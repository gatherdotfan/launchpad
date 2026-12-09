//! The launchpad program (build/launchpad.so) in LiteSVM: Agave's runtime with the real SPL Token,
//! Token-2022 and associated token account programs.
//!
//! The whole life of a launch (config, launch with a creator buy, the anti-snipe window, trading,
//! the final buy with Graduate in the same transaction, the AMM, sweep, claim, buyback and burn) is run
//! and every amount compared with the spec's formulas, worked out here independently, to the lamport.
//! Then every attack in spec §10.5 is tried, and a random run checks after each step that each SOL
//! vault holds exactly its reserve plus its ledgers.
//!
//!     cargo run --release --manifest-path tests/Cargo.toml --bin launchpad

use {
    litesvm::LiteSVM,
    solana_account::Account,
    solana_clock::Clock,
    solana_address::{address, Address},
    solana_instruction::{account_meta::AccountMeta, Instruction},
    solana_keypair::Keypair,
    solana_message::Message,
    solana_signer::Signer,
    solana_transaction::Transaction,
};

const TOKEN: Address = address!("TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA");
const TOKEN_2022: Address = address!("TokenzQdBNbLqP5VEhdkAS6EPFLC1PHnBqCXEpPxuEb");
const ATA: Address = address!("ATokenGPvbdGVxr1b2hvZbsiqW5xWH25efTNsLJA8knL");
const SYSTEM: Address = address!("11111111111111111111111111111111");
const WSOL: Address = address!("So11111111111111111111111111111111111111112");
const LOADER3: Address = address!("BPFLoaderUpgradeab1e11111111111111111111111");
const INCINERATOR: Address = address!("1nc1nerator11111111111111111111111111111111");

const SUPPLY: u64 = 1_000_000_000_000_000;
const CURVE_TOKENS: u64 = 800_000_000_000_000;
const AMM_TOKENS: u64 = 200_000_000_000_000;
const VIRT_TOKENS: u64 = 266_666_666_666_666;
const SOL: u64 = 1_000_000_000;

// pool offsets
const RES_A: usize = 208;
const RES_B: usize = 216;
const SHARES: usize = 224;
const VIRT_A: usize = 232;
const VIRT_B: usize = 240;
const FEE: usize = 12;
const PHASE: usize = 257;
const LAUNCH_SLOT: usize = 312;
const LOCKED: usize = 328;
const CREATOR_OWED: usize = 336;
const BUYBACK_OWED: usize = 344;
const TREASURY_OWED: usize = 352;

// ---------------------------------------------------------------- the spec's formulas (§5, §6)

fn mul_div(a: u64, b: u64, d: u64) -> u64 { (a as u128 * b as u128 / d as u128) as u64 }
fn mul_div_ceil(a: u64, b: u64, d: u64) -> u64 { ((a as u128 * b as u128 + d as u128 - 1) / d as u128) as u64 }

/// (fee, creator, buyback, treasury)
fn fee_split(leg: u64, fee_bps: u64, creator_bps: u64) -> (u64, u64, u64, u64) {
    let fee = mul_div_ceil(leg, fee_bps, 10_000);
    let creator = mul_div(leg, creator_bps, 10_000).min(fee);
    let protocol = fee - creator;
    let buyback = protocol / 2;
    (fee, creator, buyback, protocol - buyback)
}
fn surcharge(start: u64, slots: u64, elapsed: u64) -> u64 {
    if elapsed >= slots { 0 } else { start * (slots - elapsed) / slots }
}
/// A curve buy: (tokens out, SOL in to the reserve, SOL the fee is on, total paid)
fn curve_buy(x: u64, y: u64, real: u64, gross: u64, fee_bps: u64, creator_bps: u64) -> (u64, u64, u64, u64) {
    let (fee, ..) = fee_split(gross, fee_bps, creator_bps);
    let net = gross - fee;
    let out = mul_div(y, net, x + net);
    if out >= real {
        let need = mul_div_ceil(x, real, y - real);
        let (f2, ..) = fee_split(need, fee_bps, creator_bps);
        (real, need, need, need + f2)
    } else {
        (out, net, gross, gross)
    }
}
fn swap_out(res_in: u64, res_out: u64, amount_in: u64, fee: u64) -> u64 {
    let after = amount_in as u128 * (10000 - fee) as u128 / 10000;
    (after * res_out as u128 / (res_in as u128 + after)) as u64
}
fn isqrt(x: u128) -> u64 {
    if x <= 1 { return x as u64; }
    let mut y = (x as f64).sqrt() as u128;
    while y * y > x { y -= 1; }
    while (y + 1) * (y + 1) <= x { y += 1; }
    y as u64
}
/// ⌊√(a·b)⌋, exactly (the product in 128 bits)
fn first_shares(a: u64, b: u64) -> u64 { isqrt(a as u128 * b as u128) }

// ---------------------------------------------------------------- checks

struct Checks { passed: u32, failed: u32 }
impl Checks {
    fn check(&mut self, name: &str, ok: bool, detail: impl std::fmt::Display) {
        if ok { self.passed += 1; println!("  ok   {name}"); } else { self.failed += 1; println!("  FAIL {name}: {detail}"); }
    }
    fn refused(&mut self, name: &str, r: Result<u64, String>) {
        let ok = r.is_err();
        let d = match &r { Ok(_) => "it went through".to_string(), Err(e) => e.clone() };
        self.check(&format!("refused: {name}"), ok, d);
    }
    fn custom(&mut self, name: &str, r: Result<u64, String>, code: u32) {
        let want = format!("Custom({code})");
        let ok = matches!(&r, Err(e) if e.contains(&want));
        let d = match &r { Ok(_) => "it went through".to_string(), Err(e) => e.clone() };
        self.check(&format!("refused ({want}): {name}"), ok, d);
    }
}

// ---------------------------------------------------------------- the chain

struct Chain { svm: LiteSVM, payer: Keypair, program: Address }

impl Chain {
    fn new(so: &[u8], upgrade_authority: &Address) -> Chain {
        let mut svm = LiteSVM::new();
        let payer = Keypair::new();
        let program = Address::new_unique();
        svm.add_program(program, so).expect("the program does not load");
        // LiteSVM deploys with no upgrade authority: record one, as `solana program deploy` would
        let (pd, _) = Address::find_program_address(&[program.as_ref()], &LOADER3);
        let mut acc = svm.get_account(&pd).unwrap();
        acc.data[12] = 1;
        acc.data[13..45].copy_from_slice(upgrade_authority.as_ref());
        svm.set_account(pd, acc).unwrap();
        svm.airdrop(&payer.pubkey(), 10_000 * SOL).unwrap();
        // the native mint, as on every cluster
        let mut m = vec![0u8; 82];
        m[44] = 9;
        m[45] = 1;
        svm.set_account(WSOL, Account { lamports: 1_461_600, data: m, owner: TOKEN, ..Default::default() }).unwrap();
        Chain { svm, payer, program }
    }
    /// The loader's input for `ix` as the runtime serializes it for this program (aligned format: each account's
    /// flags, key, owner, lamports, length, data, 10 KiB of room, padding to 8, rent epoch; then the data and the
    /// program id), from the accounts as they are now.
    fn input(&self, ix: &Instruction) -> Vec<u8> {
        let mut b: Vec<u8> = Vec::new();
        b.extend_from_slice(&(ix.accounts.len() as u64).to_le_bytes());
        for (i, m) in ix.accounts.iter().enumerate() {
            if let Some(j) = ix.accounts[..i].iter().position(|x| x.pubkey == m.pubkey) {
                b.push(j as u8);
                b.extend_from_slice(&[0u8; 7]);
                continue;
            }
            let a = self.svm.get_account(&m.pubkey).unwrap_or_default();
            // the message's flags: the fee payer signs and is writable wherever it appears
            let payer = m.pubkey == self.payer.pubkey();
            let signer = payer || ix.accounts.iter().any(|x| x.pubkey == m.pubkey && x.is_signer);
            let writable = payer || ix.accounts.iter().any(|x| x.pubkey == m.pubkey && x.is_writable);
            b.extend_from_slice(&[0xff, signer as u8, writable as u8, a.executable as u8, 0, 0, 0, 0]);
            b.extend_from_slice(m.pubkey.as_ref());
            b.extend_from_slice(a.owner.as_ref());
            b.extend_from_slice(&a.lamports.to_le_bytes());
            b.extend_from_slice(&(a.data.len() as u64).to_le_bytes());
            b.extend_from_slice(&a.data);
            b.extend(std::iter::repeat(0u8).take(10240 + (8 - a.data.len() % 8) % 8));
            b.extend_from_slice(&a.rent_epoch.to_le_bytes());
        }
        b.extend_from_slice(&(ix.data.len() as u64).to_le_bytes());
        b.extend_from_slice(&ix.data);
        b.extend_from_slice(self.program.as_ref());
        b
    }
    /// With `LAUNCHPAD_DUMP=dir`, the first successful run of each instruction sent alone is written to
    /// `dir/<name>.bin` for `LaunchpadProofs/Witness.lean`: the clock (time and slot), the input, and the data after the run of each
    /// account the program owns (to compare with the source model's).
    fn dump(&self, ix: &Instruction, input: &[u8], dir: &str) {
        let op = ix.data.first().copied().unwrap_or(255);
        let names = ["init-config", "update-params", "set-role", "set-lean-pool", "launch", "buy", "sell", "graduate",
            "open-pool", "deposit", "withdraw", "swap", "sweep", "claim", "buyback"];
        let mut name = names.get(op as usize).map(|x| x.to_string()).unwrap_or(format!("op{op}"));
        if op == 4 { name += if ix.data[2..10].iter().any(|&x| x != 0) { "-with-buy" } else { "-no-buy" }; }
        if op == 2 { name += &format!("-{}", ix.data[1]); }
        let path = format!("{dir}/{name}.bin");
        if std::path::Path::new(&path).exists() { return; }
        let clock: Clock = self.svm.get_sysvar();
        let mut f: Vec<u8> = Vec::new();
        f.extend_from_slice(b"LPW2");
        f.extend_from_slice(&(clock.unix_timestamp as u64).to_le_bytes());
        f.extend_from_slice(&clock.slot.to_le_bytes());
        // the input, sparse: runs of bytes with at least 64 zeros between them
        f.extend_from_slice(&(input.len() as u64).to_le_bytes());
        let mut runs: Vec<(usize, usize)> = Vec::new();
        let mut i = 0;
        while i < input.len() {
            if input[i] == 0 { i += 1; continue; }
            let st = i;
            let mut end = i;
            while i < input.len() && i < end + 64 { if input[i] != 0 { end = i + 1; } i += 1; }
            runs.push((st, end));
            i = end;
        }
        f.extend_from_slice(&(runs.len() as u32).to_le_bytes());
        for (st, end) in &runs {
            f.extend_from_slice(&(*st as u64).to_le_bytes());
            f.extend_from_slice(&((end - st) as u32).to_le_bytes());
            f.extend_from_slice(&input[*st..*end]);
        }
        // the program's accounts after: where each one's data lies in the input, and its bytes
        let mut post: Vec<(u64, Vec<u8>)> = Vec::new();
        let mut off = 8usize;
        for (k, m) in ix.accounts.iter().enumerate() {
            if ix.accounts[..k].iter().any(|x| x.pubkey == m.pubkey) { off += 8; continue; }
            let len = u64::from_le_bytes(input[off + 80..off + 88].try_into().unwrap()) as usize;
            let after = self.svm.get_account(&m.pubkey).unwrap_or_default();
            if after.owner == self.program { post.push(((off + 88) as u64, after.data.clone())); }
            off += 88 + len + 10240 + (8 - len % 8) % 8 + 8;
        }
        f.extend_from_slice(&(post.len() as u32).to_le_bytes());
        for (o, d) in &post {
            f.extend_from_slice(&o.to_le_bytes());
            f.extend_from_slice(&(d.len() as u32).to_le_bytes());
            f.extend_from_slice(d);
        }
        std::fs::write(&path, f).expect("cannot write the dump");
    }
    fn send(&mut self, ixs: &[Instruction], signers: &[&Keypair]) -> Result<u64, String> {
        if let Ok(dir) = std::env::var("LAUNCHPAD_DUMP") {
            // each of the program's instructions, run alone on a copy of the chain after the ones before it
            for k in 0..ixs.len() {
                if ixs[k].program_id != self.program { continue; }
                let mut c2 = Chain { svm: self.svm.clone(), payer: self.payer.insecure_clone(), program: self.program };
                if k > 0 && c2.send_(&ixs[..k], signers).is_err() { continue; }
                let input = c2.input(&ixs[k]);
                if c2.send_(&ixs[k..k + 1], signers).is_ok() { c2.dump(&ixs[k], &input, &dir); }
            }
        }
        self.send_(ixs, signers)
    }
    fn send_(&mut self, ixs: &[Instruction], signers: &[&Keypair]) -> Result<u64, String> {
        self.svm.expire_blockhash();
        let mut all: Vec<Instruction> = vec![cu_limit(1_400_000)];
        all.extend_from_slice(ixs);
        let msg = Message::new(&all, Some(&self.payer.pubkey()));
        let mut keys: Vec<&Keypair> = vec![&self.payer];
        for s in signers {
            let needed = ixs.iter().any(|ix| ix.accounts.iter().any(|m| m.is_signer && m.pubkey == s.pubkey()));
            if s.pubkey() != self.payer.pubkey() && needed { keys.push(s); }
        }
        let tx = Transaction::new(&keys, msg, self.svm.latest_blockhash());
        match self.svm.send_transaction(tx) {
            Ok(m) => Ok(m.compute_units_consumed),
            Err(e) => Err(format!("{:?} {}", e.err, e.meta.logs.iter().rev().take(3).cloned().collect::<Vec<_>>().join(" | "))),
        }
    }
    fn data(&self, a: &Address) -> Vec<u8> { self.svm.get_account(a).map(|x| x.data).unwrap_or_default() }
    fn u64_at(&self, a: &Address, o: usize) -> u64 { u64::from_le_bytes(self.data(a)[o..o + 8].try_into().unwrap()) }
    fn u16_at(&self, a: &Address, o: usize) -> u64 { u16::from_le_bytes(self.data(a)[o..o + 2].try_into().unwrap()) as u64 }
    fn balance(&self, a: &Address) -> u64 { self.u64_at(a, 64) }
    fn supply(&self, mint: &Address) -> u64 { self.u64_at(mint, 36) }
    fn user(&mut self, sol: u64) -> Keypair {
        let k = Keypair::new();
        self.svm.airdrop(&k.pubkey(), sol).unwrap();
        k
    }
    fn ata_of(owner: &Address, prog: &Address, mint: &Address) -> Address {
        Address::find_program_address(&[owner.as_ref(), prog.as_ref(), mint.as_ref()], &ATA).0
    }
    fn ata(&mut self, prog: Address, mint: &Address, owner: &Address) -> Address {
        let ata = Chain::ata_of(owner, &prog, mint);
        let ix = Instruction {
            program_id: ATA,
            accounts: vec![
                AccountMeta::new(self.payer.pubkey(), true), AccountMeta::new(ata, false),
                AccountMeta::new_readonly(*owner, false), AccountMeta::new_readonly(*mint, false),
                AccountMeta::new_readonly(SYSTEM, false), AccountMeta::new_readonly(prog, false),
            ],
            data: vec![1],
        };
        self.send(&[ix], &[]).expect("the associated token account is not made");
        ata
    }
    /// `owner`'s wSOL account, holding `lamports` more of wrapped SOL.
    fn wrap(&mut self, owner: &Keypair, lamports: u64) -> Address {
        let ata = Chain::ata_of(&owner.pubkey(), &TOKEN, &WSOL);
        if self.svm.get_account(&ata).is_none() { self.ata(TOKEN, &WSOL, &owner.pubkey()); }
        if lamports > 0 {
            let ixs = [transfer_ix(&owner.pubkey(), &ata, lamports), Instruction { program_id: TOKEN, accounts: vec![AccountMeta::new(ata, false)], data: vec![17] }];
            self.send(&ixs, &[owner]).expect("SOL is not wrapped");
        }
        ata
    }
    /// A mint, its extensions' initialisation first.
    fn mint_at(&mut self, mint: Address, prog: Address, decimals: u8, authority: &Address, freeze: Option<&Address>,
               extensions: &[(Vec<u8>, usize)], lamports: u64) -> Address {
        let len = if extensions.is_empty() { 82 } else { 166 + extensions.iter().map(|e| 4 + e.1).sum::<usize>() };
        self.svm.set_account(mint, Account { lamports, data: vec![0; len], owner: prog, ..Default::default() }).unwrap();
        let mut ixs = vec![];
        for (data, _) in extensions {
            ixs.push(Instruction { program_id: prog, accounts: vec![AccountMeta::new(mint, false)], data: data.clone() });
        }
        ixs.push(init_mint_ix(prog, &mint, decimals, authority, freeze));
        self.send(&ixs, &[]).expect("the mint is not made");
        mint
    }
    fn mint_to(&mut self, prog: Address, mint: &Address, to: &Address, amount: u64) {
        let mut data = vec![7u8];
        data.extend_from_slice(&amount.to_le_bytes());
        let ix = Instruction { program_id: prog, accounts: vec![AccountMeta::new(*mint, false), AccountMeta::new(*to, false), AccountMeta::new_readonly(self.payer.pubkey(), true)], data };
        self.send(&[ix], &[]).expect("tokens are not minted");
    }
    fn new_program_account(&mut self, size: usize) -> Keypair {
        let k = Keypair::new();
        self.svm.set_account(k.pubkey(), Account { lamports: 10_000_000, data: vec![0; size], owner: self.program, ..Default::default() }).unwrap();
        k
    }
    fn slot(&self, pool: &Address) -> u64 { self.u64_at(pool, LAUNCH_SLOT) }
}

fn cu_limit(units: u32) -> Instruction {
    let mut data = vec![2u8];
    data.extend_from_slice(&units.to_le_bytes());
    Instruction { program_id: address!("ComputeBudget111111111111111111111111111111"), accounts: vec![], data }
}
fn transfer_ix(from: &Address, to: &Address, lamports: u64) -> Instruction {
    let mut data = 2u32.to_le_bytes().to_vec();
    data.extend_from_slice(&lamports.to_le_bytes());
    Instruction { program_id: SYSTEM, accounts: vec![AccountMeta::new(*from, true), AccountMeta::new(*to, false)], data }
}
fn init_mint_ix(prog: Address, mint: &Address, decimals: u8, authority: &Address, freeze: Option<&Address>) -> Instruction {
    let mut data = vec![20u8, decimals];
    data.extend_from_slice(authority.as_ref());
    match freeze { Some(f) => { data.push(1); data.extend_from_slice(f.as_ref()); } None => data.push(0) }
    Instruction { program_id: prog, accounts: vec![AccountMeta::new(*mint, false)], data }
}
/// Token-2022 `InitializeMetadataPointer(authority: none, address: mint)`.
fn metadata_pointer_ix(mint: &Address) -> (Vec<u8>, usize) {
    let mut d = vec![39u8, 0];
    d.extend_from_slice(&[0u8; 32]);
    d.extend_from_slice(mint.as_ref());
    (d, 64)
}

// ---------------------------------------------------------------- the protocol

struct Proto {
    admin: Keypair,
    keeper: Keypair,
    config: Address,
    config_bump: u8,
    gauth: Address,
    gauth_bump: u8,
    buyback_vault: Address,
    burn: Address,
    _treasury_owner: Keypair,
    treasury: Address,
    lean: Address,
}

fn init_config_ix(c: &Chain, p: &Proto, signer: &Address, cfg_bump: u8) -> Instruction {
    let (pd, _) = Address::find_program_address(&[c.program.as_ref()], &LOADER3);
    Instruction {
        program_id: c.program,
        accounts: vec![
            AccountMeta::new(*signer, true), AccountMeta::new(p.config, false),
            AccountMeta::new_readonly(c.program, false), AccountMeta::new_readonly(pd, false),
            AccountMeta::new(p.gauth, false), AccountMeta::new_readonly(WSOL, false),
            AccountMeta::new_readonly(p.buyback_vault, false), AccountMeta::new_readonly(p.lean, false),
            AccountMeta::new_readonly(p.burn, false), AccountMeta::new_readonly(p.treasury, false),
            AccountMeta::new_readonly(p.keeper.pubkey(), false), AccountMeta::new_readonly(SYSTEM, false),
            AccountMeta::new_readonly(TOKEN, false), AccountMeta::new_readonly(TOKEN_2022, false),
        ],
        data: vec![0, cfg_bump, p.gauth_bump],
    }
}

fn params_ix(c: &Chain, p: &Proto, admin: &Address, bps: [u16; 8], graduation: u64, max_buyback: u64) -> Instruction {
    params_interval_ix(c, p, admin, bps, graduation, max_buyback, 0)
}

fn params_interval_ix(c: &Chain, p: &Proto, admin: &Address, bps: [u16; 8], graduation: u64, max_buyback: u64, interval: u64) -> Instruction {
    let mut data = vec![1u8];
    for b in bps { data.extend_from_slice(&b.to_le_bytes()); }
    data.extend_from_slice(&graduation.to_le_bytes());
    data.extend_from_slice(&max_buyback.to_le_bytes());
    data.extend_from_slice(&interval.to_le_bytes());
    Instruction { program_id: c.program, accounts: vec![AccountMeta::new_readonly(*admin, true), AccountMeta::new(p.config, false)], data }
}

#[derive(Clone)]
struct Pool {
    key: Address,
    auth: Address,
    bump: u8,
    mint: Address,
    prog_a: Address,
    vault_a: Address,
    vault_b: Address,
    lp_mint: Address,
}

/// Everything a launch needs made before `Launch`: the Token-2022 mint (metadata pointer to itself, minted
/// by the pool's authority alone, no freeze), the pool account, the vaults and the LP mint.
fn prepare_launch(c: &mut Chain) -> (Pool, Keypair) {
    let key = c.new_program_account(512);
    let (auth, bump) = Address::find_program_address(&[b"auth", key.pubkey().as_ref()], &c.program);
    let mint = Address::new_unique();
    c.mint_at(mint, TOKEN_2022, 6, &auth, None, &[metadata_pointer_ix(&mint)], 20_000_000);
    let vault_a = c.ata(TOKEN_2022, &mint, &auth);
    let vault_b = c.ata(TOKEN, &WSOL, &auth);
    let lp_mint = c.mint_at(Address::new_unique(), TOKEN, 6, &auth, None, &[], 1_461_600);
    (Pool { key: key.pubkey(), auth, bump, mint, prog_a: TOKEN_2022, vault_a, vault_b, lp_mint }, key)
}

fn launch_ix(c: &Chain, p: &Proto, pool: &Pool, creator: &Address, dev_buy: u64, dev_min: u64, name: &str, symbol: &str, uri: &str) -> Instruction {
    let mut data = vec![4u8, pool.bump];
    data.extend_from_slice(&dev_buy.to_le_bytes());
    data.extend_from_slice(&dev_min.to_le_bytes());
    data.extend_from_slice(&[name.len() as u8, symbol.len() as u8, uri.len() as u8]);
    data.extend_from_slice(name.as_bytes());
    data.extend_from_slice(symbol.as_bytes());
    data.extend_from_slice(uri.as_bytes());
    Instruction {
        program_id: c.program,
        accounts: vec![
            AccountMeta::new(*creator, true), AccountMeta::new(pool.mint, false), AccountMeta::new(pool.key, true),
            AccountMeta::new(pool.auth, false), AccountMeta::new(pool.vault_a, false), AccountMeta::new(pool.vault_b, false),
            AccountMeta::new_readonly(pool.lp_mint, false), AccountMeta::new(p.config, false), AccountMeta::new_readonly(WSOL, false),
            AccountMeta::new_readonly(SYSTEM, false), AccountMeta::new_readonly(TOKEN, false), AccountMeta::new_readonly(TOKEN_2022, false),
            AccountMeta::new(Chain::ata_of(creator, &TOKEN_2022, &pool.mint), false), AccountMeta::new(Chain::ata_of(creator, &TOKEN, &WSOL), false),
        ],
        data,
    }
}

fn trade_ix(c: &Chain, pool: &Pool, user: &Address, op: u8, amount: u64, min: u64) -> Instruction {
    let mut data = vec![op];
    data.extend_from_slice(&amount.to_le_bytes());
    data.extend_from_slice(&min.to_le_bytes());
    Instruction {
        program_id: c.program,
        accounts: vec![
            AccountMeta::new_readonly(*user, true), AccountMeta::new(pool.key, false), AccountMeta::new_readonly(pool.auth, false),
            AccountMeta::new_readonly(pool.mint, false), AccountMeta::new_readonly(WSOL, false),
            AccountMeta::new(pool.vault_a, false), AccountMeta::new(pool.vault_b, false),
            AccountMeta::new(Chain::ata_of(user, &pool.prog_a, &pool.mint), false), AccountMeta::new(Chain::ata_of(user, &TOKEN, &WSOL), false),
            AccountMeta::new_readonly(TOKEN_2022, false), AccountMeta::new_readonly(TOKEN, false),
        ],
        data,
    }
}

fn graduate_ix(c: &Chain, p: &Proto, pool: &Pool) -> Instruction {
    Instruction { program_id: c.program, accounts: vec![AccountMeta::new(pool.key, false), AccountMeta::new(p.config, false)], data: vec![7] }
}

fn swap_ix(c: &Chain, pool: &Pool, user: &Address, sol_in: bool, amount: u64, min: u64) -> Instruction {
    let mut data = vec![11u8, if sol_in { 1 } else { 0 }];
    data.extend_from_slice(&amount.to_le_bytes());
    data.extend_from_slice(&min.to_le_bytes());
    Instruction {
        program_id: c.program,
        accounts: vec![
            AccountMeta::new_readonly(*user, true), AccountMeta::new(pool.key, false), AccountMeta::new_readonly(pool.auth, false),
            AccountMeta::new_readonly(pool.mint, false), AccountMeta::new_readonly(WSOL, false),
            AccountMeta::new(pool.vault_a, false), AccountMeta::new(pool.vault_b, false),
            AccountMeta::new(Chain::ata_of(user, &pool.prog_a, &pool.mint), false), AccountMeta::new(Chain::ata_of(user, &TOKEN, &WSOL), false),
            AccountMeta::new_readonly(pool.prog_a, false), AccountMeta::new_readonly(TOKEN, false),
        ],
        data,
    }
}

fn liquidity_ix(c: &Chain, pool: &Pool, user: &Address, op: u8, x: u64, y: u64, z: u64) -> Instruction {
    let mut data = vec![op];
    for v in [x, y, z] { data.extend_from_slice(&v.to_le_bytes()); }
    Instruction {
        program_id: c.program,
        accounts: vec![
            AccountMeta::new_readonly(*user, true), AccountMeta::new(pool.key, false), AccountMeta::new_readonly(pool.auth, false),
            AccountMeta::new_readonly(pool.mint, false), AccountMeta::new_readonly(WSOL, false),
            AccountMeta::new(pool.vault_a, false), AccountMeta::new(pool.vault_b, false),
            AccountMeta::new(Chain::ata_of(user, &pool.prog_a, &pool.mint), false), AccountMeta::new(Chain::ata_of(user, &TOKEN, &WSOL), false),
            AccountMeta::new(pool.lp_mint, false), AccountMeta::new(Chain::ata_of(user, &TOKEN, &pool.lp_mint), false),
            AccountMeta::new_readonly(TOKEN, false), AccountMeta::new_readonly(pool.prog_a, false), AccountMeta::new_readonly(TOKEN, false),
        ],
        data,
    }
}

fn open_pool_ix(c: &Chain, p: &Proto, pool: &Pool, mint_b: &Address) -> Instruction {
    Instruction {
        program_id: c.program,
        accounts: vec![
            AccountMeta::new(pool.key, true), AccountMeta::new(pool.auth, false), AccountMeta::new_readonly(pool.mint, false),
            AccountMeta::new_readonly(*mint_b, false), AccountMeta::new_readonly(pool.vault_a, false), AccountMeta::new_readonly(pool.vault_b, false),
            AccountMeta::new_readonly(pool.lp_mint, false), AccountMeta::new_readonly(SYSTEM, false), AccountMeta::new_readonly(TOKEN, false),
            AccountMeta::new_readonly(pool.prog_a, false), AccountMeta::new_readonly(p.config, false),
        ],
        data: vec![8, pool.bump],
    }
}

fn sweep_ix(c: &Chain, p: &Proto, pool: &Pool, buyback: &Address, treasury: &Address) -> Instruction {
    Instruction {
        program_id: c.program,
        accounts: vec![
            AccountMeta::new(pool.key, false), AccountMeta::new_readonly(pool.auth, false), AccountMeta::new_readonly(WSOL, false),
            AccountMeta::new(pool.vault_b, false), AccountMeta::new(p.config, false), AccountMeta::new(*buyback, false),
            AccountMeta::new(*treasury, false), AccountMeta::new_readonly(TOKEN, false),
        ],
        data: vec![12],
    }
}

fn claim_ix(c: &Chain, p: &Proto, pool: &Pool, creator: &Address, dest: &Address) -> Instruction {
    Instruction {
        program_id: c.program,
        accounts: vec![
            AccountMeta::new_readonly(*creator, true), AccountMeta::new(pool.key, false), AccountMeta::new_readonly(pool.auth, false),
            AccountMeta::new_readonly(WSOL, false), AccountMeta::new(pool.vault_b, false), AccountMeta::new(*dest, false),
            AccountMeta::new_readonly(TOKEN, false), AccountMeta::new(p.config, false),
        ],
        data: vec![13],
    }
}

fn buyback_ix(c: &Chain, p: &Proto, lean_pool: &Pool, keeper: &Address, max_in: u64, min_out: u64) -> Instruction {
    let mut data = vec![14u8];
    data.extend_from_slice(&max_in.to_le_bytes());
    data.extend_from_slice(&min_out.to_le_bytes());
    Instruction {
        program_id: c.program,
        accounts: vec![
            AccountMeta::new_readonly(*keeper, true), AccountMeta::new(p.config, false), AccountMeta::new_readonly(p.gauth, false),
            AccountMeta::new(p.buyback_vault, false), AccountMeta::new(lean_pool.key, false), AccountMeta::new_readonly(lean_pool.auth, false),
            AccountMeta::new(lean_pool.vault_a, false), AccountMeta::new(lean_pool.vault_b, false), AccountMeta::new(p.lean, false),
            AccountMeta::new_readonly(WSOL, false), AccountMeta::new(p.burn, false), AccountMeta::new_readonly(TOKEN, false),
            AccountMeta::new_readonly(TOKEN_2022, false),
        ],
        data,
    }
}

/// The SOL vault invariant (§5.5): vault = reserve + the three ledgers.
fn solvent(c: &Chain, pool: &Pool) -> bool {
    c.balance(&pool.vault_b) == c.u64_at(&pool.key, RES_B) + c.u64_at(&pool.key, CREATOR_OWED) + c.u64_at(&pool.key, BUYBACK_OWED) + c.u64_at(&pool.key, TREASURY_OWED)
}

/// The pool's three ledgers.
fn ledgers(c: &Chain, pool: &Address) -> (u64, u64, u64) {
    (c.u64_at(pool, CREATOR_OWED), c.u64_at(pool, BUYBACK_OWED), c.u64_at(pool, TREASURY_OWED))
}

// ---------------------------------------------------------------- the run

fn main() {
    let so = std::fs::read(std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../build/launchpad.so")).expect("build/launchpad.so: run make first");
    let mut t = Checks { passed: 0, failed: 0 };
    let admin = Keypair::new();
    let mut c = Chain::new(&so, &admin.pubkey());
    c.svm.airdrop(&admin.pubkey(), 100 * SOL).unwrap();

    println!("Config");
    let (config, config_bump) = Address::find_program_address(&[b"config"], &c.program);
    let (gauth, gauth_bump) = Address::find_program_address(&[b"auth", config.as_ref()], &c.program);
    // LEAN's stand-in: Token-2022, 6 decimals, a metadata pointer (as the real one has), no freeze authority
    let lean_auth = c.payer.pubkey();
    let lean = Address::new_unique();
    c.mint_at(lean, TOKEN_2022, 6, &lean_auth, None, &[metadata_pointer_ix(&lean)], 10_000_000);
    let buyback_vault = c.ata(TOKEN, &WSOL, &gauth);
    let burn = c.ata(TOKEN_2022, &lean, &gauth);
    let treasury_owner = Keypair::new();
    let treasury = c.ata(TOKEN, &WSOL, &treasury_owner.pubkey());
    let p = Proto { admin, keeper: Keypair::new(), config, config_bump, gauth, gauth_bump, buyback_vault, burn, _treasury_owner: treasury_owner, treasury, lean };
    c.svm.airdrop(&p.keeper.pubkey(), SOL).unwrap();
    let rent = 3_563_520; // 384 bytes
    let stranger = c.user(10 * SOL);
    t.custom("InitConfig by anyone but the upgrade authority", {
        let ix = init_config_ix(&c, &p, &stranger.pubkey(), p.config_bump);
        c.send(&[transfer_ix(&stranger.pubkey(), &p.config, rent), ix], &[&stranger])
    }, 8);
    {
        // a Config that is a keypair signing the transaction, not the PDA: the System calls would accept its
        // signature, so the program refuses a signing Config
        let kc = Keypair::new();
        let mut ix = init_config_ix(&c, &p, &p.admin.pubkey(), p.config_bump);
        ix.accounts[1] = AccountMeta::new(kc.pubkey(), true);
        t.refused("InitConfig of a Config that signs (not the PDA)", c.send(&[transfer_ix(&p.admin.pubkey(), &kc.pubkey(), rent), ix], &[&p.admin, &kc]));
        // a LEAN mint with a freeze authority (OpenPool would refuse its pool)
        let fl = Address::new_unique();
        c.mint_at(fl, TOKEN_2022, 6, &lean_auth, Some(&lean_auth), &[metadata_pointer_ix(&fl)], 10_000_000);
        let mut ix = init_config_ix(&c, &p, &p.admin.pubkey(), p.config_bump);
        ix.accounts[7] = AccountMeta::new_readonly(fl, false);
        t.custom("InitConfig of a LEAN mint with a freeze authority", c.send(&[transfer_ix(&p.admin.pubkey(), &p.config, rent), ix], &[&p.admin]), 11);
    }
    let r = { let ix = init_config_ix(&c, &p, &p.admin.pubkey(), p.config_bump); c.send(&[transfer_ix(&p.admin.pubkey(), &p.config, rent), ix], &[&p.admin]) };
    t.check("InitConfig by the upgrade authority", r.is_ok(), format!("{r:?}"));
    t.check("Config: owned by the program, its defaults", c.svm.get_account(&p.config).map(|a| a.owner) == Some(c.program)
        && c.u16_at(&p.config, 272) == 100 && c.u16_at(&p.config, 274) == 5 && c.u64_at(&p.config, 288) == 50 * SOL && c.u64_at(&p.config, 296) == SOL / 4 && c.u64_at(&p.config, 376) == 3600, "");
    t.refused("InitConfig a second time", { let ix = init_config_ix(&c, &p, &p.admin.pubkey(), p.config_bump); c.send(&[ix], &[&p.admin]) });
    t.custom("UpdateParams by a non-admin", { let ix = params_ix(&c, &p, &stranger.pubkey(), [100, 5, 400, 25, 500, 25, 5, 5], 50 * SOL, SOL / 4); c.send(&[ix], &[&stranger]) }, 2);
    t.custom("UpdateParams above a cap (curve fee 201 bps)", { let ix = params_ix(&c, &p, &p.admin.pubkey(), [201, 5, 400, 25, 500, 25, 5, 5], 50 * SOL, SOL / 4); c.send(&[ix], &[&p.admin]) }, 3);
    t.custom("UpdateParams above a cap (AMM protocol 11 bps)", { let ix = params_ix(&c, &p, &p.admin.pubkey(), [100, 5, 400, 25, 500, 25, 11, 5], 50 * SOL, SOL / 4); c.send(&[ix], &[&p.admin]) }, 3);
    t.custom("UpdateParams above a cap (graduation 501 SOL)", { let ix = params_ix(&c, &p, &p.admin.pubkey(), [100, 5, 400, 25, 500, 25, 5, 5], 501 * SOL, SOL / 4); c.send(&[ix], &[&p.admin]) }, 3);
    let r = { let ix = params_ix(&c, &p, &p.admin.pubkey(), [100, 5, 400, 25, 500, 25, 5, 5], 50 * SOL, SOL / 4); c.send(&[ix], &[&p.admin]) };
    t.check("UpdateParams within the caps", r.is_ok(), format!("{r:?}"));
    t.custom("UpdateParams above a cap (buyback interval 7 days + 1 s)", { let ix = params_interval_ix(&c, &p, &p.admin.pubkey(), [100, 5, 400, 25, 500, 25, 5, 5], 50 * SOL, SOL / 4, 604_801); c.send(&[ix], &[&p.admin]) }, 3);

    // ---------------------------------------------------------------- the LEAN/SOL pool
    println!("The LEAN/SOL pool");
    let team = c.user(1_000 * SOL);
    let lean_pool = {
        let key = c.new_program_account(512);
        let (auth, bump) = Address::find_program_address(&[b"auth", key.pubkey().as_ref()], &c.program);
        let vault_a = c.ata(TOKEN_2022, &lean, &auth);
        let vault_b = c.ata(TOKEN, &WSOL, &auth);
        let lp_mint = c.mint_at(Address::new_unique(), TOKEN, 6, &auth, None, &[], 1_461_600);
        let pool = Pool { key: key.pubkey(), auth, bump, mint: lean, prog_a: TOKEN_2022, vault_a, vault_b, lp_mint };
        let r = { let ix = open_pool_ix(&c, &p, &pool, &WSOL); c.send(&[ix], &[&key]) };
        t.check("OpenPool LEAN / wSOL", r.is_ok(), format!("{r:?}"));
        pool
    };
    let team_lean = c.ata(TOKEN_2022, &lean, &team.pubkey());
    c.mint_to(TOKEN_2022, &lean, &team_lean, 5_000_000 * 1_000_000);
    c.wrap(&team, 50 * SOL);
    c.ata(TOKEN, &lean_pool.lp_mint, &team.pubkey());
    let r = { let ix = liquidity_ix(&c, &lean_pool, &team.pubkey(), 9, 5_000_000 * 1_000_000, 50 * SOL, 0); c.send(&[ix], &[&team]) };
    t.check("the team seeds it: 5M LEAN and 50 SOL", r.is_ok(), format!("{r:?}"));
    t.custom("SetLeanPool by a non-admin", c.send(&[Instruction { program_id: c.program, accounts: vec![AccountMeta::new_readonly(stranger.pubkey(), true), AccountMeta::new(p.config, false), AccountMeta::new_readonly(lean_pool.key, false)], data: vec![3] }], &[&stranger]), 2);
    let set_lean = |c: &mut Chain| c.send(&[Instruction { program_id: c.program, accounts: vec![AccountMeta::new_readonly(p.admin.pubkey(), true), AccountMeta::new(p.config, false), AccountMeta::new_readonly(lean_pool.key, false)], data: vec![3] }], &[&p.admin]);
    let r = set_lean(&mut c);
    t.check("SetLeanPool", r.is_ok() && c.data(&p.config)[144..176] == *lean_pool.key.as_ref(), format!("{r:?}"));
    let r = set_lean(&mut c);
    t.check("SetLeanPool again: the admin may replace the LEAN pool", r.is_ok(), format!("{r:?}"));
    let set_role = |c: &mut Chain, what: u8, target: &Address| c.send(&[Instruction { program_id: c.program, accounts: vec![AccountMeta::new_readonly(p.admin.pubkey(), true), AccountMeta::new(p.config, false), AccountMeta::new_readonly(*target, false)], data: vec![2, what] }], &[&p.admin]);
    t.refused("SetRole: the LEAN pool as keeper (BuybackAndBurn could never run)", set_role(&mut c, 0, &lean_pool.key));
    t.refused("SetRole: the buyback vault as treasury (Sweep could never run)", set_role(&mut c, 2, &p.buyback_vault));
    t.refused("SetRole: an admin that does not sign", set_role(&mut c, 1, &stranger.pubkey()));
    {
        let next = Keypair::new();
        let hand = |c: &mut Chain, from: &Keypair, to: &Keypair| c.send(&[Instruction { program_id: c.program, accounts: vec![AccountMeta::new_readonly(from.pubkey(), true), AccountMeta::new(p.config, false), AccountMeta::new_readonly(to.pubkey(), true)], data: vec![2, 1] }], &[from, to]);
        let r = hand(&mut c, &p.admin, &next);
        t.check("SetRole: a new admin, signing", r.is_ok() && c.data(&p.config)[16..48] == *next.pubkey().as_ref(), format!("{r:?}"));
        let r = hand(&mut c, &next, &p.admin);
        t.check("SetRole: and back", r.is_ok() && c.data(&p.config)[16..48] == *p.admin.pubkey().as_ref(), format!("{r:?}"));
    }

    // ---------------------------------------------------------------- a launch
    println!("Launch");
    let creator = c.user(100 * SOL);
    let (pool, pool_key) = prepare_launch(&mut c);
    c.wrap(&creator, 2 * SOL);
    c.ata(TOKEN_2022, &pool.mint, &creator.pubkey());
    let dev_buy = SOL / 2; // about 3% of the supply: within the 5% cap (5% costs about 0.82 SOL)
    let uri = "ipfs://bafkreihdwdcefgh4dqkjv67uzcmw7ojee6xedzdetojuzjevtenxquvyku";
    let launches0 = c.u64_at(&p.config, 352);
    // a creator buy over the cap: set the cap at 1% for one try
    {
        let ix = params_ix(&c, &p, &p.admin.pubkey(), [100, 5, 400, 25, 100, 25, 5, 5], 50 * SOL, SOL / 4);
        c.send(&[ix], &[&p.admin]).unwrap();
        let r = { let ix = launch_ix(&c, &p, &pool, &creator.pubkey(), dev_buy, 0, "Test Coin", "TEST", uri); c.send(&[ix], &[&creator, &pool_key]) };
        t.custom("a creator buy over the cap (1% cap, ~3% bought)", r, 12);
        let ix = params_ix(&c, &p, &p.admin.pubkey(), [100, 5, 400, 25, 500, 25, 5, 5], 50 * SOL, SOL / 4);
        c.send(&[ix], &[&p.admin]).unwrap();
    }
    t.refused("Launch not signed by the pool", { let mut ix = launch_ix(&c, &p, &pool, &creator.pubkey(), 0, 0, "Test Coin", "TEST", uri); ix.accounts[2].is_signer = false; c.send(&[ix], &[&creator]) });
    t.custom("Launch with a 33-byte name", { let ix = launch_ix(&c, &p, &pool, &creator.pubkey(), 0, 0, &"x".repeat(33), "TEST", uri); c.send(&[ix], &[&creator, &pool_key]) }, 15);
    {
        // a mint with a freeze authority is refused
        let (bad, bad_key) = prepare_launch(&mut c);
        let fm = Address::new_unique();
        c.mint_at(fm, TOKEN_2022, 6, &bad.auth, Some(&creator.pubkey()), &[metadata_pointer_ix(&fm)], 20_000_000);
        let bad = Pool { mint: fm, vault_a: c.ata(TOKEN_2022, &fm, &bad.auth), ..bad };
        c.ata(TOKEN_2022, &fm, &creator.pubkey());
        t.custom("Launch of a mint with a freeze authority", { let ix = launch_ix(&c, &p, &bad, &creator.pubkey(), 0, 0, "Bad", "BAD", uri); c.send(&[ix], &[&creator, &bad_key]) }, 11);
    }
    {
        // the creator's buy goes only to a token account of the creator's
        let elsewhere = c.ata(TOKEN_2022, &pool.mint, &stranger.pubkey());
        let mut ix = launch_ix(&c, &p, &pool, &creator.pubkey(), dev_buy, 0, "Test Coin", "TEST", uri);
        ix.accounts[12] = AccountMeta::new(elsewhere, false);
        t.custom("a creator buy into someone else's token account", c.send(&[ix], &[&creator, &pool_key]), 7);
    }
    let wsol_before = c.balance(&Chain::ata_of(&creator.pubkey(), &TOKEN, &WSOL));
    let r = { let ix = launch_ix(&c, &p, &pool, &creator.pubkey(), dev_buy, 0, "Test Coin", "TEST", uri); c.send(&[ix], &[&creator, &pool_key]) };
    t.check("Launch with a creator buy of 0.5 SOL", r.is_ok(), format!("{r:?}"));
    t.check("the pool records its Config", c.data(&pool.key)[400..432] == *p.config.as_ref(), "");
    println!("       compute: {:?}", r);
    let m = c.data(&pool.mint);
    t.check("the supply is 1,000,000,000 tokens", c.supply(&pool.mint) == SUPPLY, c.supply(&pool.mint));
    t.check("no mint authority, no freeze authority", m[0..4] == [0, 0, 0, 0] && m[46..50] == [0, 0, 0, 0], "");
    // the token metadata entry (type 19): update authority none, then the name, symbol and uri
    let meta = {
        let mut o = 166; let mut found = None;
        while o + 4 <= m.len() {
            let ty = u16::from_le_bytes([m[o], m[o + 1]]); let len = u16::from_le_bytes([m[o + 2], m[o + 3]]) as usize;
            if ty == 19 { found = Some(m[o + 4..o + 4 + len].to_vec()); break; }
            if ty == 0 { break; }
            o += 4 + len;
        }
        found.unwrap_or_default()
    };
    let has = |s: &[u8]| meta.windows(s.len()).any(|w| w == s);
    t.check("the metadata: name, symbol, uri", has(b"Test Coin") && has(b"TEST") && has(uri.as_bytes()), meta.len());
    t.check("the metadata's update authority is none", meta.len() >= 64 && meta[0..32] == [0u8; 32], "");
    t.check("Config counts the launch", c.u64_at(&p.config, 352) == launches0 + 1, "");
    // the creator buy, at the curve fee with no surcharge
    let g = 50 * SOL;
    let (vs, vt) = (g / 3, VIRT_TOKENS);
    let (out, net, leg, paid) = curve_buy(vs, vt + CURVE_TOKENS, CURVE_TOKENS, dev_buy, 100, 5);
    let (fee, cr, bb, tr) = fee_split(leg, 100, 5);
    t.check("the creator buy pays what the formula says", wsol_before - c.balance(&Chain::ata_of(&creator.pubkey(), &TOKEN, &WSOL)) == paid && paid == net + fee, format!("{paid}"));
    t.check("the creator gets the tokens the formula says", c.balance(&Chain::ata_of(&creator.pubkey(), &TOKEN_2022, &pool.mint)) == out, format!("{out}"));
    t.check("0.5 SOL: 0.00025 to the creator, 0.002375 buyback, 0.002375 treasury", (fee, cr, bb, tr) == (5_000_000, 250_000, 2_375_000, 2_375_000) && ledgers(&c, &pool.key) == (cr, bb, tr), format!("{:?}", (fee, cr, bb, tr)));
    t.check("the curve: tokens left, SOL in, virtual reserves", c.u64_at(&pool.key, RES_A) == CURVE_TOKENS - out && c.u64_at(&pool.key, RES_B) == net
        && c.u64_at(&pool.key, VIRT_A) == vt && c.u64_at(&pool.key, VIRT_B) == vs, "");
    t.check("SOL vault = reserve + ledgers", solvent(&c, &pool), "");

    // ---------------------------------------------------------------- the anti-snipe window
    println!("Curve trading");
    let launch_slot = c.slot(&pool.key);
    let traders: Vec<Keypair> = (0..4).map(|_| c.user(200 * SOL)).collect();
    for u in &traders { c.wrap(u, 100 * SOL); c.ata(TOKEN_2022, &pool.mint, &u.pubkey()); }
    let snipe = |c: &mut Chain, t: &mut Checks, u: &Keypair, elapsed: u64, gross: u64| {
        c.svm.warp_to_slot(launch_slot + elapsed);
        let d = c.data(&pool.key);
        let x = u64::from_le_bytes(d[RES_B..RES_B + 8].try_into().unwrap()) + vs;
        let real = u64::from_le_bytes(d[RES_A..RES_A + 8].try_into().unwrap());
        let led0 = ledgers(c, &pool.key);
        let tok0 = c.balance(&Chain::ata_of(&u.pubkey(), &TOKEN_2022, &pool.mint));
        let bps = 100 + surcharge(400, 25, elapsed);
        let (out, _net, leg, _paid) = curve_buy(x, vt + real, real, gross, bps, 5);
        let (_, cr, bb, tr) = fee_split(leg, bps, 5);
        let r = { let ix = trade_ix(c, &pool, &u.pubkey(), 5, gross, out); c.send(&[ix], &[u]) };
        let led = ledgers(c, &pool.key);
        t.check(&format!("buy {} slot(s) after launch: {} bps", elapsed, bps), r.is_ok()
            && c.balance(&Chain::ata_of(&u.pubkey(), &TOKEN_2022, &pool.mint)) - tok0 == out
            && (led.0 - led0.0, led.1 - led0.1, led.2 - led0.2) == (cr, bb, tr), format!("{r:?}"));
    };
    snipe(&mut c, &mut t, &traders[0], 0, SOL);
    snipe(&mut c, &mut t, &traders[1], 10, SOL);
    snipe(&mut c, &mut t, &traders[2], 24, SOL);
    snipe(&mut c, &mut t, &traders[3], 25, SOL);
    t.check("the surcharge only falls: 400, 384, 240, 16, 0", (0..=25).all(|e| surcharge(400, 25, e + 1) <= surcharge(400, 25, e)) && surcharge(400, 25, 25) == 0, "");
    c.svm.warp_to_slot(launch_slot + 100);
    // a sale
    {
        let u = &traders[0];
        let held = c.balance(&Chain::ata_of(&u.pubkey(), &TOKEN_2022, &pool.mint));
        let sell = held / 2;
        let d = c.data(&pool.key);
        let res_b = u64::from_le_bytes(d[RES_B..RES_B + 8].try_into().unwrap());
        let real = u64::from_le_bytes(d[RES_A..RES_A + 8].try_into().unwrap());
        let gross = mul_div(vs + res_b, sell, vt + real + sell);
        let (fee, cr, bb, tr) = fee_split(gross, 100, 5);
        let w0 = c.balance(&Chain::ata_of(&u.pubkey(), &TOKEN, &WSOL));
        let led0 = ledgers(&c, &pool.key);
        t.custom("a sale below its minimum", { let ix = trade_ix(&c, &pool, &u.pubkey(), 6, sell, gross - fee + 1); c.send(&[ix], &[u]) }, 5);
        let r = { let ix = trade_ix(&c, &pool, &u.pubkey(), 6, sell, gross - fee); c.send(&[ix], &[u]) };
        let led = ledgers(&c, &pool.key);
        t.check("a sale pays gross − fee, the fee to the ledgers", r.is_ok() && c.balance(&Chain::ata_of(&u.pubkey(), &TOKEN, &WSOL)) - w0 == gross - fee
            && (led.0 - led0.0, led.1 - led0.1, led.2 - led0.2) == (cr, bb, tr), format!("{r:?}"));
        t.check("SOL vault = reserve + ledgers", solvent(&c, &pool), "");
    }
    t.refused("Swap on a curve (not an AMM pool yet)", { let ix = swap_ix(&c, &pool, &traders[1].pubkey(), true, SOL, 0); c.send(&[ix], &[&traders[1]]) });
    t.custom("Graduate before the curve completes", c.send(&[graduate_ix(&c, &p, &pool)], &[]), 4);

    // ---------------------------------------------------------------- the final buy, and Graduate in the same transaction
    println!("Graduation");
    let whale = c.user(200 * SOL);
    c.wrap(&whale, 80 * SOL);
    c.ata(TOKEN_2022, &pool.mint, &whale.pubkey());
    c.ata(TOKEN, &pool.lp_mint, &whale.pubkey());
    let d = c.data(&pool.key);
    let res_b = u64::from_le_bytes(d[RES_B..RES_B + 8].try_into().unwrap());
    let real = u64::from_le_bytes(d[RES_A..RES_A + 8].try_into().unwrap());
    let x = vs + res_b;
    let (out, need, _leg, paid) = curve_buy(x, vt + real, real, 80 * SOL, 100, 5);
    let w0 = c.balance(&Chain::ata_of(&whale.pubkey(), &TOKEN, &WSOL));
    let final_price_before = (x + need) as f64 / vt as f64; // SOL per token unit at the curve's end
    let r = { let ixs = [trade_ix(&c, &pool, &whale.pubkey(), 5, 80 * SOL, 0), graduate_ix(&c, &p, &pool)]; c.send(&ixs, &[&whale]) };
    t.check("the final buy and Graduate, in one transaction", r.is_ok(), format!("{r:?}"));
    println!("       compute: {:?}", r);
    t.check("the final buy gets every token left, and pays only what they cost", out == real
        && c.balance(&Chain::ata_of(&whale.pubkey(), &TOKEN_2022, &pool.mint)) == real && w0 - c.balance(&Chain::ata_of(&whale.pubkey(), &TOKEN, &WSOL)) == paid, format!("{paid}"));
    let res_b = c.u64_at(&pool.key, RES_B);
    t.check("the curve took in about 50 SOL", res_b.abs_diff(g) <= 2, res_b);
    t.check("phase AMM; reserves 200M tokens and the SOL; no virtual reserves", c.data(&pool.key)[PHASE] == 2 && c.u64_at(&pool.key, RES_A) == AMM_TOKENS
        && c.u64_at(&pool.key, VIRT_A) == 0 && c.u64_at(&pool.key, VIRT_B) == 0 && c.u16_at(&pool.key, FEE) == 25, "");
    let shares = first_shares(AMM_TOKENS, res_b);
    t.check("its liquidity locked: shares = ⌊√(A·B)⌋, minted to no one", c.u64_at(&pool.key, SHARES) == shares && c.u64_at(&pool.key, LOCKED) == shares && c.supply(&pool.lp_mint) == 0, shares);
    let amm_price = res_b as f64 / AMM_TOKENS as f64;
    t.check("the AMM opens at the curve's last price", (amm_price / final_price_before - 1.0).abs() < 1e-6, format!("{amm_price} vs {final_price_before}"));
    t.check("the token vault holds the 200M, the SOL vault reserve + ledgers", c.balance(&pool.vault_a) == AMM_TOKENS && solvent(&c, &pool), "");
    t.custom("Graduate a second time", c.send(&[graduate_ix(&c, &p, &pool)], &[]), 4);
    t.custom("a curve buy after graduation", { let ix = trade_ix(&c, &pool, &traders[1].pubkey(), 5, SOL, 0); c.send(&[ix], &[&traders[1]]) }, 4);

    // ---------------------------------------------------------------- the AMM
    println!("The AMM");
    {
        let u = &traders[1];
        let (ra, rb) = (c.u64_at(&pool.key, RES_A), c.u64_at(&pool.key, RES_B));
        let amount = 2 * SOL;
        let (fee, cr, bb, tr) = fee_split(amount, 10, 5);
        let out = swap_out(rb, ra, amount - fee, 25);
        let tok0 = c.balance(&Chain::ata_of(&u.pubkey(), &TOKEN_2022, &pool.mint));
        let led0 = ledgers(&c, &pool.key);
        let r = { let ix = swap_ix(&c, &pool, &u.pubkey(), true, amount, out); c.send(&[ix], &[u]) };
        let led = ledgers(&c, &pool.key);
        t.check("swap 2 SOL in: 0.05% creator, 0.05% protocol, then 0.25% LP", r.is_ok() && c.balance(&Chain::ata_of(&u.pubkey(), &TOKEN_2022, &pool.mint)) - tok0 == out
            && (led.0 - led0.0, led.1 - led0.1, led.2 - led0.2) == (cr, bb, tr) && (cr, bb + tr) == (SOL / 1000, SOL / 1000), format!("{r:?} {:?}", (cr, bb, tr)));
        let sell = out / 2;
        let (ra, rb) = (c.u64_at(&pool.key, RES_A), c.u64_at(&pool.key, RES_B));
        let gross = swap_out(ra, rb, sell, 25);
        let (fee, cr, bb, tr) = fee_split(gross, 10, 5);
        let w0 = c.balance(&Chain::ata_of(&u.pubkey(), &TOKEN, &WSOL));
        let led0 = ledgers(&c, &pool.key);
        let r = { let ix = swap_ix(&c, &pool, &u.pubkey(), false, sell, gross - fee); c.send(&[ix], &[u]) };
        let led = ledgers(&c, &pool.key);
        t.check("swap tokens for SOL: the fees from the SOL out", r.is_ok() && c.balance(&Chain::ata_of(&u.pubkey(), &TOKEN, &WSOL)) - w0 == gross - fee
            && (led.0 - led0.0, led.1 - led0.1, led.2 - led0.2) == (cr, bb, tr), format!("{r:?}"));
        t.check("SOL vault = reserve + ledgers", solvent(&c, &pool), "");
        // a later LP adds and takes out their own; the locked shares never come out
        let lp = &whale;
        let (ra, rb, s) = (c.u64_at(&pool.key, RES_A), c.u64_at(&pool.key, RES_B), c.u64_at(&pool.key, SHARES));
        let add_a = 10_000_000 * 1_000_000;
        let add_b = mul_div_ceil(add_a, rb, ra) + 1;
        let r = { let ix = liquidity_ix(&c, &pool, &lp.pubkey(), 9, add_a, add_b, 1); c.send(&[ix], &[lp]) };
        let mine = c.balance(&Chain::ata_of(&lp.pubkey(), &TOKEN, &pool.lp_mint));
        t.check("Deposit into a graduated pool", r.is_ok() && mine > 0 && c.u64_at(&pool.key, SHARES) == s + mine, format!("{r:?}"));
        t.refused("Withdraw more than one's own (into the locked shares)", { let ix = liquidity_ix(&c, &pool, &lp.pubkey(), 10, mine + 1, 0, 0); c.send(&[ix], &[lp]) });
        {
            // shares sent to the incinerator to be burnt: the token programs let anyone burn them, but no one
            // may redeem them through Withdraw
            let burnt = 1_000;
            let inc = c.ata(TOKEN, &pool.lp_mint, &INCINERATOR);
            let ix = Instruction { program_id: TOKEN, accounts: vec![AccountMeta::new(Chain::ata_of(&lp.pubkey(), &TOKEN, &pool.lp_mint), false), AccountMeta::new(inc, false), AccountMeta::new_readonly(lp.pubkey(), true)],
                data: { let mut d = vec![3u8]; d.extend_from_slice(&(burnt as u64).to_le_bytes()); d } };
            c.send(&[ix], &[lp]).unwrap();
            let thief = c.user(SOL);
            c.wrap(&thief, 0);
            c.ata(TOKEN_2022, &pool.mint, &thief.pubkey());
            let mut ix = liquidity_ix(&c, &pool, &thief.pubkey(), 10, burnt, 0, 0);
            ix.accounts[10] = AccountMeta::new(inc, false);
            t.refused("Withdraw of shares sent to the incinerator, by someone else", c.send(&[ix], &[&thief]));
            let r = { let ix = liquidity_ix(&c, &pool, &lp.pubkey(), 10, mine - burnt, 0, 0); c.send(&[ix], &[lp]) };
            t.check("Withdraw one's own shares", r.is_ok() && c.u64_at(&pool.key, SHARES) == s + burnt, format!("{r:?}"));
        }
        t.check("SOL vault = reserve + ledgers", solvent(&c, &pool), "");
    }

    // ---------------------------------------------------------------- sweep and claim
    println!("Sweep and claim");
    let (cr0, bb0, tr0) = ledgers(&c, &pool.key);
    let other = c.ata(TOKEN, &WSOL, &stranger.pubkey());
    {
        // a second Config, at another bump (only the upgrade authority can make one): a pool takes no
        // Config but its own
        let b2 = (0..p.config_bump).rev().find(|b| Address::create_program_address(&[b"config", &[*b]], &c.program).is_ok()).unwrap();
        let config2 = Address::create_program_address(&[b"config", &[b2]], &c.program).unwrap();
        let (gauth2, gauth2_bump) = Address::find_program_address(&[b"auth", config2.as_ref()], &c.program);
        let buyback2 = c.ata(TOKEN, &WSOL, &gauth2);
        let burn2 = c.ata(TOKEN_2022, &p.lean, &gauth2);
        let mut ix = init_config_ix(&c, &p, &p.admin.pubkey(), b2);
        ix.accounts[1] = AccountMeta::new(config2, false);
        ix.accounts[4] = AccountMeta::new(gauth2, false);
        ix.accounts[6] = AccountMeta::new_readonly(buyback2, false);
        ix.accounts[8] = AccountMeta::new_readonly(burn2, false);
        ix.accounts[9] = AccountMeta::new_readonly(other, false);
        ix.data = vec![0, b2, gauth2_bump];
        let r = c.send(&[transfer_ix(&p.admin.pubkey(), &config2, rent), ix], &[&p.admin]);
        t.check("a second Config, by the upgrade authority, at another bump", r.is_ok(), format!("{r:?}"));
        let mut ix = sweep_ix(&c, &p, &pool, &buyback2, &other);
        ix.accounts[4] = AccountMeta::new(config2, false);
        t.custom("a sweep of a pool through another Config", c.send(&[ix], &[]), 18);
        let mut ix = claim_ix(&c, &p, &pool, &creator.pubkey(), &Chain::ata_of(&creator.pubkey(), &TOKEN, &WSOL));
        ix.accounts[7] = AccountMeta::new(config2, false);
        t.custom("a claim through another Config", c.send(&[ix], &[&creator]), 18);
    }
    t.custom("a sweep to another treasury", { let ix = sweep_ix(&c, &p, &pool, &p.buyback_vault, &other); c.send(&[ix], &[]) }, 16);
    let (bv0, tv0) = (c.balance(&p.buyback_vault), c.balance(&p.treasury));
    let r = { let ix = sweep_ix(&c, &p, &pool, &p.buyback_vault, &p.treasury); c.send(&[ix], &[]) };
    t.check("Sweep, by anyone: the buyback and treasury ledgers to their vaults", r.is_ok() && c.balance(&p.buyback_vault) - bv0 == bb0 && c.balance(&p.treasury) - tv0 == tr0
        && ledgers(&c, &pool.key) == (cr0, 0, 0), format!("{r:?}"));
    t.check("buyback and treasury got the same, ± 1 lamport per trade", bb0.abs_diff(tr0) <= 20, format!("{bb0} {tr0}"));
    t.check("SOL vault = reserve + ledgers", solvent(&c, &pool), "");
    t.custom("a sweep with nothing to sweep", { let ix = sweep_ix(&c, &p, &pool, &p.buyback_vault, &p.treasury); c.send(&[ix], &[]) }, 14);
    let creator_wsol = Chain::ata_of(&creator.pubkey(), &TOKEN, &WSOL);
    t.refused("a claim by someone else", { let ix = claim_ix(&c, &p, &pool, &stranger.pubkey(), &other); c.send(&[ix], &[&stranger]) });
    t.custom("the creator's claim to someone else's account", { let ix = claim_ix(&c, &p, &pool, &creator.pubkey(), &other); c.send(&[ix], &[&creator]) }, 7);
    let w0 = c.balance(&creator_wsol);
    let r = { let ix = claim_ix(&c, &p, &pool, &creator.pubkey(), &creator_wsol); c.send(&[ix], &[&creator]) };
    t.check("ClaimCreatorFees: all of it, to the creator", r.is_ok() && c.balance(&creator_wsol) - w0 == cr0 && ledgers(&c, &pool.key).0 == 0, format!("{r:?}"));
    t.check("the pool's SOL vault holds its reserve exactly", c.balance(&pool.vault_b) == c.u64_at(&pool.key, RES_B), "");
    {
        // a statistic at its limit stops there; the trade still goes through
        let mut a = c.svm.get_account(&pool.key).unwrap();
        a.data[360..368].copy_from_slice(&(u64::MAX - 1).to_le_bytes());
        c.svm.set_account(pool.key, a).unwrap();
        let r = { let ix = swap_ix(&c, &pool, &creator.pubkey(), true, SOL / 100, 1); c.send(&[ix], &[&creator]) };
        t.check("a swap with the volume at its limit: it goes through, the volume stays at 2^64 - 1", r.is_ok() && c.u64_at(&pool.key, 360) == u64::MAX, format!("{r:?}"));
    }

    // ---------------------------------------------------------------- buyback and burn
    println!("Buyback and burn");
    let mut clock: Clock = c.svm.get_sysvar();
    clock.unix_timestamp = 1_800_000_000;
    c.svm.set_sysvar(&clock);
    let vault = c.balance(&p.buyback_vault);
    let (ra, rb) = (c.u64_at(&lean_pool.key, RES_A), c.u64_at(&lean_pool.key, RES_B));
    let sol_in = vault.min(SOL / 4);
    let lean_out = swap_out(rb, ra, sol_in, 25);
    let supply0 = c.supply(&lean);
    t.custom("BuybackAndBurn by anyone but the keeper", { let ix = buyback_ix(&c, &p, &lean_pool, &stranger.pubkey(), sol_in, 0); c.send(&[ix], &[&stranger]) }, 6);
    t.refused("BuybackAndBurn below its minimum LEAN", { let ix = buyback_ix(&c, &p, &lean_pool, &p.keeper.pubkey(), sol_in, lean_out + 1); c.send(&[ix], &[&p.keeper]) });
    let r = { let ix = buyback_ix(&c, &p, &lean_pool, &p.keeper.pubkey(), u64::MAX, lean_out); c.send(&[ix], &[&p.keeper]) };
    t.check("BuybackAndBurn: the vault's SOL (up to the cap) for LEAN, all of it burnt", r.is_ok(), format!("{r:?}"));
    t.check("LEAN's supply fell by exactly what was bought", supply0 - c.supply(&lean) == lean_out && c.balance(&p.burn) == 0, format!("{} vs {lean_out}", supply0 - c.supply(&lean)));
    t.check("the buyback paid only the LP fee; the vault spent exactly that", c.balance(&p.buyback_vault) == vault - sol_in && c.u64_at(&lean_pool.key, RES_B) == rb + sol_in, "");
    t.check("Config's stats: SOL spent, LEAN burnt, buybacks", c.u64_at(&p.config, 312) == sol_in && c.u64_at(&p.config, 320) == lean_out && c.u64_at(&p.config, 328) == 1, "");
    {
        // the cap: 0.25 SOL a call, whatever is asked
        let more = c.user(5 * SOL);
        let w = c.wrap(&more, 2 * SOL);
        let ix = Instruction { program_id: TOKEN, accounts: vec![AccountMeta::new(w, false), AccountMeta::new_readonly(WSOL, false), AccountMeta::new(p.buyback_vault, false), AccountMeta::new_readonly(more.pubkey(), true)],
            data: { let mut d = vec![12u8]; d.extend_from_slice(&(2 * SOL).to_le_bytes()); d.push(9); d } };
        c.send(&[ix], &[&more]).unwrap();
        let v0 = c.balance(&p.buyback_vault);
        let r = { let ix = buyback_ix(&c, &p, &lean_pool, &p.keeper.pubkey(), 2 * SOL, 1); c.send(&[ix], &[&p.keeper]) };
        t.check("one call spends at most the cap (0.25 SOL)", r.is_ok() && v0 - c.balance(&p.buyback_vault) == SOL / 4, format!("{r:?}"));
        // the admin's interval: one hour between buybacks
        let ix = params_interval_ix(&c, &p, &p.admin.pubkey(), [100, 5, 400, 25, 500, 25, 5, 5], 50 * SOL, SOL / 4, 3600);
        c.send(&[ix], &[&p.admin]).unwrap();
        let last = c.u64_at(&p.config, 304);
        t.check("the last buyback's time is recorded", last == 1_800_000_000, format!("{last}"));
        let at = |c: &mut Chain, t: i64| { let mut k: Clock = c.svm.get_sysvar(); k.unix_timestamp = t; c.svm.set_sysvar(&k); };
        at(&mut c, 1_800_000_000 + 3599);
        t.custom("a buyback within the interval", { let ix = buyback_ix(&c, &p, &lean_pool, &p.keeper.pubkey(), SOL / 10, 1); c.send(&[ix], &[&p.keeper]) }, 17);
        at(&mut c, 1_800_000_000 + 3600);
        let r = { let ix = buyback_ix(&c, &p, &lean_pool, &p.keeper.pubkey(), SOL / 10, 1); c.send(&[ix], &[&p.keeper]) };
        t.check("a buyback once the interval has passed", r.is_ok() && c.u64_at(&p.config, 304) == 1_800_003_600, format!("{r:?}"));
        let ix = params_ix(&c, &p, &p.admin.pubkey(), [100, 5, 400, 25, 500, 25, 5, 5], 50 * SOL, SOL / 4);
        c.send(&[ix], &[&p.admin]).unwrap();
    }

    // ---------------------------------------------------------------- OpenPool rules
    println!("OpenPool");
    {
        let make = |c: &mut Chain, mint: Address, prog: Address| {
            let key = c.new_program_account(512);
            let (auth, bump) = Address::find_program_address(&[b"auth", key.pubkey().as_ref()], &c.program);
            let vault_a = c.ata(prog, &mint, &auth);
            let vault_b = c.ata(TOKEN, &WSOL, &auth);
            let lp_mint = c.mint_at(Address::new_unique(), TOKEN, 6, &auth, None, &[], 1_461_600);
            (Pool { key: key.pubkey(), auth, bump, mint, prog_a: prog, vault_a, vault_b, lp_mint }, key)
        };
        let auth = c.payer.pubkey();
        let frozen = c.mint_at(Address::new_unique(), TOKEN, 6, &auth, Some(&auth), &[], 1_461_600);
        let (fp, fk) = make(&mut c, frozen, TOKEN);
        t.custom("OpenPool of a mint with a freeze authority", { let ix = open_pool_ix(&c, &p, &fp, &WSOL); c.send(&[ix], &[&fk]) }, 11);
        let usdc = c.mint_at(Address::new_unique(), TOKEN, 6, &auth, None, &[], 1_461_600);
        let other_b = c.mint_at(Address::new_unique(), TOKEN, 6, &auth, None, &[], 1_461_600);
        let (np, nk) = make(&mut c, usdc, TOKEN);
        let np2 = Pool { vault_b: c.ata(TOKEN, &other_b, &np.auth), ..np.clone() };
        t.custom("OpenPool of a pair that isn't against SOL", { let ix = open_pool_ix(&c, &p, &np2, &other_b); c.send(&[ix], &[&nk]) }, 10);
        let r = { let ix = open_pool_ix(&c, &p, &np, &WSOL); c.send(&[ix], &[&nk]) };
        t.check("OpenPool of a plain token against SOL: no creator fee", r.is_ok() && c.u16_at(&np.key, 272) == 0 && c.u16_at(&np.key, 270) == 5, format!("{r:?}"));
        // both sides on SPL Token: the two token-program accounts are one, the second a duplicate of the first
        let u = c.user(20 * SOL);
        let ua = c.ata(TOKEN, &usdc, &u.pubkey());
        c.mint_to(TOKEN, &usdc, &ua, 1_000_000 * 1_000_000);
        c.wrap(&u, 10 * SOL);
        c.ata(TOKEN, &np.lp_mint, &u.pubkey());
        let r = { let ix = liquidity_ix(&c, &np, &u.pubkey(), 9, 100_000 * 1_000_000, SOL, 0); c.send(&[ix], &[&u]) };
        t.check("a first deposit into it", r.is_ok() && c.u64_at(&np.key, SHARES) == first_shares(100_000 * 1_000_000, SOL), format!("{r:?}"));
        let a0 = c.balance(&ua);
        let r = { let ix = swap_ix(&c, &np, &u.pubkey(), true, SOL / 10, 1); c.send(&[ix], &[&u]) };
        t.check("a swap in it, SOL for the SPL Token side", r.is_ok() && c.balance(&ua) > a0, format!("{r:?}"));
    }

    // ---------------------------------------------------------------- a random run
    println!("A random run");
    {
        let (pool2, key2) = prepare_launch(&mut c);
        let ix = params_ix(&c, &p, &p.admin.pubkey(), [100, 5, 400, 25, 500, 25, 5, 5], 3 * SOL, SOL / 4);
        c.send(&[ix], &[&p.admin]).unwrap();
        let r = { let ix = launch_ix(&c, &p, &pool2, &creator.pubkey(), 0, 0, "Random", "RND", ""); c.send(&[ix], &[&creator, &key2]) };
        t.check("a second launch, graduating at 3 SOL", r.is_ok(), format!("{r:?}"));
        for u in &traders { c.ata(TOKEN_2022, &pool2.mint, &u.pubkey()); c.wrap(u, 10 * SOL); }
        let mut seed: u64 = 0x2545F4914F6CDD1D;
        let mut rnd = || { seed ^= seed << 13; seed ^= seed >> 7; seed ^= seed << 17; seed };
        let (mut ok, mut steps, mut bad) = (0u32, 0u32, 0u32);
        let mut graduated = false;
        for i in 0..400 {
            let u = &traders[(rnd() % 4) as usize];
            c.svm.warp_to_slot(c.slot(&pool2.key) + 30 + i);
            let r = if !graduated {
                if rnd() % 3 == 0 {
                    let held = c.balance(&Chain::ata_of(&u.pubkey(), &TOKEN_2022, &pool2.mint));
                    if held == 0 { continue; }
                    let ix = trade_ix(&c, &pool2, &u.pubkey(), 6, 1 + rnd() % held, 0); c.send(&[ix], &[u])
                } else {
                    let ix = trade_ix(&c, &pool2, &u.pubkey(), 5, 1_000_000 + rnd() % (SOL / 2), 0);
                    let r = c.send(&[ix, graduate_ix(&c, &p, &pool2)], &[u]);
                    if r.is_err() { let ix = trade_ix(&c, &pool2, &u.pubkey(), 5, 1_000_000 + rnd() % (SOL / 2), 0); c.send(&[ix], &[u]) } else { graduated = c.data(&pool2.key)[PHASE] == 2; r }
                }
            } else {
                let sol_in = rnd() % 2 == 0;
                let amount = if sol_in { 1_000_000 + rnd() % SOL } else { let h = c.balance(&Chain::ata_of(&u.pubkey(), &TOKEN_2022, &pool2.mint)); if h == 0 { continue; } 1 + rnd() % h };
                let k0 = c.u64_at(&pool2.key, RES_A) as u128 * c.u64_at(&pool2.key, RES_B) as u128;
                let ix = swap_ix(&c, &pool2, &u.pubkey(), sol_in, amount, 0);
                let r = c.send(&[ix], &[u]);
                if r.is_ok() && (c.u64_at(&pool2.key, RES_A) as u128 * c.u64_at(&pool2.key, RES_B) as u128) < k0 { bad += 1; }
                r
            };
            steps += 1;
            if r.is_ok() { ok += 1; }
            if !solvent(&c, &pool2) || c.balance(&pool2.vault_a) < c.u64_at(&pool2.key, RES_A) { bad += 1; }
            if i % 50 == 49 { let ix = sweep_ix(&c, &p, &pool2, &p.buyback_vault, &p.treasury); let _ = c.send(&[ix], &[]); }
        }
        t.check(&format!("{steps} random steps ({ok} went through), the curve graduated on the way"), graduated && ok > 100, format!("graduated {graduated}"));
        t.check("after every step: vault = reserve + ledgers, tokens ≥ reserve, k never fell on a swap", bad == 0, format!("{bad} bad steps"));
    }

    println!("\n{} passed, {} failed", t.passed, t.failed);
    if t.failed > 0 { std::process::exit(1); }
}
