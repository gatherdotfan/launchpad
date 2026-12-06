//! lean-amm's program (build/lean_amm.so, the code the launchpad reuses) in LiteSVM: Agave's runtime, with the real SPL Token, Token-2022 and associated token
//! account programs. Every amount the program moves is compared with the same formulas worked out
//! here, every attack it must refuse is tried, and a long random run checks after each step that the
//! vaults hold exactly what the pool counts.
//!
//!     cargo run --release --manifest-path tests/Cargo.toml

use {
    litesvm::LiteSVM,
    solana_account::Account,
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
const LOCKED: u64 = 1000;

// ---------------------------------------------------------------- the formulas of LeanAmm.Math

fn swap_out(res_in: u64, res_out: u64, amount_in: u64, fee: u64) -> u64 {
    let after = amount_in as u128 * (10000 - fee) as u128 / 10000;
    (after * res_out as u128 / (res_in as u128 + after)) as u64
}
fn isqrt(x: u64) -> u64 {
    if x <= 1 {
        return x;
    }
    let mut y = (x as f64).sqrt() as u64;
    while y as u128 * y as u128 > x as u128 {
        y -= 1;
    }
    while (y + 1) as u128 * (y + 1) as u128 <= x as u128 {
        y += 1;
    }
    y
}
fn first_shares(a: u64, b: u64) -> u64 {
    match a.checked_mul(b) {
        Some(p) => isqrt(p),
        None => isqrt(a) * isqrt(b),
    }
}
fn mul_div(a: u64, b: u64, d: u64) -> u64 {
    (a as u128 * b as u128 / d as u128) as u64
}
fn mul_div_ceil(a: u64, b: u64, d: u64) -> u64 {
    ((a as u128 * b as u128 + d as u128 - 1) / d as u128) as u64
}

// ---------------------------------------------------------------- the chain

struct Chain {
    svm: LiteSVM,
    payer: Keypair,
    program: Address,
}

// With CAPTURE_DIR set, each AMM instruction sent alone is written there as the accounts it starts from, its
// accounts and its data (an InstrFixture of firedancer-io/test-vectors, input only), for comparing the
// compiled program with its Lean source (lean-amm's refine check).
fn varint(out: &mut Vec<u8>, mut v: u64) {
    while v >= 0x80 { out.push((v as u8) | 0x80); v >>= 7; }
    out.push(v as u8);
}
fn field_bytes(out: &mut Vec<u8>, n: u64, b: &[u8]) { varint(out, n << 3 | 2); varint(out, b.len() as u64); out.extend_from_slice(b); }
fn field_int(out: &mut Vec<u8>, n: u64, v: u64) { varint(out, n << 3); varint(out, v); }

fn capture(svm: &LiteSVM, ix: &Instruction, payer: &Address) {
    let Ok(dir) = std::env::var("CAPTURE_DIR") else { return };
    let mut keys: Vec<Address> = Vec::new();
    let mut add = |k: Address, keys: &mut Vec<Address>| if !keys.contains(&k) { keys.push(k) };
    add(*payer, &mut keys);
    for m in &ix.accounts { add(m.pubkey, &mut keys); }
    add(ix.program_id, &mut keys);
    // a program of the upgradeable loader comes with its data account
    let loader3 = Address::from_str_const("BPFLoaderUpgradeab1e11111111111111111111111");
    for k in keys.clone() {
        if let Some(a) = svm.get_account(&k) {
            if a.owner == loader3 && a.data.len() >= 36 { add(Address::try_from(&a.data[4..36]).unwrap(), &mut keys); }
        }
    }
    let mut input = Vec::new();
    field_bytes(&mut input, 1, ix.program_id.as_ref());
    for k in &keys {
        let a = svm.get_account(k).unwrap_or_default();
        let mut acc = Vec::new();
        field_bytes(&mut acc, 1, k.as_ref());
        field_int(&mut acc, 2, a.lamports);
        field_int(&mut acc, 4, a.executable as u64);
        field_bytes(&mut acc, 6, a.owner.as_ref());
        field_bytes(&mut acc, 9, &a.data);
        field_bytes(&mut input, 3, &acc);
    }
    for m in &ix.accounts {
        let mut im = Vec::new();
        field_int(&mut im, 1, keys.iter().position(|k| *k == m.pubkey).unwrap() as u64);
        field_int(&mut im, 2, m.is_writable as u64);
        field_int(&mut im, 3, (m.is_signer || m.pubkey == *payer) as u64);
        field_bytes(&mut input, 4, &im);
    }
    field_bytes(&mut input, 5, &ix.data);
    field_int(&mut input, 6, 1_400_000);
    let mut fixture = Vec::new();
    field_bytes(&mut fixture, 2, &input);
    static N: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);
    let n = N.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
    std::fs::write(format!("{dir}/{n:05}-op{}.fix", ix.data.first().copied().unwrap_or(255)), fixture).unwrap();
}

impl Chain {
    fn new(so: &[u8]) -> Chain {
        let mut svm = LiteSVM::new();
        let payer = Keypair::new();
        let program = Address::new_unique();
        svm.add_program(program, so).expect("the program does not load");
        svm.airdrop(&payer.pubkey(), 100_000_000_000).unwrap();
        Chain { svm, payer, program }
    }

    fn send(&mut self, ixs: &[Instruction], signers: &[&Keypair]) -> Result<u64, String> {
        if ixs.len() == 1 && ixs[0].program_id == self.program {
            capture(&self.svm, &ixs[0], &self.payer.pubkey());
        }
        self.svm.expire_blockhash();
        let msg = Message::new(ixs, Some(&self.payer.pubkey()));
        let mut all: Vec<&Keypair> = vec![&self.payer];
        all.extend_from_slice(signers);
        let tx = Transaction::new(&all, msg, self.svm.latest_blockhash());
        match self.svm.send_transaction(tx) {
            Ok(m) => Ok(m.compute_units_consumed),
            Err(e) => Err(format!("{:?}", e.err)),
        }
    }

    fn data(&self, a: &Address) -> Vec<u8> {
        self.svm.get_account(a).map(|x| x.data).unwrap_or_default()
    }

    fn u64_at(&self, a: &Address, o: usize) -> u64 {
        u64::from_le_bytes(self.data(a)[o..o + 8].try_into().unwrap())
    }

    /// A mint of `prog`, with `extensions` (Token-2022 initialisation instructions, each with the
    /// length of its TLV entry) set up before it is initialised.
    fn mint_with(&mut self, prog: Address, decimals: u8, authority: &Address, freeze: Option<&Address>,
                 extensions: &[(Vec<u8>, usize)]) -> Address {
        self.mint_at(Address::new_unique(), prog, decimals, authority, freeze, extensions)
    }

    fn mint_at(&mut self, mint: Address, prog: Address, decimals: u8, authority: &Address, freeze: Option<&Address>,
               extensions: &[(Vec<u8>, usize)]) -> Address {
        let len = if extensions.is_empty() { 82 } else { 166 + extensions.iter().map(|e| 4 + e.1).sum::<usize>() };
        self.svm.set_account(mint, Account { lamports: 1_000_000_000, data: vec![0; len], owner: prog, ..Default::default() }).unwrap();
        let mut ixs = vec![];
        for (data, _) in extensions {
            ixs.push(Instruction { program_id: prog, accounts: vec![AccountMeta::new(mint, false)], data: data.clone() });
        }
        let mut data = vec![20u8, decimals];
        data.extend_from_slice(authority.as_ref());
        match freeze {
            Some(f) => { data.push(1); data.extend_from_slice(f.as_ref()); }
            None => data.push(0),
        }
        ixs.push(Instruction { program_id: prog, accounts: vec![AccountMeta::new(mint, false)], data });
        self.send(&ixs, &[]).expect("the mint is not made");
        mint
    }

    fn mint(&mut self, prog: Address, decimals: u8) -> Address {
        let authority = self.payer.pubkey();
        self.mint_with(prog, decimals, &authority, None, &[])
    }

    /// The associated token account of `owner` for `mint`, made by the ATA program.
    fn ata(&mut self, prog: Address, mint: &Address, owner: &Address) -> Address {
        let (ata, _) = Address::find_program_address(&[owner.as_ref(), prog.as_ref(), mint.as_ref()], &ATA);
        let ix = Instruction {
            program_id: ATA,
            accounts: vec![
                AccountMeta::new(self.payer.pubkey(), true),
                AccountMeta::new(ata, false),
                AccountMeta::new_readonly(*owner, false),
                AccountMeta::new_readonly(*mint, false),
                AccountMeta::new_readonly(SYSTEM, false),
                AccountMeta::new_readonly(prog, false),
            ],
            data: vec![1],
        };
        self.send(&[ix], &[]).expect("the associated token account is not made");
        ata
    }

    fn fund(&mut self, prog: Address, mint: &Address, to: &Address, amount: u64) {
        let mut data = vec![7u8];
        data.extend_from_slice(&amount.to_le_bytes());
        let ix = Instruction {
            program_id: prog,
            accounts: vec![AccountMeta::new(*mint, false), AccountMeta::new(*to, false), AccountMeta::new_readonly(self.payer.pubkey(), true)],
            data,
        };
        self.send(&[ix], &[]).expect("tokens are not minted");
    }

    fn balance(&self, a: &Address) -> u64 {
        self.u64_at(a, 64)
    }
}

// ---------------------------------------------------------------- a pool and its instructions

#[derive(Clone)]
struct Pool {
    key: Address,
    auth: Address,
    bump: u8,
    mint_a: Address,
    mint_b: Address,
    prog_a: Address,
    prog_b: Address,
    vault_a: Address,
    vault_b: Address,
    lp_mint: Address,
    fee: u64,
}

struct User {
    key: Keypair,
    a: Address,
    b: Address,
    lp: Address,
}

fn open_ix(c: &Chain, p: &Pool, bump: u8, fee: u16, auth: &Address, vaults: (&Address, &Address), lp_mint: &Address) -> Instruction {
    let mut data = vec![0u8, bump];
    data.extend_from_slice(&fee.to_le_bytes());
    Instruction {
        program_id: c.program,
        accounts: vec![
            AccountMeta::new(p.key, true),
            AccountMeta::new(*auth, false),
            AccountMeta::new_readonly(p.mint_a, false),
            AccountMeta::new_readonly(p.mint_b, false),
            AccountMeta::new_readonly(*vaults.0, false),
            AccountMeta::new_readonly(*vaults.1, false),
            AccountMeta::new_readonly(*lp_mint, false),
            AccountMeta::new_readonly(SYSTEM, false),
            AccountMeta::new_readonly(TOKEN, false),
            AccountMeta::new_readonly(p.prog_a, false),
            AccountMeta::new_readonly(p.prog_b, false),
        ],
        data,
    }
}

fn liquidity_ix(c: &Chain, p: &Pool, u: &User, op: u8, x: u64, y: u64, z: u64) -> Instruction {
    let mut data = vec![op];
    for v in [x, y, z] {
        data.extend_from_slice(&v.to_le_bytes());
    }
    Instruction {
        program_id: c.program,
        accounts: vec![
            AccountMeta::new_readonly(u.key.pubkey(), true),
            AccountMeta::new(p.key, false),
            AccountMeta::new_readonly(p.auth, false),
            AccountMeta::new_readonly(p.mint_a, false),
            AccountMeta::new_readonly(p.mint_b, false),
            AccountMeta::new(p.vault_a, false),
            AccountMeta::new(p.vault_b, false),
            AccountMeta::new(u.a, false),
            AccountMeta::new(u.b, false),
            AccountMeta::new(p.lp_mint, false),
            AccountMeta::new(u.lp, false),
            AccountMeta::new_readonly(TOKEN, false),
            AccountMeta::new_readonly(p.prog_a, false),
            AccountMeta::new_readonly(p.prog_b, false),
        ],
        data,
    }
}

fn swap_ix(c: &Chain, p: &Pool, u: &User, a_to_b: bool, amount: u64, min_out: u64) -> Instruction {
    let mut data = vec![2u8, if a_to_b { 0 } else { 1 }];
    data.extend_from_slice(&amount.to_le_bytes());
    data.extend_from_slice(&min_out.to_le_bytes());
    let (mi, mo, vi, vo, ui, uo, pi, po) = if a_to_b {
        (p.mint_a, p.mint_b, p.vault_a, p.vault_b, u.a, u.b, p.prog_a, p.prog_b)
    } else {
        (p.mint_b, p.mint_a, p.vault_b, p.vault_a, u.b, u.a, p.prog_b, p.prog_a)
    };
    Instruction {
        program_id: c.program,
        accounts: vec![
            AccountMeta::new_readonly(u.key.pubkey(), true),
            AccountMeta::new(p.key, false),
            AccountMeta::new_readonly(p.auth, false),
            AccountMeta::new_readonly(mi, false),
            AccountMeta::new_readonly(mo, false),
            AccountMeta::new(vi, false),
            AccountMeta::new(vo, false),
            AccountMeta::new(ui, false),
            AccountMeta::new(uo, false),
            AccountMeta::new_readonly(pi, false),
            AccountMeta::new_readonly(po, false),
        ],
        data,
    }
}

/// Mints and accounts for a pool of `prog_a` and `prog_b` tokens (not opened yet).
fn prepare(c: &mut Chain, prog_a: Address, prog_b: Address, fee: u64, mint_a: Option<Address>, mint_b: Option<Address>) -> (Pool, Keypair) {
    let key = Keypair::new();
    c.svm.set_account(key.pubkey(), Account { lamports: 10_000_000, data: vec![0; 256], owner: c.program, ..Default::default() }).unwrap();
    let (auth, bump) = Address::find_program_address(&[b"auth", key.pubkey().as_ref()], &c.program);
    let mint_a = mint_a.unwrap_or_else(|| c.mint(prog_a, 6));
    let mint_b = mint_b.unwrap_or_else(|| c.mint(prog_b, 9));
    let vault_a = c.ata(prog_a, &mint_a, &auth);
    let vault_b = c.ata(prog_b, &mint_b, &auth);
    let lp_mint = c.mint_with(TOKEN, 9, &auth, None, &[]);
    (Pool { key: key.pubkey(), auth, bump, mint_a, mint_b, prog_a, prog_b, vault_a, vault_b, lp_mint, fee }, key)
}

fn open(c: &mut Chain, p: &Pool, key: &Keypair) -> Result<u64, String> {
    let ix = open_ix(c, p, p.bump, p.fee as u16, &p.auth, (&p.vault_a, &p.vault_b), &p.lp_mint);
    c.send(&[ix], &[key])
}

fn user(c: &mut Chain, p: &Pool, a: u64, b: u64) -> User {
    let key = Keypair::new();
    c.svm.airdrop(&key.pubkey(), 1_000_000_000).unwrap();
    let ua = c.ata(p.prog_a, &p.mint_a, &key.pubkey());
    let ub = c.ata(p.prog_b, &p.mint_b, &key.pubkey());
    let ul = c.ata(TOKEN, &p.lp_mint, &key.pubkey());
    c.fund(p.prog_a, &p.mint_a, &ua, a);
    c.fund(p.prog_b, &p.mint_b, &ub, b);
    User { key, a: ua, b: ub, lp: ul }
}

/// What the pool counts: its reserves and its shares.
fn state(c: &Chain, p: &Pool) -> (u64, u64, u64) {
    (c.u64_at(&p.key, 208), c.u64_at(&p.key, 216), c.u64_at(&p.key, 224))
}

/// The vaults hold exactly what the pool counts, and the LP mint's supply is the shares less those locked.
fn consistent(c: &Chain, p: &Pool) -> bool {
    let (ra, rb, s) = state(c, p);
    c.balance(&p.vault_a) == ra && c.balance(&p.vault_b) == rb && (s == 0 || c.u64_at(&p.lp_mint, 36) + LOCKED == s)
}

// ---------------------------------------------------------------- the report

struct Report {
    passed: u32,
    failed: u32,
}

impl Report {
    fn check(&mut self, what: &str, ok: bool, detail: String) {
        if ok {
            self.passed += 1;
            println!("ok    {what}{}", if detail.is_empty() { String::new() } else { format!(" ({detail})") });
        } else {
            self.failed += 1;
            println!("FAIL  {what}{}", if detail.is_empty() { String::new() } else { format!(" ({detail})") });
        }
    }
    fn refused(&mut self, what: &str, r: Result<u64, String>) {
        match r {
            Ok(_) => self.check(what, false, "it went through".into()),
            Err(e) => self.check(what, true, format!("refused: {}", e.chars().take(80).collect::<String>())),
        }
    }
}

// ---------------------------------------------------------------- the tests

fn lifecycle(r: &mut Report, so: &[u8], prog_a: Address, prog_b: Address, label: &str) {
    let mut c = Chain::new(so);
    let (p, key) = prepare(&mut c, prog_a, prog_b, 30, None, None);
    let cu = open(&mut c, &p, &key);
    r.check(&format!("{label}: a pool opens"), cu.is_ok(), format!("{cu:?} units"));
    let alice = user(&mut c, &p, 10_000_000_000, 50_000_000_000_000);
    let bob = user(&mut c, &p, 10_000_000_000, 50_000_000_000_000);

    // the first deposit: √(a·b) shares, 1,000 of them locked
    let (a0, b0) = (1_000_000_000u64, 4_000_000_000_000u64);
    let cu = c.send(&[liquidity_ix(&c, &p, &alice, 1, a0, b0, 0)], &[&alice.key]);
    let want = first_shares(a0, b0);
    r.check(&format!("{label}: the first deposit gets √(a·b) less 1,000 shares"),
        cu.is_ok() && c.balance(&alice.lp) == want - LOCKED && state(&c, &p) == (a0, b0, want) && consistent(&c, &p),
        format!("{} shares, {cu:?} units", c.balance(&alice.lp)));

    // a second deposit with more B than the price asks for: it pays only what its shares are worth
    let (ra, rb, s) = state(&c, &p);
    let (ma, mb) = (300_000_000u64, 5_000_000_000_000u64);
    let shares = mul_div(ma, s, ra).min(mul_div(mb, s, rb));
    let (pa, pb) = (mul_div_ceil(shares, ra, s), mul_div_ceil(shares, rb, s));
    let before = (c.balance(&bob.a), c.balance(&bob.b));
    let cu = c.send(&[liquidity_ix(&c, &p, &bob, 1, ma, mb, shares)], &[&bob.key]);
    r.check(&format!("{label}: a later deposit pays for its shares, rounded up, and no more"),
        cu.is_ok() && c.balance(&bob.lp) == shares && before.0 - c.balance(&bob.a) == pa && before.1 - c.balance(&bob.b) == pb
            && pb < mb && consistent(&c, &p),
        format!("{shares} shares for {pa} A and {pb} B of {mb}, {cu:?} units"));
    let cu = c.send(&[liquidity_ix(&c, &p, &bob, 1, ma, mb, shares + 1)], &[&bob.key]);
    r.refused(&format!("{label}: a deposit that would get fewer shares than its minimum"), cu);

    // swaps, both ways: exactly the formula, the fee left in the pool, k never lower
    for (dir, amount) in [(true, 12_345_678u64), (false, 98_765_432_100u64), (true, 1u64), (true, 500_000_000u64)] {
        let (ra, rb, _) = state(&c, &p);
        let out = if dir { swap_out(ra, rb, amount, 30) } else { swap_out(rb, ra, amount, 30) };
        let got = if dir { c.balance(&alice.b) } else { c.balance(&alice.a) };
        let cu = c.send(&[swap_ix(&c, &p, &alice, dir, amount, out)], &[&alice.key]);
        let now = if dir { c.balance(&alice.b) } else { c.balance(&alice.a) };
        let (na, nb, _) = state(&c, &p);
        if out == 0 {
            r.check(&format!("{label}: a swap that would pay nothing is refused"), cu.is_err(), String::new());
            continue;
        }
        r.check(&format!("{label}: a swap of {amount} {} pays what the formula says", if dir { "A for B" } else { "B for A" }),
            cu.is_ok() && now - got == out && (na as u128) * (nb as u128) >= (ra as u128) * (rb as u128) && consistent(&c, &p),
            format!("{out}, k {} → {}, {cu:?} units", ra as u128 * rb as u128, na as u128 * nb as u128));
    }
    let (ra, rb, _) = state(&c, &p);
    let out = swap_out(ra, rb, 1_000_000, 30);
    r.refused(&format!("{label}: a swap below its minimum out"), c.send(&[swap_ix(&c, &p, &alice, true, 1_000_000, out + 1)], &[&alice.key]));

    // withdrawals: each share paid what it is worth, rounded down
    let (ra, rb, s) = state(&c, &p);
    let mine = c.balance(&bob.lp);
    let (oa, ob) = (mul_div(mine, ra, s), mul_div(mine, rb, s));
    let before = (c.balance(&bob.a), c.balance(&bob.b));
    let cu = c.send(&[liquidity_ix(&c, &p, &bob, 3, mine, oa, ob)], &[&bob.key]);
    r.check(&format!("{label}: a withdrawal pays each share its worth, rounded down"),
        cu.is_ok() && c.balance(&bob.a) - before.0 == oa && c.balance(&bob.b) - before.1 == ob && c.balance(&bob.lp) == 0 && consistent(&c, &p),
        format!("{mine} shares for {oa} A and {ob} B, {cu:?} units"));
    // the attack the example allowed: withdrawing what is not yours
    let alices = c.balance(&alice.lp);
    r.refused(&format!("{label}: withdrawing shares one does not hold"), c.send(&[liquidity_ix(&c, &p, &bob, 3, alices, 0, 0)], &[&bob.key]));
    // everything out: the locked shares keep the pool from emptying
    let cu = c.send(&[liquidity_ix(&c, &p, &alice, 3, alices, 0, 0)], &[&alice.key]);
    let (ra, rb, s) = state(&c, &p);
    r.check(&format!("{label}: all shares out leaves the locked 1,000 and something behind them"),
        cu.is_ok() && s == LOCKED && ra > 0 && rb > 0 && consistent(&c, &p), format!("reserves {ra} and {rb}"));
}

fn attacks(r: &mut Report, so: &[u8]) {
    let mut c = Chain::new(so);
    let thief = Keypair::new();
    // vaults that are not the pool's
    let (p, key) = prepare(&mut c, TOKEN, TOKEN, 30, None, None);
    let theirs = c.ata(TOKEN, &p.mint_a, &thief.pubkey());
    r.refused("a pool whose vault belongs to someone else", c.send(&[open_ix(&c, &p, p.bump, 30, &p.auth, (&theirs, &p.vault_b), &p.lp_mint)], &[&key]));
    // an authority that is not the pool's (and the vaults its)
    let fake = Keypair::new().pubkey();
    let fa = c.ata(TOKEN, &p.mint_a, &fake);
    let fb = c.ata(TOKEN, &p.mint_b, &fake);
    let fl = c.mint_with(TOKEN, 9, &fake, None, &[]);
    r.refused("a pool whose authority is not its program's", c.send(&[open_ix(&c, &p, p.bump, 30, &fake, (&fa, &fb), &fl)], &[&key]));
    // an authority that is a keypair, co-signing the opening: the allocation would pass on its signature
    let signer = Keypair::new();
    let sa = c.ata(TOKEN, &p.mint_a, &signer.pubkey());
    let sb = c.ata(TOKEN, &p.mint_b, &signer.pubkey());
    let sl = c.mint_with(TOKEN, 9, &signer.pubkey(), None, &[]);
    let mut ix = open_ix(&c, &p, p.bump, 30, &signer.pubkey(), (&sa, &sb), &sl);
    ix.accounts[1].is_signer = true;
    r.refused("a pool whose authority is a keypair that signs the opening", c.send(&[ix], &[&key, &signer]));
    r.refused("a pool opened with another bump", c.send(&[open_ix(&c, &p, p.bump.wrapping_sub(1), 30, &p.auth, (&p.vault_a, &p.vault_b), &p.lp_mint)], &[&key]));
    // a vault with a delegate
    let holder = Keypair::new();
    let (q, qkey) = prepare(&mut c, TOKEN, TOKEN, 30, None, None);
    let _ = holder;
    let delegated = {
        // a fresh token account of the authority, then approved by... no one can: the authority is a PDA.
        // So the only way to have a delegate is to make the account by hand.
        let v = Address::new_unique();
        let mut d = vec![0u8; 165];
        d[0..32].copy_from_slice(q.mint_a.as_ref());
        d[32..64].copy_from_slice(q.auth.as_ref());
        d[72] = 1;
        d[76..108].copy_from_slice(thief.pubkey().as_ref());
        d[108] = 1;
        c.svm.set_account(v, Account { lamports: 10_000_000, data: d, owner: TOKEN, ..Default::default() }).unwrap();
        v
    };
    r.refused("a vault with a delegate", c.send(&[open_ix(&c, &q, q.bump, 30, &q.auth, (&delegated, &q.vault_b), &q.lp_mint)], &[&qkey]));
    // LP mints that are not the pool's alone
    let frozen = c.mint_with(TOKEN, 9, &q.auth, Some(&thief.pubkey()), &[]);
    r.refused("an LP mint with a freeze authority", c.send(&[open_ix(&c, &q, q.bump, 30, &q.auth, (&q.vault_a, &q.vault_b), &frozen)], &[&qkey]));
    let other = c.mint_with(TOKEN, 9, &thief.pubkey(), None, &[]);
    r.refused("an LP mint someone else can mint", c.send(&[open_ix(&c, &q, q.bump, 30, &q.auth, (&q.vault_a, &q.vault_b), &other)], &[&qkey]));
    r.refused("a fee above 10%", c.send(&[open_ix(&c, &q, q.bump, 1001, &q.auth, (&q.vault_a, &q.vault_b), &q.lp_mint)], &[&qkey]));
    r.refused("a pool of a token with itself", {
        let mut same = q.clone();
        same.mint_b = q.mint_a;
        c.send(&[open_ix(&c, &same, q.bump, 30, &q.auth, (&q.vault_a, &q.vault_a), &q.lp_mint)], &[&qkey])
    });
    // a pool opened without its key's signature
    let mut unsigned = open_ix(&c, &q, q.bump, 30, &q.auth, (&q.vault_a, &q.vault_b), &q.lp_mint);
    unsigned.accounts[0].is_signer = false;
    r.refused("a pool opened without its own signature", c.send(&[unsigned], &[]));
    r.check("the pool opens once all is right", open(&mut c, &q, &qkey).is_ok(), String::new());
    r.refused("a pool opened twice", c.send(&[open_ix(&c, &q, q.bump, 30, &q.auth, (&q.vault_a, &q.vault_b), &q.lp_mint)], &[&qkey]));

    // swaps with the wrong accounts
    let alice = user(&mut c, &q, 10_000_000_000, 10_000_000_000);
    c.send(&[liquidity_ix(&c, &q, &alice, 1, 1_000_000_000, 1_000_000_000, 0)], &[&alice.key]).expect("deposit");
    let mut wrong = swap_ix(&c, &q, &alice, true, 1_000_000, 0);
    wrong.accounts[6].pubkey = theirs; // vault out: someone else's account of B? (theirs is A's mint)
    r.refused("a swap paying out of an account that is not the pool's vault", c.send(&[wrong], &[&alice.key]));
    let mut alias = swap_ix(&c, &q, &alice, true, 1_000_000, 0);
    alias.accounts[7].pubkey = q.vault_a; // user's in = the vault in
    r.refused("a swap from the vault into itself (the same account twice)", c.send(&[alias], &[&alice.key]));
    let mut forged = swap_ix(&c, &q, &alice, true, 1_000_000, 0);
    forged.accounts[9].pubkey = c.program; // a token program that is not one
    r.refused("a swap through a program that is not a token program", c.send(&[forged], &[&alice.key]));
    let other_pool = p.key;
    let mut elsewhere = swap_ix(&c, &q, &alice, true, 1_000_000, 0);
    elsewhere.accounts[1].pubkey = other_pool; // an account of this program's that is not an open pool
    r.refused("a swap against a pool that was never opened", c.send(&[elsewhere], &[&alice.key]));
    r.check("after all that the pool is as it was", consistent(&c, &q), String::new());

    // Token-2022 mints: those that would let the vault drift from the pool's count are refused
    let auth_ = c.payer.pubkey();
    let none = [0u8; 32];
    let mut fee_ix = vec![26u8, 0, 1];
    fee_ix.extend_from_slice(auth_.as_ref());
    fee_ix.push(1);
    fee_ix.extend_from_slice(auth_.as_ref());
    fee_ix.extend_from_slice(&50u16.to_le_bytes());
    fee_ix.extend_from_slice(&1_000_000u64.to_le_bytes());
    let fee_mint = c.mint_with(TOKEN_2022, 6, &auth_, None, &[(fee_ix, 108)]);
    let mut delegate_ix = vec![35u8];
    delegate_ix.extend_from_slice(thief.pubkey().as_ref());
    let delegate_mint = c.mint_with(TOKEN_2022, 6, &auth_, None, &[(delegate_ix, 32)]);
    let mut pointer_ix = vec![39u8, 0];
    pointer_ix.extend_from_slice(&none);
    pointer_ix.extend_from_slice(Address::new_unique().as_ref());
    let pointer_mint = c.mint_with(TOKEN_2022, 6, &auth_, None, &[(pointer_ix, 64)]);
    for (what, mint, ok) in [("a transfer fee", fee_mint, false), ("a permanent delegate", delegate_mint, false), ("a metadata pointer", pointer_mint, true)] {
        let (p2, k2) = prepare(&mut c, TOKEN_2022, TOKEN, 30, Some(mint), None);
        let res = open(&mut c, &p2, &k2);
        if ok {
            r.check(&format!("a Token-2022 mint with {what} is taken"), res.is_ok(), format!("{res:?}"));
        } else {
            r.refused(&format!("a Token-2022 mint with {what}"), res);
        }
    }

    // a mint with a close authority, closed after the pool opens and made again with a permanent
    // delegate (or other decimals) at the same address: the first deposit is refused
    let mut close_ix = vec![25u8, 1];
    close_ix.extend_from_slice(auth_.as_ref());
    for (what, extensions, decimals) in [
        ("a permanent delegate", vec![(close_ix.clone(), 32), ({ let mut d = vec![35u8]; d.extend_from_slice(thief.pubkey().as_ref()); d }, 32)], 6),
        ("other decimals", vec![], 9),
    ] {
        let closable = c.mint_with(TOKEN_2022, 6, &auth_, None, &[(close_ix.clone(), 32)]);
        let (p3, k3) = prepare(&mut c, TOKEN_2022, TOKEN, 30, Some(closable), None);
        open(&mut c, &p3, &k3).expect("open");
        let bob = user(&mut c, &p3, 0, 1_000_000);
        let payer = c.payer.pubkey();
        let close = Instruction { program_id: TOKEN_2022, data: vec![9],
            accounts: vec![AccountMeta::new(closable, false), AccountMeta::new(payer, false), AccountMeta::new_readonly(payer, true)] };
        c.send(&[close], &[]).expect("the mint closes");
        let len = if extensions.is_empty() { 82 } else { 166 + extensions.iter().map(|e| 4 + e.1).sum::<usize>() };
        c.svm.set_account(closable, Account { lamports: 1_000_000_000, data: vec![0; len], owner: TOKEN_2022, ..Default::default() }).unwrap();
        c.mint_at(closable, TOKEN_2022, decimals, &auth_, None, &extensions);
        c.fund(TOKEN_2022, &closable, &bob.a, 1_000_000);
        r.refused(&format!("a first deposit of a mint closed and made again with {what}"),
            c.send(&[liquidity_ix(&c, &p3, &bob, 1, 1_000_000, 1_000_000, 0)], &[&bob.key]));
    }
    // a first deposit made before the opener's, at a false price: the opener's, asking for the shares a
    // first deposit of theirs gets (less 0.5%, the page's slippage), is refused rather than bought in
    let (p5, k5) = prepare(&mut c, TOKEN, TOKEN, 30, None, None);
    open(&mut c, &p5, &k5).expect("open");
    let (x, y) = (1_000_000_000, 1_000_000_000);
    let front = user(&mut c, &p5, 1_000_000, 100_000_000);
    c.send(&[liquidity_ix(&c, &p5, &front, 1, 1_000_000, 100_000_000, 0)], &[&front.key]).expect("the front-runner deposits");
    let opener = user(&mut c, &p5, x, y);
    let min = (first_shares(x, y) - LOCKED) * 9950 / 10000;
    r.refused("an opener's first deposit, after another at a false price", c.send(&[liquidity_ix(&c, &p5, &opener, 1, x, y, min)], &[&opener.key]));
    let closable = c.mint_with(TOKEN_2022, 6, &auth_, None, &[(close_ix, 32)]);
    let (p4, k4) = prepare(&mut c, TOKEN_2022, TOKEN, 30, Some(closable), None);
    open(&mut c, &p4, &k4).expect("open");
    let bob = user(&mut c, &p4, 1_000_000, 1_000_000);
    let res = c.send(&[liquidity_ix(&c, &p4, &bob, 1, 1_000_000, 1_000_000, 0)], &[&bob.key]);
    r.check("a first deposit of a mint with a close authority, left as it was, is taken", res.is_ok(), format!("{res:?}"));
}

/// Many users, many random swaps, deposits and withdrawals: after each, the vaults hold exactly what
/// the pool counts, k has not fallen through a swap, and what a share is worth has not fallen.
fn random_run(r: &mut Report, so: &[u8], steps: u32) {
    let mut c = Chain::new(so);
    let (p, key) = prepare(&mut c, TOKEN_2022, TOKEN, 25, None, None);
    open(&mut c, &p, &key).expect("open");
    let users: Vec<User> = (0..4).map(|_| user(&mut c, &p, 1_000_000_000_000, 1_000_000_000_000)).collect();
    c.send(&[liquidity_ix(&c, &p, &users[0], 1, 100_000_000, 7_000_000_000, 0)], &[&users[0].key]).expect("first deposit");
    let mut seed: u64 = 0x9E3779B97F4A7C15;
    let mut next = move || { seed ^= seed << 13; seed ^= seed >> 7; seed ^= seed << 17; seed };
    let (mut swaps, mut deposits, mut withdrawals, mut refused) = (0, 0, 0, 0);
    let mut broken = String::new();
    for step in 0..steps {
        let u = &users[(next() % 4) as usize];
        let (ra, rb, s) = state(&c, &p);
        let kind = next() % 10;
        let res = if kind < 6 {
            let dir = next() % 2 == 0;
            let amount = 1 + next() % (if dir { ra } else { rb }) / 3;
            let out = if dir { swap_out(ra, rb, amount, 25) } else { swap_out(rb, ra, amount, 25) };
            let res = c.send(&[swap_ix(&c, &p, u, dir, amount, out)], &[&u.key]);
            let (na, nb, _) = state(&c, &p);
            if res.is_ok() {
                swaps += 1;
                if (na as u128) * (nb as u128) < (ra as u128) * (rb as u128) { broken = format!("k fell at step {step}"); }
            } else if out > 0 && out < (if dir { rb } else { ra }) && amount <= c.balance(if dir { &u.a } else { &u.b }) {
                broken = format!("a valid swap was refused at step {step}: {res:?}");
            }
            res
        } else if kind < 8 {
            let ma = 1 + next() % (ra * 2);
            let mb = 1 + next() % (rb * 2);
            let res = c.send(&[liquidity_ix(&c, &p, u, 1, ma, mb, 0)], &[&u.key]);
            if res.is_ok() { deposits += 1; }
            res
        } else {
            let held = c.balance(&u.lp);
            if held == 0 { continue; }
            let take = 1 + next() % held;
            let res = c.send(&[liquidity_ix(&c, &p, u, 3, take, 0, 0)], &[&u.key]);
            if res.is_ok() { withdrawals += 1; }
            res
        };
        if res.is_err() { refused += 1; }
        let (na, nb, ns) = state(&c, &p);
        // what a share is worth, in A and in B, never falls (up to the 1-unit rounding that favours the pool)
        if ns != 0 && s != 0 && ((na as u128) * (s as u128) < (ra as u128) * (ns as u128) && kind >= 6
            || (nb as u128) * (s as u128) < (rb as u128) * (ns as u128) && kind >= 6) {
            broken = format!("a share's worth fell at step {step}");
        }
        if !consistent(&c, &p) { broken = format!("the vaults and the pool disagree at step {step}"); }
        if !broken.is_empty() { break; }
    }
    r.check(&format!("{steps} random steps by 4 users"), broken.is_empty(),
        if broken.is_empty() { format!("{swaps} swaps, {deposits} deposits, {withdrawals} withdrawals, {refused} refused; vaults always equal to the pool's count") } else { broken });
}


// ---------------------------------------------------------------- launches: a curve with a virtual reserve

fn open_curve_ix(c: &Chain, p: &Pool, creator: &Address, creator_a: &Address, virt_b: u64, amount_a: u64) -> Instruction {
    let mut ix = open_ix(c, p, p.bump, p.fee as u16, &p.auth, (&p.vault_a, &p.vault_b), &p.lp_mint);
    ix.data[0] = 4;
    ix.accounts[4] = AccountMeta::new(p.vault_a, false); // vault A receives the supply
    ix.accounts.remove(6); // a curve has no LP mint
    ix.data.extend_from_slice(&virt_b.to_le_bytes());
    ix.data.extend_from_slice(&amount_a.to_le_bytes());
    ix.accounts.push(AccountMeta::new_readonly(*creator, true));
    ix.accounts.push(AccountMeta::new(*creator_a, false));
    ix
}

fn curves(r: &mut Report, so: &[u8]) {
    let mut c = Chain::new(so);
    let (p, key) = prepare(&mut c, TOKEN, TOKEN, 0, None, None);
    let supply: u64 = 1_000_000_000_000_000; // a billion, 6 decimals
    let virt: u64 = 69_400_000_000; // 69.4 of B (9 decimals): $5k at $72
    let creator = user(&mut c, &p, supply, 0);
    let ix = open_curve_ix(&c, &p, &creator.key.pubkey(), &creator.a, virt, supply);
    let cu = c.send(&[ix], &[&key, &creator.key]);
    r.check("a launch opens, the whole supply in its curve", cu.is_ok() && state(&c, &p) == (supply, 0, 0) && c.u64_at(&p.key, 240) == virt && c.balance(&creator.a) == 0, format!("{cu:?}"));
    let again = open_curve_ix(&c, &p, &creator.key.pubkey(), &creator.a, virt, supply);
    r.refused("a launch opens once", c.send(&[again], &[&key, &creator.key]));

    // a buy: B in, A out, priced on the virtual reserve
    let buyer = user(&mut c, &p, 0, 200_000_000_000);
    let out = swap_out(virt, supply, 1_000_000_000, 0);
    let cu = c.send(&[swap_ix(&c, &p, &buyer, false, 1_000_000_000, out)], &[&buyer.key]);
    r.check("a buy of 1 B pays what the curve says", cu.is_ok() && c.balance(&buyer.a) == out && state(&c, &p) == (supply - out, 1_000_000_000, 0), format!("{out} A"));
    r.check("the vaults hold what the curve counts", consistent(&c, &p), String::new());

    // selling it all back returns no more than came in
    let back = swap_out(supply - out, virt + 1_000_000_000, out, 0);
    let cu = c.send(&[swap_ix(&c, &p, &buyer, true, out, 0)], &[&buyer.key]);
    let (_, rb, _) = state(&c, &p);
    r.check("selling it back pays the curve, at most what was paid in", cu.is_ok() && back <= 1_000_000_000 && rb == 1_000_000_000 - back, format!("{back} B back"));

    // tokens from outside the curve cannot drain it: it pays out only what it holds
    let outsider = user(&mut c, &p, supply / 10, 0);
    r.refused("a sale bigger than the B the curve holds", c.send(&[swap_ix(&c, &p, &outsider, true, supply / 10, 0)], &[&outsider.key]));

    // no liquidity in or out, ever
    let lp = user(&mut c, &p, 1_000_000, 1_000_000_000);
    r.refused("a deposit into a curve", c.send(&[liquidity_ix(&c, &p, &lp, 1, 1_000_000, 1_000_000_000, 0)], &[&lp.key]));
    r.refused("a withdrawal from a curve", c.send(&[liquidity_ix(&c, &p, &lp, 3, 1, 0, 0)], &[&lp.key]));

    // up to 7 times the first price (a $5k start, $35k bonded): (√7 − 1) times the virtual reserve in, 1 − 1/√7 of the supply sold
    let need = ((7f64.sqrt() - 1.0) * virt as f64) as u64 - rb;
    let whale = user(&mut c, &p, 0, need + 1);
    let cu = c.send(&[swap_ix(&c, &p, &whale, false, need, 0)], &[&whale.key]);
    let (ra, rb2, _) = state(&c, &p);
    let sold = 1.0 - ra as f64 / supply as f64;
    let price = (rb2 + virt) as f64 / ra as f64 / ((virt as f64) / supply as f64);
    r.check("bonded: 7 times the first price with 62% of the supply sold", cu.is_ok() && (price - 7.0).abs() < 0.01 && (sold - 0.622).abs() < 0.002, format!("price ×{price:.3}, {:.1}% sold, {:.2} B in", sold * 100.0, rb2 as f64 / 1e9));
    r.check("and the vaults still hold what the curve counts", consistent(&c, &p), String::new());
}

fn main() {
    let path = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../build/lean_amm.so");
    let so = std::fs::read(&path).unwrap_or_else(|e| panic!("{}: {e} (build it first: see the README)", path.display()));
    assert_eq!(&so[0..4], b"\x7fELF");
    assert_eq!(u32::from_le_bytes(so[48..52].try_into().unwrap()), 3, "not sBPF v3");
    // LiteSVM loads p-token, mainnet's SPL Token since slot 419,472,000, through the upgradeable loader
    let p_token = Chain::new(&so).svm.get_account(&TOKEN).map(|a| a.owner) == Some(address!("BPFLoaderUpgradeab1e11111111111111111111111"));
    println!("launchpad.so: {} bytes, sBPF v3; SPL Token here is {}\n", so.len(), if p_token { "p-token, as on mainnet" } else { "spl-token 3.5" });
    let mut r = Report { passed: 0, failed: 0 };
    lifecycle(&mut r, &so, TOKEN, TOKEN, "SPL Token pair");
    lifecycle(&mut r, &so, TOKEN_2022, TOKEN, "Token-2022 / SPL Token pair");
    lifecycle(&mut r, &so, TOKEN_2022, TOKEN_2022, "Token-2022 pair");
    attacks(&mut r, &so);
    random_run(&mut r, &so, 2000);
    curves(&mut r, &so);
    println!("\n{} passed, {} failed", r.passed, r.failed);
    std::process::exit(if r.failed == 0 { 0 } else { 1 });
}
