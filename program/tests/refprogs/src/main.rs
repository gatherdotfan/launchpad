use {
    litesvm::LiteSVM,
    solana_account::Account,
    solana_address::Address,
    solana_instruction::{account_meta::AccountMeta, Instruction},
    solana_keypair::Keypair,
    solana_message::Message,
    solana_signer::Signer,
    solana_transaction::Transaction,
};

fn send(svm: &mut LiteSVM, payer: &Keypair, ix: Instruction, signers: &[&Keypair]) -> bool {
    let mut all: Vec<&Keypair> = vec![payer];
    all.extend_from_slice(signers);
    let msg = Message::new(&[ix], Some(&payer.pubkey()));
    let tx = Transaction::new(&all, msg, svm.latest_blockhash());
    let r = svm.send_transaction(tx);
    svm.expire_blockhash();
    if let Err(e) = &r { println!("  refused: {:?}", e.err); }
    r.is_ok()
}

fn escrow(so: &str) -> bool {
    let mut svm = LiteSVM::new();
    let program = Address::new_unique();
    svm.add_program_from_file(program, so).unwrap();
    let payer = Keypair::new();
    svm.airdrop(&payer.pubkey(), 10_000_000_000).unwrap();
    let (maker, taker, thief, esc) = (Keypair::new(), Keypair::new(), Keypair::new(), Keypair::new());
    for k in [&maker, &taker, &thief] { svm.airdrop(&k.pubkey(), 1_000_000_000).unwrap(); }
    svm.set_account(esc.pubkey(), Account { lamports: 5_000_000_000, data: vec![0; 64], owner: program,
        executable: false, rent_epoch: 0 }).unwrap();
    let ix = |data: Vec<u8>, m: (Address, bool), t: (Address, bool), es: bool| Instruction {
        program_id: program,
        accounts: vec![AccountMeta { pubkey: esc.pubkey(), is_signer: es, is_writable: true },
                       AccountMeta { pubkey: m.0, is_signer: m.1, is_writable: true },
                       AccountMeta { pubkey: t.0, is_signer: t.1, is_writable: true }],
        data,
    };
    let op = |o: u8, amt: u64| { let mut d = vec![o]; d.extend_from_slice(&amt.to_le_bytes()); d };
    let bal = |svm: &LiteSVM, a: Address| svm.get_account(&a).map(|x| x.lamports).unwrap_or(0);
    let (m, t, x) = (maker.pubkey(), taker.pubkey(), thief.pubkey());
    let mut ok = true;
    let mut check = |name: &str, c: bool| { println!("{} escrow: {}", if c { "ok  " } else { "FAIL" }, name); ok &= c; };
    check("init", send(&mut svm, &payer, ix(vec![0], (m, true), (t, false), true), &[&esc, &maker]));
    let d = svm.get_account(&esc.pubkey()).unwrap().data;
    check("stores maker then taker", d[..32] == m.to_bytes() && d[32..] == t.to_bytes());
    check("second init refused", !send(&mut svm, &payer, ix(vec![0], (x, true), (x, false), true), &[&esc, &thief]));
    check("release signed by the taker refused", !send(&mut svm, &payer, ix(op(1, 1_000_000), (m, false), (t, true), false), &[&taker]));
    check("release to a stranger refused", !send(&mut svm, &payer, ix(op(1, 1_000_000), (m, true), (x, false), false), &[&maker]));
    check("refund signed by the maker refused", !send(&mut svm, &payer, ix(op(2, 1_000_000), (m, true), (t, false), false), &[&maker]));
    let (e0, t0, m0) = (bal(&svm, esc.pubkey()), bal(&svm, t), bal(&svm, m));
    check("release by the maker", send(&mut svm, &payer, ix(op(1, 2_000_000_000), (m, true), (t, false), false), &[&maker]));
    check("taker got exactly it", bal(&svm, esc.pubkey()) == e0 - 2_000_000_000 && bal(&svm, t) == t0 + 2_000_000_000);
    check("refund by the taker", send(&mut svm, &payer, ix(op(2, 1_000_000_000), (m, false), (t, true), false), &[&taker]));
    check("maker got exactly it", bal(&svm, esc.pubkey()) == e0 - 3_000_000_000 && bal(&svm, m) == m0 + 1_000_000_000);
    check("overdraw refused", !send(&mut svm, &payer, ix(op(1, e0), (m, true), (t, false), false), &[&maker]));
    ok
}

fn vault(so: &str) -> bool {
    let mut svm = LiteSVM::new();
    let program = Address::new_unique();
    svm.add_program_from_file(program, so).unwrap();
    let payer = Keypair::new();
    svm.airdrop(&payer.pubkey(), 10_000_000_000).unwrap();
    let owner = Keypair::new();
    svm.airdrop(&owner.pubkey(), 1_000_000_000).unwrap();
    let thief = Keypair::new();
    svm.airdrop(&thief.pubkey(), 1_000_000_000).unwrap();
    let vault = Keypair::new();
    svm.set_account(vault.pubkey(), Account { lamports: 5_000_000_000, data: vec![0; 32], owner: program,
        executable: false, rent_epoch: 0 }).unwrap();

    let ix = |data: Vec<u8>, who: Address, vault_signs: bool| Instruction {
        program_id: program,
        accounts: vec![AccountMeta { pubkey: vault.pubkey(), is_signer: vault_signs, is_writable: true },
                       AccountMeta::new(who, true)],
        data,
    };
    let wd = |amt: u64| { let mut d = vec![1u8]; d.extend_from_slice(&amt.to_le_bytes()); d };
    let bal = |svm: &LiteSVM, a: Address| svm.get_account(&a).map(|x| x.lamports).unwrap_or(0);

    let mut ok = true;
    let mut check = |name: &str, c: bool| { println!("{} vault: {}", if c { "ok  " } else { "FAIL" }, name); ok &= c; };

    check("init without the vault's signature refused", !send(&mut svm, &payer, ix(vec![0], owner.pubkey(), false), &[&owner]));
    check("init", send(&mut svm, &payer, ix(vec![0], owner.pubkey(), true), &[&vault, &owner]));
    check("vault stores the owner", svm.get_account(&vault.pubkey()).unwrap().data == owner.pubkey().to_bytes().to_vec());
    check("second init refused", !send(&mut svm, &payer, ix(vec![0], thief.pubkey(), true), &[&vault, &thief]));
    check("withdraw by another signer refused", !send(&mut svm, &payer, ix(wd(1_000_000_000), thief.pubkey(), false), &[&thief]));
    let (v0, o0) = (bal(&svm, vault.pubkey()), bal(&svm, owner.pubkey()));
    check("withdraw by the owner", send(&mut svm, &payer, ix(wd(1_000_000_000), owner.pubkey(), false), &[&owner]));
    let (v1, o1) = (bal(&svm, vault.pubkey()), bal(&svm, owner.pubkey()));
    check("exactly the amount moved", v1 == v0 - 1_000_000_000 && o1 == o0 + 1_000_000_000);
    check("withdraw past the balance refused", !send(&mut svm, &payer, ix(wd(v1 + 1), owner.pubkey(), false), &[&owner]));
    check("unknown instruction refused", !send(&mut svm, &payer, ix(vec![7], owner.pubkey(), false), &[&owner]));
    check("short withdraw data refused", !send(&mut svm, &payer, ix(vec![1, 0, 0], owner.pubkey(), false), &[&owner]));
    check("withdraw everything", send(&mut svm, &payer, ix(wd(v1), owner.pubkey(), false), &[&owner]));
    check("owner holds it all", bal(&svm, owner.pubkey()) == o1 + v1);
    ok
}

const TOKEN: Address = solana_address::address!("TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA");

fn mint_data(decimals: u8) -> Vec<u8> {
    let mut d = vec![0u8; 82];
    d[36..44].copy_from_slice(&1_000_000u64.to_le_bytes());
    d[44] = decimals;
    d[45] = 1;
    d
}
fn token_data(mint: &Address, owner: &Address, amount: u64) -> Vec<u8> {
    let mut d = vec![0u8; 165];
    d[0..32].copy_from_slice(mint.as_ref());
    d[32..64].copy_from_slice(owner.as_ref());
    d[64..72].copy_from_slice(&amount.to_le_bytes());
    d[108] = 1;
    d
}

fn token_vault(so: &str) -> bool {
    let mut svm = LiteSVM::new();
    let program = Address::new_unique();
    svm.add_program_from_file(program, so).unwrap();
    let payer = Keypair::new();
    svm.airdrop(&payer.pubkey(), 10_000_000_000).unwrap();
    let (user, thief, state) = (Keypair::new(), Keypair::new(), Keypair::new());
    for k in [&user, &thief] { svm.airdrop(&k.pubkey(), 1_000_000_000).unwrap(); }
    svm.set_account(state.pubkey(), Account { lamports: 1_000_000_000, data: vec![0; 40], owner: program,
        executable: false, rent_epoch: 0 }).unwrap();
    let (auth, bump) = Address::find_program_address(&[b"vaul", state.pubkey().as_ref()], &program);
    let (mint, user_tok, thief_tok, vault_tok) =
        (Address::new_unique(), Address::new_unique(), Address::new_unique(), Address::new_unique());
    let acct = |data: Vec<u8>| Account { lamports: 1_000_000_000, data, owner: TOKEN, executable: false, rent_epoch: 0 };
    svm.set_account(mint, acct(mint_data(6))).unwrap();
    svm.set_account(user_tok, acct(token_data(&mint, &user.pubkey(), 1000))).unwrap();
    svm.set_account(thief_tok, acct(token_data(&mint, &thief.pubkey(), 0))).unwrap();
    svm.set_account(vault_tok, acct(token_data(&mint, &auth, 0))).unwrap();
    let ix = |data: Vec<u8>, who: Address, who_tok: Address, state_signs: bool| Instruction {
        program_id: program,
        accounts: vec![AccountMeta { pubkey: state.pubkey(), is_signer: state_signs, is_writable: true },
                       AccountMeta::new(who, true), AccountMeta::new(who_tok, false),
                       AccountMeta::new_readonly(mint, false), AccountMeta::new(vault_tok, false),
                       AccountMeta::new_readonly(TOKEN, false), AccountMeta::new_readonly(auth, false)],
        data,
    };
    let op = |o: u8, amt: u64, dec: u8| { let mut d = vec![o]; d.extend_from_slice(&amt.to_le_bytes()); d.push(dec); d };
    let amount = |svm: &LiteSVM, a: Address| u64::from_le_bytes(svm.get_account(&a).unwrap().data[64..72].try_into().unwrap());
    let (u, x) = (user.pubkey(), thief.pubkey());
    let mut ok = true;
    let mut check = |name: &str, c: bool| { println!("{} token vault: {}", if c { "ok  " } else { "FAIL" }, name); ok &= c; };
    check("init", send(&mut svm, &payer, ix(vec![0, bump], u, user_tok, true), &[&state, &user]));
    let d = svm.get_account(&state.pubkey()).unwrap().data;
    check("stores owner and bump", d[..32] == u.to_bytes() && d[32] == bump);
    check("second init refused", !send(&mut svm, &payer, ix(vec![0, bump], x, thief_tok, true), &[&state, &thief]));
    check("deposit", send(&mut svm, &payer, ix(op(1, 400, 6), u, user_tok, false), &[&user]));
    check("deposit moved exactly", amount(&svm, user_tok) == 600 && amount(&svm, vault_tok) == 400);
    check("withdraw by another signer refused", !send(&mut svm, &payer, ix(op(2, 100, 6), x, thief_tok, false), &[&thief]));
    check("withdraw by the owner", send(&mut svm, &payer, ix(op(2, 150, 6), u, user_tok, false), &[&user]));
    check("withdraw moved exactly", amount(&svm, user_tok) == 750 && amount(&svm, vault_tok) == 250);
    check("wrong decimals refused", !send(&mut svm, &payer, ix(op(2, 10, 9), u, user_tok, false), &[&user]));
    check("overdraw refused", !send(&mut svm, &payer, ix(op(2, 251, 6), u, user_tok, false), &[&user]));
    check("unknown instruction refused", !send(&mut svm, &payer, ix(op(7, 1, 6), u, user_tok, false), &[&user]));
    ok
}

/// Runs the reference programs, as built in build/ (`lake exe lean-svm build RefProgs.X ...`), in LiteSVM.
///     cargo run --release --manifest-path tests/refprogs/Cargo.toml [build dir]
fn main() {
    let dir = std::env::args().nth(1).unwrap_or_else(|| "build".into());
    let ok = vault(&format!("{dir}/refvault.so")) & escrow(&format!("{dir}/refescrow.so"))
        & token_vault(&format!("{dir}/reftokenvault.so"));
    std::process::exit(if ok { 0 } else { 1 });
}
