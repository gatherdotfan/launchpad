# Launchpad (working name)

A token launchpad and AMM on Solana, written in Lean 4, where 50% of protocol fees buy back and burn
[LEAN](https://solscan.io/token/B2HU7PEkoKmhkMhfZa5tFN3YJdwLeLq6Fg85saoo111) and 50% go to the treasury.

**Status:** the whole stack runs on a local validator: the program (launches on a bonding curve, graduation
to a locked pool, AMM, fee ledgers, sweep, creator claims, buyback and burn), the SDK, the backend, the
keeper and the site. Nothing is deployed to devnet or mainnet yet, and nothing has been audited.

## Layout

| Path | What it is |
|---|---|
| [program/](program/) | the on-chain program in Lean 4, its proofs and its tests: see [program/README.md](program/README.md) |
| [sdk/](sdk/) | the program as a client sees it: accounts, the exact quote arithmetic, every instruction |
| [server/](server/) | the backend: pools and their metadata, trades indexed from the program's events, charts, burn stats, launch metadata, an RPC relay limited to the page's transactions |
| [keeper/](keeper/) | the keeper: sweeps fee ledgers, graduates complete curves, buys back and burns LEAN |
| [web/](web/) | the site: coins, launching, trading on the curve and in the pool, liquidity, creator fees, the burn |
| [local/](local/) | a local validator with everything set up, and an end-to-end smoke test |

## Run it locally

You need the Solana CLI (`solana-test-validator`), Node 20 or later, and, to rebuild the program, Lean and
lean-svm (see [program/README.md](program/README.md)); a built `program/build/launchpad.so` is enough to run.

```sh
npm install
npm run local        # a local validator with the program, a LEAN stand-in, Config and a seeded LEAN/SOL pool
npm run web          # build the site
npm run serve        # the backend and the site: http://localhost:8787
npm run keeper       # in another terminal: sweeps, graduations, buybacks
npm run smoke        # optional: a launch's whole life through the SDK, 29 checks
bash local/stop.sh   # stop the validator
```

In the site, **Connect → Use the test wallet** makes a key kept in your browser (localnet only) and airdrops
it 10 test SOL; Settings has more airdrops. A browser wallet works too if you point it at
`http://127.0.0.1:8899`. Graduation is set to 5 SOL locally (`GRADUATION_SOL=… npm run local` to change it),
so one wallet can fill a curve.

Everything the local run makes (the ledger, its test keys, the generated config, uploaded images) is in
`local/.state/`, which git ignores. Those keys are for the local validator only.

An independent project supporting LEAN, built on [lean-amm](https://github.com/MidTermDev/lean-amm) by
MidTermDev and [lean-svm](https://github.com/aeyakovenko/lean-svm) by Anatoly Yakovenko. Not affiliated with
Lean Client or MidTermDev.

## Contributing

Before your first commit, enable the secret check (see [SECURITY.md](SECURITY.md)):

```sh
brew install gitleaks
git config core.hooksPath .githooks
```

## Licence

Apache-2.0: see [LICENSE](LICENSE) and [NOTICE](NOTICE).
