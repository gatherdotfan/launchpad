# Launchpad (working name)

A token launchpad and AMM on Solana, written in Lean 4, where 50% of protocol fees buy back and burn
[LEAN](https://solscan.io/token/B2HU7PEkoKmhkMhfZa5tFN3YJdwLeLq6Fg85saoo111) and 50% go to the treasury.

**Status:** M0, the fork. The program is lean-amm, renamed but not yet changed: it builds the same bytes
lean-amm proved, and its 71 tests pass. The launchpad's own instructions start next. Nothing is deployed.

## Layout

| Path | What it is |
|---|---|
| [program/](program/) | the on-chain program in Lean 4, its proofs and its tests: see [program/README.md](program/README.md) |
| [server/](server/) | the backend: pools, token search, an RPC relay limited to this program |
| [web/](web/) | the site: swap, pools, opening a pool (launches come later) |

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
