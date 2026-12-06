# program/

The on-chain program, written in Lean 4 and compiled to sBPF by
[lean-svm](https://github.com/aeyakovenko/lean-svm), with its proofs and its tests.

**Status: M0, the fork.** This folder is [lean-amm](https://github.com/MidTermDev/lean-amm) at commit `213b5f6`, with
only its packaging renamed. Its Lean source is unchanged, so `make` builds **the same bytes** lean-amm proved
(SHA-256 `c4f6e7e839035d6678a063f2bd9044472736e1db6e0ce46c183dd3bae0cfb48a`), and lean-amm's proofs still apply. The
launchpad's own instructions (fees, launches, graduation, buyback and burn) start in M2 and will change the build.

lean-amm's own README, which explains exactly what is proven, assumed and tested about this code, is kept as
[UPSTREAM-README.md](UPSTREAM-README.md). Its claims about deployments (addresses, hashes) are lean-amm's, not ours.

## Layout

| Path | What it is |
|---|---|
| `LeanAmm/` | the program (`Program.lean`), its formulas (`Math.lean`) and the proofs of its arithmetic (`Verify.lean`) |
| `AmmProofs/` | instruction-level statements and the bytecode theorem `bytecode_succeeds` |
| `AmmSpec/` | the compiled build's instruction words and the proof that they refine the source |
| `RefProgs/`, `Refine*.lean`, `SpecImage.lean` | reference programs and the refinement tooling |
| `tests/` | LiteSVM tests (Rust): Agave's runtime with the real SPL Token, Token-2022 and ATA programs |
| `scripts/` | build checks, deploy, on-chain comparison, refinement |
| `verify/` | the image `solana-verify` builds the program in |

The Lake package must hold its libraries under its own root, so the proofs and tests live here rather than in
separate top-level folders.

## Commands

Needs [elan](https://github.com/leanprover/elan) (it installs Lean 4.36 from `lean-toolchain`), Rust and Node.

```sh
make                          # build/launchpad.so, and its SHA-256
make test                     # the LiteSVM tests
make proofs                   # what each arithmetic theorem rests on
lake build AmmProofs.Deployed # the bytecode proof (about 8 min, 14 GB of memory)
```
