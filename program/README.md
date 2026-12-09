# program/

The on-chain program, written in Lean 4 and compiled to sBPF by
[lean-svm](https://github.com/aeyakovenko/lean-svm), with its proofs and its tests.

**Status.** The program is `Launchpad/Program.lean`, fifteen instructions, and `make` builds it into
`build/launchpad.so`. Every instruction is proved whole in Lean against that source, from the entrypoint, under
stated assumptions about the programs it calls (Layers 1 and 2, `LaunchpadProofs/`). **No theorem is yet about the
compiled bytes:** Layer 3, the refinement of `build/launchpad.so` against the source, has not started, so the
compiled program is covered by the LiteSVM tests only. [PROOFS.md](PROOFS.md) is the source of truth for what is
proved, what is assumed and what is not yet proved.

The folder began as a fork of [lean-amm](https://github.com/MidTermDev/lean-amm) at commit `213b5f6`. lean-amm's own
program (`LeanAmm/`) is still here because the launchpad reuses its helpers; its proofs (`AmmProofs/`), its bytecode
theorem among them, are about lean-amm's build `build/lean_amm.so`, **not** about the launchpad. lean-amm's README is
kept as [UPSTREAM-README.md](UPSTREAM-README.md); its claims (proofs, addresses, hashes) are lean-amm's, not ours.

## Layout

| Path | What it is |
|---|---|
| `Launchpad/` | the launchpad's program (`Program.lean`) and the proofs of its arithmetic (`Verify.lean`, Layer 1) |
| `LaunchpadProofs/` | each instruction, whole, from the entrypoint (Layer 2): see [PROOFS.md](PROOFS.md) |
| `witness/` | one recorded input per instruction, from the tests (`make witness`): `LaunchpadProofs/WitnessRuns.lean` runs each under the handler that meets every contract |
| `LeanAmm/` | lean-amm's program, whose helpers the launchpad reuses, its formulas and their proofs |
| `AmmProofs/`, `AmmSpec/` | lean-amm's instruction statements and its bytecode theorem, about `build/lean_amm.so` only |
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
make test                     # the LiteSVM tests (the launchpad's, then lean-amm's)
make audit                    # every proof checked, no escape hatch, standard axioms only (scripts/audit.sh)
make proofs                   # what each arithmetic theorem rests on
```
