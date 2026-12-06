# Security

## Reporting a vulnerability

Please do not open a public issue for a vulnerability. Report it privately through
[GitHub's private vulnerability reporting](../../security/advisories/new) for this repository.

## Keeping secrets out of this repository

This repository is public. Nothing secret may be committed, ever: once pushed, assume it has been copied.

**Never commit:**
- Solana keypairs of any kind: the program's, the keeper's, the upgrade authority's, the pre-ground `…lean` mint stock, any wallet.
- `.env` files, RPC URLs with API keys (Helius), Pinata JWTs, any API token.
- Seed phrases.

**Where they go instead:** keypairs in `~/.config/solana/` or another folder outside the repo; service secrets
in the hosting provider's secret settings (Railway, Vercel); local settings in `.env` (ignored by git). Commit
a `.env.example` with the variable names and no values.

**Checks in place:**
1. `.gitignore` excludes keypair files, `keys/`, `.env*` and build output.
2. A pre-commit hook runs [gitleaks](https://github.com/gitleaks/gitleaks) on staged changes. Enable it once per clone:
   ```sh
   brew install gitleaks
   git config core.hooksPath .githooks
   ```
3. GitHub Actions scans the full history on every push and pull request (`.github/workflows/secret-scan.yml`).
4. GitHub secret scanning with push protection is enabled on the repository.

The rules (`.gitleaks.toml`) add Solana keypair arrays, base58 secret keys, RPC URLs with API keys and seed
phrases to gitleaks' defaults.

**If a secret is committed:** treat it as leaked even if the commit is removed. Rotate it at once (a new
keypair, a new API key); for a key with on-chain authority, move the authority with the multisig first.
