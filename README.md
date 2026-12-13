# lean-study-template

A template for a research study written in Lean 4. A study made from it runs its CI on its own: no
reusable workflows from other repositories and no actions.

## Start a study

1. Create a repository from this template. Name it `research-<topic>`.
2. Add a ruleset that protects `main`: no deletion, no force-push. A template copies files only, not
   settings, so this has to be done in each repository.
3. Fill in `STUDY.md`, replace `Study/Basic.lean` with the study, list every claimed theorem in
   `axioms.lean`, and replace this README with the study's question, claims, and results.

## What the CI does

[`.github/workflows/ci.yml`](.github/workflows/ci.yml) runs on push and pull request to `main`:

1. Checks out the commit with plain `git` (the repository must be public; no token is used).
2. Runs the tests of [`scripts/check_axioms.py`](scripts/check_axioms.py).
3. Installs elan with `elan-init.sh` from the `v4.1.2` tag, checked by SHA-256, with no default toolchain,
   then installs the toolchain named in [`lean-toolchain`](lean-toolchain).
4. Runs `lake build`.
5. Runs `scripts/check_axioms.py` on `axioms.lean`. It fails if the file lists no theorem, Lean exits with an
   error, a listed theorem has no answer, or a theorem depends on `sorryAx` or on an axiom outside
   `ALLOWED_AXIOMS` (`propext Classical.choice Quot.sound` by default).

A fix to this CI does not reach studies already made from the template; copy it by hand if needed.

## Rules for studies

- No secrets in the repository. The default `GITHUB_TOKEN` of a new repository in a personal account is
  read-only; keep it.
- If a study adds an action, pin it by full commit SHA.
- Keep evidence (results, logs that support a claim) in commits or releases, not in Actions artifacts,
  which expire.
- A claim counts as proved only after CI passes on the commit; write that commit in the README.

## Known limits

- `elan-init.sh` is checked by SHA-256, but it downloads the latest elan binary, which is not pinned here.

## License

Apache License 2.0. See [LICENSE](LICENSE).
