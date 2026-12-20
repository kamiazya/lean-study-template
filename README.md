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
5. Runs `scripts/check_axioms.py` on `axioms.lean`. It fails if the file contains anything but the allowed
   forms (below), lists no theorem, Lean exits with an
   error, a listed theorem has no answer, or a theorem depends on `sorryAx` or on an axiom outside
   `ALLOWED_AXIOMS` (`propext Classical.choice Quot.sound` by default).

A fix to this CI does not reach studies already made from the template; copy it by hand if needed.

## What `axioms.lean` may contain

The check trusts Lean's answers only if the file does nothing but ask for them, so before Lean runs,
`check_axioms.py` reads the file with a small grammar and fails, naming the line, on anything else.
After comments are removed, each line is exactly one of:

- a blank line;
- `import NAME`, only before every other command;
- `open NAME`, one namespace (no `in`, `hiding`, `renaming` or `(...)`);
- `#print axioms NAME`;
- a module doc comment `/-! ... -/`, alone on its lines.

Comments are `-- ...` and `/- ... -/`; block comments may span lines and nest, as in Lean. `NAME` is a
Lean identifier: dot-separated parts, each an ordinary Lean name part or `«...»` on one line. Only the
space and LF separate tokens. A tab, a carriage return (CRLF files) and any other control character
are rejected anywhere, comments included; any other Unicode space is rejected outside comments.

Limits of this check:

- It is a syntactic gate on one file. It does not make running arbitrary Lean safe: `lake build` and
  every imported module still run their own elaboration code, which can define commands, macros or
  output. The check trusts the Lean toolchain and the imported library.
- Possible false positives (legitimate files rejected): a declaration doc comment `/-- -/` (Lean
  rejects it here too), a command split over several lines, `import A B` or `open A B` on one line, a
  `«...»` part containing `--` or `/-`, tabs or CRLF, and any command not listed above. A name written
  with `«...»` that Lean prints without them (for example `«Study».a`) has no matching answer.
- Possible false negatives (what can still go wrong): an imported module can change how
  `#print axioms` parses or what it prints, and `open NAME` can activate scoped syntax, macros,
  elaborators, notation and instances from that namespace that do the same for every later line; the
  comment and identifier rules mirror Lean's scanner as read for this toolchain and may drift in a
  later Lean. With the options `doc.verso` or `doc.verso.module` set (off by default; `set_option`
  is rejected in the file, but a lakefile or command line could set them), the body of `/-! ... -/`
  is read as Verso markup, which can run code; this check does not look for those options.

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
