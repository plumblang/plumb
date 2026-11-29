# Architecture

## Module DAG

```text
domain   (pure types: assumptions, biases, observables, entries, scopes, specs, verdicts)
  ├── syntax     (pure: .plumb parser & lowering into domain IR)
  ├── bridges    (pure: closed registry of reviewed model -> observable bridges)
  ├── evaluate   (pure: obligation router, conditioning gate, deterministic checkers)
  ├── report     (pure: AuditBody -> terminal / Markdown projection)
  ├── catalogue  (I/O: strict JSON + duplicate-key guard, lock.json, artifact SHA-256)
  └── evidence   (I/O: exact-byte hashing, atomic receipt.json + report.md writer)
        └── runner      (orchestrates load -> evaluate -> persist -> render)
              └── bin/plumb.rs  (thin CLI + exit codes)
```

## Receipt & storage invariants

- **Exact-byte SHA-256:** `RunSpec` manifests, catalogue entries, and data artifacts are hashed over exact on-disk bytes (`*.json -text` in `.gitattributes`).
- **Immutability:** Published catalogue entries live at `catalogue/entries/<domain>/<id>/v<N>.json`, pinned in `catalogue/lock.json`. Corrections publish `v(N+1).json` with `supersedes: N`.
- **Two-part receipt:** `Receipt` separates `AttemptEnvelope` (attempt ID, timestamp, toolchain/registry/spec digests, `ExecutionState`) from deterministic `AuditBody` (sorted `BTreeMap`s, `CoverageMatrix`, findings, `body_sha256`). Golden tests and `plumb compare` operate on `AuditBody`.
- **Atomic writes:** `receipt.json` is written via temp-file + `sync_all` + rename before `report.md`; existing attempt directories are never overwritten.

## CLI exit codes

- `0` — Command completed cleanly and (for `check`/`audit`) produced a valid audit result. Scientific `Conflict`, `Blocked`, `NonIdentifiable`, and `Unresolved` dispositions are valid completed outcomes, not crashes (deliberately distinct from `irred`, where exit 2 marks a scientific failure).
- `2` — Preflight or input error: bad CLI usage, malformed JSON, duplicate JSON key, schema/version mismatch, lockfile or artifact SHA-256 mismatch, missing declared file, or refused overwrite of an existing attempt directory.
- `3` — Internal or partial execution failure.

## Backend boundary

Plumb owns obligations, assumption closures, bias composition, comparability gates, and receipts. Heavy physics kernels (`irreducible`), formal proofs (`Lean 4` / `Physlib`), certified arithmetic (`Gappa` / interval libraries), and published likelihoods attach as explicit, versioned `CheckerId` backends — never as arbitrary shell commands inside catalogue cards.
