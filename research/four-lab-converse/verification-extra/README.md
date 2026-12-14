# Supplemental raw-body axiom audit

This separate check strengthens the verification evidence for frozen proof
commit `76aeb0c4f84e9919bf46b914b50e2b95efa45afe`. It does not change the proof
sources, the existing verifier, its source snapshots, or its compiled outputs.

## Why there is a second axiom audit

In the pinned Lean 4.33.1 source, `Lean.collectAxioms` uses exported precomputed
axiom lists when it reaches imported declarations. The original combined audit
therefore checks recursive axiom dependencies using that mechanism. The fresh
kernel replay separately checks declaration bodies, but accepting an axiom as
a well-formed declaration is different from checking a particular axiom
allowlist.

`RawAxiomAudit.lean` reads actual `ConstantInfo` values and walks their expression
trees without consulting `collectAxioms`, exported axiom lists, or
`Expr.foldConsts`. This avoids depending on the imported axiom metadata for the
allowlist check. It still relies on the imported declarations being the
intended mathematical definitions; it does not authenticate external compiled
dependencies against their source checkouts.

## Exact traversal

Every declaration listed by every imported `Extensions` module is a root,
including private and generated declarations. The frozen audit module is also
included. The program prints each module's complete root list. A global
worklist and visited set collect the union of reachable axioms, so a cycle
cannot hide a dependency through a partially computed per-root cache.

The traversal reads every declaration's type. For definitions, theorems, and
opaque declarations it also reads the stored value directly. It follows
mutual-block names, inductive constructors, constructor parent types, and each
recursor's parent types, constructor names, and reduction-rule expressions.
Following mutual metadata that the kernel does not use is a conservative
addition to the actual term dependencies.

The expression walker handles all expression constructors explicitly. It
visits both sides of applications; binder domains and bodies; every type,
value, and body of a `let`; metadata bodies; and projection bodies plus their
structure names. Primitive literal types `Nat` and `String` are included.
Universe levels and nonsemantic annotations have no proof-term constant
dependencies. Free variables, metavariables, missing reachable constants, and
inconsistent constant names cause failure. Unsafe and partial declarations
are not filtered out by this dependency traversal.

Only after the worklist is empty does the program report the axiom union and
check that it is contained in `{propext, Classical.choice, Quot.sound}`. The
success marker is printed after that check. Quotient primitives are reported
separately because they are kernel primitives rather than `axiomInfo` entries.

## Run and evidence

After the original verifier has successfully compiled every local source:

```bash
python3 -B research/four-lab-converse/verification-extra/run_raw_audit.py
```

Optional `--receipt` and `--output` arguments select the main verification
receipt and a new or empty supplemental output directory. The default output
is `research/four-lab-converse/build/raw-axiom-verified`.

The runner uses exactly the main receipt's isolated `LEAN_PATH`. It checks all
local source hashes against the original source snapshots and the frozen Git
commit, requires their successful compile stages, and hashes the compiled
local imports before and after the supplemental run. It separately snapshots
the raw audit source and guards both its source and runner against concurrent
changes. The audit itself runs under `autoImplicit=false` and
`warningAsError=true`.

Its separate `verification.json` records the command, elapsed time, exit code,
log hash, source and compiled-input hashes, Lean executable identity, root
coverage, and actual axiom union. The main verifier may still be replaying;
its status is recorded but never upgraded by this supplemental runner.
`SUCCESS.txt` refers only to the supplemental direct-body audit. Read the main
receipt separately for the fresh kernel replay result.

This program is executable verification infrastructure, not a proved theorem
about a graph algorithm or an independently implemented Lean kernel. Its
implementation, Lean runtime and imported `ConstantInfo` representation remain
trusted. It does not check the scientific interpretation of theorem types,
replace the kernel replay, establish provenance of external compiled caches,
or certify the host operating system and shared libraries.
