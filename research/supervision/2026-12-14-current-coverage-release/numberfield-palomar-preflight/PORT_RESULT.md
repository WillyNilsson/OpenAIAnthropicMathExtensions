# Number-field Palomar port: completed mechanical preflight

**Candidate:** [`fc599c42de45557e85a7e7ad2586474305258a93`](https://github.com/WillyNilsson/isometric-unit-lattices-lean/commit/fc599c42de45557e85a7e7ad2586474305258a93), in [draft PR3](https://github.com/WillyNilsson/isometric-unit-lattices-lean/pull/3).  
**Exact tree:** `9313a260ebe72ba9c5a551d226411c168cd1b04b`.  
**Last workflow observation:** 14 December 2026, 19:08 UTC / 20:08 Europe/Stockholm.

## Outcome

The actual migration succeeded. Both the [push workflow](https://github.com/WillyNilsson/isometric-unit-lattices-lean/actions/runs/49366551165) and the [PR workflow](https://github.com/WillyNilsson/isometric-unit-lattices-lean/actions/runs/49366608447) completed successfully. The official full Palomar mechanical preflight reports **pass**, with no errors or warnings. The separate source workflow compiled the full migrated development, checked all 217 named axiom reports, and completed fresh Lean kernel replay of `ExplicitTarget`.

No mathematical proof repair was needed after the first port commit. The source candidate remains unchanged. The local commit `f5d87b25603e275920e42569e228640a40f6f4d1` and the supervisor-published commit above have exactly the same Git tree and both preserve parent `ad39df948305206ca9cd7bf2187e1293854faf50`.

This is a passing **mechanical preflight**, not an intake receipt, editorial review, registration, novelty certification, or independent human review. Preserve this passing commit as the intake candidate; later source changes require their own matching result.

## The real mathematical Challenge

The selected declaration is `IsometricUnits.degree_twelve_counterexample`.
It has no mathematical hypotheses and asserts the existence of two totally
real degree-twelve number fields that admit no ring equivalence, together with
a real linear isometric equivalence of their complete embedding-coordinate
Euclidean spaces mapping the logarithms of **all units of the full ring of
integers** of one field exactly onto those of the other.

The [Challenge](https://github.com/WillyNilsson/isometric-unit-lattices-lean/blob/fc599c42de45557e85a7e7ad2586474305258a93/IsometricUnitsChallenge.lean)
is 55 lines / 2,690 bytes and imports only four canonical Mathlib modules. It
does not import `Twin`, the project target, the Solution, or any project
definition. Every mathematical term in the theorem is a standard Mathlib
notion. The type is textually identical, modulo whitespace, to the original
closed target and the matching Solution type.

The [Solution](https://github.com/WillyNilsson/isometric-unit-lattices-lean/blob/fc599c42de45557e85a7e7ad2586474305258a93/IsometricUnitsSolution.lean)
uses the genuine arithmetic construction and full-unit saturation proof.
It does not import the Challenge. Comparator compiled a protected canonical
Challenge separately and confirmed the Solution proves the same statement.
The deliberate statement hole in the Challenge is permitted by that protocol;
the selected Solution proof has only the three standard axioms.

The exact matrix formula, matrix order, and regulator results remain in the
substantive development and were compiled/audited by the additional workflow.
They are outside the one declaration selected for this Palomar entry. The
Challenge asserts no minimal degree, infinite family, zeta-function equality,
or class-number equality.

## What was implemented

- Installed and selected **Lean 4.35.0**, official compiler commit
  `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`.
- Pinned canonical Mathlib to `56a005855ea17e0b0958f73ec801ae140b0a1679`, whose
  own toolchain matches exactly; used its exact eight dependency pins.
- Migrated 21 legacy source files to the module system with public imports,
  public sections, and exposed definitions. The three existing modern module
  files were retained. All 24 original authored files preserve their theorem
  statements and proof bodies after removing only the specified visibility
  syntax and blank lines.
- Added the independent Challenge, matching Solution, Comparator configuration,
  source-based `formalization.yaml`, and the exact pinned full workflow.
- Added a complete **CC BY 4.0 license for this new source snapshot** and an
  explicit edition note. The earlier no-license source copies and the prior
  manuscript license are distinguished; historical receipts were not rewritten.
- Preserved Willy Nilsson's direction/authorization role and ChatGPT/Codex's
  substantive mathematical and formalization contribution. The human-only
  venue author/maintainer fields do not assert personal proof verification.

The reproducible preservation checker is committed at
`tools/verify_palomar_port.py`; the original source identities are in
`publication/palomar-port/source-baseline.json`.

## Authenticated evidence

The official reusable workflow is pinned to
`PalomarRegistry/PalomarSubmission` commit
`e54accd4d2753bddebc7a485cad6f6ca73ec6df5`, with `mode: full` and
`execution_profile: palomar-standard-v1`. Its report is bound to the exact
remote source commit, selected paths, source hashes, dependency graph, and
protected Comparator configuration.

| Check | Actual result |
|---|---|
| Repository/module/size/licensing/provenance gate | Passed for 26 authored Lean files; CC-BY-4.0 detected and matched; source-based provenance recorded |
| Canonical Mathlib/toolchain identity | Matched exactly, including all nine dependency revisions |
| Challenge provenance | High trust; canonical Mathlib only; no untrusted project sources |
| Protected Challenge/Solution comparison and Lean kernel | Accepted |
| Mandatory second kernel | **con-ron accepted 63,181 exported declarations** in verified mode |
| Advisory additional kernel | **NanoDa accepted**, exit 0 |
| con-leche fallback | Not needed; no con-leche acceptance is claimed |
| Full migrated source build | Passed; 3,250 build jobs, including Challenge, Solution and `ExplicitTarget` |
| Named-theorem axiom audit | 217 reports: the 216 historical names plus the new Solution alias; only `propext`, `Quot.sound`, `Classical.choice` |
| Fresh imported-closure Lean replay | `ExplicitTarget` passed; approximately 413.334 seconds from runner log timestamps |

The 63,181 count is the exported proof closure, not a count of new scientific
theorems. The 217-report audit likewise adds only one declaration alias to the
historical inventory.

Con-ron was the pipeline's authenticated maintainer-selected checker from the
official Lean 4.37.0-rc2 release, applied to the Lean 4.35.0 source export as
per the pinned pipeline policy. The actual release and binary hashes are
recorded in the report; this does not change the submitted compiler pin.

Both downloaded archives matched GitHub's artifact SHA-256 digests:

| Artifact | ID | Archive SHA-256 |
|---|---:|---|
| Full mechanical report | 16797894143 | `e0e900e70688e955393159a8f1b416f5f20c87f97cd1b78320116c6c174968cc` |
| Migrated source evidence | 16798583732 | `b24abcc667ce33468c960b19215d5106c772aa0518eadefaa1876be8463f32ba` |

The raw `mechanical-report.json` SHA-256 is
`4282379f8c78ff40d283e65fa807a354c1644758659fdb888e0fcf6423c0f84a`.
The independent local reconciliation script, `check_hosted_evidence.py`,
matched every reported source binding to the published Git objects, verified
the identical local/remote trees and all dependency pins, re-parsed the 217
axiom records, and checked the successful fresh-replay step. It passed.
See `hosted-evidence-review.json` for the machine-readable result.

## Resource experience and remaining work

The task-local Lean installation and all dependency source checkouts succeeded.
The imported Mathlib cache requires 3,206 modules. The local host started with
roughly 1.5 GiB of workspace space available; after approximately half the
cache downloaded, the resource guard stopped the attempt. A direct Challenge
compile then reported a missing Mathlib object file, not a proof error. The
local attempt logs are preserved. Only this task's reproducible compiled cache
and isolated runtime were removed, restoring workspace capacity and about
3 GiB of temporary-memory capacity. Shared Lean 4.33.1 objects were untouched.

The hosted standard profile completed the real checks. Its recorded candidate
phases used 18.937 seconds for Solution build, 18.774 seconds for export,
95.037 seconds for Comparator, 12.858 seconds for con-ron and 17.078 seconds for
NanoDa. Comparator's reported peak RSS was 1,789,600 KiB. These are measured
candidate phases, not the total disk needed for Lean/Mathlib installation and
cache, and not a promised timing on another host.

The official `palomar-standard-v1` admission requirements are **at least
14 GiB host memory and 20 GiB free workspace space**, as recorded in the
authenticated profile. The hosted machine met those gates with four effective
CPUs, 16,464,277,504 bytes of memory and 119,488,487,424 bytes of free workspace.
The local host could not run that full profile as configured even after
reclaiming its temporary cache; hosted verification resolved this resource
blocker without changing the proof or verification requirements.

There is **no remaining observed compiler or mechanical blocker** for this
candidate. The supervisor can proceed with the exact source through the
official intake and editorial process under the standing publication
authority. A successful preflight does not replace server-dispatched intake
verification or consent to a specific delivered review. These artifacts
contain no such intake or registration receipt.
