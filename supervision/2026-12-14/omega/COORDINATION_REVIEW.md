# Independent coordination review — 2026-12-14

## Verdict and exact reviewed inputs

The reproduced history, path, reservation and status-accounting defects were
corrected. The final candidate passes the 37 coordination tests and eleven
independent focused checks described below. No remaining material blocker was
found within this review's scope. This is a bounded AI code review and dynamic
test, not formal security verification or a mathematical proof audit.

ChatGPT/Codex performed this review separately from the implementation work,
under Willy Nilsson's research direction and orchestration. Shared integration
files were read, not edited by this reviewer. Only this report is committed
on `supervisor/2026-12-14-coordination-review`.

The integration working tree's observed HEAD was
`11cba72d901fedfc34045fca8e326a2f72a72819`. The source and test **bytes**, which
may be newer than that commit, are identified by SHA-256:

| Artifact | SHA-256 |
| --- | --- |
| Initial `tools/coordination.py`, where defects were reproduced | `520d2a4b910e7c0b4d3a63e56edae4345bfd4fa9d19784ea3471ba64a1369486` |
| Rechecked `tools/coordination.py` | `7076114e734b236c441cdc2a16fd13feff0853dc90097649174a9aecc011b629` |
| Rechecked `tests/test_coordination.py` | `f84cec35479c932ff4d5cb29560dba22d463cb7e46b360cfbf0ed258cc7ba5b6` |

Both final hashes remained unchanged after the focused rechecks. Also read:
`research/catalog.json`, `research/formalization.json`,
`research/coordination.json`, `research/publications.json`, task records,
`AGENTS.md`, `CONTRIBUTING.md`, `docs/RELEASE_CHECKLIST.md` and the coordination
workflow. The existing evidence validator was consulted to distinguish its
responsibilities from this new gate.

## Findings and verified repairs

| Finding in the initial candidate | Repair and recheck |
| --- | --- |
| Git quotes some filenames in line-oriented `--name-status` output. An altered protected `history/évidence.json` passed the history check, while an ASCII control was correctly rejected. | NUL-delimited diff parsing preserves the literal path. The same Unicode history rewrite is now rejected. |
| The actual dashboard CLI followed a `docs/PORTFOLIO.md` symlink and overwrote an unrelated fixture outside the repository. | Destination checks reject symlinked components. The same real CLI invocation now fails and leaves the target bytes unchanged. |
| `new-task` followed a symlinked `research/tasks` directory and created a file outside the repository. | The creation path now uses the checked destination routine. Repeating the case leaves the external directory empty. |
| A target could be marked completed by listing an unrelated existing Lean component in `closed_claims`. | Explicit `result_claims` declare the intended outputs. Completed targets must close exactly those results, with registered Lean status. The unrelated-component case is rejected. |
| Even with explicit outputs, a completed component's broader context claims could hide an unplanned central written theorem. | Central coverage now uses intended results of noncompleted targets. A completed component with only a written central claim as context no longer satisfies the planning check. |
| An old active task copied on a remote branch blocked reuse even after its matching task was completed on main. | A terminal record on canonical `origin/main` retires an older matching identity. The focused check confirms that newer active work and a different owner remain conflicts. |
| `valid_path('.')` succeeded, but its overlap test did not treat it as the repository root. | Empty normalized path parts are rejected. The dot-scope case now fails. |
| An admitted paper could change its legacy flag and delete its admission record. | The base comparison prevents a previously nonlegacy paper from acquiring legacy status. The same deletion-and-flag-change is rejected. |
| The documented append-only observations had no comparison rule; a historical observation could be removed. | Observation identity, referenced edition, timestamp, source and summary are validated. Existing observations are compared against the base; deletion is rejected. |
| A date-only string ending `Z` parsed as a naive datetime despite the explicit-UTC claim. | The timestamp parser requires a full UTC date and time. The date-only string is rejected. |
| Plain `check` did not compare historical records but was described too broadly. | The command explicitly reports snapshot-only checking when no base is supplied, and the contribution instructions explain `--base`. The CLI disclosure was exercised. |

The reservation resolver also skips symbolic remote aliases rather than
treating an alias of main as a separate work owner. Git base arguments must
be full hexadecimal commit identifiers, and Git commands use argument lists
rather than shell interpolation. The inspected commands contain no push,
reset, merge or branch-deletion operation.

## Coverage and provenance corrections

The dispersion catalog now includes `net-correction` among its central
claims. This is the sharp inverse-logarithmic result appearing in the
current abstract; it must not disappear behind the coarser classical bound.
The variance-extrema target lists it as an intended result as well.

Context claims and intended outputs now have separate meanings. A narrow
capacity-endpoint or helper-measurement task can finish without implying
that the general field prescription or a full operational rate theorem is
formalized. The generated view still lists remaining non-Lean claims.

The editorial task's base was corrected to its actual worktree base,
`0ebc61d774cc6a33b6d4f05f2b6eda59a9ea2218`. The original editorial commit
`55df27368e7407222cc9a707bd9439b19c8a9a72` was preserved when its local
branch was renamed to `supervisor/2026-12-14-editorial-repair`.

## Validation and practical limits

The integration command

```sh
python3 -B -m unittest discover -s tests -p test_coordination.py -v
```

passed all 37 tests. Separate temporary Git repositories reproduced the
original defects and rechecked the repaired behavior. The eleven focused
checks include actual CLI writes to controlled symlink fixtures, the Unicode
history case, completion and central-plan counterexamples, admission and
observation preservation, reservation retirement and the snapshot disclosure.
No scientific repository source or real external file was modified by those
reproductions.

The gate checks structure and recorded status. It does not decide whether a
primary source comparison is scientifically adequate, whether a selected
central claim is the right theorem, whether a written proof is correct, or
whether the manuscript follows from a Lean theorem's hypotheses. The
existing compiled evidence audit and an explicit semantic review remain
necessary before a proof-status upgrade. A declaration count is not a
percentage of mathematical completeness.

Reservations remain advisory observations, not a distributed lock. A
validated record and a fresh fetch do not establish that another active chat
has no unshared work. The workflow and repository instructions also do not
replace server-side branch protection, an authorized integration process or
the independent backup system.

The coordinator must tie this reviewed candidate to the final committed
integration and its ordinary release checks. No independent human review,
formal security verification or new mathematical certification is claimed
by this report.
