# Edition-packet integration fix

Date: 14 December 2026. ChatGPT/Codex implementation and internal review.

## Cause and narrow repair

The full unit run's 22 setup errors came from the newly expanded `docs/theorems.md` (613,563 bytes) exceeding the edition packer's shared 500,000-byte local-input limit. The registry (189,723 bytes) was not the failing file.

`tools/editions.py` now permits up to 750,000 bytes for the hash-pinned complete theorem index specifically. Other shared inputs retain the 500,000-byte cap, and the general source reader, source/release hash checks, local path and symlink restrictions, manuscript and Lean-source limits, packet limits, financial limits and transport behavior remain unchanged. Only the selected claim sections are inserted into a packet.

Once that error was removed, the two all-papers tests exposed the existing diagnostic-name filter's rejection of the new legitimate `bell-formation` slug. The filter now accepts one ASCII lowercase letter followed by at most 40 ASCII lowercase letters, digits, underscores or hyphens, using full-string matching. Dots, separators, leading dashes, Unicode and trailing newlines remain rejected.

The parent separately supplied the new papers' dated source briefs and regenerated their manifest. No manuscript, proof, source brief or generated release file was edited by this subtask. No external review or network transport was requested or performed.

## Verification

All 25 affected tests in `tests.test_referee_editions` and `tests.test_referee_astra` pass. New regressions cover a complete index exactly at the new bound with its final claim preserved, one-byte overflow, a mismatching source hash, the unchanged other-input cap, symlink and outside-root rejection, successful inclusion of a hyphenated diagnostic, and rejection of unsafe diagnostic names. Existing packet-size, Unicode serialization, receipt, spending and no-transport-on-invalid-packet tests also pass. `git diff --check` passes.

All 16 current packets build locally. The largest remains `graph`: 543,956 UTF-8 material bytes against the unchanged 544,000 cap, and 597,190 serialized request bytes against the unchanged 600,000 cap. Its remaining material headroom is small; this fix deliberately does not relax that separate gate.

Test log: `work/logs/editions_fix_tests.log`. The root owns the final full-suite rerun and task reservation update.

## Final changed source hashes

- `tools/editions.py`: `dc04f7a97d2d9c7200434e9f8323edeb54a110e863771651682875e2e90688d2`.
- `tests/test_referee_editions.py`: `609f099b8ef103a62c0b0a104907277cd59773664ba4090ea9cc050c72ed743a`.
