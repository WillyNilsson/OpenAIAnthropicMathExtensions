# Oversized editorial-packet test review

**Decision: approved.** The bounded read-only review found no blocking defect in the test-only repair. This note records the completed review; it does not report a new test execution.

Recorded: 2026-12-14T21:21:48Z. Reviewed source base: `4af72a472e94e70afb9d5973203793f61e4a8997`.

## What the repair does

The expanded repetition packet exceeds the existing material cap. Production correctly refuses it. The patch adds repetition to the explicit oversized-paper set and tests both reserve and review stages for each oversized paper, each mixed tree-plus-paper batch, and all.

The new test helper captures the actual fully assembled request while invoking the saved **original** bounds guard. It requires the exact material-limit error, more than 544,000 UTF-8 material bytes and exactly one captured request. Both complete-source and scoped-premise tests then inspect the rejected packet. They retain manuscript equality, equality of every expected Lean source, existing lossless claim-fragment checks and the ordinary context/system/bibliography assertions.

Refusal tests require zero reservation, review execution, HTTP connection and output calls. Production assembles and checks packets before reservation; its transport function also validates the entire batch before receipt processing or any call.

## Exact fingerprints

| File | SHA256 |
| --- | --- |
| `tools/editions.py`, unchanged | `f71eb7c8be4db9858aacb8d6581e5722411018008f20bb2e4963136a932aeba4` |
| Patched `tests/test_referee_editions.py` | `ad8be43471a201f81ca26a74050b2b23c546ded41a6f2a5a19191a2d424cb983` |

The patched test Git blob is `8bb716d7e87c8cf98da7cedfc3d96d56d6709683`. The production Git blob is `a85e45b503132888f96fa842bbcdfbb3dd4cf45c`.

## Preserved limits

| Limit | Unchanged value |
| --- | ---: |
| UTF-8 public material | 544,000 bytes |
| Serialized request | 600,000 bytes |
| Complete local proof index | 1,500,000 bytes |
| Maximum generated review tokens | 65,536 |
| Maximum priced call | 11,010,048 micro-USD |
| Per-call accounting buffer | 100,000 micro-USD |
| Full reservation hold | 11,120,000 micro-USD |
| Remaining review pool | 86,000,000 micro-USD |
| Historical allocation | 13,000,000 micro-USD |
| Total review allocation | 99,000,000 micro-USD |
| Maximum rounds / articles | 35 / 11 |

Production source readers, source bytes, reservation and transport behavior are unchanged.

## Scope and remaining limitation

**The complete repetition and Bell editorial requests are still refused by the fixed cap.** Only the tests now verify rejection together with complete source and context preservation. A passing suite does not make these complete requests eligible for transport.

The reviewer made no source edits, ran no tests or compilations, and performed no remote mutations. The implementation workstream owns the final suite and its receipts. This note makes no claim about that suite's eventual outcome. The original failed attempt remains a separate historical record.
