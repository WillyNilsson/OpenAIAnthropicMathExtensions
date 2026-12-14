# Recovery and schedule restart

The earlier backup observation is preserved. [OBSERVATION.json](OBSERVATION.json) records the later investigation, independent restore and reviewed workflow repair. The original cause of the missing scheduled runs was not established.

The existing successful job was rerun on 14 December 2026. It fetched current source refs and produced a new content-addressed archive at 11:17:49 UTC. All three uploaded assets were independently downloaded, matched against their GitHub SHA-256 digests and checked with `SHA256SUMS`. A fresh bare restore passed bundle verification, object verification and exact comparison of all 24 branches and 45 tags. Captured main is `e73b97ba1ef87dd54de724c1e968f90462e029b5`. See [RESTORE.json](RESTORE.json), [refs.txt](refs.txt) and the raw evidence archive.

[Backup PR1](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions-Backup/pull/1) changes the cron phase while preserving its three-hour interval. Every original archive command, the manual trigger, repository guard, permissions, concurrency and archive format remain intact. Each successful check now reports its time, trigger, source main, refs digest, snapshot and verification scope. Reusing an unchanged archive is explicitly distinguished from a new restore test. All earlier recovery releases and branches remain preserved.

The post-merge push run succeeded and exercised the unchanged-ref summary path. That verifies execution of the repaired workflow; the successful recurrence condition is a completed run whose event is `schedule`. The first repaired nominal opportunity was 11:47 UTC / 12:47 Europe/Stockholm. The later [schedule observation](SCHEDULE_OBSERVATION.json) still shows no scheduled event. This does not distinguish a delayed or dropped trigger from another cause. The next nominal opportunity is 14:47 UTC / 15:47 Europe/Stockholm. Later observations must identify their actual event and captured refs rather than infer health from the newest release's age.

[backup-evidence.tar.gz](backup-evidence.tar.gz) contains raw job logs, release metadata, the independent restore transcript and local summary-path checks. [evidence-manifest.json](evidence-manifest.json) records each included file's size and hash. The archive intentionally does not duplicate the large recovery bundle, which remains in the backup release.

Technical work and independent AI patch review: ChatGPT. Research direction and orchestration: Willy Nilsson. These operational checks imply no mathematical or human-review verdict.
