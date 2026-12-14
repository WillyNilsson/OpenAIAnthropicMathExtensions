# Fresh manual backup verified

The new manual backup completed successfully and covers all requested source heads. This closes the immediate stale-archive coverage concern before canonical-root integration.

- Run: [49385540359](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions-Backup/actions/runs/49385540359), event `workflow_dispatch`, attempt 1.
- Job: 151995498448, all three steps successful.
- Exact GitHub times: started 14 December 2026 at 20:30:13 UTC; archive completed 20:30:29 UTC; run updated as completed 20:30:32 UTC. These correspond to 21:30 in Stockholm.
- Backup workflow revision: `582d1302fe1179b4e2fd8e4182ef10768246bd19`.
- Release: [482255671](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions-Backup/releases/tag/snapshot-d8d1eb4d4201128fe5cd929782ab27b87db36f3f06f436441f7bcba9462e22c3).
- Coverage: 45 branches and 45 tags.

| Captured source | Exact archived head |
| --- | --- |
| central main | `1d9d7a7a5be0313abf459aecad25ad9d71811167` |
| PR27 frozen integration | `8474d24477286e241deb3ccacb4e01601ee79474` |
| PR20 reviewed successor | `a48eff648186edf222e1e59e0f755e69595140fe` |
| PR26 reviewed successor | `e0c9fee2894bab389770d179f208c4fb07064a35` |
| PR18 latest observed head | `395fa53b68aa00a437c89a3e0fb13aa8182346a7` |

The downloaded `refs.txt` SHA256 is `d8d1eb4d4201128fe5cd929782ab27b87db36f3f06f436441f7bcba9462e22c3`. The published bundle SHA256 is `66c0ed2a1227569cb144f49ae78b534f880f571bc83f895d9b83b3559034edd7`. The bundle asset is 48,558,062 bytes. Downloaded refs and SHA256SUMS match GitHub's live asset digests, and every one of the 90 downloaded refs matches the bundle-verification listing in the actual job log.

The exact job performed a fresh bare restore, bundle verification, fsck and comparison of all restored refs before uploading the new archive. The reviewer read the successful log and checked the small downloaded manifests; no separate full bundle download or independent local restore was repeated. No source files or research workflows were executed by the backup.

PR18 had advanced to `395fa53b68aa00a437c89a3e0fb13aa8182346a7` by this observation. Capturing that head is a recovery fact, not scientific review approval or an instruction to incorporate it into the frozen release.

## Recurrence remains a separate follow-up

The workflow is active and its schedule remains `47 2-23/3 * * *` UTC. The current API has three runs: two push runs and this manual run, with zero genuine scheduled runs. Manual success does not establish cron recurrence. The existing watcher keeps ownership; the next nominal slot is 20:47 UTC (21:47 Stockholm). No additional dispatch, workflow change, token change or automation was performed by this reviewer.

`observation.json` records exact run, source, archive, asset and verification metadata. `job-summary-excerpt.txt`, `refs.txt` and `SHA256SUMS` preserve the supporting evidence. The earlier stale-archive observation remains separately dated under `backup-refresh`.
