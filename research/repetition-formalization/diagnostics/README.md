# Preserved exploratory numerical probes

These are exploratory floating-point checks of the positive local
Hilbert–Schmidt norm of rank-one positive tensors. They are separate from
the Lean build, axiom audit and kernel replay. The four original scripts
and result files are preserved byte for byte; [MANIFEST.json](MANIFEST.json)
records their hashes and the observed case counts.

For a normalized tensor `T`, the scripts approximately optimize

`b(|T><T|) = max <T| (tensor_i X_i) |T>`,

with every local `X_i` positive and of Hilbert–Schmidt norm one. Each
alternating update contracts the other factors and normalizes the
resulting local positive matrix. The doubled search starts with the
tensor products of the best one-copy factors, in addition to independent
starts. The seed in the preserved code is `763461`.

## Recorded observations and limits

`results.json` contains 215 random examples: 100 three-qubit, 60 four-qubit,
40 three-qutrit and 15 five-qubit tensors, alternating real and complex
random inputs. The largest recorded ratio of the two optimized values is
`1.0000000003581027`. None exceeds `1 + 1e-8`.

`structured-results.json` contains five examples: the three- and four-party
determinant tensors and the five-, six- and seven-cycle graph states. The
largest recorded ratio is `1.000000000000002`.

Both searches produce approximate feasible objective values, without
certified global upper bounds. Comparing a doubled lower estimate with
the square of a one-copy lower estimate cannot certify multiplicativity
or a violation. No numerical error bounds, exhaustive state search,
independent implementation, or mathematical verification of the full
theorem is claimed. The original Python/NumPy versions were not recorded;
the fixed seed alone does not ensure bitwise reproducibility across
environments.

## Optional rerun

The preserved scripts contain their original absolute scratch paths.
`run.py` redirects those file literals in memory to a new output directory
and preserves the archived files. It requires Python and NumPy. From the
repository root:

```sh
python3 research/repetition-formalization/diagnostics/run.py --kind both --output build/repetition-probe-rerun
```

The output directory must be new or empty. `--kind random` and
`--kind structured` run just one family. The random script retains its
original 420-second cutoff, so a slower machine may produce fewer than
215 examples. The rerunner records its own software versions and start
and finish times. A rerun should be retained separately from the original
JSON records.

These probes are optional research diagnostics; they are not a required
gate for the formal proof packet.
