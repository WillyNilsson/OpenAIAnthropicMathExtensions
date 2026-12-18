# Finite checks for three recurrence manuscripts

This directory is a self-contained replay root. Run these commands here with Python 3.12. All inputs are in the source files. The scripts use the standard library, require assertions, use no network and write no files.

```sh
python3 -I -S -B verify_hidden_indices.py
python3 -I -S -B verify_shrinking_rotations.py
python3 -I -S -B verify_recurrence_ranges.py
```

| Manuscript | Reproducible calculation |
| --- | --- |
| Multiplication from polynomial values at hidden rotation times | Check the finite difference and reconstruction examples and both order-17 sequences. Each sequence supplies 1,000 terms, 983 updates and a modular rank test. |
| First-order information in shrinking rotation targets | Test the decoder against two specified inputs, check finite matrix cycles and recover 2,048 bits from 256 words. |
| Signed sums and computational degrees of linear recurrence ranges | Construct the degree-105 annihilator, check 1,095 updates and recover 15,500 residues with 31 tables. |

The three scripts are independent. The manifest runs them all. The transcripts in [expected](expected) record the output on Python 3.12. Success verifies these calculations only. No script certifies the general theorems, infinitude of the hit sets or completeness of a classification.
