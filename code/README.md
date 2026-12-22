# Verification of the maximum split size manuscript

Run this directory on its own with Python 3.10 or newer. It needs no packages, data files, network access or random seed.

```sh
python3 -B run.py
```

On Windows with the Python launcher use `py -3 -B run.py`. With a Python-enabled WSL installation, double-click `run-wsl.cmd` or invoke `run-wsl.cmd --no-pause` in a terminal. From the manuscript root use `python3 -B code/run.py`. A full run ends with `All checks passed.` and exit code zero. Checks raise exceptions on failure and remain active with Python optimization enabled.

## The eight finite certificates

`python3 -B certificates.py` reproduces the small-index calculation in the proof of the Homogeneous Factor Theorem. The script enumerates rooted child multisets in increasing order. The tag for a tree is a pair of parentheses around the concatenation of the tags of its children. A singleton is `()`.

For each edge mask the oracle in `trees.py` counts components, giving exact integer polynomials indexed by tuples of part sizes. In a difference of two equal-order attachment polynomials it finds the least surviving exponent of the homogenizing variable over the integers. It strips just this power before reducing modulo 101. The lower variables in increasing order have values 2, 5 and 11 when present. The largest variable cancels. The derivative of the monic core is multiplied by all smaller factors and all stripped same-order differences.

Each monic division produces a remainder. Reading across consecutive remainders gives the coefficient vectors in ascending order. The program searches for a pair of columns with monic gcd one. The single column at order one is paired with itself. Embedded reference rows are used only after the computation. When `../sections/03_homogeneous_factors.tex` exists, `run.py` separately reads and compares every printed entry. The standalone package checks all eight embedded rows without needing LaTeX.

## Other exact checks

|Command from this directory|Comparison|Expected coverage|
|---|---|---|
|`python3 -B paths.py`|Direct edge masks against attachment, completion, off-path products and marked derivatives. The worked examples are also checked.|486 rooted types through order 9, distinct barred polynomials in each order modulo 2, 3, 5 and 7, 647 positions, 1,697 slopes, examples of orders 6, 7, 9 and 19|
|`python3 -B marks.py`|Ordinary two-mark coefficients against the separate recursion at every enclosing vertex. Mixed derivatives and repeated derivatives are tested with their correct factorials.|11 rooted trees, 162 comparisons, 75 negative budgets, 14 triangular slices including four lower corrections|
|`python3 -B arithmetic.py`|First-layer signs, node interpolation, the double coefficient at the paired boundary, affine groups, degree bounds and complementary-position cancellation.|18 multiplicities, 1,140 node and 156 paired-product evaluations, 1,363 groups, 290,690 resultant inequalities, 55,252 complementary sums|

The path regression records nine disagreements with the putative product using the full earlier upper polynomial. The off-path product agrees in every case. The affine group test enumerates all subgroups with injective multiplier projection for moduli 2 through 24. The totient sieve stops at 10,000. The degree test takes the five admissible direction rows and all allowed integer values of the child order for each scale parameter from 1 to 300. The complementary-position test enumerates lengths 1 through 10, all binary interiors, and shifts from 1 through length plus 2.

Only the eight finite rows are used as certificates in the proof. The remaining checks concern identities and bounded parameter ranges. The code neither assumes an unrooted collision nor establishes the general tree conjecture by enumeration.
