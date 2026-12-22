# The Homogeneous Factor Theorem in Lean 4

**Shuhao Yan · Nankai University, Tianjin, China · v2.0.0**  
Companion to *Reconstructing trees with at least three edges of maximum split size*. [All versions on Zenodo](https://doi.org/10.5281/zenodo.25514130) · [ORCID](https://orcid.org/0009-0002-6707-6889) · [MIT license](LICENSE)

The library proves the Homogeneous Factor Theorem (HFT), Corollary 3.17 on ordinary and inverse weight profiles, and the correspondence with sums over subsets of deleted edges in finite simple graphs. The graph-level reconstruction statements here concern **rooted** trees. The proof in Sections 4–7 that the ordinary chromatic symmetric function distinguishes trees with at least three maximizing edges remains unformalized.

## The four entry points

| Lean declaration | Source | Statement |
| --- | --- | --- |
| `StanleyM3.HFT.theorem_HFT` | [Main.lean](StanleyM3/HFT/Main.lean) | For distinct equal-order rooted trees, an irreducible factor of positive homogeneous weight in the difference of their root-omitted polynomials is proportional over $\mathbb Q$ to $U_Z$. The order of $Z$ is the largest variable index of the factor. Every primitive integral representative equals $\pm U_Z$. |
| `StanleyM3.HFT.noncol` | [ProfileField.lean](StanleyM3/HFT/ProfileField.lean) | Three distinct rooted trees of equal order $b$ give noncollinear triples for both profiles, with coordinates $1,\ldots,b-1$ over $\mathbb Q(p_1,\ldots,p_{b-1})$. |
| `StanleyM3.Cuts.graph_HFT` | [GraphHFT.lean](StanleyM3/Cuts/GraphHFT.lean) | The factor theorem for two finite simple trees with distinguished vertices and no root-preserving isomorphism. The witness tree has vertex set `Fin r`. |
| `StanleyM3.Cuts.graph_noncol` | [GraphProfiles.lean](StanleyM3/Cuts/GraphProfiles.lean) | The two-profile assertion for three pairwise nonisomorphic rooted simple trees. Use `inv = false` for the ordinary profile and `inv = true` for the inverse profile. |

[RootedTree.lean](StanleyM3/RootedTree.lean) models children by a multiset. In [CutSum.lean](StanleyM3/CutSum.lean), `cutP` and `cutU` enumerate subsets of **deleted** edges. The first omits the component containing the root. The results `cut_sum` and [`graph_cut_sum`](StanleyM3/Cuts/FromGraph.lean) give the two directions of the correspondence. [`cutP_eq_iff_iso`](StanleyM3/Cuts/RootIso.lean) gives the rooted isomorphism criterion.

The polynomial ring in Lean admits an index zero. The proof recovers the highest index from divisibility, rules out index zero and obtains the signed primitive representative in the integer polynomial ring. For $r\le 4$, [SmallIndices.lean](StanleyM3/HFT/SmallIndices.lean) uses eight explicit rows and [Bézout identities](StanleyM3/HFT/Bezout.lean) modulo 101. Python is unnecessary for this proof.

For $2j<r$, the Lean argument uses valuations and algebraic elimination. [`eliminate_near`](StanleyM3/HFT/Eliminant.lean) turns a valuation bound into exact vanishing. [`force_equal`](StanleyM3/HFT/ForceEquality.lean) derives equality of two parameters. This proves the needed conclusion without formalizing the analytic Puiseux expansions and coefficient automorphisms of the written argument line by line.

## Reproduce the build

Run these commands in the directory containing this file, either `lean/` in the full sources or the root of the extracted `lean-hft-v2.zip`. Install Git and Lean with Elan, or use the matching Lean distribution with Lake and `leanchecker`. The [toolchain](lean-toolchain) pins Lean **4.36.0**. [lake-manifest.json](lake-manifest.json) locks the dependency revisions, including Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. Keep that manifest intact.

A fresh installation needs access to the pinned toolchain and packages. The optional Mathlib binary cache accelerates the first build. With those dependencies already available locally, omit the cache download. Neither dependency caches nor compiled objects are distributed.

```sh
lean --version
lake exe cache get   # optional on first setup
lake build
lake env lean Smoke.lean
lake env lean VerifyAxioms.lean
```

[Smoke.lean](Smoke.lean) checks the Mathlib installation. [VerifyAxioms.lean](VerifyAxioms.lean) imports the umbrella module and issues 1,044 `#print axioms` queries. The [full index](THEOREMS.md) gives source lines, declaration names and axiom dependencies. [AXIOMS.txt](AXIOMS.txt) records the expected output. The 1,043 named theorems and the `bagQPF` instance have the following audit results.

| Axiom dependencies | Declarations |
| --- | ---: |
| `propext`, `Classical.choice`, `Quot.sound` | 1,031 |
| `propext`, `Quot.sound` | 12 |
| None | 1 |

## Replay all 160 modules

The following Bash block compares the entire axiom audit, checks that [REPLAY.txt](REPLAY.txt) lists exactly the library source modules and replays each module in its own process. It stops on a failed command or mismatched module name. Run it after `lake build`.

```bash
lake env bash -eu -o pipefail <<'SH'
export LEAN_NUM_THREADS=1 LC_ALL=C
lean VerifyAxioms.lean | diff -u AXIOMS.txt -
modules=$(find StanleyM3 -type f -name '*.lean' | sed 's/\.lean$//;s|/|.|g' | sort)
recorded=$(sed -n 's/^OK //p' REPLAY.txt | sort)
test "$modules" = "$recorded"
count=0
while IFS= read -r name; do
  output=$(leanchecker -v "$name")
  test "$output" = "replaying $name"
  printf 'OK %s\n' "$name"
  count=$((count + 1))
done <<< "$modules"
test "$count" -eq 160
printf 'Verified all %s library modules.\n' "$count"
SH
```

The import-only [StanleyM3.lean](StanleyM3.lean) adds no declarations. All 160 library modules passed replay. The Lean sources contain zero occurrences of `sorry` and `native_decide`. The checker replays each module's declarations against its imports with Lean's own kernel. This check uses the same kernel as the compiler.

**Contact** · `topaace@gmail.com` · `2612088@mail.nankai.edu.cn`
