# StanleyM3 · A formal proof of reconstruction for m ≥ 3

**Shuhao Yan · Nankai University, Tianjin, China · December 26, 2026 · v3.0.0**  
[ORCID 0009-0002-6707-6889](https://orcid.org/0009-0002-6707-6889) · [All versions](https://doi.org/10.5281/zenodo.25514130) · [MIT license](LICENSE)

For a finite tree, maximize the smaller of the two component orders obtained by deleting one edge. If three or more edges attain that maximum, equality of ordinary chromatic symmetric functions with any finite tree implies a graph isomorphism. The second tree may have a different vertex type. Equality of the orders and the split statistics is derived in the proof.

## Check the result

Use Linux, Python 3.10 or later with the standard library, Git and Lean 4.36.0 with Lake and LeanChecker. Run from this directory, or directly from the root of `lean-m3-v3.zip` after extraction. The [toolchain](lean-toolchain) and [manifest](lake-manifest.json) pin Lean and nine dependencies, including Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. On a new system Lake needs access to the pinned dependencies. The optional `lake exe cache get` retrieves compatible Mathlib binaries. With the dependencies already installed the verification can run offline.

```sh
export LEAN_NUM_THREADS=1
lake build && lake env python3 scripts/check.py
```

The [checker](scripts/check.py) compares source, compiled and recursive import hashes, regenerates the axiom output, checks the declaration index, compiles and replays the independent interface, traverses the imported environment and tests proof dependencies. It writes local results under `.lake/check/`. Success ends with `All requested checks passed.` This comparison requires a matching toolchain, target and dependency build. The release records were generated on x86_64 Linux. Preserve LF line endings. A different object hash needs investigation even if a local proof compiles.

## Entry points

| Result | Lean declaration | What the statement uses |
| --- | --- | --- |
| **Main Theorem** | [`StanleyM3.main_theorem`](StanleyM3/Main.lean) | Equality of ordinary chromatic symmetric functions, with the multiplicity condition on the first tree only |
| **Colouring counts** | [`StanleyM3.InterfaceCheck.from_counts`](VerifyInterface.lean) | Equal counts for each prescribed colour multiplicity and at least three maximizing edges |
| **External statement** | [`StanleyM3.InterfaceCheck.among_finite_trees`](VerifyInterface.lean) | Only Lean and Mathlib symbols in its type, including reachability after deleting each edge |
| Noble–Welsh correspondence | [`StanleyM3.NW.ordinaryX_eq_iff_cutU_eq`](StanleyM3/NW/Ordinary.lean) | The series and the cut polynomial determine one another on trees |
| Theorem HFT | [`StanleyM3.HFT.theorem_HFT`](StanleyM3/HFT/Main.lean) | Arbitrary largest index and primitive integral sign |
| Corollary 3.17 | [`StanleyM3.HFT.noncol`](StanleyM3/HFT/ProfileField.lean) | Noncollinearity of the ordinary and inverse profiles |
| Graph versions | [`StanleyM3.Cuts.graph_HFT`](StanleyM3/Cuts/GraphHFT.lean) and [`StanleyM3.Cuts.graph_noncol`](StanleyM3/Cuts/GraphProfiles.lean) | Actual edge subsets of rooted finite simple trees |

```lean
import StanleyM3.Main
open SimpleGraph StanleyM3

example {V W : Type} [Fintype V] [Fintype W]
    {T : SimpleGraph V} {T' : SimpleGraph W}
    (hT : T.IsTree) (hT' : T'.IsTree) (hm : 3 ≤ Centroid.m T)
    (hX : NW.ordinaryX T = NW.ordinaryX T') : Nonempty (T ≃g T') :=
  main_theorem hT hT' hm hX
```

In the file-level shorthand `VerifyInterface.from_counts`, `VerifyInterface` denotes the file. The Lean namespace is `StanleyM3.InterfaceCheck`. To inspect the independent consumer, run `lake env lean VerifyInterface.lean` after building. The proof imports the library. The type of `among_finite_trees` uses 34 external constants and no project definitions. Its vertices need only be finite and may inhabit different universes. It compares colourings by positive integers for every finitely supported vector of class sizes. The file proves finiteness of each fibre, so the cardinality comparison cannot collapse infinite fibres to zero. See [INTERFACE.txt](INTERFACE.txt) for the 28 additional checks and the replay.

## What was verified

The [paper map](PAPER_MAP.md) connects the mathematical text to the code. The [dependency paths](DEPENDENCIES.md) distinguish the proof of the Main Theorem from independently proved variants. Of the 8,198 indexed declarations, 6,930 are reachable from `main_theorem`. The [factor proof](HFT_NOTES.md) uses valuations and algebraic elimination in Section 3. Section 6 uses projected power sums after rational specialization in the delayed mismatch argument. Section 7 admits a common long-interval proof for all multiplicities at least four. The short-interval four-branch proof is also checked.

| Evidence | Scope |
| --- | --- |
| [Index](THEOREMS.md) and [axiom output](AXIOMS.txt) | 8,193 named theorems and five instances. Of 8,198 queries, 8,117 use all of `propext`, `Classical.choice` and `Quot.sound`, 65 use the first and third, ten use only the first and six use none. No `sorry`, `admit` or `native_decide`. |
| [Module replay](REPLAY.txt) and [build record](BUILD.txt) | 1,083 submodules plus one import-only root. Each record binds the source, three compiled files and transitive project imports. The final set combines 1,081 unchanged modules and the three new or updated entries. Prefix modules use LeanChecker's `replayFromImports` directly. |
| [Environment](ENVIRONMENT.txt) and [joint replay](JOINT_REPLAY.txt) | 19,597 entries give 19,571 distinct names. Ten generated runtime implementations are unused by all logical declarations. The kernel replayed 19,561 logical declarations over an external base and checked their types and universe parameters. |
| [Isolated compilation](RECOMPILE.tsv) | A fresh output directory produced byte-identical `.olean`, `.olean.server` and `.olean.private` files for all 1,084 modules, totalling 3,252 files. |

## Repeat the expensive checks

After `lake build`, run each command as needed in the project root. Module and joint replay both use the Lean kernel. The quick check above verifies the stored module fingerprints and performs a separate live interface replay. The commands below rerun the underlying operations.

```sh
export LEAN_NUM_THREADS=1
lake env python3 scripts/check.py --replay
lake env lean ReplayProject.lean
lake env python3 scripts/recompile.py
```

To check just one module, use `lake env python3 scripts/check.py --replay StanleyM3.Main`. The [joint replay driver](ReplayProject.lean) reads the object files with only external modules in its starting environment. The [isolated compiler](scripts/recompile.py) excludes existing project objects from its import path. No replay driver or Python enumeration is imported by the mathematical library.
