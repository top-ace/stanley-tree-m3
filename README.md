<div align="center">

# Reconstructing Trees with at Least Three Edges of Maximum Split Size

### *Chromatic Symmetric Functions and Homogeneous Factors of Rooted Tree Polynomials*

**Shuhao Yan** · Nankai University, Tianjin, China  
December 26, 2026 · v3.0.0

[![DOI](https://img.shields.io/badge/DOI-10.5281%2Fzenodo.25651282-007EC6?style=flat-square&logo=zenodo&logoColor=white)](https://doi.org/10.5281/zenodo.25651282)
[![Preprint PDF](https://img.shields.io/badge/Preprint_PDF-100_pages-193F5C?style=flat-square&logo=adobeacrobatreader&logoColor=white)](main.pdf)
[![Version 3.0.0](https://img.shields.io/badge/Version-v3.0.0-155C62?style=flat-square&logo=github&logoColor=white)](https://github.com/top-ace/stanley-tree-m3/releases)
[![Lean 4.36 · 100% Verified (0 sorry, 1,084/1,084 leanchecker)](https://img.shields.io/badge/Lean_4.36-100%25_Verified_%280_sorry%2C_1%2C084%2F1%2C084_leanchecker%29-2E7D32?style=flat-square)](lean/README.md)
[![ORCID](https://img.shields.io/badge/ORCID-0009--0002--6707--6889-A6CE39?style=flat-square&logo=orcid&logoColor=white)](https://orcid.org/0009-0002-6707-6889)
[![Verification](https://img.shields.io/badge/Python_3.10%2B-8%2F8_Certificates_Verified-2E7D32?style=flat-square&logo=python&logoColor=white)](code/README.md)
[![Manuscript License](https://img.shields.io/badge/Manuscript-CC_BY_4.0-4A6FA5?style=flat-square&logo=creativecommons&logoColor=white)](LICENSE)
[![Code License](https://img.shields.io/badge/Code-MIT-6E5494?style=flat-square)](code/LICENSE)

[**Zenodo v3.0.0**](https://doi.org/10.5281/zenodo.25651282) · [**All versions**](https://doi.org/10.5281/zenodo.25514130) · [**Colouring counts**](lean/VerifyInterface.lean) · [**Read PDF**](main.pdf) · [**Lean proofs**](lean/README.md) · [**Proof architecture**](#proof-architecture) · [**Reproduce**](#reproduce-the-verification) · [**Citation**](#citation)

</div>

---

**What changed in v3.0.0.** Lean 4.36.0 now verifies the entire Main Theorem for $m\ge3$, from counts of proper colourings through the Noble–Welsh correspondence and all three reconstruction cases to graph isomorphism. Theorem HFT and Corollary 3.17 remain fully verified. The [paper map](lean/PAPER_MAP.md) identifies alternative arguments in Sections 3, 6 and 7. Archived on Zenodo at [10.5281/zenodo.25651282](https://doi.org/10.5281/zenodo.25651282).

## Main Results

For a finite tree $T$ of order $n \ge 2$ and each edge $e \in E(T)$ with $T - e = A \sqcup B$, let $b_T(e) = \min\{|V(A)|, |V(B)|\}$ be the smaller split size, and let $a = \max_e b_T(e)$ occur with multiplicity $m = |\{e \in E(T) : b_T(e) = a\}|$.

> [!IMPORTANT]
> **Main Theorem.** Let $T$ be a finite tree. If the maximum smaller component size $a = \max_e b_T(e)$ obtained by deleting a single edge of $T$ is attained by **at least three edges** ($m \ge 3$), then $T$ is uniquely determined up to isomorphism among **all finite trees** by its ordinary chromatic symmetric function $X_T$.
>
> *No restriction is placed on tree order $n$, diameter, secondary split size, or isomorphism among the maximum centroid branches.*

Independently of the centroid split condition, we establish a general factorization rigidity theorem over $\mathbb{Q}[p_1, p_2, \dots]$ (graded by $\mathrm{wt}(p_j) = j$) for the root-omitted cut enumerator $P_X$ and full cut enumerator $U_X$:

> [!NOTE]
> **Homogeneous Factor Theorem (Theorem HFT).** Let $X, Y$ be nonisomorphic rooted trees of the same order. If a nonconstant irreducible weighted-homogeneous polynomial $f \in \mathbb{Q}[p_1, \dots, p_r]$ with largest variable $p_r$ divides $P_X - P_Y$, then $f$ is a rational multiple of $U_Z$ for some tree $Z$ of order $r$. In particular, a primitive integral representative of $f$ has coefficient $\pm 1$ at $p_1^r$.

---

## Position Relative to Centroid-Branch Results

| Result | Condition on Maximum Centroid Branches | Restrictions |
| :--- | :--- | :--- |
| Solved Conjectures (Davis & Codex) | $m \ge 3$ **identical** copies, or $m \ge a - 1$ ($2a < n$) | Identical branch shapes or $m$ linear in $a$ |
| Xu (Dec 2026 announcement) | $m \ge 13$ | Research announcement |
| Atwell (Dec 2026 preprints) | $2m \ge a$ ($2a < n$), or $m = 3$ mixed-balance | $m$ linear in $a$, or even $a \ge 4$ with mixed bisecting branches |
| [Carptopus (21 Dec 2026)](https://doi.org/10.5281/zenodo.25490356) | $m\ge2$ largest branches of size $v$, with $c=n-mv$ and $1\le c<v$ | The tied-branch criterion requires $v-c\le m$, equivalently $n\ge(m+1)v-m$ |
| **This paper (`v3.0.0`)** | **$m \ge 3$ (unconditional)** | **None** — independent of $n$, $a$, diameter, and branch shapes |

---

## Proof Architecture

The proof compares two putative nonisomorphic counterexamples with equal $U$-polynomials via induction on a common prefix $\mathcal{I}(k)$ of root-omitted layers and upper remainder trees, eliminating all three configurations at a first disagreement until a genuine-root product exceeds the weight interval bound $a - 1$:

```mermaid
flowchart TD
    A["Centroid Data & Weight Interval<br/>(Sec. 2: single-edge invariance, small-branch reductions)"] --> C
    B["Theorem HFT (Sec. 3)<br/>(r <= 4 mod-101 certificates; j > r/2, j = r/2, j < r/2)"] --> C
    C["First Failure of Common Prefix I(k)<br/>(Sec. 4: path off-branch product C_b & pairing)"]
    C --> G["Case gamma (Sec. 5)<br/>Shared upper tree or absent descendant<br/>(prime-char primitivity + stepwise extension)"]
    C --> BE["Case beta (Sec. 6)<br/>Shared type across sides, varying lists<br/>(two-scale elimination & matched-pair descent)"]
    C --> AL["Case alpha (Sec. 7)<br/>Disjoint upper remainder lists<br/>(m >= 5, m = 4 two-mark, m = 3 original-variable descent)"]
    G --> Z["Common prefix through floor((a - 1) / m)<br/>Genuine-root product weight >= a > a - 1 ==> Contradiction"]
    BE --> Z
    AL --> Z
```

---

## Reproduce the Verification

### Lean 4.36.0

| Result | Lean declaration | What the statement uses |
| --- | --- | --- |
| **Main Theorem** | [`StanleyM3.main_theorem`](lean/StanleyM3/Main.lean) | Equality of ordinary chromatic symmetric functions, with the multiplicity condition on the first tree only |
| **Colouring counts** | [`StanleyM3.InterfaceCheck.from_counts`](lean/VerifyInterface.lean) | Equal counts for each prescribed colour multiplicity and at least three maximizing edges |
| **External statement** | [`StanleyM3.InterfaceCheck.among_finite_trees`](lean/VerifyInterface.lean) | Only Lean and Mathlib symbols in its type, including reachability after deleting each edge |
| Noble–Welsh correspondence | [`StanleyM3.NW.ordinaryX_eq_iff_cutU_eq`](lean/StanleyM3/NW/Ordinary.lean) | The series and the cut polynomial determine one another on trees |
| Theorem HFT | [`StanleyM3.HFT.theorem_HFT`](lean/StanleyM3/HFT/Main.lean) | Arbitrary largest index and primitive integral sign |
| Corollary 3.17 | [`StanleyM3.HFT.noncol`](lean/StanleyM3/HFT/ProfileField.lean) | Noncollinearity of the ordinary and inverse profiles |
| Graph versions | [`StanleyM3.Cuts.graph_HFT`](lean/StanleyM3/Cuts/GraphHFT.lean) and [`StanleyM3.Cuts.graph_noncol`](lean/StanleyM3/Cuts/GraphProfiles.lean) | Actual edge subsets of rooted finite simple trees |

From the extracted project, with the pinned dependencies available, run the following in `lean/`.

```sh
export LEAN_NUM_THREADS=1
lake build && lake env python3 scripts/check.py
```

The [verification guide](lean/README.md) explains setup, complete replay and isolated compilation. [VerifyInterface.lean](lean/VerifyInterface.lean) states the result using three distinct unordered edges, reachability after deletion and counts of functions with prescribed colour-class sizes. Its final statement contains only Lean and Mathlib symbols.

All **1,084/1,084 modules** passed [kernel replay](lean/REPLAY.txt). The [joint replay](lean/JOINT_REPLAY.txt) checked **19,561 logical declarations** over the external imports. An [independent compilation](lean/RECOMPILE.tsv) matched **3,252/3,252 artifacts** byte for byte. The [8,198 axiom queries](lean/AXIOMS.txt) cover 8,193 named theorems and five instances. Only `propext`, `Classical.choice` and `Quot.sound` occur. There are no proof placeholders.

### Python certificates and checks

From the repository root, the Python verification suite requires **Python 3.10+** with **zero third-party dependencies** and no network access:

```sh
python3 -B code/run.py
```

On Windows with WSL and Python 3 installed, you can also run `code/run-wsl.cmd`.

<details>
<summary><b>Click to view verified output summary (8/8 certificates + 290,690 resultant bounds + 55,252 complementary sums)</b></summary>

```text
()        degree= 0 lc= 1 pair=(0, 0) [1] [1] gcd=1
(())      degree= 2 lc= 2 pair=(0, 1) [4, 2] [2] gcd=1
(()())    degree= 6 lc=95 pair=(0, 1) [57, 18, 95] [57, 2] gcd=1
((()))    degree= 6 lc= 6 pair=(0, 1) [99, 52, 6] [22, 31] gcd=1
(()()())  degree=20 lc=37 pair=(0, 2) [70, 70, 47, 36, 62, 37] [2, 90, 62, 36, 44] gcd=1
(()(()))  degree=19 lc=43 pair=(0, 1) [79, 77, 37, 48, 28] [29, 0, 70, 91, 69] gcd=1
((()()))  degree=19 lc=58 pair=(0, 1) [88, 69, 59, 98, 77] [66, 6, 65, 70, 24] gcd=1
(((())))  degree=20 lc=64 pair=(0, 1) [14, 2, 88, 28, 23, 64] [11, 82, 17, 0, 88] gcd=1
HFT: all eight certificates verified
Article table: every printed entry agrees with the recomputation
Paths: 486 rooted trees, 647 segment checks, 1697 marked derivatives, 9 mismatches for the obsolete rule
Barred attachment polynomials: 486 distinct rooted profiles through order 9 in each characteristic (2, 3, 5, 7)
Two marks: 11 rooted trees, 162 host comparisons, 75 negative budgets, 28 nonzero mixed, 51 nonzero pure squares
Node variation: 1140 node evaluations, 156 paired-product evaluations
Affine orbits: 1363 translation-free groups for moduli 2..24, no full orbit in {8: 4, 24: 28}
Resultant bounds (1 <= p <= 300): {6: 44850, 8: 119900, 24: 125940}, total 290690
Complementary positions: 55252 sums, 14493 fixed-point contributions
All checks passed.
```

</details>

See [code/README.md](code/README.md) for per-module test descriptions. Of the Python computations, only the eight $r \le 4$ modulo-101 rows enter the proof as finite certificates. All remaining checks verify algebraic identities and bounded parameter ranges.

---

## Build the PDF from Source

```sh
tectonic --untrusted main.tex
```

The checked 100-page PDF (`main.pdf`) was compiled with **Tectonic 0.17.0** (zero errors, zero warnings, all 30 fonts embedded). No shell escape, BibTeX pass, external images, or code execution is required. With cached TeX bundles, `tectonic -C --untrusted main.tex` performs a fully offline build.

---

## Manuscript Roadmap & Repository Layout

| Section | Content | Pages |
| :---: | :--- | :---: |
| **1** | Introduction, Main Theorem, Theorem HFT, and Proof Architecture | 1–2 |
| **2** | Global Notation, Weight-Interval Reductions, Single-Edge Invariance, Terminal Lemma | 5–20 |
| **3** | Proof of the Homogeneous Factor Theorem ($r \le 4$, $j > r/2$, $j = r/2$, $j < r/2$) | 21–33 |
| **4** | First Divergence, Path Off-Branch Product $C_b$, Pairing, Repeated-Label Lemma | 34–41 |
| **5** | Case $\gamma$: Prime-Characteristic Primitivity & Stepwise Path Extension | 41–48 |
| **6** | Case $\beta$: Cross-Side Shared Remainder Shapes ($\beta_2$ and $\beta_1$) | 48–72 |
| **7** | Case $\alpha$: Disjoint Remainder Lists ($m \ge 5$, $m = 4$, $m = 3$) & Main Proof | 72–95 |
| **8–10** | Worked Examples, Exact Verification Details, Conclusion, and References | 96–100 |

The four archives serve different purposes. The PDF and SHA-256 manifest are separate release assets. In a source-only checkout, build `main.pdf` before following the local PDF link.

| Archive | Contents | Starting point |
| :--- | :--- | :--- |
| `paper-m3-source.zip` | Article sources, Python checks, Lean sources and audit records | `main.tex`, `code/`, `lean/` |
| `paper-m3-latex.zip` | 12 LaTeX files, including the references and ten sections | `tectonic --untrusted main.tex` |
| `verification-code.zip` | Standalone Python package | `python3 -B run.py` |
| `lean-m3-v3.zip` | Standalone Lean project with its locked manifest, sources and audit records | `README.md`, then `lake build` |

To check the complete distribution, place the four archives, `main.pdf` and `SHA256SUMS.txt` in one directory. Run `sha256sum -c SHA256SUMS.txt`. Extract the standalone packages in separate directories to keep their top-level files distinct.

```text
stanley-tree-m3/
├── main.pdf              # Compiled 100-page preprint
├── main.tex              # LaTeX entry point
├── references.tex        # Bibliography (17 references)
├── sections/             # 10 modular LaTeX sections (01_intro.tex .. 10_conclusion.tex)
├── lean/                 # Lean 4.36.0 project (MIT License)
│   ├── StanleyM3.lean    # Import-only umbrella
│   ├── StanleyM3/        # 1,083 submodules including Main.lean
│   ├── VerifyInterface.lean
│   ├── VerifyAxioms.lean
│   ├── AuditEnvironment.lean
│   ├── ReplayProject.lean
│   ├── scripts/          # Quick checks, replay and isolated compilation
│   ├── PAPER_MAP.md      # Statements, variants and their dependencies
│   ├── THEOREMS.md       # 8,198 indexed declarations
│   ├── AXIOMS.txt
│   ├── REPLAY.txt
│   ├── JOINT_REPLAY.txt
│   ├── RECOMPILE.tsv
│   ├── README.md
│   └── LICENSE
├── code/                 # Zero-dependency Python 3.10+ verification suite (MIT License)
│   ├── run.py            # One-command full verification runner
│   ├── certificates.py   # Eight modulo-101 base certificates for Theorem HFT
│   ├── trees.py          # Exact integer cut-enumerator oracle
│   ├── paths.py          # Off-branch path & marked-derivative checks
│   ├── marks.py          # Two-mark highest-vertex recursion checks
│   └── arithmetic.py     # Affine groups, resultant bounds & interpolation checks
└── LICENSE               # Dual license (Manuscript: CC BY 4.0 / Code: MIT)
```

---

## Scope & Provenance

The author worked with language models on the proofs, verification and manuscript. The eight finite certificates were independently recomputed and proved in Lean. The full reconstruction chain for $m\ge3$ has no unproved cases. The general problem for $m=1,2$ remains open. The verification concerns the mathematical statements. Section 3 uses valuations and elimination, part of Section 6 uses rational specialization and projected moments, and Section 7 treats $m\ge4$ uniformly in the main proof.

## Citation

**Version 3.0.0** includes the complete 0-sorry Lean 4.36.0 formalization of the $m \ge 3$ Main Theorem, Theorem HFT, and Corollary 3.17:

```bibtex
@misc{yan2026stanley_m3_v3,
  author       = {Shuhao Yan},
  title        = {Reconstructing trees with at least three edges of maximum split size},
  year         = {2026},
  month        = dec,
  version      = {3.0.0},
  publisher    = {Zenodo},
  doi          = {10.5281/zenodo.25651282},
  url          = {https://doi.org/10.5281/zenodo.25651282}
}
```

- **Version 3.0.0 DOI:** [10.5281/zenodo.25651282](https://doi.org/10.5281/zenodo.25651282)
- **All-versions Concept DOI:** [10.5281/zenodo.25514130](https://doi.org/10.5281/zenodo.25514130)

<details>
<summary>Archived editions and BibTeX for v2.0.0 and v1.0.0</summary>

- [v2.0.0 · 10.5281/zenodo.25526420](https://doi.org/10.5281/zenodo.25526420) includes the formal proofs of HFT and Corollary 3.17.
- [v1.0.0 · 10.5281/zenodo.25514131](https://doi.org/10.5281/zenodo.25514131) is the original preprint.

```bibtex
@misc{yan2026stanley_m3_v2,
  author       = {Shuhao Yan},
  title        = {Reconstructing trees with at least three edges of maximum split size},
  year         = {2026},
  month        = dec,
  version      = {2.0.0},
  publisher    = {Zenodo},
  doi          = {10.5281/zenodo.25526420},
  url          = {https://doi.org/10.5281/zenodo.25526420}
}

@misc{yan2026stanley_m3,
  author       = {Shuhao Yan},
  title        = {Reconstructing trees with at least three edges of maximum split size},
  year         = {2026},
  month        = dec,
  version      = {1.0.0},
  publisher    = {Zenodo},
  doi          = {10.5281/zenodo.25514131},
  url          = {https://doi.org/10.5281/zenodo.25514131}
}
```

</details>

### Companion preprints

- Shuhao Yan, *Four structural reductions for the chromatic symmetric function of a tree*, v1.0.0 (100% Lean 4.36 verified). [Zenodo DOI 10.5281/zenodo.25647288](https://doi.org/10.5281/zenodo.25647288) · [GitHub](https://github.com/top-ace/stanley-tree-reductions)
- Shuhao Yan, *Trees of diameter seven are determined by their chromatic symmetric functions*, v2.0.0 (100% Lean 4.36 verified). [Zenodo DOI 10.5281/zenodo.25654164](https://doi.org/10.5281/zenodo.25654164) · [GitHub](https://github.com/top-ace/stanley-tree-diameter7)

## License & Contact

- **Manuscript** (`main.pdf`, `main.tex`, `references.tex`, `sections/` and the root README) · [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/)
- **Verification code** · [Python](code/LICENSE) and [Lean](lean/LICENSE) are distributed under the MIT License.
- **Contact** Shuhao Yan · `topaace@gmail.com` · `2612088@mail.nankai.edu.cn` · ORCID [0009-0002-6707-6889](https://orcid.org/0009-0002-6707-6889)
