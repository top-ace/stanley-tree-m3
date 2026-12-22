# Reconstructing trees with at least three edges of maximum split size

**Author:** Shuhao Yan (Nankai University, Tianjin, China)  
**ORCID:** [0009-0002-6707-6889](https://orcid.org/0009-0002-6707-6889)  
**Contact:** `topaace@gmail.com`, `2612088@mail.nankai.edu.cn`  
**Date:** December 22, 2026  

This repository contains the preprint manuscript (`main.pdf`), full LaTeX source (`main.tex`, `references.tex`, `sections/`), and standalone Python verification code (`code/`) for the following two results on Stanley's chromatic symmetric function of trees:

1. **Main Theorem.** For any finite tree $T$, let $b_T(e)$ be the order of the smaller component of $T - e$. If $\max_e b_T(e)$ is attained by at least three edges, then $T$ is uniquely determined up to isomorphism among all finite trees by its ordinary chromatic symmetric function $X_T$.
2. **Homogeneous Factor Theorem (Theorem HFT).** If a nonconstant irreducible weighted-homogeneous polynomial $f \in \mathbb{Q}[p_1,\dots,p_r]$ with largest variable $p_r$ divides $P_X - P_Y$ for two nonisomorphic rooted trees $X, Y$ of the same order, then $f$ is a rational multiple of $U_Z$ for some tree $Z$ of order $r$.

## Build the article

From the repository root run:

```sh
tectonic --untrusted main.tex
```

The entry point is `main.tex`. All ten sections and the bibliography are included. Tectonic 0.17.0 was used to build the checked PDF (`main.pdf`). A first build on a new installation may download the TeX resource bundle; with cached resources, `tectonic -C --untrusted main.tex` performs an offline build. No shell escape, external graphics, BibTeX run, or code execution is needed to typeset the paper.

## Reproduce the calculations

```sh
python3 -B code/run.py
```

Requires Python 3.10 or newer with no third-party dependencies. On Windows with WSL and Python 3 installed, double-click `code/run-wsl.cmd`. See [code/README.md](code/README.md) for individual commands and coverage. The eight finite certificate rows for $r \le 4$ are independently reconstructed from exact integer cut counts and verified against the table in `sections/03_homogeneous_factors.tex`.

## Reading order

- **Section 1** states the results, reviews related work, and outlines the proof architecture.
- **Section 2** sets global notation, weight-interval reductions, single-edge cut invariance, and the terminal contradiction.
- **Section 3** proves Theorem HFT independently of the centroid comparison.
- **Sections 4–7** analyze the first failure of a common prefix (Cases $\gamma$, $\beta$, $\alpha$) and prove the Main Theorem.
- **Sections 8–10** present worked examples, verification details, and conclusions.

## Scope and provenance

Stanley's general tree conjecture remains open, including the unrestricted cases of one or two maximizing edges ($m = 1, 2$) and a bisecting edge with nonisomorphic rooted halves. The derivation and verification involved human and language-model collaboration; finite certificates were recomputed by exact arithmetic, and no complete Lean formalization is claimed in this release.

## License

- **Manuscript (`main.pdf`, `main.tex`, `references.tex`, `sections/`):** Licensed under [Creative Commons Attribution 4.0 International (CC BY 4.0)](https://creativecommons.org/licenses/by/4.0/).
- **Verification code (`code/`):** Licensed under the [MIT License](code/LICENSE).

See [LICENSE](LICENSE) for full details.
