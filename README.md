# S-Unit Counts Are Subexponential; Minimal Elliptic Integral Points Are Uniformly Bounded

**Author:** Dave Goel  
**Version:** v1.04 (December 13, 2026)  
**Zenodo DOI:** [10.5281/zenodo.25148807](https://doi.org/10.5281/zenodo.25148807)

## Overview

This repository accompanies the standalone preprint:

> **S-Unit Counts Are Subexponential; Minimal Elliptic Integral Points Are Uniformly Bounded**  
> Dave Goel

Assuming the effective truncated Vojta inequality of OpenAI (2026), we introduce a combinatorial contact-compression method resolving two classical counting barriers over varying number fields of bounded degree:

- **Theorem 1.1 (Rank-Free Uniform Bounds for Minimal Elliptic Integral Points):** For every integer $d \ge 1$ and $\varepsilon > 0$, the maximal number of good-place $S$-integral points (and hence locally minimal $S$-integral points) on an elliptic curve $E/K$ with $[K:\mathbb{Q}] \le d$ and $\#S = s$ is at most $C_{\mathrm{eff}}^{\mathrm{ell}}(d,\varepsilon)\exp(\varepsilon s)$, independent of Mordell–Weil rank, additive bad reduction, and twists. Over $\mathbb{Q}$ with $S = \emptyset$ this answers Buzzard's (2010) unboundedness question in the negative, and with $S = \{2,3\}$ uniformly bounds integral solutions to Mordell's equation $y^2 = x^3 + k$ for nonzero $k$ sixth-power-free outside $\{2,3\}$.
- **Theorem 1.2 (Subexponential Two-Variable Unit and $S$-Unit Counts):** Breaks the exponential barriers of Evertse (1984) and Beukers–Schlickewei (1996), establishing effective subexponential bounds $C_{\mathrm{eff}}^{\mathrm{unit}}(d,\varepsilon)\exp(\varepsilon r)$ and $C_{\mathrm{eff}}^{S\text{-unit}}(d,\varepsilon)\exp(\varepsilon s)$ over varying fields of degree at most $d$.
- **Theorem 1.3 (Subexponential Thue–Mahler and Thue Counts):** Breaks the exponential barriers of Evertse (1984, 1997) and Bombieri–Schmidt (1987) for fixed form degree $m \ge 3$ with at least three distinct roots over varying bounded-degree number fields.

## Contents

- `paper/s_unit_subexponential_minimal_elliptic_v1.04.pdf` — Standalone preprint (27 pages, 4 figures, 1 table).
- `paper/s_unit_subexponential_minimal_elliptic_v1.04.tex` — Single-source LaTeX file compiling identically to the PDF above.

## License

All rights reserved.
