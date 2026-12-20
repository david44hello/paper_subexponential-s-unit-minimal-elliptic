# S-Unit Counts Are Subexponential; Minimal Elliptic Integral Points Are Uniformly Bounded

**Author:** Dave Goel (ORCID: [0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v3` (First version: December 13, 2026; This version: December 20, 2026 — mathematics unchanged since v1; adds dated public chronology and comparison with subsequent work in Footnote 1 and Remark 1.4)  
**Zenodo DOI (latest version):** [10.5281/zenodo.25148806](https://doi.org/10.5281/zenodo.25148806)  
**Hexagon Math:** [hexagonmath.org/2612.01636](https://hexagonmath.org/2612.01636)  
**Cryptographic timestamp proofs:** [timestamps/](https://github.com/david44hello/paper_subexponential-s-unit-minimal-elliptic/tree/main/timestamps)

## Overview

This repository accompanies the standalone preprint:

> **S-Unit Counts Are Subexponential; Minimal Elliptic Integral Points Are Uniformly Bounded**  
> Dave Goel

Assuming the effective truncated Vojta inequality of OpenAI (2026), we introduce a combinatorial contact-compression method resolving two classical counting barriers over varying number fields of bounded degree:

- **Theorem 1.1 (Rank-Free Uniform Bounds for Minimal Elliptic Integral Points):** For every integer `d ≥ 1` and `ε > 0`, the maximal number of good-place `S`-integral points (and hence locally minimal `S`-integral points) on an elliptic curve `E/K` with `[K : ℚ] ≤ d` and `#S = s` is at most `C_eff^ell(d, ε) exp(ε s)`, independent of Mordell–Weil rank, additive bad reduction, and twists. Over `ℚ` with `S = ∅` this answers Buzzard's (2010) unboundedness question in the negative, and with `S = {2, 3}` uniformly bounds integral solutions to Mordell's equation `y² = x³ + k` for nonzero `k` sixth-power-free outside `{2, 3}`.
- **Theorem 1.2 (Subexponential Two-Variable Unit and `S`-Unit Counts):** Breaks the exponential barriers of Evertse (1984) and Beukers–Schlickewei (1996), establishing effective subexponential bounds `C_eff^unit(d, ε) exp(ε r)` and `C_eff^(S-unit)(d, ε) exp(ε s)` over varying fields of degree at most `d`.
- **Theorem 1.3 (Subexponential Thue–Mahler and Thue Counts):** Breaks the exponential barriers of Evertse (1984, 1997) and Bombieri–Schmidt (1987) for fixed form degree `m ≥ 3` with at least three distinct roots over varying bounded-degree number fields.

To the extent permitted by Mathlib, the main results are verified in Lean.

## Lean 4 Formalization

The folder [`lean/`](lean/) (unchanged from `v2`) contains a Lean 4 formalization of the combinatorial and algebraic core of the paper's proofs (zero custom axioms; checked with `lake comparator` using `nanoda 0.4.32`). Each of the paper's 28 theorems, propositions, lemmas, and corollaries has a Lean counterpart: 13 are proved without external inputs, and the other 15, including Theorems 1.1–1.3, are deduced in Lean from explicitly stated hypotheses (effectivity remains outside Lean). See [`lean/README.md`](lean/README.md) and [the Lean reading guide](lean/WHAT_TO_READ.md) for the exact scope and how to verify.

## Contents

- `paper/s_unit_subexponential_minimal_elliptic_v3.pdf` — Standalone preprint, version `v3` (27 pages, 4 figures, 1 table; MD5 `1b5e11a8750ae1405b3171d0431602ea`).
- `paper/s_unit_subexponential_minimal_elliptic_v3.tex` — Single-source public LaTeX file compiling identically to the PDF above (MD5 `f98887217ace53dbe2e405cbc29c9629`).
- `lean/` — Lean 4 formalization companion and comparator suite (Apache License, Version 2.0; unchanged from `v2`).
- `SHA256SUMS` — SHA-256 checksums for all tracked repository files.
- Earlier versions: tag [`v2`](https://github.com/david44hello/paper_subexponential-s-unit-minimal-elliptic/tree/v2) and tag [`v1.04`](https://github.com/david44hello/paper_subexponential-s-unit-minimal-elliptic/tree/v1.04).

## License

- Manuscript (`paper/`): Copyright © Dave Goel 2026–now. All rights reserved.
- Lean 4 formalization companion (`lean/`) and repository documentation: Copyright © Dave Goel 2026–now. Licensed under the Apache License, Version 2.0; see [`LICENSE`](LICENSE), [`LICENSE-APACHE`](LICENSE-APACHE), and [`NOTICE`](NOTICE).

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v3`** — [`timestamps/v3/TIMESTAMP_PROOF.md`](timestamps/v3/TIMESTAMP_PROOF.md) | RFC 3161 (DigiCert): `2026-12-20 09:32:00 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #980909** (`2026-12-20 10:14:44 UTC`)

The tag-time `SHA256SUMS` manifest certified by each proof is preserved verbatim at its release tag.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
