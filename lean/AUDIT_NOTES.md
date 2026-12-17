# AUDIT_NOTES — SubexpSUnit

## Target Paper Edition
- **Paper:** *S-Unit Counts Are Subexponential; Minimal Elliptic Integral Points Are Uniformly Bounded* (posted `v1.04`, Zenodo `25148807`, Hexagon `2612.01636`).
- **Frozen TeX MD5:** `2e1e09684a2cdc50649139ae4e7f1af2` (source of all line references in `CLAIM_MAP.tsv`).
- **Public Git TeX MD5:** `6163ab52d094e402868b79b7d5535622` (byte-identical to frozen TeX after removal of 19 full-line comments; zero mathematical change).
- **Frozen & Public PDF MD5:** `f656b57eaf52c8c0a0a5062dc7840e34` (27 pp.).

## External Input Classification (Zero Custom Axiom Declarations)
All external inputs enter as explicit hypothesis structures in `SubexpSUnit/Defs/Premises.lean`:
- **Cited preprint input:** Premise `(V_A)` (`[OAI26, Theorem A, p. 2, eq. (1.1)]`, OpenAI December 11, 2026 preprint, commit `0a7d702ba75db81ba09de7600adeefcd637588c1`) — modeled in `VojtaOutput`, `EllipticUniverse.rawMasterXn`, `EllipticUniverse.rawFixedFiberVA`, and `UnitUniverse.rawVojtaP1` (raw pre-cancellation inequality on bounded-degree points only).
- **Classical literature inputs:** `[BG06, Prop. 1.6.6 and Lemma 1.6.7]` (`MahlerMeasureInput`), classical 1D cubic Bézout on smooth `E_b` with pairwise projectively distinct points (`CubicBezout1D`), Dirichlet's `S`-unit rank (`2 s + 2(d - 1)`), and classical algebraic-geometry / local-field interfaces (`[Sil09]`, `[Ser79]`, `[AD09]`, `[Hir64]`, `[Vil89]`, `[BM97]`, `[Kol07]`).

## Scope and Proof Notes
- **Partial conditional scope:** All 28 Lean declarations in `SubexpSUnit/Paper/Statements.lean` are proved from Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s. The combinatorial compression engine (`lem_2_4_compression`), Segre additivity (`lem_2_2_segre_add`), Galois subfield bound (`lem_2_6_subfields`), Hesse–Weierstrass identities & stabilizer (`lem_3_2_twist_field`), local valuation descent over `WithTop ℤ` (`lem_3_3_prime_descent`), Hesse surface `I_3` factorization & Picard lattice (`lem_4_1_hesse_surface`, `lem_4_4_bigness`), algebraic determinant & log-derivative identities (`lem_4_3_logres`), terminating Hesse normal form & gcd (`lem_5_1_hesse_normal_form`), `(ℙ¹)^n` multihomogeneous grid elimination (`lem_6_2_p1_grid`), and Siegel identity / valuation locking / projective-invariant coset injection (`lem_6_4_gauss_lock`) are proved directly from Mathlib.
- **Grid elimination inside Theorems 1.1–1.2 and Prop. 5.3:** Rather than assuming `n`-dimensional grid bounds in `EllipticUniverse` / `UnitUniverse`, the universes supply only a 1-variable slice bound (`HasSliceBoundOn`) and a non-vanishing witness, and Lean proves the `n`-dimensional grid bound (`grid_of_slice_bound`) by 1-coordinate-at-a-time replacement.
- **Items outside Lean:** Scheme-theoretic instantiation of `EllipticUniverse`/`UnitUniverse` for arbitrary elliptic curves, Mordell curves, or binary forms over varying number fields; computability/algorithmic runtime witnesses; and geometric characteristic-0 desingularization (`Lemmas 4.2–4.3` formalize the algebraic adjunction, determinant, and logarithmic-derivative cores only).

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see LICENSE.
