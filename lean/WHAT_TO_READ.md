# What to Read — Scope, External Inputs, and Verification Guide

## 1. What is formally proved in Lean

Every one of the 28 declarations in `SubexpSUnit/Paper/Statements.lean` is proved using only Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axiom declarations and zero `sorry` placeholders:

- **Unconditional combinatorial & algebraic engines (`13` declarations proved from Mathlib alone):**
  - **Lemma 2.2** (`lem_2_2_segre_add`): exact Segre additivity `h_{s₁ ⊗ s₂} = h_{s₁} + h_{s₂}` and `k`-fold Segre power `h_{s₁^{⊗ k}} = k h_{s₁}` on `LocalNormSystem`.
  - **Lemma 2.4** (`lem_2_4_compression`): full rank-based contact compression over finite-dimensional `ℚ`-vector spaces (`#P_* ≥ (δ/2)(1 - δ)^R N`, `w(⋃ B(P)) ≤ (2 C / δ) min H(P)`) and `(1 - δ)^{-R} ≤ exp(2 δ R)` for `0 < δ < 1/2`.
  - **Lemma 2.6** (`lem_2_6_subfields`): finiteness and explicit Galois bound `Nat.card (IntermediateField ℚ F) ≤ 2^{D!}` for `[F : ℚ] ≤ D`.
  - **Lemma 3.2** (`lem_3_2_twist_field`): exact Hesse-to-Weierstrass cubic transformation with exact factor `(64/27)(b³ - 1)²`, discriminant `Δ_b = (4096/27)(b³ - 1)³`, `j`-invariant `j(E_b) = 27 b³ (b³ + 8)³ / (b³ - 1)³`, degree product `12 * 6 * d = 72 d`, and stabilizer twist-recovery (`ζ = 1`).
  - **Lemma 3.3** (`lem_3_3_prime_descent`): local valuation descent `ord_w(μ) = 0 ∧ ord_w(Δ₁) = 0` over `WithTop ℤ` (covering `j = 0` and `j = 1728`).
  - **Lemma 4.1** (`lem_4_1_hesse_surface`): explicit triangle factorization of singular `I_3` fibers over `b = ζ_3^j` and exact Picard lattice relations on `Bl_9(ℙ²)`.
  - **Lemma 4.2** (`lem_4_2_Xn_structure`): multidegree adjunction and codimension arithmetic core (scheme-theoretic normality remains outside Lean).
  - **Lemma 4.3** (`lem_4_3_logres`): algebraic column-indexed determinant scaling `(∏ c_j) det M = det(M · diag c)` and logarithmic-derivative pullback identity for `u ∏ z_a^{e_a}` over any field.
  - **Lemma 4.4** (`lem_4_4_bigness`): exact Picard lattice decomposition `6 N_H - (B + J) = 7 O_H + R_1`, intersection numbers `R_1² = 8`, `K_H · R_1 = -20`, `(K_H - R_1) · J = -119`, `χ(R_1) = 15`, and exact Segre height cancellation for `8 L_n - H̃_tot`.
  - **Lemma 4.5** (`lem_4_5_spreading`): weighted contact monotonicity for `{2, 3} ⊆ S_n` (integral spreading remains outside Lean).
  - **Lemma 5.1** (`lem_5_1_hesse_normal_form`): terminating cubic normal-form reduction `x_i³ ↦ 3 b x_i y_i z_i - y_i³ - z_i³` on `MvPolynomial (P2Var n) (Polynomial ℚ)` and nonzero Euclidean-domain gcd `P_G ∈ ℚ[b]` characterizing simultaneous coefficient vanishing.
  - **Corollary 5.5** (`cor_5_5_mordell`): valuation classification and non-rescalable transfers from any Theorem 1.1 constant (curve instantiation remains outside Lean).
  - **Lemma 6.2** (`lem_6_2_p1_grid`): unconditional Cartesian-grid elimination `#W ≤ max_i D_i` for nonzero multihomogeneous polynomials on `(ℙ¹)^n` over any field.

- **Conditional deductions from explicit hypothesis structures (`15` declarations, partial conditional scope):**
  - **Lemma 2.3** (`lem_2_3_segre_cancel`), **Lemma 2.5** (`lem_2_5_hadamard`), **Lemma 2.7** (`lem_2_7_northcott`), **Lemma 3.1** (`lem_3_1_contact_costs`), **Proposition 3.4** (`prop_3_4_hesse_tuples`), **Proposition 4.6** (`prop_4_6_master_Xn`), **Lemma 5.2** (`lem_5_2_bezout_grid`), **Proposition 5.3** (`prop_5_3_fixed_fiber`), **Lemma 6.1** (`lem_6_1_val_compression`), **Lemma 6.4** (`lem_6_4_gauss_lock`), **Theorem 1.1** (`thm_1_1_elliptic`), **Corollaries 5.4 and 5.6** (`cor_5_4_buzzard`, `cor_5_6_twists`), **Theorem 1.2** (`thm_1_2_unit_and_sunit`), and **Theorem 1.3** (`thm_1_3_thue_mahler_and_thue`).
  - In `EllipticUniverse` and `UnitUniverse`, raw pre-cancellation Premise `(V_A)` is kept separate from height cancellation, contact spreading, and 1-variable slice bounds (`HasSliceBoundOn`); Lean combines the supplied cancellation equalities with raw Premise `(V_A)` and proves the `n`-dimensional grid elimination step (`grid_of_slice_bound`).

## 2. Explicit External Inputs & Honest Scope Boundaries

No custom `axiom` declarations appear anywhere in the codebase. All external inputs enter as explicit structure parameters in `SubexpSUnit/Defs/Premises.lean`:

1. **Cited Preprint Input:**
   - **Premise `(V_A)`** (`[OAI26, Theorem A, p. 2, eq. (1.1)]`, OpenAI December 11, 2026 preprint, commit `0a7d702ba75db81ba09de7600adeefcd637588c1`): modeled by `VojtaOutput` and the raw pre-cancellation inequality fields of `EllipticUniverse.rawMasterXn`, `EllipticUniverse.rawFixedFiberVA`, and `UnitUniverse.rawVojtaP1` (restricted to tuples with bounded coordinate-field degree `≤ D_0` / `≤ d`).
2. **Classical Literature Inputs:**
   - **Mahler measure & coefficient bounds** (`[BG06, Prop. 1.6.6 and Lemma 1.6.7]`): `MahlerMeasureInput`.
   - **Classical 1D cubic Bézout** on smooth `E_b ⊂ ℙ²` (`b³ ≠ 1`, pairwise projectively distinct points): `CubicBezout1D`.
   - **Dirichlet `S`-unit rank** (`rank((O_{K,S}^×)^2) ≤ 2 s + 2(d - 1)`): reflected in the rank parameter of Theorem 1.2(2) and Theorem 1.3.
   - **Classical arithmetic-geometry bridges** (`[Sil09]`, `[Ser79]`, `[AD09]`, `[Hir64]`, `[Vil89]`, `[BM97]`, `[Kol07]`, surface Riemann–Roch, integral spreading, Gauss multiplicativity over local valuation rings): carried as explicit interface fields in `HadamardLatticeData`, `HomogeneousContactData`, `EllipticUniverse`, `EllipticInstance`, `UnitUniverse`, `UnitSolutionSet`, and `lem_6_4_gauss_lock`.
3. **What remains outside Lean (honest partial-conditional scope):**
   - Constructing `EllipticUniverse` / `EllipticInstance` / `UnitUniverse` / `UnitSolutionSet` from arbitrary scheme-theoretic curves, twists, Mordell curves, or binary forms over varying number fields; algorithmic/computability witnesses; and geometric characteristic-0 strong log resolution (`Lemmas 4.2–4.3` formalize the algebraic adjunction/determinant/log-derivative cores, while geometric desingularization & effectivity remain outside Lean).
   - Positive structural non-vacuity witnesses (including a 13-point `EllipticInstance` exercising `12 < goodIntegral.card`, a nonempty `UnitSolutionSet`, and a `j = 0` `LocalPrimeDescentData` witness) are proved in `SubexpSUnit/Defs/NonVacuity.lean`.

## 3. Independent Verification

The formalization is checked via:
- `./scripts/check.sh` (full `lake build`, forbidden-construct scan, `#print axioms` audit across all 28 declarations in `AUDIT.md`).
- `lake env lean PrintAxioms.lean` (headline theorem type and axiom verification).
- Independent whole-tree kernel replay (`./scripts/kernel_replay.sh`: `leanchecker`, `leanchecker --paranoid`, `lean4lean`, `con-leche`, `con-ron`, bundled `nanoda_bin`, standalone `nanoda 0.4.32`).
- `lake comparator` (standard and `--paranoid`) against minimal-mode `comparator/Challenge.lean` and `comparator.json` with `permitted_axioms = ["propext", "Classical.choice", "Quot.sound"]`.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see LICENSE.
