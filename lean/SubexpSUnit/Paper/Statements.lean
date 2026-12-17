-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
import SubexpSUnit.Defs.Core
import SubexpSUnit.Defs.Premises
import SubexpSUnit.Proofs.SegreHeight
import SubexpSUnit.Proofs.Compression
import SubexpSUnit.Proofs.HesseDescent
import SubexpSUnit.Proofs.LogResolution
import SubexpSUnit.Proofs.EllipticMain
import SubexpSUnit.Proofs.UnitThue
import Mathlib.FieldTheory.IntermediateField.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Formal Statements of All Numbered Results

Single-writer statement file matching the exact printed numbering of *S-Unit Counts Are
Subexponential; Minimal Elliptic Integral Points Are Uniformly Bounded*:
- Section 1: Theorems 1.1, 1.2, 1.3
- Section 2: Lemmas 2.2–2.7 (following Remark 2.1)
- Section 3: Lemmas 3.1–3.3, Proposition 3.4
- Section 4: Lemmas 4.1–4.5, Proposition 4.6
- Section 5: Lemmas 5.1–5.2, Proposition 5.3, Corollaries 5.4–5.6
- Section 6: Lemmas 6.1–6.2, Lemma 6.4 (following Remark 6.3)

All external inputs enter transparently as explicit hypothesis structures (`VojtaOutput`,
`EllipticUniverse`, `UnitUniverse`, `MahlerMeasureInput`, `CubicBezout1D`, etc.), with zero
custom declarations outside Lean's standard foundations. Raw Premise `(V_A)` is kept separate
from height cancellation and 1D slice grid elimination; Lean combines the supplied cancellation
equalities with raw Premise `(V_A)` and proves the `n`-dimensional grid elimination step.
-/

namespace SubexpSUnit.Paper

open scoped BigOperators
open SubexpSUnit

/-! ## Section 1: Main Theorems -/

/-- **Theorem 1.1** (Rank-free effective uniform boundedness for minimal elliptic integral points).
For every `d ≥ 1` and real `ε > 0`, produces uniform constants `C_ell ≥ 1` and `B_ell ≥ 1`
(quantified outside all `s` and all `EllipticInstance U s`) bounding finite samples of
`E(O_{K,S})^min ⊆ I(E/K, S)` by `C_ell * exp(ε s)` and `B_ell` at `s = 0`. Applies the
supplied cancellation equalities to raw Premise `(V_A)` and proves the `n`-dimensional grid
elimination step from 1D slices. -/
theorem thm_1_1_elliptic
    (d : ℕ) (hd : 1 ≤ d) (ε : ℝ) (hε : 0 < ε)
    (U : EllipticUniverse d) :
    ∃ (C_ell B_ell : ℝ), 1 ≤ C_ell ∧ 1 ≤ B_ell ∧
      (∀ (s : ℕ) (E : EllipticInstance U s),
        (E.minIntegral.card : ℝ) ≤ (E.goodIntegral.card : ℝ) ∧
        (E.goodIntegral.card : ℝ) ≤ C_ell * Real.exp (ε * (s : ℝ))) ∧
      (∀ (E : EllipticInstance U 0),
        (E.minIntegral.card : ℝ) ≤ (E.goodIntegral.card : ℝ) ∧
        (E.goodIntegral.card : ℝ) ≤ B_ell) :=
  SubexpSUnit.Proofs.thm_1_1_elliptic_proved
    (fun δ hδ0 hδ1 R =>
      (SubexpSUnit.lem_2_4_compression_proved
        (P := ({()} : Finset Unit)) (hP := ⟨(), Finset.mem_singleton_self ()⟩)
        (H := fun _ => 1) (hH := fun _ _ => one_pos)
        (w := fun _ : Unit => (0 : ℝ)) (hw := fun _ => le_refl 0)
        (B := fun _ => ∅) (C := 0) (hBC := fun _ _ => by simp [placeWeight])
        (R := R) (hR := by
          have : Module.finrank ℚ (Fin 0 → ℚ) = 0 := by
            rw [Module.finrank_pi ℚ, Fintype.card_fin]
          omega)
        (z := fun _ => (0 : Fin 0 → ℚ)) (ℓ := fun _ => (0 : (Fin 0 → ℚ) →ₗ[ℚ] ℚ))
        (hB_iff := fun _ _ _ => by simp)
        δ hδ0 hδ1).2)
    (fun hd' U' E' hN' δ' hδ0' hδ1' =>
      SubexpSUnit.Proofs.prop_3_4_hesse_tuples_proved
        (fun P hP H hH w hw B C hBC R hR z ℓ hB_iff δ hδ0 hδ1 =>
          (SubexpSUnit.lem_2_4_compression_proved
            P hP H hH w hw B C hBC R hR z ℓ hB_iff δ hδ0 hδ1).1)
        hd' U' E' hN' δ' hδ0' hδ1')
    d hd ε hε U

/-- **Theorem 1.2** (Effective subexponential counts for two-variable unit and `S`-unit equations).
For every `d ≥ 1` and real `ε > 0`, produces uniform constants `C_unit > 0` and `C_sunit > 0`
bounding finite samples of solutions to `x + y = 1` in `(a, b) Γ` (`rank Γ ≤ r`) by
`C_unit * exp(ε r)` and `a u + b v = 1` in `(O_{K,S}^×)^2` (Dirichlet rank `≤ 2 s + 2(d - 1)`)
by `C_sunit * exp(ε s)`. Applies the supplied cancellation equality to raw Premise `(V_A)` and
proves the `n`-dimensional grid elimination step from 1D slices. -/
theorem thm_1_2_unit_and_sunit
    (d : ℕ) (hd : 1 ≤ d) (ε : ℝ) (hε : 0 < ε)
    (U : UnitUniverse d) :
    ∃ (C_unit C_sunit : ℝ), 0 < C_unit ∧ 0 < C_sunit ∧
      (∀ (r : ℕ) (S_sol : UnitSolutionSet U r),
        (S_sol.sols.card : ℝ) ≤ C_unit * Real.exp (ε * (r : ℝ))) ∧
      (∀ (s : ℕ) (S_sol : UnitSolutionSet U (2 * s + 2 * (d - 1))),
        (S_sol.sols.card : ℝ) ≤ C_sunit * Real.exp (ε * (s : ℝ))) :=
  SubexpSUnit.thm_1_2_unit_and_sunit_proved d hd ε hε U

/-- **Theorem 1.3** (Effective subexponential counts for Thue–Mahler and Thue equations).
For all `d ≥ 1`, `m ≥ 3`, and real `ε > 0`, produces one shared uniform constant `C_TM > 0`
bounding both:
(1) finite samples of `S_TM(F; K, S)` (embedded into `(O_{K', S'}^×)^2` via Lemma 6.4) by
`C_TM * exp(ε s)`;
(2) finite samples of integral solutions to `F(x, y) = c` (`c ≠ 0`) by
`m * C_TM * exp(ε ω_K(c))`, where the factor `m` is proved from `m`-th roots of unity and
tied to the same existential constant `C_TM`. -/
theorem thm_1_3_thue_mahler_and_thue
    (d m : ℕ) (hd : 1 ≤ d) (hm : 3 ≤ m) (ε : ℝ) (hε : 0 < ε)
    (U_ext : UnitUniverse (d * (m * (m - 1) * (m - 2)))) :
    ∃ (C_TM : ℝ), 0 < C_TM ∧
      (∀ (s : ℕ) (STM : Type) [DecidableEq STM] (S_pts : Finset STM)
         (S_ext : ℕ) (_ : S_ext ≤ m * (m - 1) * (m - 2) * s)
         (S_sol : UnitSolutionSet U_ext (2 * S_ext + 2 * (d * (m * (m - 1) * (m - 2)) - 1)))
         (Φ : STM → U_ext.Elem),
        (∀ p ∈ S_pts, Φ p ∈ S_sol.sols) →
        (∀ p₁ ∈ S_pts, ∀ p₂ ∈ S_pts, Φ p₁ = Φ p₂ → p₁ = p₂) →
        (S_pts.card : ℝ) ≤ C_TM * Real.exp (ε * (s : ℝ))) ∧
      (∀ (K : Type) [Field K] (ω : ℕ) (F : BinaryForm K m) (c : K) (_ : c ≠ 0)
         (Sol : Finset (K × K))
         (S_ext : ℕ) (_ : S_ext ≤ m * (m - 1) * (m - 2) * ω)
         (S_sol : UnitSolutionSet U_ext (2 * S_ext + 2 * (d * (m * (m - 1) * (m - 2)) - 1)))
         (Φ : K × K → U_ext.Elem),
        (∀ p ∈ Sol, F.eval p.1 p.2 = c ∧ (p.1 ≠ 0 ∨ p.2 ≠ 0)) →
        (∀ p ∈ Sol, Φ p ∈ S_sol.sols) →
        (∀ p₁ ∈ Sol, ∀ p₂ ∈ Sol, Φ p₁ = Φ p₂ → ProjEq p₁ p₂) →
        (Sol.card : ℝ) ≤ (m : ℝ) * C_TM * Real.exp (ε * (ω : ℝ))) :=
  SubexpSUnit.thm_1_3_thue_mahler_and_thue_proved d m hd hm ε hε U_ext

/-! ## Section 2: Preliminaries, Exact Height Cancellation, and Contact Compression
(Following Remark 2.1, the numbered lemmas are Lemmas 2.2–2.7.) -/

/-- **Lemma 2.2** (Exact Segre additivity).
For basepoint-free global generating presentations `s₁`, `s₂`, the ordered Segre product satisfies
`h_{s₁ ⊗ s₂} = h_{s₁} + h_{s₂}`, and the `k`-fold Segre power satisfies `h_{s₁^{⊗ k}} = k h_{s₁}`. -/
theorem lem_2_2_segre_add
    {ι K α β : Type*} [CommMonoidWithZero K]
    [Fintype α] [Nonempty α] [Fintype β] [Nonempty β]
    (L : LocalNormSystem ι K) (s₁ : α → K) (s₂ : β → K)
    (hs₁ : IsBasepointFree L s₁) (hs₂ : IsBasepointFree L s₂) (k : ℕ) :
    presentationHeight L (segreProd s₁ s₂) =
      presentationHeight L s₁ + presentationHeight L s₂ ∧
    presentationHeight L (segrePow k s₁) =
      (k : ℝ) * presentationHeight L s₁ :=
  SubexpSUnit.lem_2_2_segre_add_proved L s₁ s₂ hs₁ hs₂ k

/-- **Lemma 2.3** (Exact height-presentation cancellation).
For `L = M ⊗ N⁻¹` with presentation `(sM, sN)`, globally generated `H` with presentation `sH`,
and `A = L^{⊗ k} ⊗ H⁻¹` with Segre difference presentation `(sM^{⊗ k}, sN^{⊗ k} ⊗ sH)`:
(1) `h_L - (1/k) h_A = (1/k) h_{sH}` identically;
(2) substituting into Premise `(V_A)` with `η = 1/k` yields
`(1/k) h_{sH}(x) ≤ d(K_0(x)) + N_{S_0}^{(1)}(D, x) + C` off `Z`. -/
theorem lem_2_3_segre_cancel
    {Pt ι K α β γ : Type*} [CommMonoidWithZero K]
    [Fintype α] [Nonempty α] [Fintype β] [Nonempty β] [Fintype γ] [Nonempty γ]
    (k : ℕ) (hk : 1 ≤ k)
    (Lsys : Pt → LocalNormSystem ι K)
    (sM : Pt → α → K) (sN : Pt → β → K) (sH : Pt → γ → K)
    (hM : ∀ x, IsBasepointFree (Lsys x) (sM x))
    (hN : ∀ x, IsBasepointFree (Lsys x) (sN x))
    (hH : ∀ x, IsBasepointFree (Lsys x) (sH x))
    (rootDisc truncCount : Pt → ℝ) (degPt : Pt → ℕ) (d' : ℕ)
    (V : VojtaOutput Pt
      (fun x => diffPresentationHeight (Lsys x) (sM x) (sN x))
      (fun x => diffPresentationHeight (Lsys x) (segrePow k (sM x))
        (segreProd (segrePow k (sN x)) (sH x)))
      rootDisc truncCount degPt d' (1 / (k : ℚ))) :
    (∀ x : Pt,
      diffPresentationHeight (Lsys x) (sM x) (sN x) -
        (1 / (k : ℝ)) * diffPresentationHeight (Lsys x) (segrePow k (sM x))
          (segreProd (segrePow k (sN x)) (sH x)) =
      (1 / (k : ℝ)) * presentationHeight (Lsys x) (sH x)) ∧
    (∀ x : Pt, ¬ V.inZ x → degPt x ≤ d' →
      (1 / (k : ℝ)) * presentationHeight (Lsys x) (sH x) ≤
        rootDisc x + truncCount x + (V.C : ℝ)) :=
  SubexpSUnit.lem_2_3_segre_cancel_proved k hk Lsys sM sN sH hM hN hH rootDisc truncCount degPt d' V

/-- **Lemma 2.4** (Rank-based contact compression).
Extracts a nonempty dense subset `P_* ⊆ P` whose entire union of contacts has weight at most
`(2 C / δ) min_{P ∈ P_*} H(P)`, and proves `(1 - δ)^{-R} ≤ exp(2 δ R)` for `0 < δ < 1/2`. -/
theorem lem_2_4_compression
    {α β V W : Type*} [DecidableEq α] [DecidableEq β]
    [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
    [AddCommGroup W] [Module ℚ W]
    (P : Finset α) (hP : P.Nonempty)
    (H : α → ℝ) (hH : ∀ p ∈ P, 0 < H p)
    (w : β → ℝ) (hw : ∀ v, 0 ≤ w v)
    (B : α → Finset β) (C : ℝ) (hBC : ∀ p ∈ P, placeWeight w (B p) ≤ C * H p)
    (R : ℕ) (hR : Module.finrank ℚ V ≤ R)
    (z : α → V) (ℓ : β → (V →ₗ[ℚ] W))
    (hB_iff : ∀ p ∈ P, ∀ v : β, v ∈ B p ↔ ℓ v (z p) ≠ 0)
    (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) :
    (∃ Pstar : Finset α, Pstar ⊆ P ∧ Pstar.Nonempty ∧
      (δ / 2) * (1 - δ) ^ R * (P.card : ℝ) ≤ (Pstar.card : ℝ) ∧
      ∀ p ∈ Pstar, placeWeight w (Pstar.biUnion B) ≤ (2 * C / δ) * H p) ∧
    ((1 - δ) ^ R)⁻¹ ≤ Real.exp (2 * δ * (R : ℝ)) :=
  SubexpSUnit.lem_2_4_compression_proved P hP H hH w hw B C hBC R hR z ℓ hB_iff δ hδ0 hδ1

/-- **Lemma 2.5** (Discriminant of the coordinate field).
(1) If a set `S ⊆ F` generates a degree-`d_F` extension `F/ℚ` as a `ℚ`-algebra, then products
of at most `d_F - 1` elements of `S` span `F` over `ℚ`.
(2) From `HadamardLatticeData`, `log |Disc(F/ℚ)| / d_F ≤ log d_F + 2 (d_F - 1) h`. -/
theorem lem_2_5_hadamard
    (F : Type*) [Field F] [Algebra ℚ F] [FiniteDimensional ℚ F]
    (S : Set F) (hgen : Algebra.adjoin ℚ S = ⊤)
    (Hdata : HadamardLatticeData) :
    (Submodule.span ℚ {x : F | ∃ (k : ℕ) (f : Fin k → F),
        k ≤ Module.finrank ℚ F - 1 ∧ (∀ i, f i ∈ S) ∧ x = ∏ i, f i} = ⊤) ∧
    (Real.log Hdata.absDisc / (Hdata.dF : ℝ) ≤
      Real.log (Hdata.dF : ℝ) + 2 * ((Hdata.dF : ℝ) - 1) * Hdata.h) :=
  SubexpSUnit.lem_2_5_hadamard_proved F S hgen Hdata

/-- **Lemma 2.6** (Subfield count).
A number field `F` of degree `finrank ℚ F ≤ D` over `ℚ` has finitely many subfields,
and at most `2^{D!}` of them. -/
theorem lem_2_6_subfields
    (F : Type*) [Field F] [CharZero F] [Algebra ℚ F] [FiniteDimensional ℚ F]
    (D : ℕ) (hD : Module.finrank ℚ F ≤ D) :
    Finite (IntermediateField ℚ F) ∧
    Nat.card (IntermediateField ℚ F) ≤ 2 ^ D.factorial :=
  SubexpSUnit.lem_2_6_subfields_proved F D hD

/-- **Lemma 2.7** (Effective Northcott count on `ℙ¹` and `ℙ²`).
From `MahlerMeasureInput` (`[BG06, Prop. 1.6.6 and Lemma 1.6.7]`, REFEREED):
(1) `#S ≤ nNorth D Htilde` for `S ⊆ ℚ̄` of degree `≤ D` and height `≤ H ≤ Htilde`;
(2) `#Q ≤ 3 * (nNorth D Htilde)^2` for `Q ⊆ ℙ²(ℚ̄)` of degree `≤ D` and height `≤ H ≤ Htilde`. -/
theorem lem_2_7_northcott
    {Alg P2Pt : Type*} [DecidableEq Alg] [DecidableEq P2Pt]
    (degAlg : Alg → ℕ) (hAlg : Alg → ℝ)
    (M : MahlerMeasureInput Alg degAlg hAlg)
    (degP2 : P2Pt → ℕ) (hP2 : P2Pt → ℝ)
    (Ch : P2ChartData P2Pt Alg degP2 hP2 degAlg hAlg)
    (D : ℕ) (hD : 1 ≤ D) (Htilde : ℚ) (hHtilde : 0 ≤ Htilde)
    (H : ℝ) (hH0 : 0 ≤ H) (hHle : H ≤ (Htilde : ℝ)) :
    (∀ (S : Finset Alg), (∀ a ∈ S, degAlg a ≤ D ∧ hAlg a ≤ H) →
      S.card ≤ nNorth D Htilde) ∧
    (∀ (Q : Finset P2Pt), (∀ q ∈ Q, degP2 q ≤ D ∧ hP2 q ≤ H) →
      Q.card ≤ 3 * (nNorth D Htilde) ^ 2) :=
  SubexpSUnit.lem_2_7_northcott_proved degAlg hAlg M degP2 hP2 Ch D hD Htilde hHtilde H hH0 hHle

/-! ## Section 3: Arithmetic Descent for the Hesse Pencil -/

/-- **Lemma 3.1** (Contact costs).
(1) General homogeneous contact bound `w_F(B) ≤ e h + log L`;
(2) Specialization to `v(u³ - v³)` (`e = 4`, `L = 2`): `w_F(T_b) ≤ 4 h(b) + log 2`;
(3) Specialization to `x + y` or `z` (`e = 1`, `L = 2`): `w_F(B_Q) ≤ h_{ℙ²}(Q) + log 2`. -/
theorem lem_3_1_contact_costs
    {Pl : Type*}
    (G : HomogeneousContactData Pl)
    (G_cusp : HomogeneousContactData Pl)
    (h_cusp_deg : G_cusp.degForm = 4) (h_cusp_norm : G_cusp.l1Norm = 2)
    (G_zero : HomogeneousContactData Pl)
    (h_zero_deg : G_zero.degForm = 1) (h_zero_norm : G_zero.l1Norm ≤ 2) :
    placeWeight G.w G.contactSet ≤ (G.degForm : ℝ) * G.height + Real.log G.l1Norm ∧
    placeWeight G_cusp.w G_cusp.contactSet ≤ 4 * G_cusp.height + Real.log 2 ∧
    placeWeight G_zero.w G_zero.contactSet ≤ G_zero.height + Real.log 2 :=
  SubexpSUnit.Proofs.lem_3_1_contact_costs_proved
    G G_cusp h_cusp_deg h_cusp_norm G_zero h_zero_deg h_zero_norm

/-- **Lemma 3.2** (The point records the twist — algebraic identities & stabilizer core).
(1) Exact Hesse-to-Weierstrass cubic transformation with exact factor `(64/27)(b³ - 1)²`;
(2) Exact discriminant `Δ_b = (4096/27)(b³ - 1)³` and `j`-invariant
`j(E_b) = 27 b³ (b³ + 8)³ / (b³ - 1)³` (for `b³ ≠ 1`);
(3) Degree bound arithmetic `12 * 6 * d = 72 * d`;
(4) Stabilizer argument: if `σ(λ) = ζ λ` fixes `P = (x₀, y₀) ∉ E[2] ∪ E[3]`, `A₀`, `b`, and
`Q = (λ² x₀, λ³ y₀)`, then `ζ = 1`. -/
theorem lem_3_2_twist_field
    {K : Type*} [Field K] [CharZero K]
    (b x y z : K) (hb : b ^ 3 ≠ 1)
    (A₀ B₀ x₀ y₀ lam ζ : K)
    (hlam : lam ≠ 0) (hy₀ : y₀ ≠ 0) (hx₀ : A₀ = 0 → x₀ ≠ 0)
    (hfix_x : (ζ * lam) ^ 2 * x₀ = lam ^ 2 * x₀)
    (hfix_y : (ζ * lam) ^ 3 * y₀ = lam ^ 3 * y₀)
    (hfix_A : (ζ * lam) ^ 4 * A₀ = lam ^ 4 * A₀) :
    (hesseToY b x y z ^ 2 * hesseToW b x y z -
      (hesseToX b x y z ^ 3 + hesseWeierstrassA b * hesseToX b x y z * hesseToW b x y z ^ 2 +
        hesseWeierstrassB b * hesseToW b x y z ^ 3) =
      (64 / 27 : K) * (b ^ 3 - 1) ^ 2 * hesseCubic b x y z) ∧
    (shortWeierstrassDisc (hesseWeierstrassA b) (hesseWeierstrassB b) =
      (4096 / 27 : K) * (b ^ 3 - 1) ^ 3) ∧
    (shortWeierstrassJ (hesseWeierstrassA b) (hesseWeierstrassB b) =
      27 * b ^ 3 * (b ^ 3 + 8) ^ 3 / (b ^ 3 - 1) ^ 3) ∧
    (∀ d : ℕ, 12 * 6 * d = D0_of d) ∧
    (ζ = 1) :=
  SubexpSUnit.Proofs.lem_3_2_twist_field_proved
    b x y z hb A₀ B₀ x₀ y₀ lam ζ hlam hy₀ hx₀ hfix_x hfix_y hfix_A

/-- **Lemma 3.3** (Descent at a prime: additive reduction is free — valuation core).
At a finite place `v ∤ 6`, `v ∉ T_b(F)` unramified in `F` (allowing `A₁ = 0` or `B₁ = 0` via
`WithTop ℤ`), the local scaling parameter `μ` satisfies `ord_w(μ) = 0` and `ord_w(Δ₁) = 0`. -/
theorem lem_3_3_prime_descent (D : LocalPrimeDescentData) :
    D.ordMu = 0 ∧ D.ordDelta1 = 0 :=
  SubexpSUnit.Proofs.lem_3_3_prime_descent_proved D

/-- **Proposition 3.4** (Common coordinate field and `n`-independent tuple bound).
For any elliptic instance `E` with `#I(E/K, S) > 12` and `0 < δ < 1/2`, there exist a subfield
`F` (`[F:ℚ] ≤ D_0`) and nonempty `P_* ⊆ I(E/K, S)` disjoint from `E[2] ∪ E[3]` of size at least
`(δ/2)(1 - δ)^{D_0 s} (N - 12) / 2^{D_0!}` on which `coordField P = F` and every `n`-tuple
satisfies `d(F) + w_F(...) ≤ C(d, δ) min H(P_i)`. -/
theorem prop_3_4_hesse_tuples
    {d s : ℕ} (hd : 1 ≤ d) (U : EllipticUniverse d) (E : EllipticInstance U s)
    (hN : 12 < E.goodIntegral.card)
    (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) :
    ∃ (F : U.FieldId) (Pstar : Finset E.Pt),
      Pstar ⊆ E.goodIntegral ∧
      Disjoint Pstar E.torsion23 ∧
      Pstar.Nonempty ∧
      U.fieldDeg F ≤ D0_of d ∧
      (∀ P ∈ Pstar, E.coordField P = F ∧ U.coordFieldPt E.b (E.phi P) = F) ∧
      (δ / 2) * (1 - δ) ^ (D0_of d * s) * (((E.goodIntegral.card : ℝ) - 12) / (2 : ℝ) ^ (D0_of d).factorial) ≤
        (Pstar.card : ℝ) ∧
      (∀ (n : ℕ) (Ps : Fin n → E.Pt),
        (∀ i, Ps i ∈ Pstar) →
        ∀ i₀ : Fin n,
          U.rootDisc F +
            placeWeight (U.placeW F)
              (((U.cuspPlaces F E.b ∪
                  Finset.univ.biUnion (fun i => U.contactPlaces F (E.phi (Ps i)))) \
                U.placesDiv6 F)) ≤
          C_ell_param d δ * (1 + U.hParam E.b + U.hP2 (E.phi (Ps i₀)))) :=
  SubexpSUnit.Proofs.prop_3_4_hesse_tuples_proved
    (fun P hP H hH w hw B C hBC R hR z ℓ hB_iff δ' hδ0' hδ1' =>
      (SubexpSUnit.lem_2_4_compression_proved
        P hP H hH w hw B C hBC R hR z ℓ hB_iff δ' hδ0' hδ1').1)
    hd U E hN δ hδ0 hδ1

/-! ## Section 4: Strong Projective Log Resolution and Positivity on `X_n` -/

/-- **Lemma 4.1** (Structure of the Hesse surface `H = Bl_9(ℙ²)` — singular fiber factorization
and Picard lattice core). -/
theorem lem_4_1_hesse_surface
    {K : Type*} [CommRing K] (ω x y z : K) (hω : ω ^ 2 + ω + 1 = 0) :
    (∀ j : Fin 3,
      hesseCubic (ω ^ j.val) x y z =
        (ω ^ j.val * x + y + z) *
        (ω ^ j.val * x + ω * y + ω ^ 2 * z) *
        (ω ^ j.val * x + ω ^ 2 * y + ω * z)) ∧
    HessePic.classB = HessePic.sub (HessePic.sub (HessePic.smul 3 HessePic.classJ) HessePic.classSumE8) HessePic.classO ∧
    HessePic.classK = HessePic.neg HessePic.classB ∧
    HessePic.inter HessePic.classB HessePic.classO = 1 ∧
    HessePic.inter HessePic.classB HessePic.classB = 0 ∧
    HessePic.inter HessePic.classK HessePic.classK = 0 :=
  SubexpSUnit.Proofs.lem_4_1_hesse_surface_proved ω x y z hω

/-- **Lemma 4.2** (Complete intersection structure — multidegree adjunction & codimension arithmetic). -/
theorem lem_4_2_Xn_structure (n : ℕ) :
    ((-2 : ℤ) + (n : ℤ) = (n : ℤ) - 2) ∧
    ((-3 : ℤ) + 3 = 0) ∧
    (((n : ℤ) - 2) + 4 = (n : ℤ) + 2) ∧
    (2 ≤ n → ((n : ℤ) + 1) - ((n : ℤ) - 2) = 3) :=
  SubexpSUnit.Proofs.lem_4_2_Xn_structure_proved n

/-- **Lemma 4.3** (Strong log resolution and effective logarithmic discrepancy — algebraic
determinant and logarithmic-derivative identities over a field; geometric log-resolution
effectivity is outside Lean).
(1) Column-indexed determinant scaling `(∏ j, c j) * det M = det (M * diag c)`;
(2) Logarithmic-derivative pullback identity for `u * ∏_{a} z_a^{e_a}` over a field `K`;
(3) Positivity weight identity `8 * (n + 2) - n = 16 + 7 * n`. -/
theorem lem_4_3_logres
    {K : Type*} [Field K]
    (n q : ℕ) (M : Matrix (Fin (n + 1)) (Fin (n + 1)) K) (c : Fin (n + 1) → K)
    (u du : K) (hu : u ≠ 0)
    (z dz : Fin q → K) (hz : ∀ a, z a ≠ 0) (e : Fin q → ℕ) :
    ((∏ j : Fin (n + 1), c j) * M.det = (M * Matrix.diagonal c).det) ∧
    ((du * (∏ a : Fin q, z a ^ e a) +
        u * ∑ a : Fin q, (e a : K) * dz a * (∏ b : Fin q, z b ^ e b) / z a) /
        (u * ∏ a : Fin q, z a ^ e a) =
      du / u + ∑ a : Fin q, (e a : K) * (dz a / z a)) ∧
    (8 * ((n : ℤ) + 2) - (n : ℤ) = 16 + 7 * (n : ℤ)) :=
  SubexpSUnit.Proofs.lem_4_3_logres_proved n q M c u du hu z dz hz e

/-- **Lemma 4.4** (Bigness of `8 L_n - H̃_tot` and exact Segre presentation).
(1) Exact Picard lattice decomposition `6 N_H - (B + J) = 7 O_H + R_1` with
`R_1 = 116 J - 41 ∑_{a=1}^8 E_a`, intersection numbers `R_1² = 8`, `K_H · R_1 = -20`,
`(K_H - R_1) · J = -119 < 0`, and Riemann–Roch lower bound `χ(R_1) = 15 > 0`;
(2) Exact Segre height cancellation `h_{L_n} - (1/8) h_{A_n} = (1/8) ∑_{i=1}^n (h(b) + h_{ℙ²}(Q_i))`. -/
theorem lem_4_4_bigness
    {ι K α β : Type*} [CommMonoidWithZero K]
    [Fintype α] [Nonempty α] [Fintype β] [Nonempty β]
    (n : ℕ)
    (Lsys : LocalNormSystem ι K)
    (sM₁ : α → K) (sM₀ : β → K)
    (sB : Fin 2 → K) (sQ : Fin n → Fin 3 → K)
    (hM₁ : IsBasepointFree Lsys sM₁)
    (hM₀ : IsBasepointFree Lsys sM₀)
    (hB : IsBasepointFree Lsys sB)
    (hQ : ∀ i : Fin n, IsBasepointFree Lsys (sQ i)) :
    (HessePic.sub (HessePic.smul 6 HessePic.classN) (HessePic.add HessePic.classB HessePic.classJ) =
      HessePic.add (HessePic.smul 7 HessePic.classO) HessePic.classR1) ∧
    (HessePic.inter HessePic.classR1 HessePic.classR1 = 8) ∧
    (HessePic.inter HessePic.classK HessePic.classR1 = -20) ∧
    (HessePic.inter (HessePic.sub HessePic.classK HessePic.classR1) HessePic.classJ = -119) ∧
    ((1 : ℤ) + (HessePic.inter HessePic.classR1 HessePic.classR1 -
      HessePic.inter HessePic.classK HessePic.classR1) / 2 = 15) ∧
    (diffPresentationHeight Lsys sM₁ sM₀ -
      (1 / 8 : ℝ) * diffPresentationHeight Lsys
        (segrePow 8 sM₁)
        (segreProd (segrePow 8 sM₀)
          (segreProd (segrePow n sB) (fun f : Fin n → Fin 3 => ∏ i : Fin n, sQ i (f i)))) =
      (1 / 8 : ℝ) * ∑ i : Fin n,
        (presentationHeight Lsys sB + presentationHeight Lsys (sQ i))) := by
  have hbM0_8 : IsBasepointFree Lsys (segrePow 8 sM₀) := by
    intro v hv
    obtain ⟨j, hj⟩ := hM₀ v hv
    refine ⟨fun _ => j, ?_⟩
    have h1 : Lsys.absVal v 1 = 1 := by
      have hm := Lsys.absVal_mul v (sM₀ j) 1
      rw [mul_one] at hm
      nlinarith
    have hpow : ∀ m : ℕ, 0 < Lsys.absVal v (∏ _i : Fin m, sM₀ j) := by
      intro m
      induction m with
      | zero => simp [h1]
      | succ m ih => rw [Fin.prod_univ_succ, Lsys.absVal_mul]; exact mul_pos hj ih
    simpa [segrePow] using hpow 8
  have hbB_n : IsBasepointFree Lsys (segrePow n sB) := by
    intro v hv
    obtain ⟨j, hj⟩ := hB v hv
    refine ⟨fun _ => j, ?_⟩
    have h1 : Lsys.absVal v 1 = 1 := by
      have hm := Lsys.absVal_mul v (sB j) 1
      rw [mul_one] at hm
      nlinarith
    have hpow : ∀ m : ℕ, 0 < Lsys.absVal v (∏ _i : Fin m, sB j) := by
      intro m
      induction m with
      | zero => simp [h1]
      | succ m ih => rw [Fin.prod_univ_succ, Lsys.absVal_mul]; exact mul_pos hj ih
    simpa [segrePow] using hpow n
  have hbQ_n : IsBasepointFree Lsys (fun f : Fin n → Fin 3 => ∏ i : Fin n, sQ i (f i)) := by
    intro v hv
    have h1 : Lsys.absVal v 1 = 1 := by
      obtain ⟨j, hj⟩ := hM₁ v hv
      have hm := Lsys.absVal_mul v (sM₁ j) 1
      rw [mul_one] at hm
      nlinarith
    have hch : ∀ i : Fin n, ∃ c : Fin 3, 0 < Lsys.absVal v (sQ i c) := fun i => hQ i v hv
    choose f hf using hch
    refine ⟨f, ?_⟩
    have hprod : ∀ S : Finset (Fin n), 0 < Lsys.absVal v (∏ i ∈ S, sQ i (f i)) := by
      intro S
      classical
      induction S using Finset.induction_on with
      | empty => simp [h1]
      | @insert a S ha ih =>
        rw [Finset.prod_insert ha, Lsys.absVal_mul]
        exact mul_pos (hf a) ih
    exact hprod Finset.univ
  have hbBQ : IsBasepointFree Lsys
      (segreProd (segrePow n sB) (fun f : Fin n → Fin 3 => ∏ i : Fin n, sQ i (f i))) := by
    intro v hv
    obtain ⟨a, ha⟩ := hbB_n v hv
    obtain ⟨b, hb⟩ := hbQ_n v hv
    refine ⟨(a, b), ?_⟩
    simp only [segreProd, Lsys.absVal_mul]
    exact mul_pos ha hb
  exact SubexpSUnit.Proofs.lem_4_4_bigness_proved n Lsys sM₁ sM₀ sB sQ hM₁ hM₀ hB hQ
    (fun s₁ s₂ h₁ h₂ => (SubexpSUnit.lem_2_2_segre_add_proved Lsys s₁ s₂ h₁ h₂ 1).1)
    ((SubexpSUnit.lem_2_2_segre_add_proved Lsys (segrePow 8 sM₀)
      (segreProd (segrePow n sB) (fun f : Fin n → Fin 3 => ∏ i : Fin n, sQ i (f i))) hbM0_8 hbBQ 1).1)
    (by simpa using (SubexpSUnit.lem_2_2_segre_add_proved Lsys sM₁ sM₀ hM₁ hM₀ 8).2)
    (by simpa using (SubexpSUnit.lem_2_2_segre_add_proved Lsys sM₀ sM₁ hM₀ hM₁ 8).2)
    (by simpa using (SubexpSUnit.lem_2_2_segre_add_proved Lsys sB sM₀ hB hM₀ n).2)

/-- **Lemma 4.5** (Integral spreading — weighted contact monotonicity when `{2, 3} ⊆ S_n`). -/
theorem lem_4_5_spreading
    {Pl : Type*} [DecidableEq Pl]
    (w : Pl → ℝ) (hw : ∀ v, 0 ≤ w v)
    (T_b : Finset Pl) (n : ℕ) (B_Q : Fin n → Finset Pl)
    (placesDiv6 excludedSn : Finset Pl)
    (h6 : placesDiv6 ⊆ excludedSn) :
    placeWeight w ((T_b ∪ Finset.univ.biUnion B_Q) \ excludedSn) ≤
      placeWeight w ((T_b ∪ Finset.univ.biUnion B_Q) \ placesDiv6) :=
  SubexpSUnit.Proofs.lem_4_5_spreading_proved w hw T_b n B_Q placesDiv6 excludedSn h6

/-- **Proposition 4.6** (Master height inequality on `X_n`).
Combining Premise `(V_A)` (`η = 1/8`), exact Segre height cancellation (Lemma 4.4(2)), and
contact preservation (Lemma 4.5) yields
`(1/8) ∑_{i=1}^n (h(b) + h_{ℙ²}(Q_i)) ≤ d(F) + w_F((T_b ∪ ⋃ B_{Q_i}) \ {v | 6}) + C_n` off `Z_n`. -/
theorem prop_4_6_master_Xn
    {Pt Pl : Type*} [DecidableEq Pl]
    (n D₀ : ℕ)
    (hL hA rootDisc : Pt → ℝ) (degPt : Pt → ℕ)
    (hB : Pt → ℝ) (hQ : Pt → Fin n → ℝ)
    (w : Pt → Pl → ℝ) (hw : ∀ x v, 0 ≤ w x v)
    (T_b : Pt → Finset Pl) (B_Q : Pt → Fin n → Finset Pl)
    (placesDiv6 excludedSn : Pt → Finset Pl)
    (h6 : ∀ x, placesDiv6 x ⊆ excludedSn x)
    (h_cancel : ∀ x, hL x - (1 / 8 : ℝ) * hA x = (1 / 8 : ℝ) * ∑ i : Fin n, (hB x + hQ x i))
    (V : VojtaOutput Pt hL hA rootDisc
      (fun x => placeWeight (w x) ((T_b x ∪ Finset.univ.biUnion (B_Q x)) \ excludedSn x))
      degPt D₀ (1 / 8)) :
    ∀ x : Pt, ¬ V.inZ x → degPt x ≤ D₀ →
      (1 / 8 : ℝ) * ∑ i : Fin n, (hB x + hQ x i) ≤
        rootDisc x +
        placeWeight (w x) ((T_b x ∪ Finset.univ.biUnion (B_Q x)) \ placesDiv6 x) +
        (V.C : ℝ) :=
  SubexpSUnit.Proofs.prop_4_6_master_Xn_proved
    n D₀ hL hA rootDisc degPt hB hQ w hw T_b B_Q placesDiv6 excludedSn h6 h_cancel V

/-! ## Section 5: Grid Elimination, Fixed Fibers, and Corollaries of Theorem 1.1 -/

/-- **Lemma 5.1** (Denominator-free Hesse normal form and simultaneous-vanishing polynomial `P_G`).
For every `G ∈ (ℚ[b])[x^(1), y^(1), z^(1); ...; x^(n), y^(n), z^(n)]`, constructs a reduced
normal form `Gbar` (`deg_{x^(i)} ≤ 2`) agreeing with `G` on every `E_b^n`, and when `Gbar ≠ 0`
constructs a nonzero `P_G ∈ ℚ[b]` whose roots are precisely the values of `b` at which every
reduced coefficient of `Gbar` vanishes simultaneously. -/
theorem lem_5_1_hesse_normal_form
    (n : ℕ) (G : MvPolynomial (P2Var n) (Polynomial ℚ)) :
    ∃ (Gbar : MvPolynomial (P2Var n) (Polynomial ℚ)),
      IsHesseReduced Gbar ∧
      (∀ (K : Type) [Field K] [Algebra ℚ K] (b : K) (pts : Fin n → HessePoint K b),
        MvPolynomial.eval₂ (Polynomial.eval₂RingHom (algebraMap ℚ K) b)
          (fun v : P2Var n =>
            match v.2 with
            | ⟨0, _⟩ => (pts v.1).x
            | ⟨1, _⟩ => (pts v.1).y
            | ⟨2, _⟩ => (pts v.1).z) G =
        MvPolynomial.eval₂ (Polynomial.eval₂RingHom (algebraMap ℚ K) b)
          (fun v : P2Var n =>
            match v.2 with
            | ⟨0, _⟩ => (pts v.1).x
            | ⟨1, _⟩ => (pts v.1).y
            | ⟨2, _⟩ => (pts v.1).z) Gbar) ∧
      (Gbar ≠ 0 → ∃ (P_G : Polynomial ℚ), P_G ≠ 0 ∧
        ∀ (K : Type) [Field K] [Algebra ℚ K] (b : K),
          Polynomial.aeval b P_G = 0 ↔
            ∀ m ∈ Gbar.support, Polynomial.aeval b (Gbar.coeff m) = 0) :=
  SubexpSUnit.Proofs.lem_5_1_hesse_normal_form_proved n G

/-- **Lemma 5.2** (Dimension-free multihomogeneous Bézout grid bound on `E_b^n`).
Given `b³ ≠ 1` (smoothness of `E_b` in characteristic zero) and the 1D cubic Bézout bound on `E_b`,
any multihomogeneous polynomial `G` of multidegree `(D_1, ..., D_n)` not vanishing identically on
`E_b^n` satisfies `#Q ≤ 3 * max_i D_i` for every finite set `Q ⊂ E_b(K)` of pairwise projectively
distinct points with `Q^n ⊆ {G = 0}`. -/
theorem lem_5_2_bezout_grid
    {K : Type*} [Field K] [DecidableEq K] (b : K) (hb : b ^ 3 ≠ 1)
    (hBez1 : CubicBezout1D K b hb)
    (n : ℕ) (hn : 1 ≤ n)
    (D : Fin n → ℕ) (G : MvPolynomial (P2Var n) K)
    (hG_homog : IsMultihomogP2 D G)
    (hG_nontriv : ∃ pts : Fin n → HessePoint K b,
      evalP2 G (fun i => ((pts i).x, (pts i).y, (pts i).z)) ≠ 0)
    (Q : Finset (HessePoint K b))
    (hQ_dist : ∀ p ∈ Q, ∀ q ∈ Q, p.projEq q → p = q)
    (hQ : ∀ pts : Fin n → HessePoint K b, (∀ i, pts i ∈ Q) →
      evalP2 G (fun i => ((pts i).x, (pts i).y, (pts i).z)) = 0) :
    Q.card ≤ 3 * Finset.univ.sup D :=
  SubexpSUnit.Proofs.lem_5_2_bezout_grid_proved b hb hBez1 n hn D G hG_homog hG_nontriv Q hQ_dist hQ

/-- **Proposition 5.3** (Effective closure on a fixed smooth Hesse fiber `E_b^n`).
Applies the supplied fiber cancellation equality to raw Premise `(V_A)` (`η = 1/4`) and proves
the `n`-dimensional grid elimination step from 1D slices, yielding `M_fib` depending only on
`(b, d, δ, n)`. -/
theorem prop_5_3_fixed_fiber
    (d : ℕ) (hd : 1 ≤ d) (U : EllipticUniverse d) (b : U.Param)
    (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2)
    (n : ℕ) (hn : n_ell_of d δ ≤ n) :
    (∀ hM hN : ℝ, (hM - hN) - (1 / 4 : ℝ) * (3 * hM - 4 * hN) = (1 / 4 : ℝ) * hM) ∧
    ∃ M_fib : ℕ, ∀ (F : U.FieldId) (Q : Finset U.P2Pt),
      U.fieldDeg F ≤ D0_of d →
      (∀ q ∈ Q, U.onSmoothFiber b q ∧ U.degP2 q ≤ D0_of d ∧ U.coordFieldPt b q = F) →
      (∀ (Qs : Fin n → U.P2Pt), (∀ i, Qs i ∈ Q) → ∀ i₀ : Fin n,
        U.rootDisc F +
          placeWeight (U.placeW F)
            (((U.cuspPlaces F b ∪
                Finset.univ.biUnion (fun i => U.contactPlaces F (Qs i))) \
              U.placesDiv6 F)) ≤
        C_ell_param d δ * (1 + U.hParam b + U.hP2 (Qs i₀))) →
      Q.card ≤ M_fib :=
  SubexpSUnit.Proofs.prop_5_3_fixed_fiber_proved d hd U b δ hδ0 hδ1 n hn

/-- **Corollary 5.4** (Minimal Weierstrass integral points and Buzzard's question).
Specializing Theorem 1.1 to `S = ∅` gives `#E(O_K)^min ≤ B_eff(d)` for every `[K:ℚ] ≤ d`. -/
theorem cor_5_4_buzzard
    (d : ℕ) (hd : 1 ≤ d) (U : EllipticUniverse d) :
    ∃ B_eff : ℝ, 1 ≤ B_eff ∧
      ∀ (E : EllipticInstance U 0), (E.minIntegral.card : ℝ) ≤ B_eff :=
  SubexpSUnit.Proofs.cor_5_4_buzzard_proved
    (fun d' hd' ε' hε' U' => thm_1_1_elliptic d' hd' ε' hε' U')
    d hd U

/-- **Corollary 5.5** (Uniform and subexponential bounds for Mordell's equation — valuation
classification and explicit transfer from ANY Theorem 1.1 constant).
(1) Additive-reduction valuation classification for `v ∤ 6` and `6 ∤ ord_v(k)`;
(2) Explicit transfer for ANY `C_ell` satisfying Theorem 1.1's bound at `(d, ε)` to
`C_ell * 3^{⌈2 d ε⌉} * exp(ε (s + s_6))` (tied to the exact same `C_ell`, non-rescalable);
(3) Explicit transfer for ANY `C_ell1` satisfying Theorem 1.1's bound at `(1, 1)` to
`8 * C_ell1` via `e² < 8` (tied to the exact same `C_ell1`, non-rescalable). -/
theorem cor_5_5_mordell
    (d : ℕ) (hd : 1 ≤ d) (ε : ℝ) (hε : 0 < ε)
    (U : EllipticUniverse d) (U₁ : EllipticUniverse 1) :
    (∀ (k_val : ℕ), ¬ (6 ∣ k_val) → 0 < 2 * (k_val % 6) ∧ 2 * (k_val % 6) < 12) ∧
    (∀ (C_ell : ℝ), 1 ≤ C_ell →
      (∀ (s' : ℕ) (E : EllipticInstance U s'),
        (E.goodIntegral.card : ℝ) ≤ C_ell * Real.exp (ε * (s' : ℝ))) →
      ∀ (s s6 s' : ℕ) (_ : s' ≤ s + s6 + 2 * d) (E : EllipticInstance U s'),
        (E.goodIntegral.card : ℝ) ≤
          C_ell * (3 : ℝ) ^ (Nat.ceil (2 * (d : ℝ) * ε)) *
            Real.exp (ε * ((s : ℝ) + (s6 : ℝ)))) ∧
    (∀ (C_ell1 : ℝ), 1 ≤ C_ell1 →
      (∀ (s' : ℕ) (E : EllipticInstance U₁ s'),
        (E.goodIntegral.card : ℝ) ≤ C_ell1 * Real.exp (1 * (s' : ℝ))) →
      ∀ (s' : ℕ) (_ : s' ≤ 2) (E : EllipticInstance U₁ s'),
        (E.goodIntegral.card : ℝ) ≤ 8 * C_ell1) :=
  SubexpSUnit.Proofs.cor_5_5_mordell_proved d hd ε hε U U₁

/-- **Corollary 5.6** (Rank-free uniform bounds across all twist families). -/
theorem cor_5_6_twists
    (d : ℕ) (hd : 1 ≤ d) (ε : ℝ) (hε : 0 < ε)
    (U : EllipticUniverse d) :
    ∃ C_ell : ℝ, 1 ≤ C_ell ∧
      ∀ (s : ℕ) (E : EllipticInstance U s),
        (E.minIntegral.card : ℝ) ≤ (E.goodIntegral.card : ℝ) ∧
        (E.goodIntegral.card : ℝ) ≤ C_ell * Real.exp (ε * (s : ℝ)) :=
  SubexpSUnit.Proofs.cor_5_6_twists_proved
    (fun d' hd' ε' hε' U' => thm_1_1_elliptic d' hd' ε' hε' U')
    d hd ε hε U

/-! ## Section 6: Valuation Compression, `(ℙ¹)^n` Grid Elimination, and Gauss Locking
(Following Remark 6.3, Gauss-valuation locking is Lemma 6.4.) -/

/-- **Lemma 6.1** (Valuation compression for finite subsets of unit solutions).
Extracts a common coordinate field `F` (`[F:ℚ] ≤ d`) and nonempty subset `U_* ⊆ U` of size
`≥ (δ / (2 * 2^{d!})) (1 - δ)^{r+1} N` whose union of boundary contacts satisfies
`w_F(U_*) ≤ (6 / δ) min_{u ∈ U_*} (1 + h(u))`. -/
theorem lem_6_1_val_compression
    {d r : ℕ} (U : UnitUniverse d) (S_sol : UnitSolutionSet U r)
    (hN : S_sol.sols.Nonempty)
    (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) :
    ∃ (F : U.FieldId) (Ustar : Finset U.Elem),
      Ustar ⊆ S_sol.sols ∧
      Ustar.Nonempty ∧
      U.fieldDeg F ≤ d ∧
      (∀ u ∈ Ustar, S_sol.coordField u = F ∧ U.coordFieldElem u = F) ∧
      (δ / (2 * (2 : ℝ) ^ d.factorial)) * (1 - δ) ^ (r + 1) * (S_sol.sols.card : ℝ) ≤
        (Ustar.card : ℝ) ∧
      (∀ u ∈ Ustar,
        placeWeight (U.placeW F) (Ustar.biUnion (fun x => U.contactPlaces F x)) ≤
          (6 / δ) * (1 + U.h u)) :=
  SubexpSUnit.lem_6_1_val_compression_proved U S_sol hN δ hδ0 hδ1

/-- **Lemma 6.2** (Cartesian-grid elimination on `(ℙ¹)^n`).
Unconditionally over any field `K`: if `G ∈ K[X_1, Y_1; ...; X_n, Y_n]` is a nonzero
multihomogeneous polynomial of multidegree `(D_1, ..., D_n)` vanishing on `W^n` for a finite
set `W` of pairwise projectively distinct nonzero pairs in `K × K`, then `#W ≤ max_i D_i`. -/
theorem lem_6_2_p1_grid
    {K : Type*} [Field K] [DecidableEq K]
    (n : ℕ) (hn : 1 ≤ n)
    (D : Fin n → ℕ) (G : MvPolynomial (P1Var n) K)
    (hG_ne : G ≠ 0) (hG_homog : IsMultihomogP1 D G)
    (W : Finset (K × K))
    (hW_nz : ∀ p ∈ W, p.1 ≠ 0 ∨ p.2 ≠ 0)
    (hW_dist : ∀ p ∈ W, ∀ q ∈ W, ProjEq p q → p = q)
    (hW_van : ∀ pts : Fin n → K × K, (∀ i, pts i ∈ W) → evalP1 G pts = 0) :
    W.card ≤ Finset.univ.sup D :=
  SubexpSUnit.lem_6_2_p1_grid_proved n hn D G hG_ne hG_homog W hW_nz hW_dist hW_van

/-- **Lemma 6.4** (Gauss-valuation locking and non-PID coset reduction).
Given a degree-`m` binary form `F` factoring over `K'` as `ℓ₁ ℓ₂ ℓ₃ g` for three pairwise
distinct roots `θ_i = [α_i : β_i]` (`D_{ij} ≠ 0`), proves the exact Siegel identity,
valuation locking, and constructs a projectively invariant map `Φ` into
`{(u, v) ∈ (O_{K', S'}^×)^2 : a u + b v = 1}` that is injective on projective classes. -/
theorem lem_6_4_gauss_lock
    {K' Pl : Type*} [Field K']
    (V : PlaceValSystem K' Pl) (S' : Finset Pl)
    (m : ℕ) (hm : 3 ≤ m)
    (F : BinaryForm K' m) (g : BinaryForm K' (m - 3))
    (α₁ β₁ α₂ β₂ α₃ β₃ : K')
    (hD₁₂ : α₁ * β₂ - α₂ * β₁ ≠ 0)
    (hD₂₃ : α₂ * β₃ - α₃ * β₂ ≠ 0)
    (hD₃₁ : α₃ * β₁ - α₁ * β₃ ≠ 0)
    (h_factor : ∀ x y : K',
      F.eval x y = (β₁ * x - α₁ * y) * (β₂ * x - α₂ * y) * (β₃ * x - α₃ * y) * g.eval x y)
    (h_gauss : ∀ v : Pl, v ∉ S' →
      F.placeVal V v =
        min (V.ord v β₁) (V.ord v (-α₁)) +
        min (V.ord v β₂) (V.ord v (-α₂)) +
        min (V.ord v β₃) (V.ord v (-α₃)) +
        g.placeVal V v)
    (x₀ y₀ : K') (h₀_nz : x₀ ≠ 0 ∨ y₀ ≠ 0)
    (h₀_def : ∀ v : Pl, v ∉ S' → DefectZeroAt V F v x₀ y₀)
    (h₀_F : F.eval x₀ y₀ ≠ 0) :
    (∀ x y : K',
      (α₂ * β₃ - α₃ * β₂) * (β₁ * x - α₁ * y) +
      (α₃ * β₁ - α₁ * β₃) * (β₂ * x - α₂ * y) +
      (α₁ * β₂ - α₂ * β₁) * (β₃ * x - α₃ * y) = 0) ∧
    (∃ (a b : K') (Φ : K' × K' → K' × K'),
      a ≠ 0 ∧ b ≠ 0 ∧
      (∀ (x₁ y₁ x₂ y₂ : K'),
        F.eval x₁ y₁ ≠ 0 → ProjEq (x₁, y₁) (x₂, y₂) → Φ (x₁, y₁) = Φ (x₂, y₂)) ∧
      (∀ x y : K', (x ≠ 0 ∨ y ≠ 0) → F.eval x y ≠ 0 →
        (∀ v : Pl, v ∉ S' → DefectZeroAt V F v x y) →
        IsSUnit V S' (Φ (x, y)).1 ∧
        IsSUnit V S' (Φ (x, y)).2 ∧
        a * (Φ (x, y)).1 + b * (Φ (x, y)).2 = 1) ∧
      (∀ (x₁ y₁ x₂ y₂ : K'),
        (x₁ ≠ 0 ∨ y₁ ≠ 0) → (x₂ ≠ 0 ∨ y₂ ≠ 0) →
        F.eval x₁ y₁ ≠ 0 → F.eval x₂ y₂ ≠ 0 →
        Φ (x₁, y₁) = Φ (x₂, y₂) → ProjEq (x₁, y₁) (x₂, y₂))) :=
  SubexpSUnit.lem_6_4_gauss_lock_proved
    V S' m hm F g α₁ β₁ α₂ β₂ α₃ β₃ hD₁₂ hD₂₃ hD₃₁ h_factor h_gauss x₀ y₀ h₀_nz h₀_def h₀_F

end SubexpSUnit.Paper
