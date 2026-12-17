-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
import SubexpSUnit.Defs.Core
import SubexpSUnit.Defs.Premises
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Section 3 Proofs: Arithmetic Descent for the Hesse Pencil

Proves Lemmas 3.1, 3.2, 3.3, and Proposition 3.4 (parametrized on Lemma 2.3 contact compression).
-/

namespace SubexpSUnit.Proofs

open scoped BigOperators
open SubexpSUnit

/-- Proof of **Lemma 3.1** (Contact costs). -/
theorem lem_3_1_contact_costs_proved
    {Pl : Type*}
    (G : HomogeneousContactData Pl)
    (G_cusp : HomogeneousContactData Pl)
    (h_cusp_deg : G_cusp.degForm = 4) (h_cusp_norm : G_cusp.l1Norm = 2)
    (G_zero : HomogeneousContactData Pl)
    (h_zero_deg : G_zero.degForm = 1) (h_zero_norm : G_zero.l1Norm ≤ 2) :
    placeWeight G.w G.contactSet ≤ (G.degForm : ℝ) * G.height + Real.log G.l1Norm ∧
    placeWeight G_cusp.w G_cusp.contactSet ≤ 4 * G_cusp.height + Real.log 2 ∧
    placeWeight G_zero.w G_zero.contactSet ≤ G_zero.height + Real.log 2 := by
  have hgen : ∀ H : HomogeneousContactData Pl,
      placeWeight H.w H.contactSet ≤ (H.degForm : ℝ) * H.height + Real.log H.l1Norm := by
    intro H
    unfold placeWeight
    calc
      ∑ v ∈ H.contactSet, H.w v
          ≤ ∑ v ∈ H.contactSet, H.localOrder v * H.w v := by
            apply Finset.sum_le_sum
            intro v hv
            have h1 := H.localOrder_ge_one v hv
            have h2 := H.w_nonneg v
            nlinarith
      _ ≤ (H.degForm : ℝ) * H.height + Real.log H.l1Norm := H.product_formula_bound
  refine ⟨hgen G, ?_, ?_⟩
  · have h1 := hgen G_cusp
    rw [h_cusp_deg, h_cusp_norm] at h1
    simpa using h1
  · have h1 := hgen G_zero
    rw [h_zero_deg] at h1
    have hlog : Real.log G_zero.l1Norm ≤ Real.log 2 :=
      Real.log_le_log G_zero.l1Norm_pos h_zero_norm
    simp only [Nat.cast_one, one_mul] at h1
    linarith

/-- Proof of **Lemma 3.2** (The point records the twist). -/
theorem lem_3_2_twist_field_proved
    {K : Type*} [Field K] [CharZero K]
    (b x y z : K) (hb : b ^ 3 ≠ 1)
    (A₀ _B₀ x₀ y₀ lam ζ : K)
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
    (ζ = 1) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [hesseToY, hesseToX, hesseToW, hesseScaleA, hesseWeierstrassA, hesseWeierstrassB,
      hesseCubic]
    ring
  · unfold shortWeierstrassDisc hesseWeierstrassA hesseWeierstrassB
    ring
  · have hb_sub : b ^ 3 - 1 ≠ 0 := sub_ne_zero.mpr hb
    have hden : 4 * hesseWeierstrassA b ^ 3 + 27 * hesseWeierstrassB b ^ 2 ≠ 0 := by
      have hdisc : 4 * hesseWeierstrassA b ^ 3 + 27 * hesseWeierstrassB b ^ 2 =
          -(256 / 27 : K) * (b ^ 3 - 1) ^ 3 := by
        unfold hesseWeierstrassA hesseWeierstrassB
        ring
      rw [hdisc]
      exact mul_ne_zero (by norm_num) (pow_ne_zero 3 hb_sub)
    unfold shortWeierstrassJ
    rw [div_eq_div_iff hden (pow_ne_zero 3 hb_sub)]
    unfold hesseWeierstrassA hesseWeierstrassB
    ring
  · intro d
    unfold D0_of
    ring
  · have hζ3 : ζ ^ 3 = 1 := by
      have h1 : (ζ ^ 3 - 1) * (lam ^ 3 * y₀) = 0 := by
        calc
          (ζ ^ 3 - 1) * (lam ^ 3 * y₀) = (ζ * lam) ^ 3 * y₀ - lam ^ 3 * y₀ := by ring
          _ = 0 := sub_eq_zero.mpr hfix_y
      have hne : lam ^ 3 * y₀ ≠ 0 := mul_ne_zero (pow_ne_zero 3 hlam) hy₀
      exact sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_right hne)
    by_cases hA : A₀ = 0
    · have hx : x₀ ≠ 0 := hx₀ hA
      have hζ2 : ζ ^ 2 = 1 := by
        have h1 : (ζ ^ 2 - 1) * (lam ^ 2 * x₀) = 0 := by
          calc
            (ζ ^ 2 - 1) * (lam ^ 2 * x₀) = (ζ * lam) ^ 2 * x₀ - lam ^ 2 * x₀ := by ring
            _ = 0 := sub_eq_zero.mpr hfix_x
        have hne : lam ^ 2 * x₀ ≠ 0 := mul_ne_zero (pow_ne_zero 2 hlam) hx
        exact sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_right hne)
      calc
        ζ = ζ * 1 := (mul_one ζ).symm
        _ = ζ * ζ ^ 2 := by rw [hζ2]
        _ = ζ ^ 3 := by ring
        _ = 1 := hζ3
    · have hζ4 : ζ ^ 4 = 1 := by
        have h1 : (ζ ^ 4 - 1) * (lam ^ 4 * A₀) = 0 := by
          calc
            (ζ ^ 4 - 1) * (lam ^ 4 * A₀) = (ζ * lam) ^ 4 * A₀ - lam ^ 4 * A₀ := by ring
            _ = 0 := sub_eq_zero.mpr hfix_A
        have hne : lam ^ 4 * A₀ ≠ 0 := mul_ne_zero (pow_ne_zero 4 hlam) hA
        exact sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_right hne)
      calc
        ζ = ζ * 1 := (mul_one ζ).symm
        _ = ζ * ζ ^ 3 := by rw [hζ3]
        _ = ζ ^ 4 := by ring
        _ = 1 := hζ4

/-- Proof of **Lemma 3.3** (Descent at a prime: additive reduction is free, allowing `j = 0, 1728`). -/
theorem lem_3_3_prime_descent_proved (D : LocalPrimeDescentData) :
    D.ordMu = 0 ∧ D.ordDelta1 = 0 := by
  have hmu_ge : 0 ≤ D.ordMu := by
    by_contra hlt
    push Not at hlt
    rcases D.minimal_A1_or_B1 with hA | hB
    · cases hA1 : D.ordA1 with
      | top => rw [hA1] at hA; exact not_top_lt hA
      | coe a1 =>
        have ha1 : a1 < 4 := by
          rw [hA1] at hA
          exact WithTop.coe_lt_coe.mp hA
        have hAb0 : (0 : WithTop ℤ) ≤ ((4 * D.ordMu + a1 : ℤ) : WithTop ℤ) := by
          have h := D.ordAb_nonneg
          rw [D.scale_A, hA1] at h
          simpa [WithTop.coe_add] using h
        have hAb0' : (0 : ℤ) ≤ 4 * D.ordMu + a1 := WithTop.coe_le_coe.mp hAb0
        omega
    · cases hB1 : D.ordB1 with
      | top => rw [hB1] at hB; exact not_top_lt hB
      | coe b1 =>
        have hb1 : b1 < 6 := by
          rw [hB1] at hB
          exact WithTop.coe_lt_coe.mp hB
        have hBb0 : (0 : WithTop ℤ) ≤ ((6 * D.ordMu + b1 : ℤ) : WithTop ℤ) := by
          have h := D.ordBb_nonneg
          rw [D.scale_B, hB1] at h
          simpa [WithTop.coe_add] using h
        have hBb0' : (0 : ℤ) ≤ 6 * D.ordMu + b1 := WithTop.coe_le_coe.mp hBb0
        omega
  have hmu_le : D.ordMu ≤ 0 := by
    linarith [D.ordDeltab_zero, D.ordDelta1_nonneg, D.scale_Delta]
  have hmu : D.ordMu = 0 := le_antisymm hmu_le hmu_ge
  refine ⟨hmu, ?_⟩
  linarith [D.ordDeltab_zero, D.scale_Delta, hmu]

/-- Helper: pigeonhole principle over a finite pool of fibers. -/
private lemma exists_large_fiber {α ι : Type*} [DecidableEq α] [DecidableEq ι]
    (S : Finset α) (T : Finset ι) (f : α → ι)
    (hf : ∀ a ∈ S, f a ∈ T) (hS : S.Nonempty) :
    ∃ t ∈ T, ((S.card : ℝ) / (T.card : ℝ)) ≤ ((S.filter (fun a => f a = t)).card : ℝ) := by
  have hT_nonempty : T.Nonempty := by
    rcases hS with ⟨a, ha⟩
    exact ⟨f a, hf a ha⟩
  have hsum : ∑ t ∈ T, (S.filter (fun a => f a = t)).card = S.card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext a
      simp only [Finset.mem_biUnion, Finset.mem_filter]
      exact ⟨fun ⟨_, _, ha, _⟩ => ha, fun ha => ⟨f a, hf a ha, ha, rfl⟩⟩
    · intro t₁ _ t₂ _ hne
      exact Finset.disjoint_left.mpr fun a ha₁ ha₂ => by
        simp only [Finset.mem_filter] at ha₁ ha₂
        exact hne (ha₁.2.symm.trans ha₂.2)
  have hTpos : (0 : ℝ) < (T.card : ℝ) := by
    exact_mod_cast Finset.Nonempty.card_pos hT_nonempty
  by_contra hnone
  push Not at hnone
  have hstrict : ∑ t ∈ T, ((S.filter (fun a => f a = t)).card : ℝ) <
      ∑ _t ∈ T, ((S.card : ℝ) / (T.card : ℝ)) :=
    Finset.sum_lt_sum_of_nonempty hT_nonempty (fun t ht => hnone t ht)
  have hsumR : ∑ t ∈ T, ((S.filter (fun a => f a = t)).card : ℝ) = (S.card : ℝ) := by
    exact_mod_cast hsum
  rw [hsumR, Finset.sum_const, nsmul_eq_mul, mul_div_cancel₀ _ (ne_of_gt hTpos)] at hstrict
  exact lt_irrefl _ hstrict

/-- Proof of **Proposition 3.4** (Common coordinate field and `n`-independent tuple bound),
parametrized on Lemma 2.3 (contact compression). -/
theorem prop_3_4_hesse_tuples_proved
    (hComp : ∀ {α β V W : Type} [DecidableEq α] [DecidableEq β]
      [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
      [AddCommGroup W] [Module ℚ W]
      (P : Finset α) (_ : P.Nonempty)
      (H : α → ℝ) (_ : ∀ p ∈ P, 0 < H p)
      (w : β → ℝ) (_ : ∀ v, 0 ≤ w v)
      (B : α → Finset β) (C : ℝ) (_ : ∀ p ∈ P, placeWeight w (B p) ≤ C * H p)
      (R : ℕ) (_ : Module.finrank ℚ V ≤ R)
      (z : α → V) (ℓ : β → (V →ₗ[ℚ] W))
      (_ : ∀ p ∈ P, ∀ v : β, v ∈ B p ↔ ℓ v (z p) ≠ 0)
      (δ : ℝ) (_ : 0 < δ) (_ : δ < 1 / 2),
      ∃ Pstar : Finset α, Pstar ⊆ P ∧ Pstar.Nonempty ∧
        (δ / 2) * (1 - δ) ^ R * (P.card : ℝ) ≤ (Pstar.card : ℝ) ∧
        ∀ p ∈ Pstar, placeWeight w (Pstar.biUnion B) ≤ (2 * C / δ) * H p)
    {d s : ℕ} (_hd : 1 ≤ d) (U : EllipticUniverse d) (E : EllipticInstance U s)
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
          C_ell_param d δ * (1 + U.hParam E.b + U.hP2 (E.phi (Ps i₀)))) := by
  classical
  set PnotTors : Finset E.Pt := E.goodIntegral \ E.torsion23 with hPnotTors_def
  have hcard_notTors : E.goodIntegral.card - 12 ≤ PnotTors.card := by
    have hsub : PnotTors.card + (E.goodIntegral ∩ E.torsion23).card = E.goodIntegral.card := by
      rw [hPnotTors_def]
      exact Finset.card_sdiff_add_card_inter E.goodIntegral E.torsion23
    have hint : (E.goodIntegral ∩ E.torsion23).card ≤ E.torsion23.card :=
      Finset.card_le_card Finset.inter_subset_right
    have h2 := E.torsion23_card
    omega
  have hPnotTors_nonempty : PnotTors.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    rw [hemp, Finset.card_empty] at hcard_notTors
    omega
  -- Pigeonhole over subfields in `E.subfieldPool`
  obtain ⟨F, hF_mem, hF_card⟩ := exists_large_fiber PnotTors E.subfieldPool E.coordField
    (fun P hP => E.coordField_mem P (Finset.mem_sdiff.mp hP).1) hPnotTors_nonempty
  set P₀ : Finset E.Pt := PnotTors.filter (fun P => E.coordField P = F) with hP0_def
  have hP0_sub_notTors : P₀ ⊆ PnotTors := Finset.filter_subset _ _
  have hP0_sub_good : P₀ ⊆ E.goodIntegral := hP0_sub_notTors.trans Finset.sdiff_subset
  have hP0_card_lb : ((E.goodIntegral.card : ℝ) - 12) / (2 : ℝ) ^ (D0_of d).factorial ≤
      (P₀.card : ℝ) := by
    have hpool_pos : (0 : ℝ) < (E.subfieldPool.card : ℝ) := by
      exact_mod_cast Finset.Nonempty.card_pos ⟨F, hF_mem⟩
    have hpool_le : (E.subfieldPool.card : ℝ) ≤ (2 : ℝ) ^ (D0_of d).factorial := by
      exact_mod_cast E.subfieldPool_card
    have hnum_le : (E.goodIntegral.card : ℝ) - 12 ≤ (PnotTors.card : ℝ) := by
      have h12 : (12 : ℕ) ≤ E.goodIntegral.card := le_of_lt hN
      have hcast : ((E.goodIntegral.card - 12 : ℕ) : ℝ) = (E.goodIntegral.card : ℝ) - 12 := by
        rw [Nat.cast_sub h12]
        norm_num
      rw [← hcast]
      exact_mod_cast hcard_notTors
    have hnum_nonneg : 0 ≤ (E.goodIntegral.card : ℝ) - 12 := by
      have : (12 : ℝ) < (E.goodIntegral.card : ℝ) := by exact_mod_cast hN
      linarith
    calc
      ((E.goodIntegral.card : ℝ) - 12) / (2 : ℝ) ^ (D0_of d).factorial
          ≤ (PnotTors.card : ℝ) / (2 : ℝ) ^ (D0_of d).factorial := by
            apply div_le_div_of_nonneg_right hnum_le (by positivity)
      _ ≤ (PnotTors.card : ℝ) / (E.subfieldPool.card : ℝ) := by
            apply div_le_div_of_nonneg_left (Nat.cast_nonneg _) hpool_pos hpool_le
      _ ≤ (P₀.card : ℝ) := hF_card
  have hP0_nonempty : P₀.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hpos : (0 : ℝ) < ((E.goodIntegral.card : ℝ) - 12) / (2 : ℝ) ^ (D0_of d).factorial := by
      have h12 : (12 : ℝ) < (E.goodIntegral.card : ℝ) := by exact_mod_cast hN
      positivity
    rw [hemp, Finset.card_empty, Nat.cast_zero] at hP0_card_lb
    linarith
  -- Set up indicator vectors in `V := {v // v ∈ E.badPool F} → ℚ`
  let Hfun : E.Pt → ℝ := fun P => 1 + U.hParam E.b + U.hP2 (E.phi P)
  let Bfun : E.Pt → Finset U.Place := fun P =>
    U.contactPlaces F (E.phi P) \ (E.ramPlaces F ∪ U.cuspPlaces F E.b ∪ U.placesDiv6 F)
  let V := {v : U.Place // v ∈ E.badPool F} → ℚ
  have hR_V : Module.finrank ℚ V ≤ D0_of d * s := by
    have hfr : Module.finrank ℚ V = Fintype.card {v : U.Place // v ∈ E.badPool F} := by
      exact Module.finrank_pi ℚ
    rw [hfr, Fintype.card_coe]
    exact E.badPool_card F
  let zfun : E.Pt → V := fun P v => if v.1 ∈ Bfun P then (1 : ℚ) else 0
  let ℓfun : U.Place → (V →ₗ[ℚ] ℚ) := fun v =>
    if hv : v ∈ E.badPool F then
      { toFun := fun f => f ⟨v, hv⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    else 0
  have hH_pos : ∀ P ∈ P₀, 0 < Hfun P := by
    intro P _
    have hb := U.hParam_nonneg E.b
    have hq := U.hP2_nonneg (E.phi P)
    dsimp only [Hfun]
    linarith
  have hBC : ∀ P ∈ P₀, placeWeight (U.placeW F) (Bfun P) ≤ 1 * Hfun P := by
    intro P hP
    have hPgood : P ∈ E.goodIntegral := hP0_sub_good hP
    have hPF : E.coordField P = F := (Finset.mem_filter.mp hP).2
    have hcost := E.contact_cost P hPgood
    rw [hPF] at hcost
    have hsub : Bfun P ⊆ U.contactPlaces F (E.phi P) := Finset.sdiff_subset
    have hle : placeWeight (U.placeW F) (Bfun P) ≤
        placeWeight (U.placeW F) (U.contactPlaces F (E.phi P)) := by
      unfold placeWeight
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun v _ _ => U.placeW_nonneg F v)
    dsimp only [Hfun]
    linarith
  have hB_iff : ∀ P ∈ P₀, ∀ v : U.Place, v ∈ Bfun P ↔ ℓfun v (zfun P) ≠ 0 := by
    intro P hP v
    have hPnt : P ∈ PnotTors := hP0_sub_notTors hP
    have hPgood : P ∈ E.goodIntegral := (Finset.mem_sdiff.mp hPnt).1
    have hPnotT : P ∉ E.torsion23 := (Finset.mem_sdiff.mp hPnt).2
    have hPF : E.coordField P = F := (Finset.mem_filter.mp hP).2
    have hBsub : Bfun P ⊆ E.badPool F := by
      have hd_mem := E.prime_descent_mem P hPgood hPnotT
      rw [hPF] at hd_mem
      exact hd_mem
    constructor
    · intro hvB
      have hvPool : v ∈ E.badPool F := hBsub hvB
      simp [ℓfun, zfun, hvPool, hvB]
    · intro hne
      by_cases hvPool : v ∈ E.badPool F
      · simp only [ℓfun, hvPool, dite_true, LinearMap.coe_mk, AddHom.coe_mk, zfun] at hne
        by_contra hvNotB
        simp [hvNotB] at hne
      · simp [ℓfun, hvPool] at hne
  -- Invoke Lemma 2.3 (contact compression)
  obtain ⟨Pstar, hPstar_sub, hPstar_nonempty, hPstar_card, hPstar_weight⟩ :=
    @hComp E.Pt U.Place V ℚ _ _ _ _ _ _ _
      P₀ hP0_nonempty Hfun hH_pos (U.placeW F) (U.placeW_nonneg F)
      Bfun 1 hBC (D0_of d * s) hR_V zfun ℓfun hB_iff δ hδ0 hδ1
  have hPstar_sub_good : Pstar ⊆ E.goodIntegral := hPstar_sub.trans hP0_sub_good
  have ⟨P_wit, hP_wit⟩ := hPstar_nonempty
  have hF_deg : U.fieldDeg F ≤ D0_of d := by
    have hPF : E.coordField P_wit = F := (Finset.mem_filter.mp (hPstar_sub hP_wit)).2
    rw [← hPF]
    exact E.coordField_deg_le P_wit (hPstar_sub_good hP_wit)
  have hPstar_disj : Disjoint Pstar E.torsion23 := by
    rw [Finset.disjoint_left]
    intro P hP
    exact (Finset.mem_sdiff.mp (hP0_sub_notTors (hPstar_sub hP))).2
  refine ⟨F, Pstar, hPstar_sub_good, hPstar_disj, hPstar_nonempty, hF_deg, ?_, ?_, ?_⟩
  · intro P hP
    have hPF : E.coordField P = F := (Finset.mem_filter.mp (hPstar_sub hP)).2
    have heq := E.coordField_eq P (hPstar_sub_good hP)
    exact ⟨hPF, by rw [← heq, hPF]⟩
  · have hfac_nonneg : 0 ≤ (δ / 2) * (1 - δ) ^ (D0_of d * s) := by
      have h1d : 0 ≤ 1 - δ := by linarith
      positivity
    calc
      (δ / 2) * (1 - δ) ^ (D0_of d * s) *
          (((E.goodIntegral.card : ℝ) - 12) / (2 : ℝ) ^ (D0_of d).factorial)
          ≤ (δ / 2) * (1 - δ) ^ (D0_of d * s) * (P₀.card : ℝ) :=
            mul_le_mul_of_nonneg_left hP0_card_lb hfac_nonneg
      _ ≤ (Pstar.card : ℝ) := hPstar_card
  · intro n Ps hPs i₀
    have hPi0 : Ps i₀ ∈ Pstar := hPs i₀
    have hPi0_nt : Ps i₀ ∈ PnotTors := hP0_sub_notTors (hPstar_sub hPi0)
    have hPi0_good : Ps i₀ ∈ E.goodIntegral := (Finset.mem_sdiff.mp hPi0_nt).1
    have hPi0_notT : Ps i₀ ∉ E.torsion23 := (Finset.mem_sdiff.mp hPi0_nt).2
    have hPi0_F : E.coordField (Ps i₀) = F := (Finset.mem_filter.mp (hPstar_sub hPi0)).2
    have hram := E.ram_cusp_bound (Ps i₀) hPi0_good hPi0_notT
    rw [hPi0_F] at hram
    have hcomp_w := hPstar_weight (Ps i₀) hPi0
    -- Split places into `(ram ∪ cusp)` and `Pstar.biUnion Bfun`
    have hcov :
        ((U.cuspPlaces F E.b ∪
            Finset.univ.biUnion (fun i => U.contactPlaces F (E.phi (Ps i)))) \
          U.placesDiv6 F) ⊆
        (E.ramPlaces F ∪ U.cuspPlaces F E.b) ∪ Pstar.biUnion Bfun := by
      intro v hv
      simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ,
        true_and] at hv ⊢
      rcases hv with ⟨hcusp | ⟨i, hci⟩, hnot6⟩
      · exact Or.inl (Or.inr hcusp)
      · by_cases hrc : v ∈ E.ramPlaces F ∨ v ∈ U.cuspPlaces F E.b
        · exact Or.inl hrc
        · refine Or.inr ⟨Ps i, hPs i, ?_⟩
          simp only [Bfun, Finset.mem_sdiff, Finset.mem_union]
          refine ⟨hci, ?_⟩
          intro hbad
          rcases hbad with (hr | hc) | h6
          · exact hrc (Or.inl hr)
          · exact hrc (Or.inr hc)
          · exact hnot6 h6
    have hw_split :
        placeWeight (U.placeW F)
          (((U.cuspPlaces F E.b ∪
              Finset.univ.biUnion (fun i => U.contactPlaces F (E.phi (Ps i)))) \
            U.placesDiv6 F)) ≤
        placeWeight (U.placeW F) (E.ramPlaces F ∪ U.cuspPlaces F E.b) +
        placeWeight (U.placeW F) (Pstar.biUnion Bfun) := by
      unfold placeWeight
      calc
        ∑ v ∈ ((U.cuspPlaces F E.b ∪
              Finset.univ.biUnion (fun i => U.contactPlaces F (E.phi (Ps i)))) \
            U.placesDiv6 F), U.placeW F v
            ≤ ∑ v ∈ ((E.ramPlaces F ∪ U.cuspPlaces F E.b) ∪ Pstar.biUnion Bfun),
                U.placeW F v :=
              Finset.sum_le_sum_of_subset_of_nonneg hcov (fun v _ _ => U.placeW_nonneg F v)
        _ ≤ (∑ v ∈ (E.ramPlaces F ∪ U.cuspPlaces F E.b), U.placeW F v) +
            (∑ v ∈ Pstar.biUnion Bfun, U.placeW F v) := by
            have hiu := Finset.sum_union_inter
              (s₁ := E.ramPlaces F ∪ U.cuspPlaces F E.b) (s₂ := Pstar.biUnion Bfun)
              (f := U.placeW F)
            have hnonneg : 0 ≤ ∑ v ∈ (E.ramPlaces F ∪ U.cuspPlaces F E.b) ∩ Pstar.biUnion Bfun,
                U.placeW F v :=
              Finset.sum_nonneg (fun v _ => U.placeW_nonneg F v)
            linarith
    unfold C_ell_param
    dsimp only [Hfun] at hcomp_w
    have hmul : (2 * 1 / δ) = 2 / δ := by ring
    rw [hmul] at hcomp_w
    linarith

end SubexpSUnit.Proofs
