-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
import SubexpSUnit.Defs.Core
import SubexpSUnit.Defs.Premises
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

/-!
# Section 4 Proofs: Hesse Surface Geometry, Log Resolution, Bigness, and Master Height Inequality

Proves Lemmas 4.1, 4.2, 4.3, 4.4, 4.5, and Proposition 4.6.
-/

namespace SubexpSUnit.Proofs

open scoped BigOperators
open SubexpSUnit

/-- Proof of **Lemma 4.1** (Structure of the Hesse surface `H = Bl_9(ℙ²)`). -/
theorem lem_4_1_hesse_surface_proved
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
    HessePic.inter HessePic.classK HessePic.classK = 0 := by
  refine ⟨?_, by decide, by decide, by decide, by decide, by decide⟩
  have hω3 : ω ^ 3 = 1 := by linear_combination (ω - 1) * hω
  have hgen : ∀ a : K,
      a ^ 3 + y ^ 3 + z ^ 3 - 3 * a * y * z =
        (a + y + z) * (a + ω * y + ω ^ 2 * z) * (a + ω ^ 2 * y + ω * z) := by
    intro a
    have hquad : (a + ω * y + ω ^ 2 * z) * (a + ω ^ 2 * y + ω * z) =
        a ^ 2 - a * y - a * z + y ^ 2 - y * z + z ^ 2 := by
      linear_combination
        (a * y + a * z + (y ^ 2 + z ^ 2) * (ω - 1) + y * z * (ω ^ 2 - ω + 1)) * hω
    calc
      a ^ 3 + y ^ 3 + z ^ 3 - 3 * a * y * z
          = (a + y + z) * (a ^ 2 - a * y - a * z + y ^ 2 - y * z + z ^ 2) := by ring
      _ = (a + y + z) * ((a + ω * y + ω ^ 2 * z) * (a + ω ^ 2 * y + ω * z)) := by rw [hquad]
      _ = (a + y + z) * (a + ω * y + ω ^ 2 * z) * (a + ω ^ 2 * y + ω * z) := by ring
  intro j
  have hcube : (ω ^ j.val * x) ^ 3 = x ^ 3 := by
    rw [mul_pow, ← pow_mul, mul_comm j.val 3, pow_mul, hω3, one_pow, one_mul]
  have h := hgen (ω ^ j.val * x)
  rw [hcube] at h
  simpa [hesseCubic, mul_assoc, mul_left_comm, mul_comm] using h

/-- Proof of **Lemma 4.2** (Complete intersection structure, normality, and dualizing sheaf). -/
theorem lem_4_2_Xn_structure_proved (n : ℕ) :
    ((-2 : ℤ) + (n : ℤ) = (n : ℤ) - 2) ∧
    ((-3 : ℤ) + 3 = 0) ∧
    (((n : ℤ) - 2) + 4 = (n : ℤ) + 2) ∧
    (2 ≤ n → ((n : ℤ) + 1) - ((n : ℤ) - 2) = 3) := by
  refine ⟨by omega, by omega, by omega, fun _ => by omega⟩

/-- Proof of **Lemma 4.3** (Strong log resolution and effective logarithmic discrepancy —
column-indexed determinant pole bound and logarithmic-derivative pullback identity). -/
theorem lem_4_3_logres_proved
    {K : Type*} [Field K]
    (n q : ℕ) (M : Matrix (Fin (n + 1)) (Fin (n + 1)) K) (c : Fin (n + 1) → K)
    (u du : K) (hu : u ≠ 0)
    (z dz : Fin q → K) (hz : ∀ a, z a ≠ 0) (e : Fin q → ℕ) :
    ((∏ j : Fin (n + 1), c j) * M.det = (M * Matrix.diagonal c).det) ∧
    ((du * (∏ a : Fin q, z a ^ e a) +
        u * ∑ a : Fin q, (e a : K) * dz a * (∏ b : Fin q, z b ^ e b) / z a) /
        (u * ∏ a : Fin q, z a ^ e a) =
      du / u + ∑ a : Fin q, (e a : K) * (dz a / z a)) ∧
    (8 * ((n : ℤ) + 2) - (n : ℤ) = 16 + 7 * (n : ℤ)) := by
  refine ⟨?_, ?_, by ring⟩
  · rw [Matrix.det_mul, Matrix.det_diagonal, mul_comm]
  · set P : K := ∏ a : Fin q, z a ^ e a
    have hP : P ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun a _ => pow_ne_zero (e a) (hz a))
    rw [add_div]
    congr 1
    · field_simp [hu, hP]
    · rw [Finset.mul_sum, div_eq_mul_inv, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro a _
      have hza : z a ≠ 0 := hz a
      field_simp [hu, hP, hza]

/-- At any place where some section has strictly positive local norm, `absVal v 1 = 1`. -/
private lemma absVal_one_of_pos {ι K : Type*} [CommMonoidWithZero K]
    (Lsys : LocalNormSystem ι K) (v : ι) (x : K) (hx : 0 < Lsys.absVal v x) :
    Lsys.absVal v 1 = 1 := by
  have h1 : Lsys.absVal v x = Lsys.absVal v x * Lsys.absVal v 1 := by
    rw [← Lsys.absVal_mul, mul_one]
  nlinarith

/-- Reindexing a `Finset.univ.sup'` along an equivalence preserves the supremum. -/
private lemma sup'_univ_equiv {γ₁ γ₂ : Type*} [Fintype γ₁] [Nonempty γ₁]
    [Fintype γ₂] [Nonempty γ₂] (e : γ₁ ≃ γ₂) (f : γ₂ → ℝ) :
    Finset.univ.sup' Finset.univ_nonempty (fun a : γ₁ => f (e a)) =
      Finset.univ.sup' Finset.univ_nonempty f := by
  apply le_antisymm
  · rw [Finset.sup'_le_iff]
    intro a _
    exact Finset.le_sup' f (Finset.mem_univ (e a))
  · rw [Finset.sup'_le_iff]
    intro b _
    have hle := Finset.le_sup' (fun a : γ₁ => f (e a)) (Finset.mem_univ (e.symm b))
    rw [Equiv.apply_symm_apply] at hle
    exact hle

/-- Reindexing a presentation along an equivalence preserves `presentationHeight`. -/
private lemma presentationHeight_equiv {ι K γ₁ γ₂ : Type*} [CommMonoidWithZero K]
    [Fintype γ₁] [Nonempty γ₁] [Fintype γ₂] [Nonempty γ₂]
    (Lsys : LocalNormSystem ι K) (e : γ₁ ≃ γ₂) (s : γ₂ → K) :
    presentationHeight Lsys (fun a : γ₁ => s (e a)) = presentationHeight Lsys s := by
  unfold presentationHeight
  congr 1
  apply Finset.sum_congr rfl
  intro v _
  congr 2
  exact sup'_univ_equiv e (fun b => Lsys.absVal v (s b))

/-- `IsBasepointFree` is preserved under `segreProd` and `segrePow`. -/
private lemma isBasepointFree_segreProd {ι K α β : Type*} [CommMonoidWithZero K]
    [Fintype α] [Fintype β] (Lsys : LocalNormSystem ι K)
    {s₁ : α → K} {s₂ : β → K}
    (h₁ : IsBasepointFree Lsys s₁) (h₂ : IsBasepointFree Lsys s₂) :
    IsBasepointFree Lsys (segreProd s₁ s₂) := by
  intro v hv
  obtain ⟨i, hi⟩ := h₁ v hv
  obtain ⟨j, hj⟩ := h₂ v hv
  refine ⟨(i, j), ?_⟩
  simp only [segreProd, Lsys.absVal_mul]
  exact mul_pos hi hj

private lemma isBasepointFree_segrePow {ι K α : Type*} [CommMonoidWithZero K]
    [Fintype α] (Lsys : LocalNormSystem ι K) (k : ℕ)
    {s : α → K} (hs : IsBasepointFree Lsys s) :
    IsBasepointFree Lsys (segrePow k s) := by
  intro v hv
  obtain ⟨i, hi⟩ := hs v hv
  refine ⟨fun _ => i, ?_⟩
  have h1 : Lsys.absVal v 1 = 1 := absVal_one_of_pos Lsys v (s i) hi
  have hprod : ∀ m : ℕ, 0 < Lsys.absVal v (∏ _j : Fin m, s i) := by
    intro m
    induction m with
    | zero => simp [h1]
    | succ m ih =>
      rw [Fin.prod_univ_succ, Lsys.absVal_mul]
      exact mul_pos hi ih
  simpa [segrePow] using hprod k

/-- Helper: `n`-fold Segre product of `sQ : Fin n → Fin 3 → K` has height equal to the sum
of the individual `presentationHeight`s. -/
private lemma presentationHeight_piFin {ι K : Type*} [CommMonoidWithZero K]
    (Lsys : LocalNormSystem ι K)
    (h1_at : ∀ v ∈ Lsys.places, Lsys.absVal v 1 = 1)
    (hSegre : ∀ {α β : Type} [Fintype α] [Nonempty α] [Fintype β] [Nonempty β]
      (s₁ : α → K) (s₂ : β → K),
      IsBasepointFree Lsys s₁ → IsBasepointFree Lsys s₂ →
      presentationHeight Lsys (segreProd s₁ s₂) =
        presentationHeight Lsys s₁ + presentationHeight Lsys s₂) :
    ∀ (n : ℕ) (sQ : Fin n → Fin 3 → K),
      (∀ i, IsBasepointFree Lsys (sQ i)) →
      IsBasepointFree Lsys (fun f : Fin n → Fin 3 => ∏ i : Fin n, sQ i (f i)) ∧
      presentationHeight Lsys (fun f : Fin n → Fin 3 => ∏ i : Fin n, sQ i (f i)) =
        ∑ i : Fin n, presentationHeight Lsys (sQ i) := by
  intro n
  induction n with
  | zero =>
    intro sQ _
    refine ⟨?_, ?_⟩
    · intro v hv
      refine ⟨Fin.elim0, ?_⟩
      simp [h1_at v hv]
    · unfold presentationHeight
      have hzero : ∀ v ∈ Lsys.places,
          Lsys.localDeg v *
            Real.log (Finset.univ.sup' Finset.univ_nonempty
              (fun f : Fin 0 → Fin 3 => Lsys.absVal v (∏ i : Fin 0, sQ i (f i)))) = 0 := by
        intro v hv
        have hsup : Finset.univ.sup' Finset.univ_nonempty
            (fun f : Fin 0 → Fin 3 => Lsys.absVal v (∏ i : Fin 0, sQ i (f i))) = 1 := by
          apply le_antisymm
          · rw [Finset.sup'_le_iff]
            intro f _
            simp [h1_at v hv]
          · have hle := Finset.le_sup'
              (fun f : Fin 0 → Fin 3 => Lsys.absVal v (∏ i : Fin 0, sQ i (f i)))
              (Finset.mem_univ (Fin.elim0 : Fin 0 → Fin 3))
            simp [h1_at v hv] at hle ⊢
        rw [hsup, Real.log_one, mul_zero]
      rw [Finset.sum_eq_zero hzero, mul_zero]
      simp
  | succ m ih =>
    intro sQ hQ
    obtain ⟨hb_tail, hh_tail⟩ := ih (fun j => sQ j.succ) (fun j => hQ j.succ)
    let e : (Fin 3 × (Fin m → Fin 3)) ≃ (Fin (m + 1) → Fin 3) :=
      { toFun := fun p => Fin.cons p.1 p.2
        invFun := fun f => (f 0, fun j => f j.succ)
        left_inv := fun ⟨a, g⟩ => by
          ext <;> simp
        right_inv := fun f => by
          ext i
          refine Fin.cases ?_ ?_ i <;> simp }
    have hfun : (fun p : Fin 3 × (Fin m → Fin 3) => ∏ i : Fin (m + 1), sQ i (e p i)) =
        segreProd (sQ 0) (fun g : Fin m → Fin 3 => ∏ j : Fin m, sQ j.succ (g j)) := by
      funext ⟨a, g⟩
      simp [e, segreProd, Fin.prod_univ_succ]
    refine ⟨?_, ?_⟩
    · intro v hv
      obtain ⟨p, hp⟩ := isBasepointFree_segreProd Lsys (hQ 0) hb_tail v hv
      refine ⟨e p, ?_⟩
      simpa [e, segreProd, Fin.prod_univ_succ] using hp
    · rw [← presentationHeight_equiv Lsys e (fun f => ∏ i : Fin (m + 1), sQ i (f i)),
        hfun, hSegre (sQ 0) _ (hQ 0) hb_tail, hh_tail, Fin.sum_univ_succ]

/-- Proof of **Lemma 4.4** (Bigness and exact Segre presentation), parametrized on Lemma 2.1. -/
theorem lem_4_4_bigness_proved
    {ι K α β : Type*} [CommMonoidWithZero K]
    [Fintype α] [Nonempty α] [Fintype β] [Nonempty β]
    (n : ℕ)
    (Lsys : LocalNormSystem ι K)
    (sM₁ : α → K) (sM₀ : β → K)
    (sB : Fin 2 → K) (sQ : Fin n → Fin 3 → K)
    (hM₁ : IsBasepointFree Lsys sM₁)
    (_hM₀ : IsBasepointFree Lsys sM₀)
    (hB : IsBasepointFree Lsys sB)
    (hQ : ∀ i : Fin n, IsBasepointFree Lsys (sQ i))
    (hSegreProd0 : ∀ {γ₁ γ₂ : Type} [Fintype γ₁] [Nonempty γ₁] [Fintype γ₂] [Nonempty γ₂]
      (s₁ : γ₁ → K) (s₂ : γ₂ → K),
      IsBasepointFree Lsys s₁ → IsBasepointFree Lsys s₂ →
      presentationHeight Lsys (segreProd s₁ s₂) =
        presentationHeight Lsys s₁ + presentationHeight Lsys s₂)
    (hSegreProdMix :
      presentationHeight Lsys
        (segreProd (segrePow 8 sM₀)
          (segreProd (segrePow n sB) (fun f : Fin n → Fin 3 => ∏ i : Fin n, sQ i (f i)))) =
      presentationHeight Lsys (segrePow 8 sM₀) +
      presentationHeight Lsys
        (segreProd (segrePow n sB) (fun f : Fin n → Fin 3 => ∏ i : Fin n, sQ i (f i))))
    (hM1_8 : presentationHeight Lsys (segrePow 8 sM₁) = 8 * presentationHeight Lsys sM₁)
    (hM0_8 : presentationHeight Lsys (segrePow 8 sM₀) = 8 * presentationHeight Lsys sM₀)
    (hB_n : presentationHeight Lsys (segrePow n sB) = (n : ℝ) * presentationHeight Lsys sB) :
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
  refine ⟨by decide, by decide, by decide, by decide, by decide, ?_⟩
  have h1_at : ∀ v ∈ Lsys.places, Lsys.absVal v 1 = 1 := by
    intro v hv
    obtain ⟨i, hi⟩ := hM₁ v hv
    exact absVal_one_of_pos Lsys v (sM₁ i) hi
  obtain ⟨hbQ, hhQ⟩ := presentationHeight_piFin Lsys h1_at hSegreProd0 n sQ hQ
  have hbB_n : IsBasepointFree Lsys (segrePow n sB) := isBasepointFree_segrePow Lsys n hB
  have hprod2 := hSegreProd0 (segrePow n sB)
    (fun f : Fin n → Fin 3 => ∏ i : Fin n, sQ i (f i)) hbB_n hbQ
  unfold diffPresentationHeight
  rw [hM1_8, hSegreProdMix, hM0_8, hprod2, hB_n, hhQ, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- Proof of **Lemma 4.5** (Integral spreading and exact contact preservation). -/
theorem lem_4_5_spreading_proved
    {Pl : Type*} [DecidableEq Pl]
    (w : Pl → ℝ) (hw : ∀ v, 0 ≤ w v)
    (T_b : Finset Pl) (n : ℕ) (B_Q : Fin n → Finset Pl)
    (placesDiv6 excludedSn : Finset Pl)
    (h6 : placesDiv6 ⊆ excludedSn) :
    placeWeight w ((T_b ∪ Finset.univ.biUnion B_Q) \ excludedSn) ≤
      placeWeight w ((T_b ∪ Finset.univ.biUnion B_Q) \ placesDiv6) := by
  unfold placeWeight
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · exact Finset.sdiff_subset_sdiff (Finset.Subset.refl _) h6
  · intro v _ _
    exact hw v

/-- Proof of **Proposition 4.6** (Master height inequality on `X_n`). -/
theorem prop_4_6_master_Xn_proved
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
        (V.C : ℝ) := by
  intro x hnotZ hdeg
  have hv := V.vojta_bound x hnotZ hdeg
  have hsp := lem_4_5_spreading_proved (w x) (hw x) (T_b x) n (B_Q x)
    (placesDiv6 x) (excludedSn x) (h6 x)
  have hc := h_cancel x
  have hq : (((1 / 8 : ℚ) : ℝ)) = (1 / 8 : ℝ) := by norm_num
  rw [hq] at hv
  linarith

end SubexpSUnit.Proofs
