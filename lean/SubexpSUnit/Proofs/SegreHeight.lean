-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import SubexpSUnit.Defs.Core
import SubexpSUnit.Defs.Premises

/-!
# Exact Segre Height Additivity and Height-Presentation Cancellation

Pure Mathlib proofs of:
- `lem_2_2_segre_add_proved`: Exact Segre additivity for binary products and `k`-fold powers
  of basepoint-free global generating presentations.
- `lem_2_3_segre_cancel_proved`: Exact height-presentation cancellation `h_L - (1/k) h_A = (1/k) h_{s_H}`
  and its substitution into Premise `(V_A)`.
-/

namespace SubexpSUnit

open scoped BigOperators

namespace SegreAux

lemma finset_prod_le_prod {ι : Type*} (s : Finset ι) (u v : ι → ℝ)
    (hu : ∀ i ∈ s, 0 ≤ u i) (huv : ∀ i ∈ s, u i ≤ v i) :
    ∏ i ∈ s, u i ≤ ∏ i ∈ s, v i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hua : 0 ≤ u a := hu a (Finset.mem_insert_self a t)
    have huva : u a ≤ v a := huv a (Finset.mem_insert_self a t)
    have hprod_nn : 0 ≤ ∏ i ∈ t, u i :=
      Finset.prod_nonneg (fun i hi => hu i (Finset.mem_insert_of_mem hi))
    have hprod_le : ∏ i ∈ t, u i ≤ ∏ i ∈ t, v i :=
      ih (fun i hi => hu i (Finset.mem_insert_of_mem hi))
        (fun i hi => huv i (Finset.mem_insert_of_mem hi))
    exact mul_le_mul huva hprod_le hprod_nn (hua.trans huva)

lemma absVal_one_of_pos {ι K : Type*} [CommMonoidWithZero K]
    (L : LocalNormSystem ι K) (v : ι) (x : K) (hx : 0 < L.absVal v x) :
    L.absVal v 1 = 1 := by
  have h := L.absVal_mul v 1 x
  rw [one_mul] at h
  have hne : L.absVal v x ≠ 0 := ne_of_gt hx
  nlinarith

lemma absVal_finset_prod {ι K γ : Type*} [CommMonoidWithZero K]
    (L : LocalNormSystem ι K) (v : ι) (h1 : L.absVal v 1 = 1)
    (s : Finset γ) (f : γ → K) :
    L.absVal v (∏ j ∈ s, f j) = ∏ j ∈ s, L.absVal v (f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using h1
  | @insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, L.absVal_mul, ih]

lemma sup'_pos_of_basepointFree {ι K α : Type*} [CommMonoidWithZero K]
    [Fintype α] [Nonempty α] (L : LocalNormSystem ι K) (s : α → K)
    (hs : IsBasepointFree L s) {v : ι} (hv : v ∈ L.places) :
    0 < Finset.univ.sup' Finset.univ_nonempty (fun i => L.absVal v (s i)) := by
  rcases hs v hv with ⟨i, hi⟩
  exact lt_of_lt_of_le hi (Finset.le_sup' (fun j => L.absVal v (s j)) (Finset.mem_univ i))

lemma sup'_prod_mul_eq {α β : Type*} [Fintype α] [Nonempty α] [Fintype β] [Nonempty β]
    (f : α → ℝ) (g : β → ℝ) (hf : ∀ i, 0 ≤ f i) (hg : ∀ j, 0 ≤ g j) :
    Finset.univ.sup' Finset.univ_nonempty (fun p : α × β => f p.1 * g p.2) =
      Finset.univ.sup' Finset.univ_nonempty f * Finset.univ.sup' Finset.univ_nonempty g := by
  apply le_antisymm
  · refine Finset.sup'_le _ _ (fun p _ => ?_)
    have h1 : f p.1 ≤ Finset.univ.sup' Finset.univ_nonempty f :=
      Finset.le_sup' f (Finset.mem_univ p.1)
    have h2 : g p.2 ≤ Finset.univ.sup' Finset.univ_nonempty g :=
      Finset.le_sup' g (Finset.mem_univ p.2)
    exact mul_le_mul h1 h2 (hg p.2) ((hf p.1).trans h1)
  · rcases Finset.exists_mem_eq_sup' Finset.univ_nonempty f with ⟨i, _, hi⟩
    rcases Finset.exists_mem_eq_sup' Finset.univ_nonempty g with ⟨j, _, hj⟩
    rw [hi, hj]
    exact Finset.le_sup' (fun p : α × β => f p.1 * g p.2) (Finset.mem_univ (i, j))

lemma sup'_fin_prod_eq {α : Type*} [Fintype α] [Nonempty α] (k : ℕ)
    (f : α → ℝ) (hf : ∀ i, 0 ≤ f i) :
    Finset.univ.sup' Finset.univ_nonempty (fun g : Fin k → α => ∏ j : Fin k, f (g j)) =
      (Finset.univ.sup' Finset.univ_nonempty f) ^ k := by
  apply le_antisymm
  · refine Finset.sup'_le _ _ (fun g _ => ?_)
    calc ∏ j : Fin k, f (g j)
        ≤ ∏ _j : Fin k, Finset.univ.sup' Finset.univ_nonempty f :=
          finset_prod_le_prod Finset.univ _ _
            (fun j _ => hf (g j))
            (fun j _ => Finset.le_sup' f (Finset.mem_univ (g j)))
      _ = (Finset.univ.sup' Finset.univ_nonempty f) ^ k := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  · rcases Finset.exists_mem_eq_sup' Finset.univ_nonempty f with ⟨i, _, hi⟩
    rw [hi]
    have hconst : (f i) ^ k = ∏ _j : Fin k, f i := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [hconst]
    exact Finset.le_sup' (fun g : Fin k → α => ∏ j : Fin k, f (g j))
      (Finset.mem_univ (fun _ : Fin k => i))

lemma isBasepointFree_segrePow {ι K α : Type*} [CommMonoidWithZero K]
    [Fintype α] (L : LocalNormSystem ι K) (s : α → K)
    (hs : IsBasepointFree L s) (k : ℕ) :
    IsBasepointFree L (segrePow k s) := by
  intro v hv
  rcases hs v hv with ⟨i, hi⟩
  refine ⟨fun _ => i, ?_⟩
  have h1 : L.absVal v 1 = 1 := absVal_one_of_pos L v (s i) hi
  change 0 < L.absVal v (∏ _j : Fin k, s i)
  rw [absVal_finset_prod L v h1, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact pow_pos hi k

end SegreAux

/-- **Lemma 2.2: Exact Segre additivity** (binary product and `k`-fold Segre power). -/
theorem lem_2_2_segre_add_proved
    {ι K α β : Type*} [CommMonoidWithZero K]
    [Fintype α] [Nonempty α] [Fintype β] [Nonempty β]
    (L : LocalNormSystem ι K) (s₁ : α → K) (s₂ : β → K)
    (hs₁ : IsBasepointFree L s₁) (hs₂ : IsBasepointFree L s₂) (k : ℕ) :
    presentationHeight L (segreProd s₁ s₂) =
      presentationHeight L s₁ + presentationHeight L s₂ ∧
    presentationHeight L (segrePow k s₁) =
      (k : ℝ) * presentationHeight L s₁ := by
  constructor
  · unfold presentationHeight
    rw [← mul_add, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl (fun v hv => ?_)
    have hsup :
        Finset.univ.sup' Finset.univ_nonempty (fun p : α × β => L.absVal v (segreProd s₁ s₂ p)) =
          Finset.univ.sup' Finset.univ_nonempty (fun i => L.absVal v (s₁ i)) *
          Finset.univ.sup' Finset.univ_nonempty (fun j => L.absVal v (s₂ j)) := by
      have hfun : (fun p : α × β => L.absVal v (segreProd s₁ s₂ p)) =
          (fun p : α × β => L.absVal v (s₁ p.1) * L.absVal v (s₂ p.2)) := by
        funext p
        exact L.absVal_mul v (s₁ p.1) (s₂ p.2)
      rw [hfun]
      exact SegreAux.sup'_prod_mul_eq _ _ (fun i => L.absVal_nonneg v (s₁ i))
        (fun j => L.absVal_nonneg v (s₂ j))
    have hm1 : 0 < Finset.univ.sup' Finset.univ_nonempty (fun i => L.absVal v (s₁ i)) :=
      SegreAux.sup'_pos_of_basepointFree L s₁ hs₁ hv
    have hm2 : 0 < Finset.univ.sup' Finset.univ_nonempty (fun j => L.absVal v (s₂ j)) :=
      SegreAux.sup'_pos_of_basepointFree L s₂ hs₂ hv
    rw [hsup, Real.log_mul (ne_of_gt hm1) (ne_of_gt hm2), mul_add]
  · unfold presentationHeight
    have hsum :
        ∑ v ∈ L.places, L.localDeg v *
          Real.log (Finset.univ.sup' Finset.univ_nonempty (fun f : Fin k → α => L.absVal v (segrePow k s₁ f))) =
        (k : ℝ) * ∑ v ∈ L.places, L.localDeg v *
          Real.log (Finset.univ.sup' Finset.univ_nonempty (fun i => L.absVal v (s₁ i))) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun v hv => ?_)
      rcases hs₁ v hv with ⟨i₀, hi₀⟩
      have h1 : L.absVal v 1 = 1 := SegreAux.absVal_one_of_pos L v (s₁ i₀) hi₀
      have hfun : (fun f : Fin k → α => L.absVal v (segrePow k s₁ f)) =
          (fun f : Fin k → α => ∏ j : Fin k, L.absVal v (s₁ (f j))) := by
        funext f
        exact SegreAux.absVal_finset_prod L v h1 Finset.univ (fun j => s₁ (f j))
      rw [hfun, SegreAux.sup'_fin_prod_eq k _ (fun i => L.absVal_nonneg v (s₁ i)), Real.log_pow]
      ring
    rw [hsum]
    ring

/-- **Lemma 2.3: Exact height-presentation cancellation** and substitution into Premise `(V_A)`. -/
theorem lem_2_3_segre_cancel_proved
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
        rootDisc x + truncCount x + (V.C : ℝ)) := by
  have hk_ne : (k : ℝ) ≠ 0 := by
    have : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
    exact ne_of_gt this
  have hcancel : ∀ x : Pt,
      diffPresentationHeight (Lsys x) (sM x) (sN x) -
        (1 / (k : ℝ)) * diffPresentationHeight (Lsys x) (segrePow k (sM x))
          (segreProd (segrePow k (sN x)) (sH x)) =
      (1 / (k : ℝ)) * presentationHeight (Lsys x) (sH x) := by
    intro x
    unfold diffPresentationHeight
    have hMk := (lem_2_2_segre_add_proved (Lsys x) (sM x) (sN x) (hM x) (hN x) k).2
    have hNk := (lem_2_2_segre_add_proved (Lsys x) (sN x) (sH x) (hN x) (hH x) k).2
    have hNpow_bf := SegreAux.isBasepointFree_segrePow (Lsys x) (sN x) (hN x) k
    have hprod := (lem_2_2_segre_add_proved (Lsys x) (segrePow k (sN x)) (sH x) hNpow_bf (hH x) 1).1
    rw [hMk, hprod, hNk]
    field_simp [hk_ne]
    ring
  refine ⟨hcancel, ?_⟩
  intro x hnotZ hdeg
  have hv := V.vojta_bound x hnotZ hdeg
  have hcast : ((1 / (k : ℚ) : ℚ) : ℝ) = 1 / (k : ℝ) := by
    push_cast
    rfl
  rw [hcast] at hv
  linarith [hcancel x]

end SubexpSUnit
