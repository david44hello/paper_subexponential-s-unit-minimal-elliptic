-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Int.Interval
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.PolynomialGaloisGroup
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import SubexpSUnit.Defs.Core
import SubexpSUnit.Defs.Premises

/-!
# Contact Compression, Coordinate-Field Discriminant, Subfield Count, and Effective Northcott

Pure Mathlib proofs of the Section 2 combinatorial and arithmetic lemmas (following Remark 2.1):
- `lem_2_4_compression_proved`: Rank-based contact compression and `(1 - δ)^{-R} ≤ exp(2 δ R)`.
- `lem_2_5_hadamard_proved`: Degree-`< d_F` monomial span and logarithmic discriminant inequality.
- `lem_2_6_subfields_proved`: Finiteness and subfield count `Nat.card (IntermediateField ℚ F) ≤ 2^{D!}`.
- `lem_2_7_northcott_proved`: Effective Northcott counts on `ℙ¹` and `ℙ²` from `MahlerMeasureInput`.
-/

namespace SubexpSUnit

open scoped BigOperators
open Finset

namespace CompressionAux

lemma mem_biUnion_iff {α β : Type*} [DecidableEq β] {B : α → Finset β} {Q : Finset α} {v : β} :
    v ∈ Q.biUnion B ↔ ∃ p ∈ Q, v ∈ B p :=
  Finset.mem_biUnion

lemma map_eq_zero_on_span {α V W : Type*}
    [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]
    (z : α → V) (f : V →ₗ[ℚ] W) (Q : Finset α)
    (h0 : ∀ p ∈ Q, f (z p) = 0) {x : V}
    (hx : x ∈ Submodule.span ℚ (z '' (Q : Set α))) : f x = 0 := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨p, hp, rfl⟩
    exact h0 p hp
  · simp
  · intro x y _ _ hx hy
    rw [map_add, hx, hy, add_zero]
  · intro c x _ hx
    rw [map_smul, hx, smul_zero]

lemma rare_contact_pruning {α β V W : Type*} [DecidableEq α] [DecidableEq β]
    [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
    [AddCommGroup W] [Module ℚ W]
    (B : α → Finset β) (z : α → V) (ℓ : β → (V →ₗ[ℚ] W))
    (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) :
    ∀ (d : ℕ) (Q : Finset α),
      Q.Nonempty →
      (∀ p ∈ Q, ∀ v : β, v ∈ B p ↔ ℓ v (z p) ≠ 0) →
      Module.finrank ℚ (Submodule.span ℚ (z '' (Q : Set α))) ≤ d →
      ∃ Mset : Finset α, Mset ⊆ Q ∧ Mset.Nonempty ∧
        (1 - δ) ^ d * (Q.card : ℝ) ≤ (Mset.card : ℝ) ∧
        ∀ v ∈ Mset.biUnion B,
          δ * (Mset.card : ℝ) ≤ ((Mset.filter (fun p => v ∈ B p)).card : ℝ) := by
  classical
  intro d
  induction d with
  | zero =>
    intro Q hQ hBiff hdim
    refine ⟨Q, Subset.rfl, hQ, by simp, ?_⟩
    intro v hv
    exfalso
    rcases mem_biUnion_iff.mp hv with ⟨p, hp, hvp⟩
    have hbot : Submodule.span ℚ (z '' (Q : Set α)) = ⊥ :=
      Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero hdim)
    have hmem : z p ∈ Submodule.span ℚ (z '' (Q : Set α)) :=
      Submodule.subset_span ⟨p, hp, rfl⟩
    rw [hbot, Submodule.mem_bot] at hmem
    have hne : ℓ v (z p) ≠ 0 := (hBiff p hp v).mp hvp
    rw [hmem, map_zero] at hne
    exact hne rfl
  | succ d ih =>
    intro Q hQ hBiff hdim
    by_cases hdense : ∀ v ∈ Q.biUnion B,
        δ * (Q.card : ℝ) ≤ ((Q.filter (fun p => v ∈ B p)).card : ℝ)
    · refine ⟨Q, Subset.rfl, hQ, ?_, hdense⟩
      have h1 : (1 - δ) ^ (d + 1) ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
      nlinarith [Nat.cast_nonneg (α := ℝ) Q.card]
    · push Not at hdense
      rcases hdense with ⟨v, hv, hlt⟩
      let Q1 : Finset α := Q.filter (fun p => v ∉ B p)
      let Qbad : Finset α := Q.filter (fun p => v ∈ B p)
      have hcard_add : Q1.card + Qbad.card = Q.card := by
        simpa [Q1, Qbad, add_comm] using
          Finset.card_filter_add_card_filter_not (s := Q) (p := fun p => v ∈ B p)
      have hcard_Q1_gt : (1 - δ) * (Q.card : ℝ) < (Q1.card : ℝ) := by
        have hcast : (Q1.card : ℝ) + (Qbad.card : ℝ) = (Q.card : ℝ) := by
          exact_mod_cast hcard_add
        linarith
      have hQcard_pos : (0 : ℝ) < (Q.card : ℝ) := Nat.cast_pos.mpr hQ.card_pos
      have hQ1_pos : (0 : ℝ) < (Q1.card : ℝ) := by nlinarith
      have hQ1_ne : Q1.Nonempty := Finset.card_pos.mp (Nat.cast_pos.mp hQ1_pos)
      have hQ1_sub : Q1 ⊆ Q := Finset.filter_subset _ _
      have hspan_le : Submodule.span ℚ (z '' (Q1 : Set α)) ≤
          Submodule.span ℚ (z '' (Q : Set α)) :=
        Submodule.span_mono (Set.image_mono (by exact_mod_cast hQ1_sub))
      rcases mem_biUnion_iff.mp hv with ⟨pstar, hpstar_mem, hvpstar⟩
      have hpstar_ne : ℓ v (z pstar) ≠ 0 := (hBiff pstar hpstar_mem v).mp hvpstar
      have hpstar_not_in : z pstar ∉ Submodule.span ℚ (z '' (Q1 : Set α)) := by
        intro hmem
        have hzero : ℓ v (z pstar) = 0 := map_eq_zero_on_span z (ℓ v) Q1 (fun p hp1 => by
          have hpQ : p ∈ Q := hQ1_sub hp1
          have hnot : v ∉ B p := (Finset.mem_filter.mp hp1).2
          by_contra hne
          exact hnot ((hBiff p hpQ v).mpr hne)) hmem
        exact hpstar_ne hzero
      have hdim_lt : Module.finrank ℚ (Submodule.span ℚ (z '' (Q1 : Set α))) <
          Module.finrank ℚ (Submodule.span ℚ (z '' (Q : Set α))) := by
        let S_all := Submodule.span ℚ (z '' (Q : Set α))
        let S_1 := Submodule.span ℚ (z '' (Q1 : Set α))
        have hne_top : S_1.comap S_all.subtype ≠ ⊤ := by
          intro htop
          have hmem : (⟨z pstar, Submodule.subset_span ⟨pstar, hpstar_mem, rfl⟩⟩ : S_all) ∈
              S_1.comap S_all.subtype := by
            rw [htop]
            trivial
          exact hpstar_not_in hmem
        have heq_rank : Module.finrank ℚ (S_1.comap S_all.subtype) = Module.finrank ℚ S_1 :=
          (Submodule.comapSubtypeEquivOfLe hspan_le).finrank_eq
        rw [← heq_rank]
        exact Submodule.finrank_lt hne_top
      have hdim_Q1 : Module.finrank ℚ (Submodule.span ℚ (z '' (Q1 : Set α))) ≤ d := by
        omega
      rcases ih Q1 hQ1_ne (fun p hp => hBiff p (hQ1_sub hp)) hdim_Q1 with
        ⟨Mset, hMQ1, hMne, hMcard, hMdense⟩
      refine ⟨Mset, hMQ1.trans hQ1_sub, hMne, ?_, hMdense⟩
      have hpow_nn : 0 ≤ (1 - δ) ^ d := pow_nonneg (by linarith) d
      calc (1 - δ) ^ (d + 1) * (Q.card : ℝ)
          = (1 - δ) ^ d * ((1 - δ) * (Q.card : ℝ)) := by ring
        _ ≤ (1 - δ) ^ d * (Q1.card : ℝ) :=
            mul_le_mul_of_nonneg_left (le_of_lt hcard_Q1_gt) hpow_nn
        _ ≤ (Mset.card : ℝ) := hMcard

lemma exp_le_three_pow_ceil (t : ℝ) :
    Real.exp t ≤ (3 : ℝ) ^ (Nat.ceil t) := by
  have h1 : t ≤ (Nat.ceil t : ℝ) := Nat.le_ceil t
  have hexp1 : Real.exp 1 ≤ 3 := by
    have hlt := Real.exp_one_lt_d9
    linarith
  calc Real.exp t
      ≤ Real.exp (Nat.ceil t : ℝ) := Real.exp_le_exp.mpr h1
    _ = Real.exp ((Nat.ceil t : ℕ) * (1 : ℝ)) := by rw [mul_one]
    _ = (Real.exp 1) ^ (Nat.ceil t) := by rw [Real.exp_nat_mul]
    _ ≤ (3 : ℝ) ^ (Nat.ceil t) := pow_le_pow_left₀ (le_of_lt (Real.exp_pos 1)) hexp1 _

end CompressionAux

/-- **Lemma 2.4: Rank-based contact compression** and `(1 - δ)^{-R} ≤ exp(2 δ R)`. -/
theorem lem_2_4_compression_proved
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
    ((1 - δ) ^ R)⁻¹ ≤ Real.exp (2 * δ * (R : ℝ)) := by
  classical
  have hC_nn : 0 ≤ C := by
    rcases hP with ⟨p0, hp0⟩
    have hw0 : 0 ≤ placeWeight w (B p0) := Finset.sum_nonneg (fun v _ => hw v)
    have hH0 : 0 < H p0 := hH p0 hp0
    have hle : 0 ≤ C * H p0 := hw0.trans (hBC p0 hp0)
    exact nonneg_of_mul_nonneg_left hle hH0
  have hspan_le : Module.finrank ℚ (Submodule.span ℚ (z '' (P : Set α))) ≤ R :=
    (Submodule.finrank_le _).trans hR
  constructor
  · rcases CompressionAux.rare_contact_pruning B z ℓ δ hδ0 hδ1 R P hP hB_iff hspan_le with
      ⟨Q, hQP, hQne, hQcard, hQdense⟩
    set m : ℕ := Q.card with hm_def
    have hm_pos : 0 < m := hQne.card_pos
    have hm_real_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
    let e0 : Fin m ≃ Q := (Q.equivFin).symm
    let f : Fin m → ℝ := fun i => H (e0 i).1
    let σ : Equiv.Perm (Fin m) := Tuple.sort f
    let g : Fin m ≃ Q := σ.trans e0
    have hg_mono : Monotone (fun i : Fin m => H (g i).1) := Tuple.monotone_sort f
    let r : ℕ := Nat.floor ((δ / 2) * (m : ℝ))
    have hr_le_real : (r : ℝ) ≤ (δ / 2) * (m : ℝ) := Nat.floor_le (by positivity)
    have hr_lt_real : (r : ℝ) < (m : ℝ) := by
      have : (δ / 2) * (m : ℝ) < (m : ℝ) := by nlinarith
      linarith
    have hr_lt : r < m := Nat.cast_lt.mp hr_lt_real
    let k0 : ℕ := m - 1 - r
    have hk0_lt : k0 < m := by omega
    let idx_le : Finset (Fin m) := Finset.univ.filter (fun i : Fin m => i.1 ≤ k0)
    let idx_ge : Finset (Fin m) := Finset.univ.filter (fun i : Fin m => k0 ≤ i.1)
    let idx_gt : Finset (Fin m) := Finset.univ.filter (fun i : Fin m => k0 < i.1)
    let Q_le : Finset α := idx_le.image (fun i => (g i).1)
    let Pstar : Finset α := idx_ge.image (fun i => (g i).1)
    have hinj : Function.Injective (fun i : Fin m => (g i).1) :=
      Subtype.val_injective.comp g.injective
    have hQ_le_sub : Q_le ⊆ Q := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
      exact (g i).2
    have hPstar_sub_Q : Pstar ⊆ Q := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
      exact (g i).2
    have hPstar_sub : Pstar ⊆ P := hPstar_sub_Q.trans hQP
    have hk0_mem_ge : (⟨k0, hk0_lt⟩ : Fin m) ∈ idx_ge := by simp [idx_ge]
    have hPstar_ne : Pstar.Nonempty := ⟨(g ⟨k0, hk0_lt⟩).1, Finset.mem_image_of_mem _ hk0_mem_ge⟩
    have hcard_idx_ge : idx_ge.card = r + 1 := by
      have hbij : idx_ge.card = (Finset.Ico k0 m).card := by
        refine Finset.card_bij (fun i _ => i.1) ?_ ?_ ?_
        · intro i hi
          simp only [idx_ge, Finset.mem_filter, Finset.mem_univ, true_and] at hi
          exact Finset.mem_Ico.mpr ⟨hi, i.2⟩
        · intro i₁ _ i₂ _ h; exact Fin.ext h
        · intro a ha
          rcases Finset.mem_Ico.mp ha with ⟨h1, h2⟩
          exact ⟨⟨a, h2⟩, by simp [idx_ge, h1], rfl⟩
      rw [hbij, Nat.card_Ico]; omega
    have hcard_idx_gt : idx_gt.card = r := by
      have hbij : idx_gt.card = (Finset.Ico (k0 + 1) m).card := by
        refine Finset.card_bij (fun i _ => i.1) ?_ ?_ ?_
        · intro i hi
          simp only [idx_gt, Finset.mem_filter, Finset.mem_univ, true_and] at hi
          exact Finset.mem_Ico.mpr ⟨hi, i.2⟩
        · intro i₁ _ i₂ _ h; exact Fin.ext h
        · intro a ha
          rcases Finset.mem_Ico.mp ha with ⟨h1, h2⟩
          exact ⟨⟨a, h2⟩, by simp [idx_gt]; omega, rfl⟩
      rw [hbij, Nat.card_Ico]; omega
    have hPstar_card : Pstar.card = r + 1 := by
      rw [Finset.card_image_of_injective _ hinj, hcard_idx_ge]
    have hPstar_card_lb : (δ / 2) * (1 - δ) ^ R * (P.card : ℝ) ≤ (Pstar.card : ℝ) := by
      have hfloor_lt : (δ / 2) * (m : ℝ) < (r : ℝ) + 1 := Nat.lt_floor_add_one _
      have hPstar_ge_Q : (δ / 2) * (m : ℝ) ≤ (Pstar.card : ℝ) := by
        rw [hPstar_card]; push_cast; exact le_of_lt hfloor_lt
      calc (δ / 2) * (1 - δ) ^ R * (P.card : ℝ)
          = (δ / 2) * ((1 - δ) ^ R * (P.card : ℝ)) := by ring
        _ ≤ (δ / 2) * (m : ℝ) := mul_le_mul_of_nonneg_left hQcard (by positivity)
        _ ≤ (Pstar.card : ℝ) := hPstar_ge_Q
    have hQ_eq_image : Q = Finset.univ.image (fun i : Fin m => (g i).1) := by
      ext x
      constructor
      · intro hx; exact Finset.mem_image.mpr ⟨g.symm ⟨x, hx⟩, Finset.mem_univ _, by simp⟩
      · intro hx; rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩; exact (g i).2
    have hQ_sdiff_eq : Q \ Q_le = idx_gt.image (fun i : Fin m => (g i).1) := by
      ext x
      simp only [Finset.mem_sdiff, hQ_eq_image, Q_le, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨i, rfl⟩, hnot⟩
        refine ⟨i, ?_, rfl⟩
        simp only [idx_gt, Finset.mem_filter, Finset.mem_univ, true_and]
        by_contra hle; push Not at hle
        exact hnot ⟨i, by simp [idx_le, hle], rfl⟩
      · rintro ⟨i, hi, rfl⟩
        refine ⟨⟨i, rfl⟩, ?_⟩
        rintro ⟨j, hj, hij⟩
        have hji : j = i := hinj hij
        subst hji
        simp only [idx_gt, idx_le, Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
        omega
    have hQ_sdiff_card : (Q \ Q_le).card = r := by
      rw [hQ_sdiff_eq, Finset.card_image_of_injective _ hinj, hcard_idx_gt]
    have hfreq_Q_le : ∀ v ∈ Pstar.biUnion B,
        (δ / 2) * (m : ℝ) ≤ ((Q_le.filter (fun p => v ∈ B p)).card : ℝ) := by
      intro v hv
      have hvQ : v ∈ Q.biUnion B := Finset.biUnion_subset_biUnion_of_subset_left B hPstar_sub_Q hv
      have h1 := hQdense v hvQ
      have hsub : Q.filter (fun p => v ∈ B p) ⊆
          Q_le.filter (fun p => v ∈ B p) ∪ (Q \ Q_le) := by
        intro p hpmem
        rcases Finset.mem_filter.mp hpmem with ⟨hpQ, hpv⟩
        by_cases hple : p ∈ Q_le
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hple, hpv⟩)
        · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hpQ, hple⟩)
      have hcard_le : (Q.filter (fun p => v ∈ B p)).card ≤
          (Q_le.filter (fun p => v ∈ B p)).card + (Q \ Q_le).card :=
        (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      have hcard_le_real : ((Q.filter (fun p => v ∈ B p)).card : ℝ) ≤
          ((Q_le.filter (fun p => v ∈ B p)).card : ℝ) + (r : ℝ) := by
        rw [← hQ_sdiff_card]; exact_mod_cast hcard_le
      linarith
    let pk : α := (g ⟨k0, hk0_lt⟩).1
    have hpk_H_pos : 0 < H pk := hH pk (hPstar_sub (Finset.mem_image_of_mem _ hk0_mem_ge))
    have hH_le_pk : ∀ p ∈ Q_le, H p ≤ H pk := by
      intro p hpmem
      rcases Finset.mem_image.mp hpmem with ⟨i, hi, rfl⟩
      simp only [idx_le, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact hg_mono (show i ≤ ⟨k0, hk0_lt⟩ from hi)
    have hpk_le_Pstar : ∀ p ∈ Pstar, H pk ≤ H p := by
      intro p hpmem
      rcases Finset.mem_image.mp hpmem with ⟨i, hi, rfl⟩
      simp only [idx_ge, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact hg_mono (show ⟨k0, hk0_lt⟩ ≤ i from hi)
    have hdouble : ((δ / 2) * (m : ℝ)) * placeWeight w (Pstar.biUnion B) ≤
        (m : ℝ) * C * H pk := by
      unfold placeWeight
      calc ((δ / 2) * (m : ℝ)) * ∑ v ∈ Pstar.biUnion B, w v
          = ∑ v ∈ Pstar.biUnion B, ((δ / 2) * (m : ℝ)) * w v := by rw [Finset.mul_sum]
        _ ≤ ∑ v ∈ Pstar.biUnion B,
              ((Q_le.filter (fun p => v ∈ B p)).card : ℝ) * w v :=
              Finset.sum_le_sum (fun v hv =>
                mul_le_mul_of_nonneg_right (hfreq_Q_le v hv) (hw v))
        _ = ∑ v ∈ Pstar.biUnion B, ∑ p ∈ Q_le, (if v ∈ B p then w v else 0) :=
              Finset.sum_congr rfl (fun v _ => by
                rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul])
        _ = ∑ p ∈ Q_le, ∑ v ∈ Pstar.biUnion B, (if v ∈ B p then w v else 0) :=
              Finset.sum_comm
        _ ≤ ∑ p ∈ Q_le, ∑ v ∈ B p, w v := by
              refine Finset.sum_le_sum (fun p _ => ?_)
              rw [← Finset.sum_filter]
              exact Finset.sum_le_sum_of_subset_of_nonneg
                (fun v hv => (Finset.mem_filter.mp hv).2) (fun v _ _ => hw v)
        _ ≤ ∑ p ∈ Q_le, C * H p :=
              Finset.sum_le_sum (fun p hpmem => hBC p (hQP (hQ_le_sub hpmem)))
        _ ≤ ∑ p ∈ Q_le, C * H pk :=
              Finset.sum_le_sum (fun p hpmem =>
                mul_le_mul_of_nonneg_left (hH_le_pk p hpmem) hC_nn)
        _ = (Q_le.card : ℝ) * (C * H pk) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (m : ℝ) * (C * H pk) := by
              have hQle_le_m : (Q_le.card : ℝ) ≤ (m : ℝ) := by
                exact_mod_cast Finset.card_le_card hQ_le_sub
              exact mul_le_mul_of_nonneg_right hQle_le_m (mul_nonneg hC_nn (le_of_lt hpk_H_pos))
        _ = (m : ℝ) * C * H pk := by ring
    have hsum_Pstar : placeWeight w (Pstar.biUnion B) ≤ (2 * C / δ) * H pk := by
      have hdenom_pos : 0 < (δ / 2) * (m : ℝ) := by positivity
      have hmul : ((δ / 2) * (m : ℝ)) * placeWeight w (Pstar.biUnion B) ≤
          ((δ / 2) * (m : ℝ)) * ((2 * C / δ) * H pk) := by
        calc ((δ / 2) * (m : ℝ)) * placeWeight w (Pstar.biUnion B)
            ≤ (m : ℝ) * C * H pk := hdouble
          _ = ((δ / 2) * (m : ℝ)) * ((2 * C / δ) * H pk) := by
              field_simp [ne_of_gt hδ0]
      exact le_of_mul_le_mul_left hmul hdenom_pos
    refine ⟨Pstar, hPstar_sub, hPstar_ne, hPstar_card_lb, ?_⟩
    intro p hp
    calc placeWeight w (Pstar.biUnion B)
        ≤ (2 * C / δ) * H pk := hsum_Pstar
      _ ≤ (2 * C / δ) * H p :=
          mul_le_mul_of_nonneg_left (hpk_le_Pstar p hp) (by positivity)
  · have h1 : 0 < 1 - δ := by linarith
    have hlog : -2 * δ ≤ Real.log (1 - δ) := by
      have h2 : Real.log (1 - δ)⁻¹ ≤ (1 - δ)⁻¹ - 1 :=
        Real.log_le_sub_one_of_pos (inv_pos.mpr h1)
      rw [Real.log_inv] at h2
      have h3 : (1 - δ)⁻¹ - 1 ≤ 2 * δ := by
        have hinv : (1 - δ)⁻¹ < 2 := by
          rw [inv_lt_comm₀ h1 (by norm_num)]
          linarith
        have heq : (1 - δ)⁻¹ - 1 = δ * (1 - δ)⁻¹ := by
          field_simp [ne_of_gt h1]
          ring
        rw [heq]
        nlinarith
      linarith
    have hpow_ge : Real.exp (-(2 * δ * (R : ℝ))) ≤ (1 - δ) ^ R := by
      have heq : (1 - δ) ^ R = Real.exp ((R : ℝ) * Real.log (1 - δ)) := by
        rw [← Real.log_pow, Real.exp_log (pow_pos h1 _)]
      rw [heq]
      apply Real.exp_le_exp.mpr
      have hR_nn : (0 : ℝ) ≤ (R : ℝ) := Nat.cast_nonneg R
      nlinarith
    rw [inv_le_comm₀ (pow_pos h1 _) (Real.exp_pos _), ← Real.exp_neg]
    exact hpow_ge

/-- **Lemma 2.5: Discriminant of the coordinate field**:
(1) Monomials of degree `≤ d_F - 1` in algebra generators `S` span `F` over `ℚ`;
(2) `log |Disc(F/ℚ)| / d_F ≤ log d_F + 2 (d_F - 1) h` from `HadamardLatticeData`. -/
theorem lem_2_5_hadamard_proved
    (F : Type*) [Field F] [Algebra ℚ F] [FiniteDimensional ℚ F]
    (S : Set F) (hgen : Algebra.adjoin ℚ S = ⊤)
    (Hdata : HadamardLatticeData) :
    (Submodule.span ℚ {x : F | ∃ (k : ℕ) (f : Fin k → F),
        k ≤ Module.finrank ℚ F - 1 ∧ (∀ i, f i ∈ S) ∧ x = ∏ i, f i} = ⊤) ∧
    (Real.log Hdata.absDisc / (Hdata.dF : ℝ) ≤
      Real.log (Hdata.dF : ℝ) + 2 * ((Hdata.dF : ℝ) - 1) * Hdata.h) := by
  constructor
  · let U : ℕ → Submodule ℚ F := fun m =>
      Submodule.span ℚ {x : F | ∃ (k : ℕ) (f : Fin k → F), k ≤ m ∧ (∀ i, f i ∈ S) ∧ x = ∏ i, f i}
    have hU_mono : ∀ {m₁ m₂ : ℕ}, m₁ ≤ m₂ → U m₁ ≤ U m₂ := by
      intro m₁ m₂ hm
      refine Submodule.span_mono ?_
      rintro x ⟨k, f, hk, hf, rfl⟩
      exact ⟨k, f, hk.trans hm, hf, rfl⟩
    have h1_mem : ∀ m : ℕ, (1 : F) ∈ U m := by
      intro m
      refine Submodule.subset_span ?_
      exact ⟨0, Fin.elim0, Nat.zero_le m, fun i => i.elim0, by simp⟩
    have hmul_step : ∀ (m : ℕ) (s : F), s ∈ S → ∀ x ∈ U m, s * x ∈ U (m + 1) := by
      intro m s hs x hx
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
      · rintro _ ⟨k, f, hk, hf, rfl⟩
        refine Submodule.subset_span ?_
        refine ⟨k + 1, Fin.cons s f, Nat.add_le_add_right hk 1, ?_, ?_⟩
        · intro i
          refine Fin.cases ?_ ?_ i
          · exact hs
          · intro j; exact hf j
        · rw [Fin.prod_univ_succ]
          simp
      · simp
      · intro a b _ _ ha hb
        rw [mul_add]
        exact (U (m + 1)).add_mem ha hb
      · intro c a _ ha
        rw [mul_smul_comm]
        exact (U (m + 1)).smul_mem c ha
    have hstab : ∀ m : ℕ, U m = U (m + 1) → U m = ⊤ := by
      intro m heq
      let A : Subalgebra ℚ F :=
        { carrier := {a : F | ∀ x ∈ U m, a * x ∈ U m}
          mul_mem' := by
            intro a b ha hb x hx
            rw [mul_assoc]
            exact ha _ (hb x hx)
          one_mem' := by
            intro x hx
            simpa using hx
          add_mem' := by
            intro a b ha hb x hx
            rw [add_mul]
            exact (U m).add_mem (ha x hx) (hb x hx)
          zero_mem' := by
            intro x _
            simp
          algebraMap_mem' := by
            intro r x hx
            rw [← Algebra.smul_def]
            exact (U m).smul_mem r hx }
      have hSA : S ⊆ (A : Set F) := by
        intro s hs x hx
        rw [heq]
        exact hmul_step m s hs x hx
      have hA_top : A = ⊤ := by
        rw [eq_top_iff, ← hgen]
        exact Algebra.adjoin_le hSA
      rw [eq_top_iff]
      intro a _
      have haA : a ∈ A := by rw [hA_top]; trivial
      simpa using haA 1 (h1_mem m)
    set d : ℕ := Module.finrank ℚ F
    have hd_pos : 0 < d := Module.finrank_pos
    by_contra hne
    have hlt_all : ∀ j : ℕ, j < d - 1 → U j < U (j + 1) := by
      intro j hj
      have hle : U j ≤ U (j + 1) := hU_mono (Nat.le_succ j)
      refine lt_of_le_of_ne hle ?_
      intro heq
      have htop : U j = ⊤ := hstab j heq
      have htop_d : U (d - 1) = ⊤ := eq_top_iff.mpr (htop ▸ hU_mono (Nat.le_of_lt hj))
      exact hne htop_d
    have hrank_ge : ∀ j : ℕ, j ≤ d - 1 → j + 1 ≤ Module.finrank ℚ (U j) := by
      intro j
      induction j with
      | zero =>
        intro _
        have hne_bot : U 0 ≠ ⊥ := by
          intro hbot
          have h10 : (1 : F) = 0 := by
            have := h1_mem 0
            rw [hbot, Submodule.mem_bot] at this
            exact this
          exact one_ne_zero h10
        have hpos : 0 < Module.finrank ℚ (U 0) := by
          by_contra h0
          have hz : Module.finrank ℚ (U 0) = 0 := by omega
          exact hne_bot (Submodule.finrank_eq_zero.mp hz)
        omega
      | succ j ih =>
        intro hj
        have hj' : j < d - 1 := by omega
        have h1 : j + 1 ≤ Module.finrank ℚ (U j) := ih (Nat.le_of_lt hj')
        have h2 : Module.finrank ℚ (U j) < Module.finrank ℚ (U (j + 1)) :=
          Submodule.finrank_lt_finrank_of_lt (hlt_all j hj')
        omega
    have hfull : Module.finrank ℚ (U (d - 1)) = d :=
      le_antisymm (Submodule.finrank_le _) (by have := hrank_ge (d - 1) le_rfl; omega)
    exact hne (Submodule.eq_top_of_finrank_eq hfull)
  · have hdF_pos : (0 : ℝ) < (Hdata.dF : ℝ) := Nat.cast_pos.mpr Hdata.dF_pos
    have hlhs_pos : 0 < Hdata.absDisc * Hdata.normI ^ (-2 * ((Hdata.dF : ℤ) - 1)) :=
      mul_pos Hdata.absDisc_pos (zpow_pos Hdata.normI_pos _)
    have hlog_le := Real.log_le_log hlhs_pos Hdata.hadamard_sq
    rw [Real.log_mul (ne_of_gt Hdata.absDisc_pos) (ne_of_gt (zpow_pos Hdata.normI_pos _)),
      Real.log_zpow,
      Real.log_mul (ne_of_gt (pow_pos hdF_pos _)) (ne_of_gt (pow_pos Hdata.prodM_pos _)),
      Real.log_pow, Real.log_pow] at hlog_le
    have hcast1 : ((-2 * ((Hdata.dF : ℤ) - 1) : ℤ) : ℝ) = -2 * ((Hdata.dF : ℝ) - 1) := by
      push_cast; ring
    have hcast2 : ((2 * (Hdata.dF - 1) : ℕ) : ℝ) = 2 * ((Hdata.dF : ℝ) - 1) := by
      have h1 : 1 ≤ Hdata.dF := Hdata.dF_pos
      rw [Nat.cast_mul, Nat.cast_sub h1]
      push_cast; ring
    rw [hcast1, hcast2] at hlog_le
    have hsum : Real.log Hdata.absDisc ≤
        (Hdata.dF : ℝ) * Real.log (Hdata.dF : ℝ) +
          2 * ((Hdata.dF : ℝ) - 1) * ((Hdata.dF : ℝ) * Hdata.h) := by
      have hmul : 2 * ((Hdata.dF : ℝ) - 1) * ((Hdata.dF : ℝ) * Hdata.h) =
          2 * ((Hdata.dF : ℝ) - 1) * Real.log Hdata.normI +
            2 * ((Hdata.dF : ℝ) - 1) * Real.log Hdata.prodM := by
        rw [Hdata.height_eq]; ring
      linarith
    rw [div_le_iff₀ hdF_pos]
    linarith

namespace SubfieldAux

lemma subfields_le_two_pow_factorial
    (K F : Type*) [Field K] [CharZero K] [Field F] [Algebra K F] [FiniteDimensional K F]
    (D : ℕ) (hD : Module.finrank K F ≤ D) :
    Finite (IntermediateField K F) ∧
    Nat.card (IntermediateField K F) ≤ 2 ^ D.factorial := by
  classical
  have : Algebra.IsSeparable K F := inferInstance
  obtain ⟨α, hα⟩ := Field.exists_primitive_element K F
  let p : Polynomial K := minpoly K α
  have hint : IsIntegral K α := Algebra.IsIntegral.isIntegral α
  have hp_deg : p.natDegree ≤ D := by
    have hfin : Module.finrank K (IntermediateField.adjoin K {α}) = p.natDegree :=
      IntermediateField.adjoin.finrank hint
    have htop : Module.finrank K (IntermediateField.adjoin K {α}) = Module.finrank K F := by
      rw [hα]
      exact (IntermediateField.topEquiv (F := K) (E := F)).toLinearEquiv.finrank_eq
    omega
  let E := p.SplittingField
  have : Fact ((p.map (algebraMap K E)).Splits) := ⟨Polynomial.SplittingField.splits p⟩
  have : IsGalois K E :=
    { to_isSeparable := inferInstance
      to_normal := inferInstance }
  have hp_pos : 0 < p.natDegree := minpoly.natDegree_pos hint
  have hroot_ex : ∃ β : E, Polynomial.aeval β p = 0 := by
    have hmap_ne : p.map (algebraMap K E) ≠ 0 := Polynomial.map_ne_zero (minpoly.ne_zero hint)
    have hdeg_map : (p.map (algebraMap K E)).natDegree ≠ 0 := by
      rw [Polynomial.natDegree_map_eq_of_injective (algebraMap K E).injective]
      omega
    have hdeg_ne : (p.map (algebraMap K E)).degree ≠ 0 := by
      rw [Polynomial.degree_eq_natDegree hmap_ne]
      intro h0
      have : (p.map (algebraMap K E)).natDegree = 0 := Nat.cast_eq_zero.mp (WithBot.coe_injective h0)
      exact hdeg_map this
    obtain ⟨β, hβ⟩ := Polynomial.Splits.exists_eval_eq_zero (Polynomial.SplittingField.splits p) hdeg_ne
    exact ⟨β, by simpa [Polynomial.aeval_def, Polynomial.eval_map] using hβ⟩
  obtain ⟨β, hβ⟩ := hroot_ex
  let pb := IntermediateField.adjoin.powerBasis hint
  have hβ_min : Polynomial.aeval β (minpoly K pb.gen) = 0 := by
    have hgen : minpoly K pb.gen = p := by
      have h1 := minpoly.algHom_eq (IntermediateField.adjoin K {α}).val Subtype.val_injective pb.gen
      have h2 : (IntermediateField.adjoin K {α}).val pb.gen = α :=
        congrArg Subtype.val (IntermediateField.adjoin.powerBasis_gen hint)
      rw [h2] at h1
      exact h1.symm
    rw [hgen]
    exact hβ
  let lift0 : IntermediateField.adjoin K {α} →ₐ[K] E := pb.lift β hβ_min
  let toAdjoin : F ≃ₐ[K] IntermediateField.adjoin K {α} :=
    IntermediateField.topEquiv.symm.trans (IntermediateField.equivOfEq hα.symm)
  let emb : F →ₐ[K] E := lift0.comp toAdjoin.toAlgHom
  have hemb_inj : Function.Injective emb := emb.injective
  have hmap_inj : Function.Injective (fun L : IntermediateField K F => L.map emb) := by
    intro L₁ L₂ hEq
    dsimp only at hEq
    ext x
    constructor
    · intro hx
      have hmem : emb x ∈ L₁.map emb := ⟨x, hx, rfl⟩
      rw [hEq] at hmem
      rcases hmem with ⟨y, hy, hyx⟩
      rwa [← hemb_inj hyx]
    · intro hx
      have hmem : emb x ∈ L₂.map emb := ⟨x, hx, rfl⟩
      rw [← hEq] at hmem
      rcases hmem with ⟨y, hy, hyx⟩
      rwa [← hemb_inj hyx]
  have e := IsGalois.intermediateFieldEquivSubgroup (F := K) (E := E)
  have : Finite (Subgroup (E ≃ₐ[K] E)) :=
    Finite.of_injective (fun H : Subgroup (E ≃ₐ[K] E) => (H : Set (E ≃ₐ[K] E))) SetLike.coe_injective
  have : Finite (IntermediateField K E) :=
    Finite.of_equiv (Subgroup (E ≃ₐ[K] E))ᵒᵈ e.symm.toEquiv
  have hcard1 : Nat.card (IntermediateField K F) ≤ Nat.card (IntermediateField K E) :=
    Nat.card_le_card_of_injective _ hmap_inj
  have hcard2 : Nat.card (IntermediateField K E) = Nat.card (Subgroup (E ≃ₐ[K] E)) := by
    calc Nat.card (IntermediateField K E)
        = Nat.card (Subgroup (E ≃ₐ[K] E))ᵒᵈ := Nat.card_congr e.toEquiv
      _ = Nat.card (Subgroup (E ≃ₐ[K] E)) := Nat.card_congr OrderDual.ofDual
  have hcard3 : Nat.card (Subgroup (E ≃ₐ[K] E)) ≤ 2 ^ Nat.card (E ≃ₐ[K] E) := by
    have hsub : Nat.card (Subgroup (E ≃ₐ[K] E)) ≤ Nat.card (Set (E ≃ₐ[K] E)) :=
      Nat.card_le_card_of_injective (fun H : Subgroup (E ≃ₐ[K] E) => (H : Set (E ≃ₐ[K] E)))
        SetLike.coe_injective
    have hset : Nat.card (Set (E ≃ₐ[K] E)) = 2 ^ Nat.card (E ≃ₐ[K] E) := by
      let _ : Fintype (E ≃ₐ[K] E) := Fintype.ofFinite (E ≃ₐ[K] E)
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_set]
    exact hsub.trans_eq hset
  have hgal_le : Nat.card (E ≃ₐ[K] E) ≤ D.factorial := by
    have hinj := Polynomial.Gal.galActionHom_injective p E
    have hle1 : Nat.card p.Gal ≤ Nat.card (Equiv.Perm (Polynomial.rootSet p E)) :=
      Nat.card_le_card_of_injective _ hinj
    let _ : Fintype (Polynomial.rootSet p E) := Fintype.ofFinite (Polynomial.rootSet p E)
    have hperm : Nat.card (Equiv.Perm (Polynomial.rootSet p E)) =
        (Fintype.card (Polynomial.rootSet p E)).factorial := by
      rw [Nat.card_eq_fintype_card, Fintype.card_perm]
    have hroots : Fintype.card (Polynomial.rootSet p E) ≤ p.natDegree := by
      have hmap_ne : p.map (algebraMap K E) ≠ 0 := Polynomial.map_ne_zero (minpoly.ne_zero hint)
      have hsub : Finset.univ.image (fun x : Polynomial.rootSet p E => (x : E)) ⊆
          (p.map (algebraMap K E)).roots.toFinset := by
        intro r hr
        rcases Finset.mem_image.mp hr with ⟨x, _, rfl⟩
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hmap_ne]
        have hx := Polynomial.mem_rootSet.mp x.2
        simpa [Polynomial.aeval_def, Polynomial.eval_map] using hx.2
      calc Fintype.card (Polynomial.rootSet p E)
          = (Finset.univ : Finset (Polynomial.rootSet p E)).card := rfl
        _ = (Finset.univ.image (fun x : Polynomial.rootSet p E => (x : E))).card :=
            (Finset.card_image_of_injective _ Subtype.val_injective).symm
        _ ≤ (p.map (algebraMap K E)).roots.toFinset.card := Finset.card_le_card hsub
        _ ≤ (p.map (algebraMap K E)).roots.card := Multiset.toFinset_card_le _
        _ ≤ (p.map (algebraMap K E)).natDegree := Polynomial.card_roots' _
        _ = p.natDegree := Polynomial.natDegree_map_eq_of_injective (algebraMap K E).injective p
    have hfact : (Fintype.card (Polynomial.rootSet p E)).factorial ≤ D.factorial :=
      Nat.factorial_le (hroots.trans hp_deg)
    exact hle1.trans (hperm.le.trans hfact)
  have hfinF : Finite (IntermediateField K F) := Finite.of_injective _ hmap_inj
  refine ⟨hfinF, ?_⟩
  calc Nat.card (IntermediateField K F)
      ≤ Nat.card (IntermediateField K E) := hcard1
    _ = Nat.card (Subgroup (E ≃ₐ[K] E)) := hcard2
    _ ≤ 2 ^ Nat.card (E ≃ₐ[K] E) := hcard3
    _ ≤ 2 ^ D.factorial := Nat.pow_le_pow_right (by norm_num) hgal_le

end SubfieldAux

/-- **Lemma 2.6: Subfield count**: a number field `F` of degree `[F:ℚ] ≤ D` has finitely many
subfields, and at most `2^{D!}` of them. -/
theorem lem_2_6_subfields_proved
    (F : Type*) [Field F] [CharZero F] [Algebra ℚ F] [FiniteDimensional ℚ F]
    (D : ℕ) (hD : Module.finrank ℚ F ≤ D) :
    Finite (IntermediateField ℚ F) ∧
    Nat.card (IntermediateField ℚ F) ≤ 2 ^ D.factorial :=
  SubfieldAux.subfields_le_two_pow_factorial ℚ F D hD

/-- **Lemma 2.7: Effective Northcott count on `ℙ¹` and `ℙ²`** from `MahlerMeasureInput` and `P2ChartData`. -/
theorem lem_2_7_northcott_proved
    {Alg P2Pt : Type*} [DecidableEq Alg] [DecidableEq P2Pt]
    (degAlg : Alg → ℕ) (hAlg : Alg → ℝ)
    (M : MahlerMeasureInput Alg degAlg hAlg)
    (degP2 : P2Pt → ℕ) (hP2 : P2Pt → ℝ)
    (Ch : P2ChartData P2Pt Alg degP2 hP2 degAlg hAlg)
    (D : ℕ) (_hD : 1 ≤ D) (Htilde : ℚ) (_hHtilde : 0 ≤ Htilde)
    (H : ℝ) (hH0 : 0 ≤ H) (hHle : H ≤ (Htilde : ℝ)) :
    (∀ (S : Finset Alg), (∀ a ∈ S, degAlg a ≤ D ∧ hAlg a ≤ H) →
      S.card ≤ nNorth D Htilde) ∧
    (∀ (Q : Finset P2Pt), (∀ q ∈ Q, degP2 q ≤ D ∧ hP2 q ≤ H) →
      Q.card ≤ 3 * (nNorth D Htilde) ^ 2) := by
  classical
  have hpart1 : ∀ (S : Finset Alg), (∀ a ∈ S, degAlg a ≤ D ∧ hAlg a ≤ H) →
      S.card ≤ nNorth D Htilde := by
    intro S hS
    let Kceil : ℕ := Nat.ceil ((D : ℚ) * Htilde)
    let B : ℕ := 2 ^ D * 3 ^ Kceil
    let box : Finset (Fin (D + 1) → ℤ) :=
      Fintype.piFinset (fun _ : Fin (D + 1) => Finset.Icc (-(B : ℤ)) (B : ℤ))
    have hbox_card : box.card = (2 * B + 1) ^ (D + 1) := by
      rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      congr 1
      rw [Int.card_Icc]
      omega
    let coeffVec : Polynomial ℤ → (Fin (D + 1) → ℤ) := fun f j => f.coeff j.1
    let polys : Finset (Polynomial ℤ) := S.image M.minPoly
    have hpolys_sub : polys.image coeffVec ⊆ box := by
      intro v hv
      rcases Finset.mem_image.mp hv with ⟨f, hf, rfl⟩
      rcases Finset.mem_image.mp hf with ⟨a, ha, rfl⟩
      rw [Fintype.mem_piFinset]
      intro j
      rw [Finset.mem_Icc]
      have hdeg_a := (hS a ha).1
      have hh_a := (hS a ha).2
      have hcb := M.minPoly_coeff_bound a D H hdeg_a hh_a hH0 j.1
      have hDH_le_ceil : (D : ℝ) * H ≤ (Kceil : ℝ) := by
        have h1 : (D : ℝ) * H ≤ (((D : ℚ) * Htilde : ℚ) : ℝ) := by
          push_cast
          exact mul_le_mul_of_nonneg_left hHle (Nat.cast_nonneg D)
        have h2 : (((D : ℚ) * Htilde : ℚ) : ℝ) ≤ (Kceil : ℝ) := by
          exact_mod_cast (Nat.le_ceil ((D : ℚ) * Htilde))
        exact h1.trans h2
      have hexp_le : Real.exp ((D : ℝ) * H) ≤ (3 : ℝ) ^ Kceil := by
        have hexp1 : Real.exp 1 ≤ 3 := by
          have hlt := Real.exp_one_lt_d9
          linarith
        calc Real.exp ((D : ℝ) * H)
            ≤ Real.exp (Kceil : ℝ) := Real.exp_le_exp.mpr hDH_le_ceil
          _ = Real.exp ((Kceil : ℕ) * (1 : ℝ)) := by rw [mul_one]
          _ = (Real.exp 1) ^ Kceil := by rw [Real.exp_nat_mul]
          _ ≤ (3 : ℝ) ^ Kceil := pow_le_pow_left₀ (le_of_lt (Real.exp_pos 1)) hexp1 _
      have habs_le_real : ((|(M.minPoly a).coeff j.1| : ℤ) : ℝ) ≤ (B : ℝ) := by
        have hBcast : (B : ℝ) = (2 : ℝ) ^ D * (3 : ℝ) ^ Kceil := by
          dsimp [B]; push_cast; rfl
        rw [hBcast]
        calc ((|(M.minPoly a).coeff j.1| : ℤ) : ℝ)
            ≤ (2 : ℝ) ^ D * Real.exp ((D : ℝ) * H) := hcb
          _ ≤ (2 : ℝ) ^ D * (3 : ℝ) ^ Kceil :=
              mul_le_mul_of_nonneg_left hexp_le (by positivity)
      have habs_le_int : |(M.minPoly a).coeff j.1| ≤ (B : ℤ) := by
        have : ((|(M.minPoly a).coeff j.1| : ℤ) : ℝ) ≤ ((B : ℤ) : ℝ) := by
          simpa using habs_le_real
        exact_mod_cast this
      exact abs_le.mp habs_le_int
    have hcoeff_inj : Set.InjOn coeffVec (polys : Set (Polynomial ℤ)) := by
      intro f₁ hf₁ f₂ hf₂ hEq
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hf₁) with ⟨a₁, ha₁, rfl⟩
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hf₂) with ⟨a₂, ha₂, rfl⟩
      have hd₁ : (M.minPoly a₁).natDegree ≤ D := (M.minPoly_natDegree_le a₁).trans (hS a₁ ha₁).1
      have hd₂ : (M.minPoly a₂).natDegree ≤ D := (M.minPoly_natDegree_le a₂).trans (hS a₂ ha₂).1
      ext n
      by_cases hn : n < D + 1
      · exact congrFun hEq ⟨n, hn⟩
      · have h1 : (M.minPoly a₁).natDegree < n := by omega
        have h2 : (M.minPoly a₂).natDegree < n := by omega
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt h1, Polynomial.coeff_eq_zero_of_natDegree_lt h2]
    have hpolys_card : polys.card ≤ (2 * B + 1) ^ (D + 1) := by
      calc polys.card
          = (polys.image coeffVec).card := (Finset.card_image_of_injOn hcoeff_inj).symm
        _ ≤ box.card := Finset.card_le_card hpolys_sub
        _ = (2 * B + 1) ^ (D + 1) := hbox_card
    have hS_le : S.card ≤ polys.card * D := by
      have hfib : ∀ f ∈ polys, (S.filter (fun a => M.minPoly a = f)).card ≤ D := by
        intro f hf
        rcases Finset.mem_image.mp hf with ⟨a0, ha0, rfl⟩
        have h1 : (S.filter (fun a => M.minPoly a = M.minPoly a0)).card ≤
            (M.minPoly a0).natDegree :=
          M.root_inj_card (M.minPoly a0) (M.minPoly_ne_zero a0) _
            (fun a ha => (Finset.mem_filter.mp ha).2)
        exact h1.trans ((M.minPoly_natDegree_le a0).trans (hS a0 ha0).1)
      have hcard_eq : S.card = ∑ f ∈ polys, (S.filter (fun a => M.minPoly a = f)).card := by
        simpa [polys] using (Finset.card_eq_sum_card_image M.minPoly S)
      rw [hcard_eq]
      calc ∑ f ∈ polys, (S.filter (fun a => M.minPoly a = f)).card
          ≤ ∑ _f ∈ polys, D := Finset.sum_le_sum hfib
        _ = polys.card * D := by rw [Finset.sum_const, smul_eq_mul]
    calc S.card
        ≤ polys.card * D := hS_le
      _ = D * polys.card := Nat.mul_comm _ _
      _ ≤ D * (2 * B + 1) ^ (D + 1) := Nat.mul_le_mul_left D hpolys_card
      _ = nNorth D Htilde := by
          unfold nNorth
          dsimp [B, Kceil]
          ring
  refine ⟨hpart1, ?_⟩
  intro Q hQ
  let S₁ : Finset Alg := Q.image Ch.coord1
  let S₂ : Finset Alg := Q.image Ch.coord2
  have hS₁ : S₁.card ≤ nNorth D Htilde := by
    refine hpart1 S₁ (fun a ha => ?_)
    rcases Finset.mem_image.mp ha with ⟨q, hq, rfl⟩
    exact ⟨(Ch.deg_coord1 q).trans (hQ q hq).1, (Ch.h_coord1 q).trans (hQ q hq).2⟩
  have hS₂ : S₂.card ≤ nNorth D Htilde := by
    refine hpart1 S₂ (fun a ha => ?_)
    rcases Finset.mem_image.mp ha with ⟨q, hq, rfl⟩
    exact ⟨(Ch.deg_coord2 q).trans (hQ q hq).1, (Ch.h_coord2 q).trans (hQ q hq).2⟩
  let φ : P2Pt → Fin 3 × Alg × Alg := fun q => (Ch.chart q, Ch.coord1 q, Ch.coord2 q)
  have hφ_inj : Function.Injective φ := by
    intro q₁ q₂ hEq
    have h1 : Ch.chart q₁ = Ch.chart q₂ := congrArg Prod.fst hEq
    have h2 : Ch.coord1 q₁ = Ch.coord1 q₂ := congrArg (fun p => p.2.1) hEq
    have h3 : Ch.coord2 q₁ = Ch.coord2 q₂ := congrArg (fun p => p.2.2) hEq
    exact Ch.chart_inj q₁ q₂ h1 h2 h3
  have hφ_sub : Q.image φ ⊆ (Finset.univ : Finset (Fin 3)) ×ˢ (S₁ ×ˢ S₂) := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨q, hq, rfl⟩
    exact Finset.mem_product.mpr ⟨Finset.mem_univ _,
      Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hq, Finset.mem_image_of_mem _ hq⟩⟩
  calc Q.card
      = (Q.image φ).card := (Finset.card_image_of_injective Q hφ_inj).symm
    _ ≤ ((Finset.univ : Finset (Fin 3)) ×ˢ (S₁ ×ˢ S₂)).card := Finset.card_le_card hφ_sub
    _ = 3 * (S₁.card * S₂.card) := by
        rw [Finset.card_product, Finset.card_product, Finset.card_univ, Fintype.card_fin]
    _ ≤ 3 * (nNorth D Htilde * nNorth D Htilde) :=
        Nat.mul_le_mul_left 3 (Nat.mul_le_mul hS₁ hS₂)
    _ = 3 * (nNorth D Htilde) ^ 2 := by ring

end SubexpSUnit
