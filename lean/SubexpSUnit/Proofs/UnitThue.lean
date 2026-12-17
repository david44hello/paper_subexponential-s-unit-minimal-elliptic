-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Card
import Mathlib.RingTheory.RootsOfUnity.Minpoly
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import SubexpSUnit.Defs.Core
import SubexpSUnit.Defs.Premises
import SubexpSUnit.Proofs.Compression

/-!
# Valuation Compression, `(ℙ¹)^n` Grid Elimination, Gauss Locking, and Theorems 1.2 & 1.3

Pure Mathlib proofs of all Section 6 lemmas and main theorems for unit, `S`-unit, Thue–Mahler,
and Thue equations:
- `lem_6_1_val_compression_proved`
- `lem_6_2_p1_grid_proved`
- `thm_1_2_unit_and_sunit_proved`
- `lem_6_4_gauss_lock_proved`
- `thm_1_3_thue_mahler_and_thue_proved`
-/

namespace SubexpSUnit

open scoped BigOperators
open Finset

/-! ## Lemma 6.1: Valuation Compression for Finite Subsets of Unit Solutions -/

theorem lem_6_1_val_compression_proved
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
          (6 / δ) * (1 + U.h u)) := by
  classical
  have hpool_ne : S_sol.subfieldPool.Nonempty := by
    rcases hN with ⟨u0, hu0⟩
    exact ⟨S_sol.coordField u0, S_sol.coordField_mem u0 hu0⟩
  have hsum_fib : S_sol.sols.card =
      ∑ F ∈ S_sol.subfieldPool, (S_sol.sols.filter (fun u => S_sol.coordField u = F)).card := by
    have hmaps : ∀ u ∈ S_sol.sols, S_sol.coordField u ∈ S_sol.subfieldPool := S_sol.coordField_mem
    simpa using (Finset.card_eq_sum_card_fiberwise hmaps)
  rcases Finset.exists_max_image S_sol.subfieldPool
      (fun F => (S_sol.sols.filter (fun u => S_sol.coordField u = F)).card) hpool_ne with
    ⟨F, hF_mem, hF_max⟩
  let U0 : Finset U.Elem := S_sol.sols.filter (fun u => S_sol.coordField u = F)
  have hU0_sub : U0 ⊆ S_sol.sols := Finset.filter_subset _ _
  have hU0_mul : S_sol.sols.card ≤ S_sol.subfieldPool.card * U0.card := by
    rw [hsum_fib]
    calc ∑ F' ∈ S_sol.subfieldPool, (S_sol.sols.filter (fun u => S_sol.coordField u = F')).card
        ≤ ∑ _F' ∈ S_sol.subfieldPool, U0.card := Finset.sum_le_sum hF_max
      _ = S_sol.subfieldPool.card * U0.card := by rw [Finset.sum_const, smul_eq_mul]
  have hU0_mul_pow : S_sol.sols.card ≤ 2 ^ d.factorial * U0.card :=
    hU0_mul.trans (Nat.mul_le_mul_right U0.card S_sol.subfieldPool_card)
  have hU0_ne : U0.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have h0 : U0.card = 0 := by rw [hemp]; rfl
    rw [h0, mul_zero] at hU0_mul_pow
    have hpos : 0 < S_sol.sols.card := hN.card_pos
    omega
  have hF_deg : U.fieldDeg F ≤ d := by
    rcases hU0_ne with ⟨u0, hu0⟩
    have hu0s : u0 ∈ S_sol.sols := (Finset.mem_filter.mp hu0).1
    have hu0F : S_sol.coordField u0 = F := (Finset.mem_filter.mp hu0).2
    rw [← hu0F]
    exact S_sol.coordField_deg_le u0 hu0s
  have hH_pos : ∀ u ∈ U0, 0 < 1 + U.h u := fun u _ => by linarith [U.h_nonneg u]
  have hBC : ∀ u ∈ U0, placeWeight (U.placeW F) (U.contactPlaces F u) ≤ 3 * (1 + U.h u) := by
    intro u hu
    have hus : u ∈ S_sol.sols := (Finset.mem_filter.mp hu).1
    have huF : S_sol.coordField u = F := (Finset.mem_filter.mp hu).2
    simpa [huF] using S_sol.contact_cost u hus
  have hBiff : ∀ u ∈ U0, ∀ v : U.Place,
      v ∈ U.contactPlaces F u ↔ S_sol.valProj F v (S_sol.valVec F u) ≠ 0 := by
    intro u hu v
    have hus : u ∈ S_sol.sols := (Finset.mem_filter.mp hu).1
    have huF : S_sol.coordField u = F := (Finset.mem_filter.mp hu).2
    have h0 := S_sol.valProj_iff u hus v
    cases huF
    exact h0
  rcases (lem_2_4_compression_proved U0 hU0_ne (fun u => 1 + U.h u) hH_pos
      (U.placeW F) (U.placeW_nonneg F) (fun u => U.contactPlaces F u) 3 hBC
      (r + 1) (S_sol.valSpace_rank F) (S_sol.valVec F) (S_sol.valProj F) hBiff
      δ hδ0 hδ1).1 with
    ⟨Ustar, hUstar_U0, hUstar_ne, hUstar_card, hUstar_wt⟩
  refine ⟨F, Ustar, hUstar_U0.trans hU0_sub, hUstar_ne, hF_deg, ?_, ?_, ?_⟩
  · intro u hu
    have hu0 : u ∈ U0 := hUstar_U0 hu
    have hus : u ∈ S_sol.sols := (Finset.mem_filter.mp hu0).1
    have huF : S_sol.coordField u = F := (Finset.mem_filter.mp hu0).2
    exact ⟨huF, (S_sol.coordField_eq u hus).symm.trans huF⟩
  · have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ d.factorial := by positivity
    have hU0_real : (S_sol.sols.card : ℝ) / (2 : ℝ) ^ d.factorial ≤ (U0.card : ℝ) := by
      rw [div_le_iff₀ hpow_pos]
      have hcast : (S_sol.sols.card : ℝ) ≤ (2 : ℝ) ^ d.factorial * (U0.card : ℝ) := by
        exact_mod_cast hU0_mul_pow
      linarith
    have hfac_nn : 0 ≤ (δ / 2) * (1 - δ) ^ (r + 1) := by
      have : 0 ≤ 1 - δ := by linarith
      positivity
    calc (δ / (2 * (2 : ℝ) ^ d.factorial)) * (1 - δ) ^ (r + 1) * (S_sol.sols.card : ℝ)
        = ((δ / 2) * (1 - δ) ^ (r + 1)) * ((S_sol.sols.card : ℝ) / (2 : ℝ) ^ d.factorial) := by
            field_simp [ne_of_gt hpow_pos]
      _ ≤ ((δ / 2) * (1 - δ) ^ (r + 1)) * (U0.card : ℝ) :=
            mul_le_mul_of_nonneg_left hU0_real hfac_nn
      _ = (δ / 2) * (1 - δ) ^ (r + 1) * (U0.card : ℝ) := by ring
      _ ≤ (Ustar.card : ℝ) := hUstar_card
  · intro u hu
    have hw := hUstar_wt u hu
    have h6 : 2 * (3 : ℝ) / δ = 6 / δ := by ring
    rwa [h6] at hw

/-! ## Lemma 6.2: Cartesian-Grid Elimination on `(ℙ¹)^n` -/

namespace P1GridAux

lemma p1_grid_one {K : Type*} [Field K] [DecidableEq K]
    (D₀ : ℕ) (P : MvPolynomial (Fin 2) K)
    (hP_ne : P ≠ 0) (hP_homog : ∀ m ∈ P.support, m 0 + m 1 = D₀)
    (W : Finset (K × K))
    (hW_nz : ∀ p ∈ W, p.1 ≠ 0 ∨ p.2 ≠ 0)
    (hW_dist : ∀ p ∈ W, ∀ q ∈ W, ProjEq p q → p = q)
    (hW_van : ∀ p ∈ W, MvPolynomial.eval (fun j : Fin 2 => if j = 0 then p.1 else p.2) P = 0) :
    W.card ≤ D₀ := by
  classical
  let mon : ℕ → (Fin 2 →₀ ℕ) := fun j => Finsupp.single 0 j + Finsupp.single 1 (D₀ - j)
  let f : Polynomial K := ∑ j ∈ Finset.range (D₀ + 1), Polynomial.monomial j (P.coeff (mon j))
  have hf_coeff : ∀ j : ℕ, f.coeff j = if j ≤ D₀ then P.coeff (mon j) else 0 := by
    intro j
    simp only [f, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
    by_cases hj : j ≤ D₀
    · have hj_mem : j ∈ Finset.range (D₀ + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hj)
      rw [ite_eq_left_iff.mpr (fun h => absurd hj h), Finset.sum_eq_single j]
      · simp
      · intro b _ hbj; simp [hbj]
      · intro hnot; exact absurd hj_mem hnot
    · rw [ite_eq_right_iff.mpr (fun h => absurd h hj)]
      refine Finset.sum_eq_zero (fun b hb => ?_)
      have hblt : b < D₀ + 1 := Finset.mem_range.mp hb
      have hbj : b ≠ j := by omega
      simp [hbj]
  have hmon_eq : ∀ m ∈ P.support, mon (m 0) = m := by
    intro m hm
    have hsum : m 0 + m 1 = D₀ := hP_homog m hm
    ext i
    fin_cases i
    · simp [mon]
    · simp [mon]; omega
  have hf_ne : f ≠ 0 := by
    rcases MvPolynomial.support_nonempty.mpr hP_ne with ⟨m, hm⟩
    have hm0 : m 0 ≤ D₀ := by have := hP_homog m hm; omega
    intro hf0
    have hc := congrArg (fun q : Polynomial K => q.coeff (m 0)) hf0
    rw [Polynomial.coeff_zero, hf_coeff (m 0)] at hc
    simp only [hm0, ↓reduceIte, hmon_eq m hm] at hc
    exact (MvPolynomial.mem_support_iff.mp hm) hc
  have hf_deg : f.natDegree ≤ D₀ := by
    refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr (fun j hj => ?_)
    rw [hf_coeff j]
    have hnot : ¬ j ≤ D₀ := by omega
    simp [hnot]
  have heval_eq : ∀ x y : K,
      MvPolynomial.eval (fun j : Fin 2 => if j = 0 then x else y) P =
        ∑ j ∈ Finset.range (D₀ + 1), P.coeff (mon j) * x ^ j * y ^ (D₀ - j) := by
    intro x y
    rw [MvPolynomial.eval_eq']
    have hsub : P.support ⊆ (Finset.range (D₀ + 1)).image mon := by
      intro m hm
      have hm0 : m 0 ≤ D₀ := by have := hP_homog m hm; omega
      exact Finset.mem_image.mpr ⟨m 0, Finset.mem_range.mpr (Nat.lt_succ_of_le hm0), hmon_eq m hm⟩
    have hinj : Set.InjOn mon (Finset.range (D₀ + 1) : Set ℕ) := by
      intro a _ b _ hEq
      have := congrArg (fun μ : Fin 2 →₀ ℕ => μ 0) hEq
      simpa [mon] using this
    calc ∑ m ∈ P.support, P.coeff m * ∏ i : Fin 2, (if i = 0 then x else y) ^ m i
        = ∑ m ∈ (Finset.range (D₀ + 1)).image mon,
            P.coeff m * ∏ i : Fin 2, (if i = 0 then x else y) ^ m i := by
          refine Finset.sum_subset hsub (fun m _ hm_not => ?_)
          have h0 : P.coeff m = 0 := by
            by_contra hne
            exact hm_not (MvPolynomial.mem_support_iff.mpr hne)
          simp [h0]
      _ = ∑ j ∈ Finset.range (D₀ + 1),
            P.coeff (mon j) * ∏ i : Fin 2, (if i = 0 then x else y) ^ (mon j) i :=
          Finset.sum_image (fun a ha b hb h => hinj ha hb h)
      _ = ∑ j ∈ Finset.range (D₀ + 1), P.coeff (mon j) * x ^ j * y ^ (D₀ - j) := by
          refine Finset.sum_congr rfl (fun j _ => ?_)
          rw [Fin.prod_univ_two]
          simp [mon, mul_assoc]
  have heval_affine : ∀ x y : K, y ≠ 0 →
      MvPolynomial.eval (fun j : Fin 2 => if j = 0 then x else y) P =
        y ^ D₀ * f.eval (x / y) := by
    intro x y hy
    rw [heval_eq x y]
    simp only [f, Polynomial.eval_finsetSum, Polynomial.eval_monomial, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j hj => ?_)
    have hjle : j ≤ D₀ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [div_pow]
    have hyj : y ^ D₀ = y ^ j * y ^ (D₀ - j) := by
      rw [← pow_add, Nat.add_sub_of_le hjle]
    rw [hyj]
    have hyj_ne : y ^ j ≠ 0 := pow_ne_zero j hy
    field_simp [hyj_ne]
  let W0 : Finset (K × K) := W.filter (fun p => p.2 = 0)
  let W1 : Finset (K × K) := W.filter (fun p => p.2 ≠ 0)
  have hW_split : W.card = W0.card + W1.card := by
    simpa [W0, W1] using (Finset.card_filter_add_card_filter_not (s := W) (p := fun p : K × K => p.2 = 0)).symm
  have hW0_card : W0.card ≤ 1 := by
    refine Finset.card_le_one.mpr (fun p hp q hq => ?_)
    have hpW : p ∈ W := (Finset.mem_filter.mp hp).1
    have hp2 : p.2 = 0 := (Finset.mem_filter.mp hp).2
    have hqW : q ∈ W := (Finset.mem_filter.mp hq).1
    have hq2 : q.2 = 0 := (Finset.mem_filter.mp hq).2
    have hp1 : p.1 ≠ 0 := (hW_nz p hpW).resolve_right (not_not.mpr hp2)
    have hq1 : q.1 ≠ 0 := (hW_nz q hqW).resolve_right (not_not.mpr hq2)
    refine hW_dist p hpW q hqW ⟨q.1 / p.1, div_ne_zero hq1 hp1, ?_, ?_⟩
    · field_simp [hp1]
    · simp [hp2, hq2]
  have hW1_card : W1.card ≤ f.natDegree := by
    let φ : K × K → K := fun p => p.1 / p.2
    have hφ_inj : Set.InjOn φ (W1 : Set (K × K)) := by
      intro p hp q hq hEq
      have hpW : p ∈ W := (Finset.mem_filter.mp (Finset.mem_coe.mp hp)).1
      have hp2 : p.2 ≠ 0 := (Finset.mem_filter.mp (Finset.mem_coe.mp hp)).2
      have hqW : q ∈ W := (Finset.mem_filter.mp (Finset.mem_coe.mp hq)).1
      have hq2 : q.2 ≠ 0 := (Finset.mem_filter.mp (Finset.mem_coe.mp hq)).2
      refine hW_dist p hpW q hqW ⟨q.2 / p.2, div_ne_zero hq2 hp2, ?_, ?_⟩
      · have hdiv : p.1 / p.2 = q.1 / q.2 := hEq
        field_simp [hp2, hq2] at hdiv ⊢
        linear_combination -hdiv
      · field_simp [hp2]
    have hφ_sub : W1.image φ ⊆ f.roots.toFinset := by
      intro r hr
      rcases Finset.mem_image.mp hr with ⟨p, hp, rfl⟩
      have hpW : p ∈ W := (Finset.mem_filter.mp hp).1
      have hp2 : p.2 ≠ 0 := (Finset.mem_filter.mp hp).2
      have hv0 := hW_van p hpW
      rw [heval_affine p.1 p.2 hp2] at hv0
      have hr0 : f.eval (p.1 / p.2) = 0 := (mul_eq_zero.mp hv0).resolve_left (pow_ne_zero D₀ hp2)
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hf_ne]
      exact hr0
    calc W1.card
        = (W1.image φ).card := (Finset.card_image_of_injOn hφ_inj).symm
      _ ≤ f.roots.toFinset.card := Finset.card_le_card hφ_sub
      _ ≤ f.roots.card := Multiset.toFinset_card_le _
      _ ≤ f.natDegree := Polynomial.card_roots' f
  by_cases hW0_ne : W0.Nonempty
  · rcases hW0_ne with ⟨p0, hp0⟩
    have hp0W : p0 ∈ W := (Finset.mem_filter.mp hp0).1
    have hp02 : p0.2 = 0 := (Finset.mem_filter.mp hp0).2
    have hp01 : p0.1 ≠ 0 := (hW_nz p0 hp0W).resolve_right (not_not.mpr hp02)
    have hv0 := hW_van p0 hp0W
    rw [heval_eq p0.1 p0.2, hp02] at hv0
    have hsum_single : ∑ j ∈ Finset.range (D₀ + 1), P.coeff (mon j) * p0.1 ^ j * (0 : K) ^ (D₀ - j) =
        P.coeff (mon D₀) * p0.1 ^ D₀ := by
      rw [Finset.sum_eq_single D₀]
      · simp
      · intro j hj hjne
        have hjlt : j < D₀ := by
          have := Finset.mem_range.mp hj
          omega
        have hpos : D₀ - j ≠ 0 := by omega
        simp [zero_pow hpos]
      · intro hnot
        exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self D₀)) hnot
    rw [hsum_single] at hv0
    have htop0 : P.coeff (mon D₀) = 0 := (mul_eq_zero.mp hv0).resolve_right (pow_ne_zero D₀ hp01)
    have hf_deg_lt : f.natDegree < D₀ := by
      by_contra hge
      have heq : f.natDegree = D₀ := by omega
      have hlc : f.coeff f.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hf_ne
      rw [heq, hf_coeff D₀] at hlc
      simp only [le_refl, ↓reduceIte] at hlc
      exact hlc htop0
    omega
  · rw [Finset.not_nonempty_iff_eq_empty] at hW0_ne
    have h0 : W0.card = 0 := by rw [hW0_ne]; rfl
    omega

/-- Restrict a monomial on `P1Var (n + 1)` to `P1Var n` via `Fin.castSucc`. -/
noncomputable def restrictMon {n : ℕ} (m : P1Var (n + 1) →₀ ℕ) : P1Var n →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun v : P1Var n => m (v.1.castSucc, v.2))

@[simp]
lemma restrictMon_apply {n : ℕ} (m : P1Var (n + 1) →₀ ℕ) (v : P1Var n) :
    restrictMon m v = m (v.1.castSucc, v.2) := by
  simp [restrictMon]

lemma p1_grid_succ {K : Type*} [Field K] [DecidableEq K] :
    ∀ (m : ℕ) (D : Fin (m + 1) → ℕ) (G : MvPolynomial (P1Var (m + 1)) K),
      G ≠ 0 → IsMultihomogP1 D G →
      ∀ (W : Finset (K × K)),
        (∀ p ∈ W, p.1 ≠ 0 ∨ p.2 ≠ 0) →
        (∀ p ∈ W, ∀ q ∈ W, ProjEq p q → p = q) →
        (∀ pts : Fin (m + 1) → K × K, (∀ i, pts i ∈ W) → evalP1 G pts = 0) →
        W.card ≤ Finset.univ.sup D := by
  classical
  intro m
  induction m with
  | zero =>
    intro D G hG_ne hG_homog W hW_nz hW_dist hW_van
    let e : P1Var 1 ≃ Fin 2 :=
      { toFun := fun v => v.2
        invFun := fun j => (0, j)
        left_inv := fun ⟨i, j⟩ => Prod.ext (Fin.eq_zero i).symm rfl
        right_inv := fun _ => rfl }
    let P : MvPolynomial (Fin 2) K := MvPolynomial.rename e G
    have hP_ne : P ≠ 0 := by
      intro h0
      apply hG_ne
      exact (MvPolynomial.rename_injective e e.injective) (by simpa [P] using h0)
    have hP_homog : ∀ μ ∈ P.support, μ 0 + μ 1 = D 0 := by
      intro μ hμ
      have hsupp : P.support = G.support.image (Finsupp.mapDomain e) :=
        MvPolynomial.support_rename_of_injective (p := G) e.injective
      have hμ_map : μ ∈ G.support.image (Finsupp.mapDomain e) := hsupp ▸ hμ
      rcases Finset.mem_image.mp hμ_map with ⟨m0, hm0, rfl⟩
      have hmap : ∀ j : Fin 2, Finsupp.mapDomain e m0 j = m0 (0, j) := by
        intro j
        rw [Finsupp.mapDomain_apply, Finsupp.sum_fintype _ _ (fun _ => by simp)]
        rw [Finset.sum_eq_single (0, j)]
        · simp [e]
        · intro v _ hv
          have hne : e v ≠ j := fun h => hv (Prod.ext (Fin.eq_zero v.1) h)
          exact Finsupp.single_eq_of_ne hne.symm
        · intro hnot; exact absurd (Finset.mem_univ _) hnot
      rw [hmap 0, hmap 1]
      exact hG_homog m0 hm0 0
    have hW_van1 : ∀ p ∈ W, MvPolynomial.eval (fun j : Fin 2 => if j = 0 then p.1 else p.2) P = 0 := by
      intro p hp
      have hv := hW_van (fun _ => p) (fun _ => hp)
      have hren : MvPolynomial.eval (fun j : Fin 2 => if j = 0 then p.1 else p.2) P =
          evalP1 G (fun _ => p) := by
        simp only [P, evalP1, MvPolynomial.eval_rename, e]
        rfl
      rw [hren, hv]
    have hle := p1_grid_one (D 0) P hP_ne hP_homog W hW_nz hW_dist hW_van1
    have hsup : D 0 ≤ Finset.univ.sup D := Finset.le_sup (Finset.mem_univ (0 : Fin 1))
    exact hle.trans hsup
  | succ m ih =>
    intro D G hG_ne hG_homog W hW_nz hW_dist hW_van
    by_contra hgt
    push Not at hgt
    let n' : ℕ := m + 1
    let lastIdx : Fin (n' + 1) := Fin.last n'
    let D' : Fin n' → ℕ := fun i => D i.castSucc
    rcases MvPolynomial.support_nonempty.mpr hG_ne with ⟨m0, hm0⟩
    let j0 : ℕ := m0 (lastIdx, 0)
    have hj0_le : j0 ≤ D lastIdx := by have := hG_homog m0 hm0 lastIdx; omega
    let S_j0 : Finset (P1Var (n' + 1) →₀ ℕ) := G.support.filter (fun μ => μ (lastIdx, 0) = j0)
    let G_j0 : MvPolynomial (P1Var n') K :=
      ∑ μ ∈ S_j0, MvPolynomial.monomial (restrictMon μ) (G.coeff μ)
    have hres_inj : Set.InjOn restrictMon (S_j0 : Set (P1Var (n' + 1) →₀ ℕ)) := by
      intro μ₁ hμ₁ μ₂ hμ₂ hEq
      have h1G : μ₁ ∈ G.support := (Finset.mem_filter.mp (Finset.mem_coe.mp hμ₁)).1
      have h10 : μ₁ (lastIdx, 0) = j0 := (Finset.mem_filter.mp (Finset.mem_coe.mp hμ₁)).2
      have h2G : μ₂ ∈ G.support := (Finset.mem_filter.mp (Finset.mem_coe.mp hμ₂)).1
      have h20 : μ₂ (lastIdx, 0) = j0 := (Finset.mem_filter.mp (Finset.mem_coe.mp hμ₂)).2
      ext ⟨i, k⟩
      refine Fin.lastCases ?_ ?_ i
      · fin_cases k
        · exact h10.trans h20.symm
        · have hs1 := hG_homog μ₁ h1G lastIdx
          have hs2 := hG_homog μ₂ h2G lastIdx
          change μ₁ (lastIdx, 1) = μ₂ (lastIdx, 1)
          omega
      · intro i'
        have := congrArg (fun ν : P1Var n' →₀ ℕ => ν (i', k)) hEq
        simpa [restrictMon] using this
    have hGj0_ne : G_j0 ≠ 0 := by
      intro h0
      have hc := congrArg (fun q : MvPolynomial (P1Var n') K => q.coeff (restrictMon m0)) h0
      simp only [G_j0, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial] at hc
      rw [show (0 : MvPolynomial (P1Var n') K).coeff (restrictMon m0) = 0 from rfl] at hc
      have hm0_in : m0 ∈ S_j0 := Finset.mem_filter.mpr ⟨hm0, rfl⟩
      rw [Finset.sum_eq_single m0] at hc
      · simp at hc
        exact (MvPolynomial.mem_support_iff.mp hm0) hc
      · intro μ hμ hne
        have hne_res : restrictMon μ ≠ restrictMon m0 := fun hEq =>
          hne (hres_inj hμ hm0_in hEq)
        simp [hne_res]
      · intro hnot; exact absurd hm0_in hnot
    have hGj0_homog : IsMultihomogP1 D' G_j0 := by
      intro ν hν i
      have hne : G_j0.coeff ν ≠ 0 := MvPolynomial.mem_support_iff.mp hν
      simp only [G_j0, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial] at hne
      rcases Finset.exists_ne_zero_of_sum_ne_zero hne with ⟨μ, hμ, hterm⟩
      have hEq : restrictMon μ = ν := by
        by_contra hne'
        exact hterm (by simp [hne'])
      rw [← hEq]
      simp only [restrictMon_apply, D']
      exact hG_homog μ (Finset.mem_filter.mp hμ).1 i.castSucc
    have hnot_van : ¬ (∀ pts' : Fin n' → K × K, (∀ i, pts' i ∈ W) → evalP1 G_j0 pts' = 0) := by
      intro hall
      have hle := ih D' G_j0 hGj0_ne hGj0_homog W hW_nz hW_dist hall
      have hsup_le : Finset.univ.sup D' ≤ Finset.univ.sup D := by
        refine Finset.sup_le (fun i _ => ?_)
        exact Finset.le_sup (f := D) (Finset.mem_univ i.castSucc)
      omega
    push Not at hnot_van
    rcases hnot_van with ⟨pts', hpts'_W, hpts'_ne⟩
    -- Specialize G at pts' in the first n' coordinates to get a degree D lastIdx form P on Fin 2
    let evalPrefix : (P1Var (n' + 1) →₀ ℕ) → K := fun μ =>
      ∏ i : Fin n', (pts' i).1 ^ μ (i.castSucc, 0) * (pts' i).2 ^ μ (i.castSucc, 1)
    let tailMon : (P1Var (n' + 1) →₀ ℕ) → (Fin 2 →₀ ℕ) := fun μ =>
      Finsupp.single 0 (μ (lastIdx, 0)) + Finsupp.single 1 (μ (lastIdx, 1))
    let P : MvPolynomial (Fin 2) K :=
      ∑ μ ∈ G.support, MvPolynomial.monomial (tailMon μ) (G.coeff μ * evalPrefix μ)
    have hP_eval : ∀ w : K × K,
        MvPolynomial.eval (fun j : Fin 2 => if j = 0 then w.1 else w.2) P =
          evalP1 G (Fin.snoc pts' w) := by
      intro w
      simp only [P, map_sum, MvPolynomial.eval_monomial]
      unfold evalP1
      rw [MvPolynomial.eval_eq']
      refine Finset.sum_congr rfl (fun μ _ => ?_)
      have hprod_split :
          ∏ v : P1Var (n' + 1),
              (if v.2 = 0 then (Fin.snoc (α := fun _ => K × K) pts' w v.1).1
               else (Fin.snoc (α := fun _ => K × K) pts' w v.1).2) ^ μ v =
            evalPrefix μ * (w.1 ^ μ (lastIdx, 0) * w.2 ^ μ (lastIdx, 1)) := by
        rw [Fintype.prod_prod_type, Fin.prod_univ_castSucc]
        simp only [Fin.prod_univ_two, Fin.snoc_castSucc, Fin.snoc_last, evalPrefix, lastIdx]
        rfl
      have htail_prod :
          ∏ j : Fin 2, (if j = 0 then w.1 else w.2) ^ (tailMon μ) j =
            w.1 ^ μ (lastIdx, 0) * w.2 ^ μ (lastIdx, 1) := by
        rw [Fin.prod_univ_two]
        simp [tailMon]
      rw [hprod_split, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), htail_prod, mul_assoc]
    have hP_homog : ∀ ν ∈ P.support, ν 0 + ν 1 = D lastIdx := by
      intro ν hν
      have hne : P.coeff ν ≠ 0 := MvPolynomial.mem_support_iff.mp hν
      simp only [P, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial] at hne
      rcases Finset.exists_ne_zero_of_sum_ne_zero hne with ⟨μ, hμ, hterm⟩
      have hEq : tailMon μ = ν := by
        by_contra hne'
        exact hterm (by simp [hne'])
      rw [← hEq]
      simpa [tailMon] using hG_homog μ hμ lastIdx
    have hP_ne : P ≠ 0 := by
      let ν0 : Fin 2 →₀ ℕ := Finsupp.single 0 j0 + Finsupp.single 1 (D lastIdx - j0)
      intro h0
      have hc := congrArg (fun q : MvPolynomial (Fin 2) K => q.coeff ν0) h0
      simp only [P, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial] at hc
      rw [show (0 : MvPolynomial (Fin 2) K).coeff ν0 = 0 from rfl] at hc
      have hfilter_eq :
          ∑ μ ∈ G.support, (if tailMon μ = ν0 then G.coeff μ * evalPrefix μ else 0) =
            ∑ μ ∈ S_j0, G.coeff μ * evalPrefix μ := by
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext μ
        simp only [Finset.mem_filter, S_j0]
        constructor
        · rintro ⟨hμ, hEq⟩
          refine ⟨hμ, ?_⟩
          have := congrArg (fun ν : Fin 2 →₀ ℕ => ν 0) hEq
          simpa [tailMon, ν0] using this
        · rintro ⟨hμ, h0eq⟩
          refine ⟨hμ, ?_⟩
          have hs := hG_homog μ hμ lastIdx
          ext k
          fin_cases k
          · simpa [tailMon, ν0] using h0eq
          · simp [tailMon, ν0]; omega
      rw [hfilter_eq] at hc
      have heval_Gj0 : evalP1 G_j0 pts' = ∑ μ ∈ S_j0, G.coeff μ * evalPrefix μ := by
        simp only [G_j0, evalP1, map_sum, MvPolynomial.eval_monomial]
        refine Finset.sum_congr rfl (fun μ _ => ?_)
        congr 1
        rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fintype.prod_prod_type]
        refine Finset.prod_congr rfl (fun i _ => ?_)
        rw [Fin.prod_univ_two]
        simp [restrictMon_apply]
      rw [← heval_Gj0] at hc
      exact hpts'_ne hc
    have hP_van : ∀ w ∈ W, MvPolynomial.eval (fun j : Fin 2 => if j = 0 then w.1 else w.2) P = 0 := by
      intro w hw
      rw [hP_eval w]
      refine hW_van (Fin.snoc pts' w) (fun i => ?_)
      refine Fin.lastCases ?_ ?_ i
      · simpa using hw
      · intro i'; simpa using hpts'_W i'
    have hle := p1_grid_one (D lastIdx) P hP_ne hP_homog W hW_nz hW_dist hP_van
    have hsup : D lastIdx ≤ Finset.univ.sup D := Finset.le_sup (Finset.mem_univ lastIdx)
    omega

end P1GridAux

theorem lem_6_2_p1_grid_proved
    {K : Type*} [Field K] [DecidableEq K]
    (n : ℕ) (hn : 1 ≤ n)
    (D : Fin n → ℕ) (G : MvPolynomial (P1Var n) K)
    (hG_ne : G ≠ 0) (hG_homog : IsMultihomogP1 D G)
    (W : Finset (K × K))
    (hW_nz : ∀ p ∈ W, p.1 ≠ 0 ∨ p.2 ≠ 0)
    (hW_dist : ∀ p ∈ W, ∀ q ∈ W, ProjEq p q → p = q)
    (hW_van : ∀ pts : Fin n → K × K, (∀ i, pts i ∈ W) → evalP1 G pts = 0) :
    W.card ≤ Finset.univ.sup D := by
  cases n with
  | zero => omega
  | succ m =>
    exact P1GridAux.p1_grid_succ m D G hG_ne hG_homog W hW_nz hW_dist hW_van

/-! ## Theorem 1.2: Subexponential Counts for Two-Variable Unit and `S`-Unit Equations -/

/-- Dimension-free `n`-fold grid elimination from a 1-variable slice bound (`HasSliceBoundOn`):
replacing coordinates of a non-vanishing witness one at a time yields `#W ≤ D`. -/
lemma grid_of_slice_bound {X : Type*} {n D : ℕ} {Dom : X → Prop}
    {inG : (Fin n → X) → Prop}
    (hslice : HasSliceBoundOn Dom inG D)
    (hw : ∃ w : Fin n → X, (∀ i, Dom (w i)) ∧ ¬ inG w)
    (W : Finset X) (hW_dom : ∀ x ∈ W, Dom x)
    (hW_inG : ∀ xs : Fin n → X, (∀ i, xs i ∈ W) → inG xs) :
    W.card ≤ D := by
  by_contra hgt
  push Not at hgt
  have hstep : ∀ k : ℕ, k ≤ n →
      ∃ z : Fin n → X, (∀ i, Dom (z i)) ∧ ¬ inG z ∧ ∀ i : Fin n, i.val < k → z i ∈ W := by
    intro k
    induction k with
    | zero =>
      intro _
      rcases hw with ⟨w, hw_dom, hw_not⟩
      exact ⟨w, hw_dom, hw_not, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
    | succ k ih =>
      intro hk
      rcases ih (Nat.le_of_succ_le hk) with ⟨z, hz_dom, hz_not, hz_mem⟩
      let i0 : Fin n := ⟨k, hk⟩
      have hex_y : ∃ y : X, Dom y ∧ ¬ inG (Function.update z i0 y) :=
        ⟨z i0, hz_dom i0, by simpa using hz_not⟩
      have hex_W : ∃ x ∈ W, ¬ inG (Function.update z i0 x) := by
        by_contra hall
        push Not at hall
        have hcard := hslice i0 z hz_dom hex_y W (fun x hx => ⟨hW_dom x hx, hall x hx⟩)
        omega
      rcases hex_W with ⟨x, hxW, hx_not⟩
      refine ⟨Function.update z i0 x, ?_, hx_not, ?_⟩
      · intro j
        by_cases hj : j = i0
        · subst hj; simpa using hW_dom x hxW
        · simpa [Function.update_of_ne hj] using hz_dom j
      · intro j hj
        by_cases hjeq : j = i0
        · subst hjeq; simpa using hxW
        · have hjlt : j.val < k := by
            have hne : j.val ≠ k := fun h => hjeq (Fin.ext h)
            omega
          simpa [Function.update_of_ne hjeq] using hz_mem j hjlt
  rcases hstep n le_rfl with ⟨z, _, hz_not, hz_all⟩
  exact hz_not (hW_inG z (fun i => hz_all i i.isLt))

theorem thm_1_2_unit_and_sunit_proved
    (d : ℕ) (hd : 1 ≤ d) (ε : ℝ) (hε : 0 < ε)
    (U : UnitUniverse d) :
    ∃ (C_unit C_sunit : ℝ), 0 < C_unit ∧ 0 < C_sunit ∧
      (∀ (r : ℕ) (S_sol : UnitSolutionSet U r),
        (S_sol.sols.card : ℝ) ≤ C_unit * Real.exp (ε * (r : ℝ))) ∧
      (∀ (s : ℕ) (S_sol : UnitSolutionSet U (2 * s + 2 * (d - 1))),
        (S_sol.sols.card : ℝ) ≤ C_sunit * Real.exp (ε * (s : ℝ))) := by
  classical
  have hpart1 : ∀ (ε₁ : ℝ), 0 < ε₁ →
      ∃ C_u : ℝ, 0 < C_u ∧
        ∀ (r : ℕ) (S_sol : UnitSolutionSet U r),
          (S_sol.sols.card : ℝ) ≤ C_u * Real.exp (ε₁ * (r : ℝ)) := by
    intro ε₁ hε₁
    let δ : ℝ := min (1 / 4 : ℝ) (ε₁ / 2)
    have hδ0 : 0 < δ := lt_min (by norm_num) (by linarith)
    have hδ1 : δ < 1 / 2 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    have h2δ_le : 2 * δ ≤ ε₁ := by
      have := min_le_right (1 / 4 : ℝ) (ε₁ / 2)
      linarith
    let n : ℕ := n_unit_of d δ
    have hn_pos : 0 < n := by
      dsimp [n, n_unit_of]
      omega
    rcases U.rawVojtaP1 n hn_pos with
      ⟨C_v, D_max, inZ, inG, hL, hA, truncCount, _hCv_pos,
       hRawVojta, hCancel, hCount, hZG, hwG, hSlice⟩
    have hVojta : ∀ (F : U.FieldId) (us : Fin n → U.Elem),
        U.fieldDeg F ≤ d →
        (∀ i, U.coordFieldElem (us i) = F) →
        ¬ inZ us →
        (1 / 2 : ℝ) * ∑ i : Fin n, U.h (us i) ≤
          U.rootDisc F +
          placeWeight (U.placeW F) (Finset.univ.biUnion (fun i => U.contactPlaces F (us i))) +
          (C_v : ℝ) := by
      intro F us hFdeg hFall hnotZ
      have h1 := hRawVojta F us hFdeg hFall hnotZ
      have h2 := hCancel us
      have h3 := hCount F us
      linarith
    have hGrid : ∀ (W : Finset U.Elem),
        (∀ us : Fin n → U.Elem, (∀ i, us i ∈ W) → inZ us) →
        W.card ≤ D_max := by
      intro W hW
      refine grid_of_slice_bound hSlice ?_ W (fun _ _ => trivial) (fun us hus => hZG us (hW us hus))
      rcases hwG with ⟨w, hw⟩
      exact ⟨w, fun _ => trivial, hw⟩
    let H0_real : ℝ := (d : ℝ) + 6 / δ + (C_v : ℝ)
    let H0_nat : ℕ := Nat.ceil H0_real
    let H0_rat : ℚ := (H0_nat : ℚ)
    have hH0_le : H0_real ≤ (H0_rat : ℝ) := by
      simpa [H0_rat, H0_nat] using Nat.le_ceil H0_real
    have hnorth_pos : 0 < nNorth d H0_rat := by
      unfold nNorth
      have hbase_pos : 0 < 2 * 2 ^ d * 3 ^ (Nat.ceil ((d : ℚ) * H0_rat)) + 1 := Nat.succ_pos _
      exact Nat.mul_pos (by omega) (pow_pos hbase_pos _)
    let C_u : ℝ := (2 * (2 : ℝ) ^ d.factorial * Real.exp ε₁ / δ) *
      ((nNorth d H0_rat : ℝ) + (D_max : ℝ))
    have hCu_pos : 0 < C_u := by
      have h1 : (0 : ℝ) < (nNorth d H0_rat : ℝ) := Nat.cast_pos.mpr hnorth_pos
      have h2 : (0 : ℝ) ≤ (D_max : ℝ) := Nat.cast_nonneg D_max
      have h3 : (0 : ℝ) < (nNorth d H0_rat : ℝ) + (D_max : ℝ) := by linarith
      positivity
    refine ⟨C_u, hCu_pos, ?_⟩
    intro r S_sol
    by_cases hN : S_sol.sols.Nonempty
    · rcases lem_6_1_val_compression_proved U S_sol hN δ hδ0 hδ1 with
        ⟨F, Ustar, hUstar_sub, _hUstar_ne, hF_deg, hUstar_F, hUstar_card, hUstar_wt⟩
      let U_small : Finset U.Elem := Ustar.filter (fun u => U.h u ≤ (H0_rat : ℝ))
      let U_large : Finset U.Elem := Ustar.filter (fun u => (H0_rat : ℝ) < U.h u)
      have hsplit : Ustar.card = U_small.card + U_large.card := by
        have := Finset.card_filter_add_card_filter_not (s := Ustar) (p := fun u => U.h u ≤ (H0_rat : ℝ))
        have hnot : Ustar.filter (fun u => ¬ U.h u ≤ (H0_rat : ℝ)) = U_large := by
          ext u; simp [U_large]
        rw [hnot] at this
        exact this.symm
      have hsmall_le : U_small.card ≤ nNorth d H0_rat := by
        refine U.northcottP1 H0_rat U_small (fun u hu => ?_)
        have huStar : u ∈ Ustar := (Finset.mem_filter.mp hu).1
        exact ⟨S_sol.deg_le u (hUstar_sub huStar), (Finset.mem_filter.mp hu).2⟩
      have hlarge_inZ : ∀ us : Fin n → U.Elem, (∀ i, us i ∈ U_large) → inZ us := by
        intro us hus
        by_contra hnotZ
        have : Nonempty (Fin n) := ⟨⟨0, hn_pos⟩⟩
        rcases Finset.exists_min_image Finset.univ (fun i : Fin n => U.h (us i))
            Finset.univ_nonempty with ⟨i0, _, hi0_min⟩
        have hF_all : ∀ i : Fin n, U.coordFieldElem (us i) = F := fun i =>
          (hUstar_F (us i) (Finset.mem_filter.mp (hus i)).1).2
        have hv := hVojta F us hF_deg hF_all hnotZ
        have hlhs : ((n : ℝ) / 2) * U.h (us i0) ≤ (1 / 2 : ℝ) * ∑ i : Fin n, U.h (us i) := by
          have hsum_ge : (n : ℝ) * U.h (us i0) ≤ ∑ i : Fin n, U.h (us i) := by
            calc (n : ℝ) * U.h (us i0)
                = ∑ _i : Fin n, U.h (us i0) := by
                    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              _ ≤ ∑ i : Fin n, U.h (us i) := Finset.sum_le_sum (fun i _ => hi0_min i (Finset.mem_univ i))
          linarith
        have hdisc : U.rootDisc F ≤ (d : ℝ) + 2 * ((d : ℝ) - 1) * U.h (us i0) := by
          have hu0_star : us i0 ∈ Ustar := (Finset.mem_filter.mp (hus i0)).1
          have hhad := S_sol.hadamard_bound (us i0) (hUstar_sub hu0_star)
          rw [(hUstar_F (us i0) hu0_star).1] at hhad
          have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
          have hlog_le : Real.log (d : ℝ) ≤ (d : ℝ) := by
            have := Real.log_le_sub_one_of_pos hd_pos
            linarith
          linarith
        have hwt : placeWeight (U.placeW F) (Finset.univ.biUnion (fun i => U.contactPlaces F (us i))) ≤
            (6 / δ) * (1 + U.h (us i0)) := by
          have hsub : Finset.univ.biUnion (fun i => U.contactPlaces F (us i)) ⊆
              Ustar.biUnion (fun x => U.contactPlaces F x) := by
            intro v hv
            rcases Finset.mem_biUnion.mp hv with ⟨i, _, hvi⟩
            exact Finset.mem_biUnion.mpr ⟨us i, (Finset.mem_filter.mp (hus i)).1, hvi⟩
          have hmono : placeWeight (U.placeW F) (Finset.univ.biUnion (fun i => U.contactPlaces F (us i))) ≤
              placeWeight (U.placeW F) (Ustar.biUnion (fun x => U.contactPlaces F x)) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun v _ _ => U.placeW_nonneg F v)
          exact hmono.trans (hUstar_wt (us i0) (Finset.mem_filter.mp (hus i0)).1)
        have hcoef : (1 : ℝ) ≤ (n : ℝ) / 2 - 2 * ((d : ℝ) - 1) - 6 / δ := by
          have hceil := Nat.le_ceil (2 * ((d : ℝ) - 1) + 6 / δ)
          have hn_cast : (n : ℝ) = 2 * (Nat.ceil (2 * ((d : ℝ) - 1) + 6 / δ) : ℝ) + 2 := by
            dsimp [n, n_unit_of]
            push_cast
            rfl
          linarith
        have hhi0_nn : 0 ≤ U.h (us i0) := U.h_nonneg (us i0)
        have h1 : ((n : ℝ) / 2 - 2 * ((d : ℝ) - 1) - 6 / δ) * U.h (us i0) ≤ H0_real := by
          dsimp [H0_real]
          linarith
        have h2 : U.h (us i0) ≤ ((n : ℝ) / 2 - 2 * ((d : ℝ) - 1) - 6 / δ) * U.h (us i0) := by
          nlinarith
        have h3 : U.h (us i0) ≤ (H0_rat : ℝ) := (h2.trans h1).trans hH0_le
        have hgt : (H0_rat : ℝ) < U.h (us i0) := (Finset.mem_filter.mp (hus i0)).2
        linarith
      have hlarge_le : U_large.card ≤ D_max := hGrid U_large hlarge_inZ
      have hUstar_le : (Ustar.card : ℝ) ≤ (nNorth d H0_rat : ℝ) + (D_max : ℝ) := by
        have : Ustar.card ≤ nNorth d H0_rat + D_max := by omega
        exact_mod_cast this
      have hexp_inv : ((1 - δ) ^ (r + 1))⁻¹ ≤ Real.exp (2 * δ * ((r + 1 : ℕ) : ℝ)) :=
        (lem_2_4_compression_proved (V := ℚ) (W := ℚ)
          ({(0 : ℕ)} : Finset ℕ) (Finset.singleton_nonempty 0)
          (fun _ => 1) (fun _ _ => zero_lt_one)
          (fun _ : Unit => (0 : ℝ)) (fun _ => le_refl 0)
          (fun _ => ∅) 0 (fun _ _ => by simp [placeWeight])
          (r + 1) (by rw [Module.finrank_self]; omega)
          (fun _ => 0) (fun _ => 0) (fun _ _ _ => by simp)
          δ hδ0 hδ1).2
      have hfac_pos : 0 < (δ / (2 * (2 : ℝ) ^ d.factorial)) * (1 - δ) ^ (r + 1) := by
        have h1 : 0 < 1 - δ := by linarith
        positivity
      have hpow_pos : 0 < (1 - δ) ^ (r + 1) := pow_pos (by linarith) _
      have hN_le : (S_sol.sols.card : ℝ) ≤
          (2 * (2 : ℝ) ^ d.factorial / δ) * ((1 - δ) ^ (r + 1))⁻¹ * (Ustar.card : ℝ) := by
        have hmul : (S_sol.sols.card : ℝ) * ((δ / (2 * (2 : ℝ) ^ d.factorial)) * (1 - δ) ^ (r + 1)) ≤
            (Ustar.card : ℝ) := by linarith
        calc (S_sol.sols.card : ℝ)
            = ((S_sol.sols.card : ℝ) * ((δ / (2 * (2 : ℝ) ^ d.factorial)) * (1 - δ) ^ (r + 1))) *
                ((2 * (2 : ℝ) ^ d.factorial / δ) * ((1 - δ) ^ (r + 1))⁻¹) := by
                field_simp [ne_of_gt hδ0, ne_of_gt hpow_pos]
          _ ≤ (Ustar.card : ℝ) * ((2 * (2 : ℝ) ^ d.factorial / δ) * ((1 - δ) ^ (r + 1))⁻¹) :=
                mul_le_mul_of_nonneg_right hmul (by positivity)
          _ = (2 * (2 : ℝ) ^ d.factorial / δ) * ((1 - δ) ^ (r + 1))⁻¹ * (Ustar.card : ℝ) := by ring
      have hexp_le : Real.exp (2 * δ * ((r + 1 : ℕ) : ℝ)) ≤ Real.exp ε₁ * Real.exp (ε₁ * (r : ℝ)) := by
        rw [← Real.exp_add]
        apply Real.exp_le_exp.mpr
        push_cast
        have hr_nn : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
        nlinarith
      have hinv_le : ((1 - δ) ^ (r + 1))⁻¹ ≤ Real.exp ε₁ * Real.exp (ε₁ * (r : ℝ)) :=
        hexp_inv.trans hexp_le
      calc (S_sol.sols.card : ℝ)
          ≤ (2 * (2 : ℝ) ^ d.factorial / δ) * ((1 - δ) ^ (r + 1))⁻¹ * (Ustar.card : ℝ) := hN_le
        _ ≤ (2 * (2 : ℝ) ^ d.factorial / δ) * (Real.exp ε₁ * Real.exp (ε₁ * (r : ℝ))) *
              ((nNorth d H0_rat : ℝ) + (D_max : ℝ)) := by
              have h1 : (2 * (2 : ℝ) ^ d.factorial / δ) * ((1 - δ) ^ (r + 1))⁻¹ ≤
                  (2 * (2 : ℝ) ^ d.factorial / δ) * (Real.exp ε₁ * Real.exp (ε₁ * (r : ℝ))) :=
                mul_le_mul_of_nonneg_left hinv_le (by positivity)
              exact mul_le_mul h1 hUstar_le (Nat.cast_nonneg _) (by positivity)
        _ = C_u * Real.exp (ε₁ * (r : ℝ)) := by dsimp [C_u]; ring
    · rw [Finset.not_nonempty_iff_eq_empty] at hN
      rw [hN, Finset.card_empty, Nat.cast_zero]
      positivity
  rcases hpart1 ε hε with ⟨C_unit, hCu_pos, hCu_bound⟩
  rcases hpart1 (ε / 2) (by linarith) with ⟨C_half, hCh_pos, hCh_bound⟩
  let C_sunit : ℝ := C_half * Real.exp (ε * ((d : ℝ) - 1))
  have hCs_pos : 0 < C_sunit := mul_pos hCh_pos (Real.exp_pos _)
  refine ⟨C_unit, C_sunit, hCu_pos, hCs_pos, hCu_bound, ?_⟩
  intro s S_sol
  have hb := hCh_bound (2 * s + 2 * (d - 1)) S_sol
  have hexp_eq : Real.exp ((ε / 2) * ((2 * s + 2 * (d - 1) : ℕ) : ℝ)) =
      Real.exp (ε * ((d : ℝ) - 1)) * Real.exp (ε * (s : ℝ)) := by
    rw [← Real.exp_add]
    congr 1
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hd]
    push_cast
    ring
  rw [hexp_eq] at hb
  calc (S_sol.sols.card : ℝ)
      ≤ C_half * (Real.exp (ε * ((d : ℝ) - 1)) * Real.exp (ε * (s : ℝ))) := hb
    _ = C_sunit * Real.exp (ε * (s : ℝ)) := by dsimp [C_sunit]; ring

/-! ## Lemma 6.4: Gauss-Valuation Locking and Non-PID Coset Reduction -/

namespace GaussLockAux

lemma ord_pow {K Pl : Type*} [Field K] (V : PlaceValSystem K Pl) (v : Pl) (x : K) :
    ∀ k : ℕ, V.ord v (x ^ k) = k • V.ord v x := by
  intro k
  induction k with
  | zero => simp [V.ord_one]
  | succ k ih =>
    rw [pow_succ, V.ord_mul, ih, succ_nsmul]

lemma ord_sum_ge_inf {K Pl ι : Type*} [Field K] (V : PlaceValSystem K Pl) (v : Pl)
    (s : Finset ι) (f : ι → K) (b : WithTop ℤ)
    (hb : ∀ i ∈ s, b ≤ V.ord v (f i)) :
    b ≤ V.ord v (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, V.ord_zero]
    exact le_top
  | @insert a t ha ih =>
    rw [Finset.sum_insert ha]
    have h1 : b ≤ V.ord v (f a) := hb a (Finset.mem_insert_self a t)
    have h2 : b ≤ V.ord v (∑ i ∈ t, f i) :=
      ih (fun i hi => hb i (Finset.mem_insert_of_mem hi))
    exact (le_min h1 h2).trans (V.ord_add_ge v _ _)

lemma ord_linear_ge {K Pl : Type*} [Field K] (V : PlaceValSystem K Pl) (v : Pl)
    (α β x y : K) :
    min (V.ord v β) (V.ord v (-α)) + pairVal V v x y ≤ V.ord v (β * x - α * y) := by
  have heq : β * x - α * y = β * x + (-α) * y := by ring
  rw [heq]
  have h1 : min (V.ord v β) (V.ord v (-α)) + pairVal V v x y ≤ V.ord v (β * x) := by
    rw [V.ord_mul]
    exact add_le_add (min_le_left _ _) (min_le_left _ _)
  have h2 : min (V.ord v β) (V.ord v (-α)) + pairVal V v x y ≤ V.ord v ((-α) * y) := by
    rw [V.ord_mul]
    exact add_le_add (min_le_right _ _) (min_le_right _ _)
  exact (le_min h1 h2).trans (V.ord_add_ge v _ _)

lemma ord_binaryForm_ge {K Pl : Type*} [Field K] {k : ℕ}
    (V : PlaceValSystem K Pl) (v : Pl) (g : BinaryForm K k) (x y : K) :
    g.placeVal V v + k • pairVal V v x y ≤ V.ord v (g.eval x y) := by
  unfold BinaryForm.eval
  refine ord_sum_ge_inf V v Finset.univ _ _ (fun j _ => ?_)
  rw [V.ord_mul, V.ord_mul, ord_pow, ord_pow]
  have hc : g.placeVal V v ≤ V.ord v (g.coeff j) :=
    Finset.inf'_le (fun i => V.ord v (g.coeff i)) (Finset.mem_univ j)
  have hx : (k - j.val) • pairVal V v x y ≤ (k - j.val) • V.ord v x :=
    nsmul_le_nsmul_right (min_le_left _ _) (k - j.val)
  have hy : j.val • pairVal V v x y ≤ j.val • V.ord v y :=
    nsmul_le_nsmul_right (min_le_right _ _) j.val
  have hsum : k • pairVal V v x y = (k - j.val) • pairVal V v x y + j.val • pairVal V v x y := by
    rw [← add_nsmul, Nat.sub_add_cancel (Nat.le_of_lt_succ j.isLt)]
  rw [hsum, add_assoc]
  exact add_le_add hc (add_le_add hx hy)

lemma withTop_eq_of_sum4_eq {a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ : WithTop ℤ}
    (h1 : a₁ ≤ b₁) (h2 : a₂ ≤ b₂) (h3 : a₃ ≤ b₃) (h4 : a₄ ≤ b₄)
    (hb1 : b₁ ≠ ⊤) (hb2 : b₂ ≠ ⊤) (hb3 : b₃ ≠ ⊤) (hb4 : b₄ ≠ ⊤)
    (hsum : b₁ + b₂ + b₃ + b₄ = a₁ + a₂ + a₃ + a₄) :
    b₁ = a₁ ∧ b₂ = a₂ ∧ b₃ = a₃ ∧ b₄ = a₄ := by
  obtain ⟨z₁, rfl⟩ := WithTop.ne_top_iff_exists.mp hb1
  obtain ⟨z₂, rfl⟩ := WithTop.ne_top_iff_exists.mp hb2
  obtain ⟨z₃, rfl⟩ := WithTop.ne_top_iff_exists.mp hb3
  obtain ⟨z₄, rfl⟩ := WithTop.ne_top_iff_exists.mp hb4
  obtain ⟨w₁, rfl⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_le_ne_top WithTop.coe_ne_top h1)
  obtain ⟨w₂, rfl⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_le_ne_top WithTop.coe_ne_top h2)
  obtain ⟨w₃, rfl⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_le_ne_top WithTop.coe_ne_top h3)
  obtain ⟨w₄, rfl⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_le_ne_top WithTop.coe_ne_top h4)
  have h1' : w₁ ≤ z₁ := WithTop.coe_le_coe.mp h1
  have h2' : w₂ ≤ z₂ := WithTop.coe_le_coe.mp h2
  have h3' : w₃ ≤ z₃ := WithTop.coe_le_coe.mp h3
  have h4' : w₄ ≤ z₄ := WithTop.coe_le_coe.mp h4
  have hsum' : z₁ + z₂ + z₃ + z₄ = w₁ + w₂ + w₃ + w₄ := by
    exact WithTop.coe_injective (by simpa [WithTop.coe_add] using hsum)
  refine ⟨?_, ?_, ?_, ?_⟩ <;> exact congrArg WithTop.some (by omega)

lemma ord_div_eq_zero_of_ord_eq {K Pl : Type*} [Field K] (V : PlaceValSystem K Pl)
    (v : Pl) (x y : K) (hy : y ≠ 0) (heq : V.ord v x = V.ord v y) :
    V.ord v (x / y) = 0 := by
  have hmul : V.ord v (x / y) + V.ord v y = V.ord v y := by
    rw [← V.ord_mul, div_mul_cancel₀ x hy, heq]
  rcases V.ord_ne_zero v y hy with ⟨zy, hzy⟩
  have hne : V.ord v (x / y) ≠ ⊤ := by
    intro htop
    rw [htop, WithTop.top_add, hzy] at hmul
    exact WithTop.top_ne_coe hmul
  obtain ⟨z, hz⟩ := WithTop.ne_top_iff_exists.mp hne
  rw [← hz, hzy] at hmul
  have hz0 : z = 0 := by
    have : z + zy = zy := WithTop.coe_injective (by simpa [WithTop.coe_add] using hmul)
    omega
  rw [← hz, hz0]
  rfl

end GaussLockAux

theorem lem_6_4_gauss_lock_proved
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
    (x₀ y₀ : K') (_h₀_nz : x₀ ≠ 0 ∨ y₀ ≠ 0)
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
        Φ (x₁, y₁) = Φ (x₂, y₂) → ProjEq (x₁, y₁) (x₂, y₂))) := by
  have hsiegel : ∀ x y : K',
      (α₂ * β₃ - α₃ * β₂) * (β₁ * x - α₁ * y) +
      (α₃ * β₁ - α₁ * β₃) * (β₂ * x - α₂ * y) +
      (α₁ * β₂ - α₂ * β₁) * (β₃ * x - α₃ * y) = 0 := by
    intro x y; ring
  refine ⟨hsiegel, ?_⟩
  let ℓ₁ : K' → K' → K' := fun x y => β₁ * x - α₁ * y
  let ℓ₂ : K' → K' → K' := fun x y => β₂ * x - α₂ * y
  let ℓ₃ : K' → K' → K' := fun x y => β₃ * x - α₃ * y
  have hnz_factors : ∀ x y : K', F.eval x y ≠ 0 →
      ℓ₁ x y ≠ 0 ∧ ℓ₂ x y ≠ 0 ∧ ℓ₃ x y ≠ 0 ∧ g.eval x y ≠ 0 := by
    intro x y hF
    rw [h_factor x y] at hF
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro h0; apply hF; simp [ℓ₁] at h0; simp [h0]
    · intro h0; apply hF; simp [ℓ₂] at h0; simp [h0]
    · intro h0; apply hF; simp [ℓ₃] at h0; simp [h0]
    · intro h0; apply hF; simp [h0]
  have hlock : ∀ (x y : K') (v : Pl), v ∉ S' → DefectZeroAt V F v x y →
      V.ord v (ℓ₁ x y) = min (V.ord v β₁) (V.ord v (-α₁)) + pairVal V v x y ∧
      V.ord v (ℓ₂ x y) = min (V.ord v β₂) (V.ord v (-α₂)) + pairVal V v x y ∧
      V.ord v (ℓ₃ x y) = min (V.ord v β₃) (V.ord v (-α₃)) + pairVal V v x y := by
    intro x y v hv hdef
    have hFne : F.eval x y ≠ 0 := hdef.1
    rcases hnz_factors x y hFne with ⟨h1, h2, h3, h4⟩
    have hnt1 : V.ord v (ℓ₁ x y) ≠ ⊤ := by
      rcases V.ord_ne_zero v (ℓ₁ x y) h1 with ⟨z, hz⟩; rw [hz]; exact WithTop.coe_ne_top
    have hnt2 : V.ord v (ℓ₂ x y) ≠ ⊤ := by
      rcases V.ord_ne_zero v (ℓ₂ x y) h2 with ⟨z, hz⟩; rw [hz]; exact WithTop.coe_ne_top
    have hnt3 : V.ord v (ℓ₃ x y) ≠ ⊤ := by
      rcases V.ord_ne_zero v (ℓ₃ x y) h3 with ⟨z, hz⟩; rw [hz]; exact WithTop.coe_ne_top
    have hnt4 : V.ord v (g.eval x y) ≠ ⊤ := by
      rcases V.ord_ne_zero v (g.eval x y) h4 with ⟨z, hz⟩; rw [hz]; exact WithTop.coe_ne_top
    have hsum : V.ord v (ℓ₁ x y) + V.ord v (ℓ₂ x y) + V.ord v (ℓ₃ x y) + V.ord v (g.eval x y) =
        (min (V.ord v β₁) (V.ord v (-α₁)) + pairVal V v x y) +
        (min (V.ord v β₂) (V.ord v (-α₂)) + pairVal V v x y) +
        (min (V.ord v β₃) (V.ord v (-α₃)) + pairVal V v x y) +
        (g.placeVal V v + (m - 3) • pairVal V v x y) := by
      have hL : V.ord v (F.eval x y) =
          V.ord v (ℓ₁ x y) + V.ord v (ℓ₂ x y) + V.ord v (ℓ₃ x y) + V.ord v (g.eval x y) := by
        rw [h_factor x y, V.ord_mul, V.ord_mul, V.ord_mul]
      rw [← hL, hdef.2, h_gauss v hv]
      have hm_eq : m • pairVal V v x y =
          pairVal V v x y + pairVal V v x y + pairVal V v x y + (m - 3) • pairVal V v x y := by
        have h1 : m = 1 + 1 + 1 + (m - 3) := by omega
        conv_lhs => rw [h1]
        simp only [add_nsmul, one_nsmul]
      rw [hm_eq]
      abel
    have hres := GaussLockAux.withTop_eq_of_sum4_eq
      (GaussLockAux.ord_linear_ge V v α₁ β₁ x y)
      (GaussLockAux.ord_linear_ge V v α₂ β₂ x y)
      (GaussLockAux.ord_linear_ge V v α₃ β₃ x y)
      (GaussLockAux.ord_binaryForm_ge V v g x y)
      hnt1 hnt2 hnt3 hnt4 hsum
    exact ⟨hres.1, hres.2.1, hres.2.2.1⟩
  rcases hnz_factors x₀ y₀ h₀_F with ⟨h0_1, h0_2, h0_3, _⟩
  let u₀ : K' := ℓ₁ x₀ y₀ / ℓ₃ x₀ y₀
  let v₀ : K' := ℓ₂ x₀ y₀ / ℓ₃ x₀ y₀
  have hu₀ : u₀ ≠ 0 := div_ne_zero h0_1 h0_3
  have hv₀ : v₀ ≠ 0 := div_ne_zero h0_2 h0_3
  let a : K' := -((α₂ * β₃ - α₃ * β₂) / (α₁ * β₂ - α₂ * β₁)) * u₀
  let b : K' := -((α₃ * β₁ - α₁ * β₃) / (α₁ * β₂ - α₂ * β₁)) * v₀
  have ha : a ≠ 0 := mul_ne_zero (neg_ne_zero.mpr (div_ne_zero hD₂₃ hD₁₂)) hu₀
  have hb : b ≠ 0 := mul_ne_zero (neg_ne_zero.mpr (div_ne_zero hD₃₁ hD₁₂)) hv₀
  let Φ : K' × K' → K' × K' := fun p =>
    (ℓ₁ p.1 p.2 / (u₀ * ℓ₃ p.1 p.2), ℓ₂ p.1 p.2 / (v₀ * ℓ₃ p.1 p.2))
  refine ⟨a, b, Φ, ha, hb, ?_, ?_, ?_⟩
  · intro x₁ y₁ x₂ y₂ hF1 hproj
    rcases hproj with ⟨lam, hlam, hx2, hy2⟩
    dsimp only at hx2 hy2
    rcases hnz_factors x₁ y₁ hF1 with ⟨_, _, h1_3, _⟩
    have hℓ1 : ℓ₁ x₂ y₂ = lam * ℓ₁ x₁ y₁ := by
      dsimp [ℓ₁]; rw [hx2, hy2]; ring
    have hℓ2 : ℓ₂ x₂ y₂ = lam * ℓ₂ x₁ y₁ := by
      dsimp [ℓ₂]; rw [hx2, hy2]; ring
    have hℓ3 : ℓ₃ x₂ y₂ = lam * ℓ₃ x₁ y₁ := by
      dsimp [ℓ₃]; rw [hx2, hy2]; ring
    refine Prod.ext ?_ ?_
    · dsimp [Φ]; rw [hℓ1, hℓ3]; field_simp [hlam, hu₀, h1_3]
    · dsimp [Φ]; rw [hℓ2, hℓ3]; field_simp [hlam, hv₀, h1_3]
  · intro x y _ hFne hdef
    rcases hnz_factors x y hFne with ⟨h1, h2, h3, _⟩
    have hunit1 : IsSUnit V S' (Φ (x, y)).1 := by
      refine ⟨div_ne_zero h1 (mul_ne_zero hu₀ h3), ?_⟩
      intro v hv
      have hxy := hlock x y v hv (hdef v hv)
      have h00 := hlock x₀ y₀ v hv (h₀_def v hv)
      have hrew : ℓ₁ x y / (u₀ * ℓ₃ x y) = (ℓ₁ x y * ℓ₃ x₀ y₀) / (ℓ₁ x₀ y₀ * ℓ₃ x y) := by
        dsimp [u₀]
        field_simp [h0_1, h0_3, h3]
      change V.ord v (ℓ₁ x y / (u₀ * ℓ₃ x y)) = 0
      rw [hrew]
      refine GaussLockAux.ord_div_eq_zero_of_ord_eq V v _ _ (mul_ne_zero h0_1 h3) ?_
      rw [V.ord_mul, V.ord_mul, hxy.1, hxy.2.2, h00.1, h00.2.2]
      abel
    have hunit2 : IsSUnit V S' (Φ (x, y)).2 := by
      refine ⟨div_ne_zero h2 (mul_ne_zero hv₀ h3), ?_⟩
      intro v hv
      have hxy := hlock x y v hv (hdef v hv)
      have h00 := hlock x₀ y₀ v hv (h₀_def v hv)
      have hrew : ℓ₂ x y / (v₀ * ℓ₃ x y) = (ℓ₂ x y * ℓ₃ x₀ y₀) / (ℓ₂ x₀ y₀ * ℓ₃ x y) := by
        dsimp [v₀]
        field_simp [h0_2, h0_3, h3]
      change V.ord v (ℓ₂ x y / (v₀ * ℓ₃ x y)) = 0
      rw [hrew]
      refine GaussLockAux.ord_div_eq_zero_of_ord_eq V v _ _ (mul_ne_zero h0_2 h3) ?_
      rw [V.ord_mul, V.ord_mul, hxy.2.1, hxy.2.2, h00.2.1, h00.2.2]
      abel
    have heq1 : a * (Φ (x, y)).1 + b * (Φ (x, y)).2 = 1 := by
      have hcomb : a * (Φ (x, y)).1 + b * (Φ (x, y)).2 =
          (-((α₂ * β₃ - α₃ * β₂) * ℓ₁ x y + (α₃ * β₁ - α₁ * β₃) * ℓ₂ x y)) /
            ((α₁ * β₂ - α₂ * β₁) * ℓ₃ x y) := by
        dsimp [a, b, Φ]
        field_simp [hD₁₂, hu₀, hv₀, h3]
        ring
      have hnum : -((α₂ * β₃ - α₃ * β₂) * ℓ₁ x y + (α₃ * β₁ - α₁ * β₃) * ℓ₂ x y) =
          (α₁ * β₂ - α₂ * β₁) * ℓ₃ x y := by
        dsimp [ℓ₁, ℓ₂, ℓ₃]
        ring
      rw [hcomb, hnum, div_self (mul_ne_zero hD₁₂ h3)]
    exact ⟨hunit1, hunit2, heq1⟩
  · intro x₁ y₁ x₂ y₂ _ _ hF1 hF2 hEq
    rcases hnz_factors x₁ y₁ hF1 with ⟨_, _, h1_3, _⟩
    rcases hnz_factors x₂ y₂ hF2 with ⟨_, _, h2_3, _⟩
    have hfst : ℓ₁ x₁ y₁ / (u₀ * ℓ₃ x₁ y₁) = ℓ₁ x₂ y₂ / (u₀ * ℓ₃ x₂ y₂) := congrArg Prod.fst hEq
    let lam : K' := ℓ₃ x₂ y₂ / ℓ₃ x₁ y₁
    have hlam : lam ≠ 0 := div_ne_zero h2_3 h1_3
    have h3eq : ℓ₃ x₂ y₂ = lam * ℓ₃ x₁ y₁ := by
      dsimp [lam]; field_simp [h1_3]
    have h1eq : ℓ₁ x₂ y₂ = lam * ℓ₁ x₁ y₁ := by
      dsimp [lam]
      field_simp [hu₀, h1_3, h2_3] at hfst ⊢
      linear_combination -hfst
    have hd1 : β₁ * (x₂ - lam * x₁) - α₁ * (y₂ - lam * y₁) = 0 := by
      dsimp [ℓ₁] at h1eq
      linear_combination h1eq
    have hd3 : β₃ * (x₂ - lam * x₁) - α₃ * (y₂ - lam * y₁) = 0 := by
      dsimp [ℓ₃] at h3eq
      linear_combination h3eq
    have hx_zero : (α₃ * β₁ - α₁ * β₃) * (x₂ - lam * x₁) = 0 := by
      linear_combination α₃ * hd1 - α₁ * hd3
    have hy_zero : (α₃ * β₁ - α₁ * β₃) * (y₂ - lam * y₁) = 0 := by
      linear_combination β₃ * hd1 - β₁ * hd3
    have hx : x₂ = lam * x₁ := sub_eq_zero.mp ((mul_eq_zero.mp hx_zero).resolve_left hD₃₁)
    have hy : y₂ = lam * y₁ := sub_eq_zero.mp ((mul_eq_zero.mp hy_zero).resolve_left hD₃₁)
    exact ⟨lam, hlam, hx, hy⟩

/-! ## Theorem 1.3: Effective Subexponential Counts for Thue–Mahler and Thue Equations -/

namespace ThueAux

lemma binaryForm_eval_smul {K : Type*} [CommRing K] {m : ℕ}
    (F : BinaryForm K m) (lam x y : K) :
    F.eval (lam * x) (lam * y) = lam ^ m * F.eval x y := by
  unfold BinaryForm.eval
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [mul_pow, mul_pow]
  have hpow : lam ^ (m - j.val) * lam ^ j.val = lam ^ m := by
    rw [← pow_add, Nat.sub_add_cancel (Nat.le_of_lt_succ j.isLt)]
  calc F.coeff j * (lam ^ (m - j.val) * x ^ (m - j.val)) * (lam ^ j.val * y ^ j.val)
      = (lam ^ (m - j.val) * lam ^ j.val) * (F.coeff j * x ^ (m - j.val) * y ^ j.val) := by ring
    _ = lam ^ m * (F.coeff j * x ^ (m - j.val) * y ^ j.val) := by rw [hpow]

end ThueAux

theorem thm_1_3_thue_mahler_and_thue_proved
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
        (Sol.card : ℝ) ≤ (m : ℝ) * C_TM * Real.exp (ε * (ω : ℝ))) := by
  classical
  let M : ℕ := m * (m - 1) * (m - 2)
  have hM_pos : 0 < M := by
    have h1 : 0 < m := by omega
    have h2 : 0 < m - 1 := by omega
    have h3 : 0 < m - 2 := by omega
    exact Nat.mul_pos (Nat.mul_pos h1 h2) h3
  have hM_real_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos
  have hd_ext : 1 ≤ d * M := Nat.mul_pos (by omega) hM_pos
  have hε' : 0 < ε / (M : ℝ) := div_pos hε hM_real_pos
  rcases thm_1_2_unit_and_sunit_proved (d * M) hd_ext (ε / (M : ℝ)) hε' U_ext with
    ⟨_, C_TM, _, hCTM_pos, _, hSunit⟩
  refine ⟨C_TM, hCTM_pos, ?_, ?_⟩
  · intro s STM _ S_pts S_ext hSext_le S_sol Φ hΦ_mem hΦ_inj
    have hcard_le : S_pts.card ≤ S_sol.sols.card := by
      have himg : S_pts.image Φ ⊆ S_sol.sols := by
        intro e he
        rcases Finset.mem_image.mp he with ⟨p, hp, rfl⟩
        exact hΦ_mem p hp
      calc S_pts.card
          = (S_pts.image Φ).card := (Finset.card_image_of_injOn (fun p₁ hp₁ p₂ hp₂ h =>
              hΦ_inj p₁ (Finset.mem_coe.mp hp₁) p₂ (Finset.mem_coe.mp hp₂) h)).symm
        _ ≤ S_sol.sols.card := Finset.card_le_card himg
    have hb := hSunit S_ext S_sol
    have hexp_le : Real.exp ((ε / (M : ℝ)) * (S_ext : ℝ)) ≤ Real.exp (ε * (s : ℝ)) := by
      apply Real.exp_le_exp.mpr
      have hcast : (S_ext : ℝ) ≤ (M : ℝ) * (s : ℝ) := by exact_mod_cast hSext_le
      calc (ε / (M : ℝ)) * (S_ext : ℝ)
          ≤ (ε / (M : ℝ)) * ((M : ℝ) * (s : ℝ)) := mul_le_mul_of_nonneg_left hcast (le_of_lt hε')
        _ = ε * (s : ℝ) := by field_simp [ne_of_gt hM_real_pos]
    calc (S_pts.card : ℝ)
        ≤ (S_sol.sols.card : ℝ) := by exact_mod_cast hcard_le
      _ ≤ C_TM * Real.exp ((ε / (M : ℝ)) * (S_ext : ℝ)) := hb
      _ ≤ C_TM * Real.exp (ε * (s : ℝ)) := mul_le_mul_of_nonneg_left hexp_le (le_of_lt hCTM_pos)
  · intro K _ ω F c hc Sol S_ext hSext_le S_sol Φ hSol_eq hΦ_mem hΦ_proj
    let img : Finset U_ext.Elem := Sol.image Φ
    have himg_sub : img ⊆ S_sol.sols := by
      intro e he
      rcases Finset.mem_image.mp he with ⟨p, hp, rfl⟩
      exact hΦ_mem p hp
    have hfib_le : ∀ e ∈ img, (Sol.filter (fun p => Φ p = e)).card ≤ m := by
      intro e he
      let fib : Finset (K × K) := Sol.filter (fun p => Φ p = e)
      by_cases hne : fib.Nonempty
      · rcases hne with ⟨p0, hp0⟩
        have hp0S : p0 ∈ Sol := (Finset.mem_filter.mp hp0).1
        have hp0e : Φ p0 = e := (Finset.mem_filter.mp hp0).2
        have hp0_eq : F.eval p0.1 p0.2 = c := (hSol_eq p0 hp0S).1
        have hp0_nz : p0.1 ≠ 0 ∨ p0.2 ≠ 0 := (hSol_eq p0 hp0S).2
        let ratio : K × K → K := fun p => if p0.1 ≠ 0 then p.1 / p0.1 else p.2 / p0.2
        have hratio_inj : Set.InjOn ratio (fib : Set (K × K)) := by
          intro p₁ hp₁ p₂ hp₂ hEq
          have hp₁S : p₁ ∈ Sol := (Finset.mem_filter.mp (Finset.mem_coe.mp hp₁)).1
          have hp₁e : Φ p₁ = e := (Finset.mem_filter.mp (Finset.mem_coe.mp hp₁)).2
          have hp₂S : p₂ ∈ Sol := (Finset.mem_filter.mp (Finset.mem_coe.mp hp₂)).1
          have hp₂e : Φ p₂ = e := (Finset.mem_filter.mp (Finset.mem_coe.mp hp₂)).2
          rcases hΦ_proj p0 hp0S p₁ hp₁S (hp0e.trans hp₁e.symm) with ⟨l₁, _, h1x, h1y⟩
          rcases hΦ_proj p0 hp0S p₂ hp₂S (hp0e.trans hp₂e.symm) with ⟨l₂, _, h2x, h2y⟩
          have hl : l₁ = l₂ := by
            by_cases hx0 : p0.1 ≠ 0
            · have hr1 : ratio p₁ = l₁ := by simp [ratio, hx0, h1x, mul_div_cancel_right₀ _ hx0]
              have hr2 : ratio p₂ = l₂ := by simp [ratio, hx0, h2x, mul_div_cancel_right₀ _ hx0]
              rw [← hr1, ← hr2, hEq]
            · have hy0 : p0.2 ≠ 0 := hp0_nz.resolve_left hx0
              have hr1 : ratio p₁ = l₁ := by simp [ratio, hx0, h1y, mul_div_cancel_right₀ _ hy0]
              have hr2 : ratio p₂ = l₂ := by simp [ratio, hx0, h2y, mul_div_cancel_right₀ _ hy0]
              rw [← hr1, ← hr2, hEq]
          exact Prod.ext (by rw [h1x, h2x, hl]) (by rw [h1y, h2y, hl])
        have hratio_root : fib.image ratio ⊆ (Polynomial.nthRoots m (1 : K)).toFinset := by
          intro l hl
          rcases Finset.mem_image.mp hl with ⟨p, hp, rfl⟩
          have hpS : p ∈ Sol := (Finset.mem_filter.mp hp).1
          have hpe : Φ p = e := (Finset.mem_filter.mp hp).2
          rcases hΦ_proj p0 hp0S p hpS (hp0e.trans hpe.symm) with ⟨lam, _, hpx, hpy⟩
          have hrl : ratio p = lam := by
            by_cases hx0 : p0.1 ≠ 0
            · simp [ratio, hx0, hpx, mul_div_cancel_right₀ _ hx0]
            · have hy0 : p0.2 ≠ 0 := hp0_nz.resolve_left hx0
              simp [ratio, hx0, hpy, mul_div_cancel_right₀ _ hy0]
          rw [hrl, Multiset.mem_toFinset, Polynomial.mem_nthRoots (by omega)]
          have hev : F.eval (lam * p0.1) (lam * p0.2) = c := by
            rw [← hpx, ← hpy]
            exact (hSol_eq p hpS).1
          rw [ThueAux.binaryForm_eval_smul, hp0_eq] at hev
          exact mul_right_cancel₀ hc (by simpa using hev)
        calc fib.card
            = (fib.image ratio).card := (Finset.card_image_of_injOn hratio_inj).symm
          _ ≤ (Polynomial.nthRoots m (1 : K)).toFinset.card := Finset.card_le_card hratio_root
          _ ≤ (Polynomial.nthRoots m (1 : K)).card := Multiset.toFinset_card_le _
          _ ≤ m := Polynomial.card_nthRoots m (1 : K)
      · rw [Finset.not_nonempty_iff_eq_empty] at hne
        change fib.card ≤ m
        rw [hne, Finset.card_empty]
        exact Nat.zero_le m
    have hSol_le : Sol.card ≤ img.card * m := by
      have hsum : Sol.card = ∑ e ∈ img, (Sol.filter (fun p => Φ p = e)).card := by
        simpa [img] using Finset.card_eq_sum_card_image Φ Sol
      rw [hsum]
      calc ∑ e ∈ img, (Sol.filter (fun p => Φ p = e)).card
          ≤ ∑ _e ∈ img, m := Finset.sum_le_sum hfib_le
        _ = img.card * m := by rw [Finset.sum_const, smul_eq_mul]
    have himg_le : (img.card : ℝ) ≤ C_TM * Real.exp (ε * (ω : ℝ)) := by
      have hb := hSunit S_ext S_sol
      have hexp_le : Real.exp ((ε / (M : ℝ)) * (S_ext : ℝ)) ≤ Real.exp (ε * (ω : ℝ)) := by
        apply Real.exp_le_exp.mpr
        have hcast : (S_ext : ℝ) ≤ (M : ℝ) * (ω : ℝ) := by exact_mod_cast hSext_le
        calc (ε / (M : ℝ)) * (S_ext : ℝ)
            ≤ (ε / (M : ℝ)) * ((M : ℝ) * (ω : ℝ)) := mul_le_mul_of_nonneg_left hcast (le_of_lt hε')
          _ = ε * (ω : ℝ) := by field_simp [ne_of_gt hM_real_pos]
      calc (img.card : ℝ)
          ≤ (S_sol.sols.card : ℝ) := by exact_mod_cast Finset.card_le_card himg_sub
        _ ≤ C_TM * Real.exp ((ε / (M : ℝ)) * (S_ext : ℝ)) := hb
        _ ≤ C_TM * Real.exp (ε * (ω : ℝ)) := mul_le_mul_of_nonneg_left hexp_le (le_of_lt hCTM_pos)
    calc (Sol.card : ℝ)
        ≤ (img.card : ℝ) * (m : ℝ) := by exact_mod_cast hSol_le
      _ = (m : ℝ) * (img.card : ℝ) := mul_comm _ _
      _ ≤ (m : ℝ) * (C_TM * Real.exp (ε * (ω : ℝ))) :=
            mul_le_mul_of_nonneg_left himg_le (Nat.cast_nonneg m)
      _ = (m : ℝ) * C_TM * Real.exp (ε * (ω : ℝ)) := by ring

end SubexpSUnit
