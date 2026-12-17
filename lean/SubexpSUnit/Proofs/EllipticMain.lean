-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
import SubexpSUnit.Defs.Core
import SubexpSUnit.Defs.Premises
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Algebra.EuclideanDomain.Basic
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Section 5 Proofs: Grid Elimination, Fixed Fibers, Theorem 1.1, and Corollaries 5.4–5.6

Proves Lemmas 5.1, 5.2, Proposition 5.3, Theorem 1.1, and Corollaries 5.4, 5.5, and 5.6.
-/

namespace SubexpSUnit.Proofs

open scoped BigOperators
open SubexpSUnit

/-! ## Lemma 5.1: Denominator-Free Hesse Normal Form and Computable Exceptional Base Locus -/

/-- Monic cubic normal-form reduction of `(x^(i))^d` modulo `x_i³ + y_i³ + z_i³ - 3 b x_i y_i z_i`,
keeping `deg_{x^(i)} ≤ 2` and touching only the `i`-th projective plane variables. -/
private noncomputable def reduceXPower (n : ℕ) (i : Fin n) :
    ℕ → MvPolynomial (P2Var n) (Polynomial ℚ)
  | 0 => 1
  | 1 => MvPolynomial.X (i, 0)
  | 2 => MvPolynomial.X (i, 0) ^ 2
  | k + 3 =>
      MvPolynomial.C (3 * Polynomial.X) * MvPolynomial.X (i, 1) * MvPolynomial.X (i, 2) *
        reduceXPower n i (k + 1) -
      (MvPolynomial.X (i, 1) ^ 3 + MvPolynomial.X (i, 2) ^ 3) * reduceXPower n i k

/-- Auxiliary support predicate: `P` has `deg_{x^(i)} ≤ 2` and zero degree in `x^(j)` for `j ≠ i`. -/
private def OnlyCoordReduced (n : ℕ) (i : Fin n) (P : MvPolynomial (P2Var n) (Polynomial ℚ)) : Prop :=
  ∀ m ∈ P.support, m (i, 0) ≤ 2 ∧ ∀ j : Fin n, j ≠ i → m (j, 0) = 0

private lemma onlyCoordReduced_add {n : ℕ} {i : Fin n}
    {P Q : MvPolynomial (P2Var n) (Polynomial ℚ)}
    (hP : OnlyCoordReduced n i P) (hQ : OnlyCoordReduced n i Q) :
    OnlyCoordReduced n i (P + Q) := by
  intro m hm
  rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with h | h
  · exact hP m h
  · exact hQ m h

private lemma support_C_eq_zero {σ R : Type*} [DecidableEq σ] [CommSemiring R] {c : R} {m : σ →₀ ℕ}
    (hm : m ∈ (MvPolynomial.C c : MvPolynomial σ R).support) : m = 0 := by
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_C] at hm
  by_contra hne
  exact hm (by simp [Ne.symm hne])

private lemma onlyCoordReduced_sub {n : ℕ} {i : Fin n}
    {P Q : MvPolynomial (P2Var n) (Polynomial ℚ)}
    (hP : OnlyCoordReduced n i P) (hQ : OnlyCoordReduced n i Q) :
    OnlyCoordReduced n i (P - Q) := by
  rw [sub_eq_add_neg]
  refine onlyCoordReduced_add hP ?_
  intro m hm
  have hm' : m ∈ Q.support := by
    rw [MvPolynomial.mem_support_iff] at hm ⊢
    intro h0
    apply hm
    change (-Q).coeff m = 0
    have : (-Q).coeff m = -(Q.coeff m) := rfl
    rw [this, h0, neg_zero]
  exact hQ m hm'

private lemma onlyCoordReduced_mul_noX {n : ℕ} {i : Fin n}
    {A P : MvPolynomial (P2Var n) (Polynomial ℚ)}
    (hA : ∀ m ∈ A.support, ∀ j : Fin n, m (j, 0) = 0)
    (hP : OnlyCoordReduced n i P) :
    OnlyCoordReduced n i (A * P) := by
  intro m hm
  rcases Finset.mem_add.mp (MvPolynomial.support_mul A P hm) with ⟨m₁, hm₁, m₂, hm₂, rfl⟩
  have h1 := hA m₁ hm₁
  have h2 := hP m₂ hm₂
  refine ⟨?_, ?_⟩
  · simp [Finsupp.add_apply, h1 i, h2.1]
  · intro j hj
    simp [Finsupp.add_apply, h1 j, h2.2 j hj]

private lemma noX_C {n : ℕ} (c : Polynomial ℚ) :
    ∀ m ∈ (MvPolynomial.C c : MvPolynomial (P2Var n) (Polynomial ℚ)).support,
      ∀ j : Fin n, m (j, 0) = 0 := by
  intro m hm j
  have hm0 : m = 0 := support_C_eq_zero hm
  simp [hm0]

private lemma noX_X_non0 {n : ℕ} (i : Fin n) (c : Fin 3) (hc : c ≠ 0) :
    ∀ m ∈ (MvPolynomial.X (i, c) : MvPolynomial (P2Var n) (Polynomial ℚ)).support,
      ∀ j : Fin n, m (j, 0) = 0 := by
  intro m hm j
  have hm1 : m = Finsupp.single (i, c) 1 := by
    simpa [MvPolynomial.support_X] using hm
  subst hm1
  have hne : (i, c) ≠ (j, 0) := fun h => hc (congrArg Prod.snd h)
  exact Finsupp.single_eq_of_ne hne.symm

private lemma noX_mul {n : ℕ} {A B : MvPolynomial (P2Var n) (Polynomial ℚ)}
    (hA : ∀ m ∈ A.support, ∀ j : Fin n, m (j, 0) = 0)
    (hB : ∀ m ∈ B.support, ∀ j : Fin n, m (j, 0) = 0) :
    ∀ m ∈ (A * B).support, ∀ j : Fin n, m (j, 0) = 0 := by
  intro m hm j
  rcases Finset.mem_add.mp (MvPolynomial.support_mul A B hm) with ⟨m₁, hm₁, m₂, hm₂, rfl⟩
  simp [Finsupp.add_apply, hA m₁ hm₁ j, hB m₂ hm₂ j]

private lemma noX_add {n : ℕ} {A B : MvPolynomial (P2Var n) (Polynomial ℚ)}
    (hA : ∀ m ∈ A.support, ∀ j : Fin n, m (j, 0) = 0)
    (hB : ∀ m ∈ B.support, ∀ j : Fin n, m (j, 0) = 0) :
    ∀ m ∈ (A + B).support, ∀ j : Fin n, m (j, 0) = 0 := by
  intro m hm j
  rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with h | h
  · exact hA m h j
  · exact hB m h j

private lemma noX_pow {n : ℕ} {A : MvPolynomial (P2Var n) (Polynomial ℚ)}
    (hA : ∀ m ∈ A.support, ∀ j : Fin n, m (j, 0) = 0) :
    ∀ k : ℕ, ∀ m ∈ (A ^ k).support, ∀ j : Fin n, m (j, 0) = 0 := by
  intro k
  induction k with
  | zero =>
    intro m hm j
    have h1 : (A ^ 0 : MvPolynomial (P2Var n) (Polynomial ℚ)) = MvPolynomial.C 1 := by simp
    rw [h1] at hm
    exact noX_C 1 m hm j
  | succ k ih =>
    rw [pow_succ]
    exact noX_mul ih hA

private lemma reduceXPower_reduced (n : ℕ) (i : Fin n) :
    ∀ d : ℕ, OnlyCoordReduced n i (reduceXPower n i d) := by
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    match d with
    | 0 =>
      intro m hm
      have h1 : (reduceXPower n i 0) = MvPolynomial.C 1 := by simp [reduceXPower]
      rw [h1] at hm
      have hm0 := support_C_eq_zero hm
      subst hm0
      exact ⟨Nat.zero_le 2, fun _ _ => rfl⟩
    | 1 =>
      intro m hm
      simp only [reduceXPower, MvPolynomial.support_X, Finset.mem_singleton] at hm
      subst hm
      refine ⟨by simp, fun j hj => ?_⟩
      have hne : (i, (0 : Fin 3)) ≠ (j, 0) := fun h => hj (congrArg Prod.fst h).symm
      exact Finsupp.single_eq_of_ne hne.symm
    | 2 =>
      intro m hm
      simp only [reduceXPower, sq] at hm
      rcases Finset.mem_add.mp (MvPolynomial.support_mul _ _ hm) with ⟨m₁, hm₁, m₂, hm₂, rfl⟩
      simp only [MvPolynomial.support_X, Finset.mem_singleton] at hm₁ hm₂
      subst hm₁; subst hm₂
      refine ⟨by simp, fun j hj => ?_⟩
      have hne : (i, (0 : Fin 3)) ≠ (j, 0) := fun h => hj (congrArg Prod.fst h).symm
      rw [Finsupp.add_apply, Finsupp.single_eq_of_ne hne.symm, add_zero]
    | k + 3 =>
      simp only [reduceXPower]
      refine onlyCoordReduced_sub ?_ ?_
      · refine onlyCoordReduced_mul_noX ?_ (ih (k + 1) (by omega))
        exact noX_mul (noX_mul (noX_C _) (noX_X_non0 i 1 (by decide))) (noX_X_non0 i 2 (by decide))
      · refine onlyCoordReduced_mul_noX ?_ (ih k (by omega))
        exact noX_add (noX_pow (noX_X_non0 i 1 (by decide)) 3)
          (noX_pow (noX_X_non0 i 2 (by decide)) 3)

private lemma eval_reduceXPower {K : Type*} [Field K] [Algebra ℚ K] {n : ℕ}
    (b : K) (pts : Fin n → HessePoint K b) (i : Fin n) :
    ∀ d : ℕ,
      MvPolynomial.eval₂ (Polynomial.eval₂RingHom (algebraMap ℚ K) b)
        (fun v : P2Var n =>
          match v.2 with
          | ⟨0, _⟩ => (pts v.1).x
          | ⟨1, _⟩ => (pts v.1).y
          | ⟨2, _⟩ => (pts v.1).z) (reduceXPower n i d) =
      (pts i).x ^ d := by
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    match d with
    | 0 => simp [reduceXPower]
    | 1 => simp [reduceXPower]
    | 2 => simp [reduceXPower]
    | k + 3 =>
      let ev := MvPolynomial.eval₂Hom (Polynomial.eval₂RingHom (algebraMap ℚ K) b)
        (fun v : P2Var n =>
          match v.2 with
          | ⟨0, _⟩ => (pts v.1).x
          | ⟨1, _⟩ => (pts v.1).y
          | ⟨2, _⟩ => (pts v.1).z)
      change ev (reduceXPower n i (k + 3)) = (pts i).x ^ (k + 3)
      simp only [reduceXPower, map_sub, map_mul, map_add, map_pow, ev, MvPolynomial.eval₂Hom_C,
        MvPolynomial.eval₂Hom_X']
      change _ * MvPolynomial.eval₂ (Polynomial.eval₂RingHom (algebraMap ℚ K) b) _ (reduceXPower n i (k + 1)) -
        _ * MvPolynomial.eval₂ (Polynomial.eval₂RingHom (algebraMap ℚ K) b) _ (reduceXPower n i k) = _
      rw [ih (k + 1) (by omega), ih k (by omega)]
      have hX : Polynomial.eval₂RingHom (algebraMap ℚ K) b Polynomial.X = b :=
        Polynomial.eval₂_X _ _
      simp only [hX, map_ofNat]
      have hon : (pts i).x ^ 3 + (pts i).y ^ 3 + (pts i).z ^ 3 - 3 * b * (pts i).x * (pts i).y * (pts i).z = 0 :=
        (pts i).on_curve
      have hx3 : (pts i).x ^ 3 =
          3 * b * (pts i).x * (pts i).y * (pts i).z - ((pts i).y ^ 3 + (pts i).z ^ 3) := by
        linear_combination hon
      calc
        3 * b * (pts i).y * (pts i).z * (pts i).x ^ (k + 1) -
            ((pts i).y ^ 3 + (pts i).z ^ 3) * (pts i).x ^ k
            = (3 * b * (pts i).x * (pts i).y * (pts i).z - ((pts i).y ^ 3 + (pts i).z ^ 3)) *
                (pts i).x ^ k := by ring
        _ = (pts i).x ^ 3 * (pts i).x ^ k := by rw [hx3]
        _ = (pts i).x ^ (k + 3) := by ring

/-- Reduction of a single monomial `m : P2Var n →₀ ℕ`. -/
private noncomputable def reduceMonomial (n : ℕ) (m : P2Var n →₀ ℕ) :
    MvPolynomial (P2Var n) (Polynomial ℚ) :=
  ∏ i : Fin n,
    reduceXPower n i (m (i, 0)) *
      MvPolynomial.X (i, 1) ^ (m (i, 1)) *
      MvPolynomial.X (i, 2) ^ (m (i, 2))

private lemma reduceMonomial_reduced (n : ℕ) (m : P2Var n →₀ ℕ) :
    IsHesseReduced (reduceMonomial n m) := by
  have hprod : ∀ (S : Finset (Fin n)),
      ∀ m' ∈ (∏ i ∈ S,
        reduceXPower n i (m (i, 0)) *
          MvPolynomial.X (i, 1) ^ (m (i, 1)) *
          MvPolynomial.X (i, 2) ^ (m (i, 2))).support,
      ∀ j : Fin n, (j ∈ S → m' (j, 0) ≤ 2) ∧ (j ∉ S → m' (j, 0) = 0) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro m' hm' j
      rw [Finset.prod_empty] at hm'
      have h1 : (1 : MvPolynomial (P2Var n) (Polynomial ℚ)) = MvPolynomial.C 1 := rfl
      rw [h1] at hm'
      have hm0 := support_C_eq_zero hm'
      subst hm0
      exact ⟨fun h => (Finset.notMem_empty _ h).elim, fun _ => rfl⟩
    | @insert a S ha ih =>
      intro m' hm' j
      rw [Finset.prod_insert ha] at hm'
      rcases Finset.mem_add.mp (MvPolynomial.support_mul _ _ hm') with ⟨m₁, hm₁, m₂, hm₂, rfl⟩
      have ha_red : OnlyCoordReduced n a
          (reduceXPower n a (m (a, 0)) * MvPolynomial.X (a, 1) ^ (m (a, 1)) * MvPolynomial.X (a, 2) ^ (m (a, 2))) := by
        have hcomm :
            reduceXPower n a (m (a, 0)) * MvPolynomial.X (a, 1) ^ (m (a, 1)) * MvPolynomial.X (a, 2) ^ (m (a, 2)) =
            (MvPolynomial.X (a, 1) ^ (m (a, 1)) * MvPolynomial.X (a, 2) ^ (m (a, 2))) *
              reduceXPower n a (m (a, 0)) := by ring
        rw [hcomm]
        exact onlyCoordReduced_mul_noX
          (noX_mul (noX_pow (noX_X_non0 a 1 (by decide)) _) (noX_pow (noX_X_non0 a 2 (by decide)) _))
          (reduceXPower_reduced n a (m (a, 0)))
      have h1 := ha_red m₁ hm₁
      have h2 := ih m₂ hm₂ j
      refine ⟨?_, ?_⟩
      · intro hj
        rcases Finset.mem_insert.mp hj with rfl | hjS
        · simp [Finsupp.add_apply, h1.1, h2.2 ha]
        · have hne : j ≠ a := fun h => ha (h ▸ hjS)
          simp [Finsupp.add_apply, h1.2 j hne, h2.1 hjS]
      · intro hj
        have hne : j ≠ a := fun h => hj (Finset.mem_insert.mpr (Or.inl h))
        have hjS : j ∉ S := fun h => hj (Finset.mem_insert.mpr (Or.inr h))
        simp [Finsupp.add_apply, h1.2 j hne, h2.2 hjS]
  intro m' hm' i
  exact (hprod Finset.univ m' hm' i).1 (Finset.mem_univ i)

private lemma eval_reduceMonomial {K : Type*} [Field K] [Algebra ℚ K] {n : ℕ}
    (b : K) (pts : Fin n → HessePoint K b) (m : P2Var n →₀ ℕ) :
    MvPolynomial.eval₂ (Polynomial.eval₂RingHom (algebraMap ℚ K) b)
      (fun v : P2Var n =>
        match v.2 with
        | ⟨0, _⟩ => (pts v.1).x
        | ⟨1, _⟩ => (pts v.1).y
        | ⟨2, _⟩ => (pts v.1).z) (reduceMonomial n m) =
    m.prod (fun v k =>
      (match v.2 with
        | ⟨0, _⟩ => (pts v.1).x
        | ⟨1, _⟩ => (pts v.1).y
        | ⟨2, _⟩ => (pts v.1).z) ^ k) := by
  let f : P2Var n → K := fun v =>
    match v.2 with
    | ⟨0, _⟩ => (pts v.1).x
    | ⟨1, _⟩ => (pts v.1).y
    | ⟨2, _⟩ => (pts v.1).z
  let ev := MvPolynomial.eval₂Hom (Polynomial.eval₂RingHom (algebraMap ℚ K) b) f
  change ev (reduceMonomial n m) = m.prod (fun v k => f v ^ k)
  unfold reduceMonomial
  rw [map_prod]
  have hterm : ∀ i : Fin n,
      ev (reduceXPower n i (m (i, 0)) * MvPolynomial.X (i, 1) ^ m (i, 1) * MvPolynomial.X (i, 2) ^ m (i, 2)) =
      ∏ c : Fin 3, f (i, c) ^ m (i, c) := by
    intro i
    simp only [map_mul, map_pow, ev, MvPolynomial.eval₂Hom_X']
    change MvPolynomial.eval₂ (Polynomial.eval₂RingHom (algebraMap ℚ K) b) f (reduceXPower n i (m (i, 0))) *
      f (i, 1) ^ m (i, 1) * f (i, 2) ^ m (i, 2) = _
    rw [eval_reduceXPower b pts i (m (i, 0))]
    rw [Fin.prod_univ_three]
  simp_rw [hterm]
  rw [Finsupp.prod_of_support_subset m (Finset.subset_univ m.support) (fun v k => f v ^ k) (by simp)]
  exact (Fintype.prod_prod_type (fun v : P2Var n => f v ^ m v)).symm

private lemma exists_finset_poly_gcd {α : Type*} [DecidableEq α]
    (S : Finset α) (f : α → Polynomial ℚ) :
    ∃ (g : Polynomial ℚ) (c : α → Polynomial ℚ),
      (∀ a ∈ S, g ∣ f a) ∧
      g = ∑ a ∈ S, c a * f a := by
  induction S using Finset.induction_on with
  | empty =>
    exact ⟨0, fun _ => 0, fun _ h => (Finset.notMem_empty _ h).elim, by simp⟩
  | @insert a S ha ih =>
    obtain ⟨g₀, c₀, hdvd₀, hbez₀⟩ := ih
    let g := EuclideanDomain.gcd (f a) g₀
    let A := EuclideanDomain.gcdA (f a) g₀
    let B := EuclideanDomain.gcdB (f a) g₀
    refine ⟨g, fun x => if x = a then A else B * c₀ x, ?_, ?_⟩
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hxS
      · exact EuclideanDomain.gcd_dvd_left (f x) g₀
      · exact (EuclideanDomain.gcd_dvd_right (f a) g₀).trans (hdvd₀ x hxS)
    · rw [Finset.sum_insert ha]
      simp only [ite_true]
      have hsumS : ∑ x ∈ S, (if x = a then A else B * c₀ x) * f x =
          B * ∑ x ∈ S, c₀ x * f x := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro x hx
        have hxa : x ≠ a := fun h => ha (h ▸ hx)
        simp [hxa, mul_assoc]
      rw [hsumS, ← hbez₀]
      have hgab := EuclideanDomain.gcd_eq_gcd_ab (f a) g₀
      dsimp only [g, A, B]
      rw [hgab]
      ring

/-- Proof of **Lemma 5.1** (Denominator-free Hesse normal form and computable exceptional base locus). -/
theorem lem_5_1_hesse_normal_form_proved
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
            ∀ m ∈ Gbar.support, Polynomial.aeval b (Gbar.coeff m) = 0) := by
  let Gbar : MvPolynomial (P2Var n) (Polynomial ℚ) :=
    ∑ m ∈ G.support, MvPolynomial.C (G.coeff m) * reduceMonomial n m
  refine ⟨Gbar, ?_, ?_, ?_⟩
  · -- `IsHesseReduced Gbar`
    have hsum_red : ∀ (S : Finset (P2Var n →₀ ℕ)),
        IsHesseReduced (∑ m ∈ S, MvPolynomial.C (G.coeff m) * reduceMonomial n m) := by
      intro S
      induction S using Finset.induction_on with
      | empty =>
        intro m hm
        simp at hm
      | @insert a S ha ih =>
        rw [Finset.sum_insert ha]
        intro m hm i
        rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with h1 | h2
        · rcases Finset.mem_add.mp (MvPolynomial.support_mul _ _ h1) with ⟨m₁, hm₁, m₂, hm₂, rfl⟩
          have hm1_0 : m₁ = 0 := support_C_eq_zero hm₁
          subst hm1_0
          simpa using reduceMonomial_reduced n a m₂ hm₂ i
        · exact ih m h2 i
    exact hsum_red G.support
  · -- Evaluation equality on `E_b^n`
    intro K _ _ b pts
    let ev := MvPolynomial.eval₂Hom (Polynomial.eval₂RingHom (algebraMap ℚ K) b)
      (fun v : P2Var n =>
        match v.2 with
        | ⟨0, _⟩ => (pts v.1).x
        | ⟨1, _⟩ => (pts v.1).y
        | ⟨2, _⟩ => (pts v.1).z)
    change ev G = ev Gbar
    dsimp only [Gbar]
    rw [map_sum]
    conv_lhs => rw [G.as_sum]
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro m _
    simp only [ev, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_monomial, map_mul,
      MvPolynomial.eval₂_C]
    rw [eval_reduceMonomial b pts m]
  · -- Nonzero gcd `P_G` characterizing simultaneous vanishing
    intro hGbar_ne
    obtain ⟨P_G, c, hdvd, hbez⟩ := exists_finset_poly_gcd Gbar.support (fun m => Gbar.coeff m)
    have hne : P_G ≠ 0 := by
      intro hzero
      have hsupp : Gbar.support.Nonempty := MvPolynomial.support_nonempty.mpr hGbar_ne
      obtain ⟨m, hm⟩ := hsupp
      have hm_ne : Gbar.coeff m ≠ 0 := MvPolynomial.mem_support_iff.mp hm
      have hdiv := hdvd m hm
      rw [hzero, zero_dvd_iff] at hdiv
      exact hm_ne hdiv
    refine ⟨P_G, hne, ?_⟩
    intro K _ _ b
    constructor
    · intro hPG0 m hm
      obtain ⟨q, hq⟩ := hdvd m hm
      rw [hq, map_mul, hPG0, zero_mul]
    · intro hall
      rw [hbez, map_sum]
      apply Finset.sum_eq_zero
      intro m hm
      rw [map_mul, hall m hm, mul_zero]

/-! ## Lemma 5.2: Dimension-Free Multihomogeneous Bézout Grid Bound on `E_b^n` -/

/-- Specialize the first `m` plane factors of `G : MvPolynomial (P2Var (m + 1)) K` to `pts'`
to obtain a 3-variable polynomial in the last factor. -/
private noncomputable def sliceLastP2 {K : Type*} [CommRing K] {m : ℕ}
    (G : MvPolynomial (P2Var (m + 1)) K) (pts' : Fin m → K × K × K) :
    MvPolynomial (Fin 3) K :=
  MvPolynomial.eval₂Hom MvPolynomial.C
    (fun v : P2Var (m + 1) =>
      if h : v.1.val < m then
        let p := pts' ⟨v.1.val, h⟩
        match v.2 with
        | ⟨0, _⟩ => MvPolynomial.C p.1
        | ⟨1, _⟩ => MvPolynomial.C p.2.1
        | ⟨2, _⟩ => MvPolynomial.C p.2.2
      else
        MvPolynomial.X v.2) G

/-- Specialize the last plane factor of `G : MvPolynomial (P2Var (m + 1)) K` to `q`. -/
private noncomputable def sliceInitP2 {K : Type*} [CommRing K] {m : ℕ}
    (G : MvPolynomial (P2Var (m + 1)) K) (q : K × K × K) :
    MvPolynomial (P2Var m) K :=
  MvPolynomial.eval₂Hom MvPolynomial.C
    (fun v : P2Var (m + 1) =>
      if h : v.1.val < m then
        MvPolynomial.X (⟨v.1.val, h⟩, v.2)
      else
        match v.2 with
        | ⟨0, _⟩ => MvPolynomial.C q.1
        | ⟨1, _⟩ => MvPolynomial.C q.2.1
        | ⟨2, _⟩ => MvPolynomial.C q.2.2) G

private lemma eval_sliceLastP2 {K : Type*} [CommRing K] {m : ℕ}
    (G : MvPolynomial (P2Var (m + 1)) K) (pts' : Fin m → K × K × K) (q : K × K × K) :
    MvPolynomial.eval (fun c : Fin 3 => match c with | ⟨0,_⟩ => q.1 | ⟨1,_⟩ => q.2.1 | ⟨2,_⟩ => q.2.2)
      (sliceLastP2 G pts') =
    evalP2 G (Fin.snoc (α := fun _ => K × K × K) pts' q) := by
  unfold sliceLastP2 evalP2
  induction G using MvPolynomial.induction_on with
  | C a => simp
  | add p₁ p₂ ih₁ ih₂ => rw [map_add, map_add, map_add, ih₁, ih₂]
  | mul_X p v ih =>
    rw [map_mul, map_mul, map_mul, ih]
    congr 1
    simp only [MvPolynomial.eval₂Hom_X', MvPolynomial.eval_X]
    rcases v with ⟨v1, v2⟩
    by_cases h : v1.val < m
    · simp only [h, dite_true]
      have hsnoc : Fin.snoc (α := fun _ => K × K × K) pts' q v1 = pts' ⟨v1.val, h⟩ := by
        simp [Fin.snoc, h]; rfl
      rw [hsnoc]
      fin_cases v2 <;> simp
    · simp only [h, dite_false, MvPolynomial.eval_X]
      have hlast : v1 = Fin.last m := by
        ext
        have hlt := v1.isLt
        rw [Fin.val_last]
        omega
      rw [hlast, Fin.snoc_last]
      rfl

private lemma eval_sliceInitP2 {K : Type*} [CommRing K] {m : ℕ}
    (G : MvPolynomial (P2Var (m + 1)) K) (pts' : Fin m → K × K × K) (q : K × K × K) :
    evalP2 (sliceInitP2 G q) pts' = evalP2 G (Fin.snoc (α := fun _ => K × K × K) pts' q) := by
  unfold sliceInitP2 evalP2
  induction G using MvPolynomial.induction_on with
  | C a => simp
  | add p₁ p₂ ih₁ ih₂ => rw [map_add, map_add, map_add, ih₁, ih₂]
  | mul_X p v ih =>
    rw [map_mul, map_mul, map_mul, ih]
    congr 1
    simp only [MvPolynomial.eval₂Hom_X', MvPolynomial.eval_X]
    rcases v with ⟨v1, v2⟩
    by_cases h : v1.val < m
    · simp only [h, dite_true, MvPolynomial.eval_X]
      have hsnoc : Fin.snoc (α := fun _ => K × K × K) pts' q v1 = pts' ⟨v1.val, h⟩ := by
        simp [Fin.snoc, h]; rfl
      rw [hsnoc]
    · simp only [h, dite_false]
      have hlast : v1 = Fin.last m := by
        ext
        have hlt := v1.isLt
        rw [Fin.val_last]
        omega
      rw [hlast, Fin.snoc_last]
      fin_cases v2 <;> simp

private lemma sliceLastP2_homog {K : Type*} [CommRing K] {m : ℕ}
    (D : Fin (m + 1) → ℕ) (G : MvPolynomial (P2Var (m + 1)) K)
    (hG : IsMultihomogP2 D G) (pts' : Fin m → K × K × K) :
    ∀ d ∈ (sliceLastP2 G pts').support, d 0 + d 1 + d 2 = D (Fin.last m) := by
  -- Express `sliceLastP2 G pts'` via `G.as_sum`
  let φ : P2Var (m + 1) → MvPolynomial (Fin 3) K := fun v =>
    if h : v.1.val < m then
      let p := pts' ⟨v.1.val, h⟩
      match v.2 with
      | ⟨0, _⟩ => MvPolynomial.C p.1
      | ⟨1, _⟩ => MvPolynomial.C p.2.1
      | ⟨2, _⟩ => MvPolynomial.C p.2.2
    else MvPolynomial.X v.2
  have hterm : ∀ mu ∈ G.support,
      ∀ d ∈ (MvPolynomial.eval₂ MvPolynomial.C φ (MvPolynomial.monomial mu (G.coeff mu))).support,
        d 0 + d 1 + d 2 = D (Fin.last m) := by
    intro mu hmu d hd
    rw [MvPolynomial.eval₂_monomial] at hd
    -- Compute `mu.prod (fun v k => φ v ^ k)` as `C const * monomial d_last 1`
    let d_last : Fin 3 →₀ ℕ :=
      Finsupp.single 0 (mu (Fin.last m, 0)) +
      Finsupp.single 1 (mu (Fin.last m, 1)) +
      Finsupp.single 2 (mu (Fin.last m, 2))
    have hprod_eq : ∃ c : K,
        mu.prod (fun v k => φ v ^ k) = MvPolynomial.monomial d_last c := by
      have hprod_S : ∀ (S : Finset (P2Var (m + 1))),
          ∃ c : K, ∏ v ∈ S, φ v ^ mu v =
            MvPolynomial.monomial
              (∑ v ∈ S, if v.1.val < m then 0 else Finsupp.single v.2 (mu v)) c := by
        intro S
        induction S using Finset.induction_on with
        | empty => exact ⟨1, by simp⟩
        | @insert v S hv ih =>
          obtain ⟨c, hc⟩ := ih
          rw [Finset.prod_insert hv, hc, Finset.sum_insert hv]
          rcases v with ⟨v1, v2⟩
          by_cases hlt : v1.val < m
          · simp only [hlt, ite_true, zero_add, φ, dite_true]
            fin_cases v2
            · exact ⟨(pts' ⟨v1.val, hlt⟩).1 ^ mu (v1, 0) * c, by
                dsimp only; rw [← map_pow, MvPolynomial.C_mul_monomial]; rfl⟩
            · exact ⟨(pts' ⟨v1.val, hlt⟩).2.1 ^ mu (v1, 1) * c, by
                dsimp only; rw [← map_pow, MvPolynomial.C_mul_monomial]; rfl⟩
            · exact ⟨(pts' ⟨v1.val, hlt⟩).2.2 ^ mu (v1, 2) * c, by
                dsimp only; rw [← map_pow, MvPolynomial.C_mul_monomial]; rfl⟩
          · simp only [hlt, ite_false, φ, dite_false]
            refine ⟨c, ?_⟩
            rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, one_mul]
      obtain ⟨c, hc⟩ := hprod_S mu.support
      refine ⟨c, ?_⟩
      change ∏ v ∈ mu.support, φ v ^ mu v = MvPolynomial.monomial d_last c
      rw [hc]
      apply congrArg (fun d => MvPolynomial.monomial d c)
      ext j
      rw [Finsupp.finsetSum_apply]
      have hsub : mu.support ⊆ Finset.univ := Finset.subset_univ _
      rw [Finset.sum_subset hsub]
      · simp only [d_last]
        rw [Finset.sum_eq_single (Fin.last m, j)]
        · have hnotlt : ¬ (Fin.last m).val < m := by simp
          simp only [hnotlt, ite_false, Finsupp.single_eq_same, Finsupp.add_apply]
          fin_cases j <;> simp
        · intro v _ hne
          by_cases hlt : v.1.val < m
          · simp [hlt]
          · simp only [hlt, ite_false]
            have hv1 : v.1 = Fin.last m := by
              ext; have hlt' := v.1.isLt; rw [Fin.val_last]; omega
            have hv2 : v.2 ≠ j := fun h => hne (Prod.ext hv1 h)
            exact Finsupp.single_eq_of_ne hv2.symm
        · intro h; exact (h (Finset.mem_univ _)).elim
      · intro v _ hv_not
        have hmu0 : mu v = 0 := Finsupp.notMem_support_iff.mp hv_not
        by_cases hlt : v.1.val < m <;> simp [hlt, hmu0]
    obtain ⟨c, hc⟩ := hprod_eq
    rw [hc, MvPolynomial.C_mul_monomial] at hd
    have hdeq : d = d_last := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hd)
    subst hdeq
    have hdeg := hG mu hmu (Fin.last m)
    simp only [d_last, Finsupp.add_apply]
    simpa [Finsupp.single_apply] using hdeg
  intro d hd
  have hsum : sliceLastP2 G pts' =
      ∑ mu ∈ G.support, MvPolynomial.eval₂ MvPolynomial.C φ (MvPolynomial.monomial mu (G.coeff mu)) := by
    unfold sliceLastP2
    conv_lhs => rw [G.as_sum]
    rw [map_sum]
    rfl
  rw [hsum] at hd
  rcases Finset.mem_biUnion.mp (MvPolynomial.support_sum hd) with ⟨mu, hmu, hdmu⟩
  exact hterm mu hmu d hdmu

private lemma sliceInitP2_homog {K : Type*} [CommRing K] {m : ℕ}
    (D : Fin (m + 1) → ℕ) (G : MvPolynomial (P2Var (m + 1)) K)
    (hG : IsMultihomogP2 D G) (q : K × K × K) :
    IsMultihomogP2 (fun i : Fin m => D i.castSucc) (sliceInitP2 G q) := by
  let φ : P2Var (m + 1) → MvPolynomial (P2Var m) K := fun v =>
    if h : v.1.val < m then
      MvPolynomial.X (⟨v.1.val, h⟩, v.2)
    else
      match v.2 with
      | ⟨0, _⟩ => MvPolynomial.C q.1
      | ⟨1, _⟩ => MvPolynomial.C q.2.1
      | ⟨2, _⟩ => MvPolynomial.C q.2.2
  have hterm : ∀ mu ∈ G.support,
      ∀ d ∈ (MvPolynomial.eval₂ MvPolynomial.C φ (MvPolynomial.monomial mu (G.coeff mu))).support,
        ∀ i : Fin m, d (i, 0) + d (i, 1) + d (i, 2) = D i.castSucc := by
    intro mu hmu d hd i
    rw [MvPolynomial.eval₂_monomial] at hd
    have hprod_S : ∀ (S : Finset (P2Var (m + 1))),
        ∃ c : K, ∏ v ∈ S, φ v ^ mu v =
          MvPolynomial.monomial
            (∑ v ∈ S, if h : v.1.val < m then Finsupp.single (⟨v.1.val, h⟩, v.2) (mu v) else 0) c := by
      intro S
      induction S using Finset.induction_on with
      | empty => exact ⟨1, by simp⟩
      | @insert v S hv ih =>
        obtain ⟨c, hc⟩ := ih
        rw [Finset.prod_insert hv, hc, Finset.sum_insert hv]
        rcases v with ⟨v1, v2⟩
        by_cases hlt : v1.val < m
        · simp only [hlt, dite_true, φ]
          refine ⟨c, ?_⟩
          rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, one_mul]
        · simp only [hlt, dite_false, zero_add, φ]
          fin_cases v2
          · exact ⟨q.1 ^ mu (v1, 0) * c, by
              dsimp only; rw [← map_pow, MvPolynomial.C_mul_monomial]; rfl⟩
          · exact ⟨q.2.1 ^ mu (v1, 1) * c, by
              dsimp only; rw [← map_pow, MvPolynomial.C_mul_monomial]; rfl⟩
          · exact ⟨q.2.2 ^ mu (v1, 2) * c, by
              dsimp only; rw [← map_pow, MvPolynomial.C_mul_monomial]; rfl⟩
    obtain ⟨c, hc⟩ := hprod_S mu.support
    change d ∈ (MvPolynomial.C (G.coeff mu) * ∏ v ∈ mu.support, φ v ^ mu v).support at hd
    rw [hc, MvPolynomial.C_mul_monomial] at hd
    have hdeq := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hd)
    subst hdeq
    have hcoord : ∀ j : Fin 3,
        (∑ v ∈ mu.support, if h : v.1.val < m then Finsupp.single (⟨v.1.val, h⟩, v.2) (mu v) else 0) (i, j) =
        mu (i.castSucc, j) := by
      intro j
      rw [Finsupp.finsetSum_apply]
      rw [Finset.sum_subset (Finset.subset_univ mu.support)]
      · rw [Finset.sum_eq_single (i.castSucc, j)]
        · have hi : (i.castSucc).val < m := i.isLt
          simp only [hi, dite_true]
          have hfin : (⟨(i.castSucc).val, hi⟩ : Fin m) = i := by ext; rfl
          rw [hfin, Finsupp.single_eq_same]
        · intro v _ hne
          by_cases hlt : v.1.val < m
          · simp only [hlt, dite_true]
            have hne' : (⟨v.1.val, hlt⟩, v.2) ≠ (i, j) := by
              intro heq
              apply hne
              rcases Prod.mk.inj heq with ⟨h1, h2⟩
              have hv1 : v.1 = i.castSucc := Fin.ext (by
                have := congrArg Fin.val h1
                simpa using this)
              exact Prod.ext hv1 h2
            exact Finsupp.single_eq_of_ne hne'.symm
          · simp [hlt]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · intro v _ hv_not
        have hmu0 : mu v = 0 := Finsupp.notMem_support_iff.mp hv_not
        by_cases hlt : v.1.val < m <;> simp [hlt, hmu0]
    rw [hcoord 0, hcoord 1, hcoord 2]
    exact hG mu hmu i.castSucc
  intro d hd i
  have hsum : sliceInitP2 G q =
      ∑ mu ∈ G.support, MvPolynomial.eval₂ MvPolynomial.C φ (MvPolynomial.monomial mu (G.coeff mu)) := by
    unfold sliceInitP2
    conv_lhs => rw [G.as_sum]
    rw [map_sum]
    rfl
  rw [hsum] at hd
  rcases Finset.mem_biUnion.mp (MvPolynomial.support_sum hd) with ⟨mu, hmu, hdmu⟩
  exact hterm mu hmu d hdmu i

/-- Proof of **Lemma 5.2** (Dimension-free multihomogeneous Bézout grid bound on `E_b^n`). -/
theorem lem_5_2_bezout_grid_proved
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
    Q.card ≤ 3 * Finset.univ.sup D := by
  induction n with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      -- Base case `n = 1`: apply `hBez1.evalOn`
      let g : MvPolynomial (Fin 3) K := MvPolynomial.rename (fun v : P2Var 1 => v.2) G
      have heval_g : ∀ p : HessePoint K b,
          MvPolynomial.eval (fun c : Fin 3 => match c with | ⟨0,_⟩ => p.x | ⟨1,_⟩ => p.y | ⟨2,_⟩ => p.z) g =
          evalP2 G (fun _ => (p.x, p.y, p.z)) := by
        intro p
        unfold g evalP2
        rw [MvPolynomial.eval_rename]
        rfl
      have hg_homog : ∀ d ∈ g.support, d 0 + d 1 + d 2 = D 0 := by
        intro d hd
        have hsum : g = ∑ mu ∈ G.support,
            MvPolynomial.monomial (Finsupp.mapDomain (fun v : P2Var 1 => v.2) mu) (G.coeff mu) := by
          unfold g
          conv_lhs => rw [G.as_sum]
          rw [map_sum]
          apply Finset.sum_congr rfl
          intro mu _
          exact MvPolynomial.rename_monomial _ mu (G.coeff mu)
        rw [hsum] at hd
        rcases Finset.mem_biUnion.mp (MvPolynomial.support_sum hd) with ⟨mu, hmu, hdmu⟩
        have hdeq : d = Finsupp.mapDomain (fun v : P2Var 1 => v.2) mu :=
          Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hdmu)
        subst hdeq
        have hdeg := hG_homog mu hmu 0
        have hmap : ∀ c : Fin 3, (Finsupp.mapDomain (fun v : P2Var 1 => v.2) mu) c = mu (0, c) := by
          intro c
          rw [Finsupp.mapDomain, Finsupp.sum_apply]
          rw [Finsupp.sum_of_support_subset mu (Finset.subset_univ mu.support) _ (by simp)]
          rw [Finset.sum_eq_single (0, c)]
          · simp
          · intro b _ hne
            have h2 : b.2 ≠ c := fun h => hne (Prod.ext (Fin.ext (by have := b.1.isLt; omega)) h)
            exact Finsupp.single_eq_of_ne h2.symm
          · intro h; exact (h (Finset.mem_univ _)).elim
        rw [hmap 0, hmap 1, hmap 2]
        exact hdeg
      have hg_nontriv : ∃ p : HessePoint K b,
          MvPolynomial.eval (fun c : Fin 3 => match c with | ⟨0,_⟩ => p.x | ⟨1,_⟩ => p.y | ⟨2,_⟩ => p.z) g ≠ 0 := by
        obtain ⟨pts, hpts⟩ := hG_nontriv
        refine ⟨pts 0, ?_⟩
        rw [heval_g]
        have heq : (fun _ : Fin 1 => ((pts 0).x, (pts 0).y, (pts 0).z)) =
            (fun i : Fin 1 => ((pts i).x, (pts i).y, (pts i).z)) := by
          funext i
          rw [Subsingleton.elim i 0]
        rw [heq]
        exact hpts
      have hcard := hBez1.evalOn (D 0) g hg_homog hg_nontriv Q hQ_dist (fun p hp => by
        exact (heval_g p).trans (hQ (fun _ => p) (fun _ => hp)))
      have hsup : D 0 ≤ Finset.univ.sup D := Finset.le_sup (Finset.mem_univ (0 : Fin 1))
      omega
    | succ m' =>
      -- Inductive step `m = m' + 1 ≥ 1`
      by_contra hgt
      push Not at hgt
      have hlast_le : D (Fin.last (m' + 1)) ≤ Finset.univ.sup D :=
        Finset.le_sup (Finset.mem_univ (Fin.last (m' + 1)))
      have hQ_gt_last : 3 * D (Fin.last (m' + 1)) < Q.card := by omega
      -- Step 1: For every `pts' ∈ Q^{m'+1}`, `G(pts', y)` vanishes identically on `E_b`
      have hall_y : ∀ (pts' : Fin (m' + 1) → HessePoint K b), (∀ i, pts' i ∈ Q) →
          ∀ y₀ : HessePoint K b,
            evalP2 G (Fin.snoc (fun i => ((pts' i).x, (pts' i).y, (pts' i).z)) (y₀.x, y₀.y, y₀.z)) = 0 := by
        intro pts' hpts' y₀
        let g := sliceLastP2 G (fun i => ((pts' i).x, (pts' i).y, (pts' i).z))
        have hg_homog := sliceLastP2_homog D G hG_homog (fun i => ((pts' i).x, (pts' i).y, (pts' i).z))
        by_contra hne
        have hg_nontriv : ∃ p : HessePoint K b,
            MvPolynomial.eval (fun c : Fin 3 => match c with | ⟨0,_⟩ => p.x | ⟨1,_⟩ => p.y | ⟨2,_⟩ => p.z) g ≠ 0 := by
          refine ⟨y₀, ?_⟩
          have hev := eval_sliceLastP2 G (fun i => ((pts' i).x, (pts' i).y, (pts' i).z)) (y₀.x, y₀.y, y₀.z)
          simpa only [g] using hev.symm ▸ hne
        have hcard := hBez1.evalOn (D (Fin.last (m' + 1))) g hg_homog hg_nontriv Q hQ_dist (fun q hq => by
          have hev := eval_sliceLastP2 G (fun i => ((pts' i).x, (pts' i).y, (pts' i).z)) (q.x, q.y, q.z)
          have hsnoc_eq : Fin.snoc (α := fun _ => K × K × K)
              (fun i => ((pts' i).x, (pts' i).y, (pts' i).z)) (q.x, q.y, q.z) =
              fun i => ((Fin.snoc (α := fun _ => HessePoint K b) pts' q i).x,
                        (Fin.snoc (α := fun _ => HessePoint K b) pts' q i).y,
                        (Fin.snoc (α := fun _ => HessePoint K b) pts' q i).z) := by
            funext i
            refine Fin.lastCases ?_ ?_ i
            · simp
            · intro j; simp
          have hzero := hQ (Fin.snoc (α := fun _ => HessePoint K b) pts' q)
            (fun i => Fin.lastCases (by simpa using hq) (fun j => by simpa using hpts' j) i)
          exact hev.trans (hsnoc_eq.symm ▸ hzero))
        omega
      -- Step 2: Fix `y₀ = pts (Fin.last (m' + 1))` from `hG_nontriv` and apply `ih` to `sliceInitP2`
      obtain ⟨pts, hpts⟩ := hG_nontriv
      let y₀ := pts (Fin.last (m' + 1))
      let G₀ := sliceInitP2 G (y₀.x, y₀.y, y₀.z)
      have hG₀_homog := sliceInitP2_homog D G hG_homog (y₀.x, y₀.y, y₀.z)
      have hG₀_nontriv : ∃ pts' : Fin (m' + 1) → HessePoint K b,
          evalP2 G₀ (fun i => ((pts' i).x, (pts' i).y, (pts' i).z)) ≠ 0 := by
        refine ⟨fun i => pts i.castSucc, ?_⟩
        rw [eval_sliceInitP2]
        have hsnoc : Fin.snoc (fun i : Fin (m' + 1) => ((pts i.castSucc).x, (pts i.castSucc).y, (pts i.castSucc).z))
            (y₀.x, y₀.y, y₀.z) = fun i => ((pts i).x, (pts i).y, (pts i).z) := by
          funext i
          refine Fin.lastCases ?_ ?_ i
          · simp [y₀]
          · intro j; simp
        rw [hsnoc]
        exact hpts
      have hG₀_van : ∀ pts' : Fin (m' + 1) → HessePoint K b, (∀ i, pts' i ∈ Q) →
          evalP2 G₀ (fun i => ((pts' i).x, (pts' i).y, (pts' i).z)) = 0 := by
        intro pts' hpts'
        rw [eval_sliceInitP2]
        exact hall_y pts' hpts' y₀
      have hcard_ih := ih (by omega) (fun i => D i.castSucc) G₀ hG₀_homog hG₀_nontriv hG₀_van
      have hsup_le : Finset.univ.sup (fun i : Fin (m' + 1) => D i.castSucc) ≤ Finset.univ.sup D := by
        rw [Finset.sup_le_iff]
        intro i _
        exact Finset.le_sup (Finset.mem_univ i.castSucc)
      omega

/-! ## Grid Elimination from a 1-Variable Slice Bound -/

/-- General dimension-free grid bound proved from a 1-variable slice bound `HasSliceBoundOn`:
if `inG` fails at some witness `w` in `Dom^n` and every non-identically-true 1D slice hits at
most `D` points of `Dom`, then any `S ⊆ Dom` with `S^n ⊆ inG` satisfies `#S ≤ D`. -/
lemma grid_of_slice_bound {X : Type*} {n : ℕ} {Dom : X → Prop}
    {inG : (Fin n → X) → Prop} {D : ℕ}
    (hw : ∃ w : Fin n → X, (∀ i, Dom (w i)) ∧ ¬ inG w)
    (hslice : HasSliceBoundOn Dom inG D)
    (S : Finset X) (hS_dom : ∀ x ∈ S, Dom x)
    (hS_grid : ∀ xs : Fin n → X, (∀ i, xs i ∈ S) → inG xs) :
    S.card ≤ D := by
  by_contra hgt
  push Not at hgt
  have hstep : ∀ k : ℕ, k ≤ n →
      ∃ u : Fin n → X, (∀ i, Dom (u i)) ∧ (∀ i : Fin n, i.val < k → u i ∈ S) ∧ ¬ inG u := by
    intro k
    induction k with
    | zero =>
      intro _
      obtain ⟨w, hw_dom, hw_not⟩ := hw
      exact ⟨w, hw_dom, fun i hi => (Nat.not_lt_zero _ hi).elim, hw_not⟩
    | succ k ih =>
      intro hk
      obtain ⟨u, hu_dom, hu_pref, hu_not⟩ := ih (Nat.le_of_succ_le hk)
      let ik : Fin n := ⟨k, hk⟩
      have hex_y : ∃ y : X, Dom y ∧ ¬ inG (Function.update u ik y) := by
        refine ⟨u ik, hu_dom ik, ?_⟩
        simpa [Function.update_eq_self] using hu_not
      have hex_S : ∃ y ∈ S, ¬ inG (Function.update u ik y) := by
        by_contra hall
        push Not at hall
        have hle := hslice ik u hu_dom hex_y S (fun y hy => ⟨hS_dom y hy, hall y hy⟩)
        omega
      obtain ⟨y, hyS, hy_not⟩ := hex_S
      refine ⟨Function.update u ik y, ?_, ?_, hy_not⟩
      · intro i
        by_cases hi : i = ik
        · subst hi; simp [Function.update_self, hS_dom y hyS]
        · simp [Function.update_of_ne hi, hu_dom i]
      · intro i hi
        by_cases hik : i = ik
        · subst hik; simp [Function.update_self, hyS]
        · have hlt : i.val < k := by
            have hne : i.val ≠ k := fun h => hik (Fin.ext h)
            omega
          simp [Function.update_of_ne hik, hu_pref i hlt]
  obtain ⟨u, _, hu_all, hu_not⟩ := hstep n (le_refl n)
  exact hu_not (hS_grid u (fun i => hu_all i i.isLt))

/-! ## Proposition 5.3: Effective Closure on a Fixed Smooth Hesse Fiber `E_b^n` -/

/-- Helper: height-vs-grid sum lower bound `∑ H(i) ≥ H(i_max) + (n - 1) * H(i_min)`. -/
private lemma sum_ge_max_add_mul_min {n : ℕ} (hn : 0 < n) (f : Fin n → ℝ) :
    ∃ (i_min i_max : Fin n),
      (∀ i, f i_min ≤ f i) ∧
      (∀ i, f i ≤ f i_max) ∧
      f i_max + ((n : ℝ) - 1) * f i_min ≤ ∑ i : Fin n, f i := by
  have huniv : (Finset.univ : Finset (Fin n)).Nonempty :=
    Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩
  obtain ⟨i_min, _, hmin⟩ := Finset.exists_min_image Finset.univ f huniv
  obtain ⟨i_max, _, hmax⟩ := Finset.exists_max_image Finset.univ f huniv
  refine ⟨i_min, i_max, fun i => hmin i (Finset.mem_univ i), fun i => hmax i (Finset.mem_univ i), ?_⟩
  have hsplit : ∑ i : Fin n, f i = f i_max + ∑ i ∈ Finset.univ.erase i_max, f i := by
    rw [Finset.add_sum_erase Finset.univ f (Finset.mem_univ i_max)]
  rw [hsplit]
  have hrest : ((n : ℝ) - 1) * f i_min ≤ ∑ i ∈ Finset.univ.erase i_max, f i := by
    have hcard : (Finset.univ.erase i_max).card = n - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ i_max), Finset.card_univ, Fintype.card_fin]
    calc
      ((n : ℝ) - 1) * f i_min
          = ((Finset.univ.erase i_max).card : ℝ) * f i_min := by
            rw [hcard, Nat.cast_sub (Nat.succ_le_of_lt hn), Nat.cast_one]
      _ = ∑ _i ∈ Finset.univ.erase i_max, f i_min := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ i ∈ Finset.univ.erase i_max, f i :=
            Finset.sum_le_sum (fun i _ => hmin i (Finset.mem_univ i))
  linarith

/-- Proof of **Proposition 5.3** (Effective closure on a fixed smooth Hesse fiber `E_b^n`). -/
theorem prop_5_3_fixed_fiber_proved
    (d : ℕ) (_hd : 1 ≤ d) (U : EllipticUniverse d) (b : U.Param)
    (δ : ℝ) (hδ0 : 0 < δ) (_hδ1 : δ < 1 / 2)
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
      Q.card ≤ M_fib := by
  refine ⟨fun hM hN => by ring, ?_⟩
  have hn_pos : 0 < n := by
    unfold n_ell_of at hn
    omega
  have hn_ge : 16 * C_ell_param d δ ≤ (n : ℝ) - 1 := by
    have h1 : (Nat.ceil (16 * C_ell_param d δ) + 1 : ℕ) ≤ n := hn
    have h2 : (Nat.ceil (16 * C_ell_param d δ) : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast h1
    have h3 : 16 * C_ell_param d δ ≤ (Nat.ceil (16 * C_ell_param d δ) : ℝ) := Nat.le_ceil _
    linarith
  obtain ⟨C_b', U_b, D_b', inZb, inGb, hLb, hAb, truncCount, _, _, hb_lt_Ub,
      hVA_raw, hCancel, hSpread, hZ_sub_G, hw_notG, hSlice⟩ := U.rawFixedFiberVA n b hn_pos
  let H_b' : ℕ := 4 * C_b' + n * (1 + U_b)
  refine ⟨3 * (nNorth (D0_of d) (H_b' : ℚ)) ^ 2 + 3 * D_b', ?_⟩
  intro F Q hFdeg hQ_prop hQ_contact
  classical
  let Q_low : Finset U.P2Pt := Q.filter (fun q => 1 + U.hParam b + U.hP2 q ≤ (H_b' : ℝ))
  let Q_high : Finset U.P2Pt := Q.filter (fun q => ¬ (1 + U.hParam b + U.hP2 q ≤ (H_b' : ℝ)))
  have hcard_split : Q.card = Q_low.card + Q_high.card :=
    (Finset.card_filter_add_card_filter_not _).symm
  have hlow_card : Q_low.card ≤ 3 * (nNorth (D0_of d) (H_b' : ℚ)) ^ 2 := by
    apply U.northcottP2 (H_b' : ℚ) Q_low
    intro q hq
    have hqQ : q ∈ Q := (Finset.mem_filter.mp hq).1
    have hqH : 1 + U.hParam b + U.hP2 q ≤ (H_b' : ℝ) := (Finset.mem_filter.mp hq).2
    have hb0 : 0 ≤ U.hParam b := U.hParam_nonneg b
    refine ⟨(hQ_prop q hqQ).2.1, ?_⟩
    have hcast : ((H_b' : ℚ) : ℝ) = (H_b' : ℝ) := by norm_cast
    rw [hcast]
    linarith
  have hhigh_inZ : ∀ (Qs : Fin n → U.P2Pt), (∀ i, Qs i ∈ Q_high) → inZb Qs := by
    intro Qs hQs
    by_contra hnotZ
    have hQs_Q : ∀ i, Qs i ∈ Q := fun i => (Finset.mem_filter.mp (hQs i)).1
    have hva_raw := hVA_raw F Qs hFdeg
      (fun i => ⟨(hQ_prop (Qs i) (hQs_Q i)).1, (hQ_prop (Qs i) (hQs_Q i)).2.2⟩) hnotZ
    have hva_cancel := hCancel Qs
    have hva_spread := hSpread F Qs
    have hva : (1 / 4 : ℝ) * ∑ i : Fin n, U.hP2 (Qs i) ≤
        U.rootDisc F +
        placeWeight (U.placeW F)
          (((U.cuspPlaces F b ∪ Finset.univ.biUnion (fun i => U.contactPlaces F (Qs i))) \
            U.placesDiv6 F)) +
        (C_b' : ℝ) := by linarith
    let Hfun : Fin n → ℝ := fun i => 1 + U.hParam b + U.hP2 (Qs i)
    obtain ⟨i_min, i_max, _, _, hsum_ge⟩ := sum_ge_max_add_mul_min hn_pos Hfun
    have hcont := hQ_contact Qs hQs_Q i_min
    have hH_sum : ∑ i : Fin n, U.hP2 (Qs i) =
        (∑ i : Fin n, Hfun i) - (n : ℝ) * (1 + U.hParam b) := by
      have h1 : ∑ i : Fin n, Hfun i =
          (n : ℝ) * (1 + U.hParam b) + ∑ i : Fin n, U.hP2 (Qs i) := by
        simp only [Hfun, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]
        ring
      linarith
    have hHmin_pos : 0 ≤ Hfun i_min := by
      have hb0 := U.hParam_nonneg b
      have hq0 := U.hP2_nonneg (Qs i_min)
      dsimp only [Hfun]; linarith
    have hC_pos : 0 ≤ C_ell_param d δ := by
      unfold C_ell_param
      positivity
    have hmax_gt : (H_b' : ℝ) < Hfun i_max := by
      have h := (Finset.mem_filter.mp (hQs i_max)).2
      push Not at h
      exact h
    have h1 : (1 / 4 : ℝ) * (Hfun i_max + ((n : ℝ) - 1) * Hfun i_min - (n : ℝ) * (1 + (U_b : ℝ))) ≤
        C_ell_param d δ * Hfun i_min + (C_b' : ℝ) := by
      have hstep : (n : ℝ) * (1 + U.hParam b) ≤ (n : ℝ) * (1 + (U_b : ℝ)) := by
        apply mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg n)
      linarith
    have h2 : 16 * C_ell_param d δ * Hfun i_min ≤ ((n : ℝ) - 1) * Hfun i_min :=
      mul_le_mul_of_nonneg_right hn_ge hHmin_pos
    have hHb_cast : (H_b' : ℝ) = 4 * (C_b' : ℝ) + (n : ℝ) * (1 + (U_b : ℝ)) := by
      dsimp only [H_b']
      push_cast
      ring
    nlinarith
  have hhigh_card : Q_high.card ≤ 3 * D_b' :=
    grid_of_slice_bound hw_notG hSlice Q_high
      (fun q hq => (hQ_prop q (Finset.mem_filter.mp hq).1).1)
      (fun Qs hQs => hZ_sub_G Qs (hhigh_inZ Qs hQs))
  omega

/-! ## Theorem 1.1: Rank-Free Effective Uniform Boundedness for Minimal Elliptic Integral Points -/

/-- Helper: given any `0 < δ < 1/2`, computes `M_*(d, δ) ≥ 1` bounding `#P_* ≤ M_*(d, δ)`
uniformly across all `s` and all `E : EllipticInstance U s`. -/
private theorem elliptic_Mstar_bound
    (hProp34 : ∀ {d s : ℕ} (_hd : 1 ≤ d) (U : EllipticUniverse d) (E : EllipticInstance U s)
      (_hN : 12 < E.goodIntegral.card) (δ : ℝ) (_hδ0 : 0 < δ) (_hδ1 : δ < 1 / 2),
      ∃ (F : U.FieldId) (Pstar : Finset E.Pt),
        Pstar ⊆ E.goodIntegral ∧
        Disjoint Pstar E.torsion23 ∧
        Pstar.Nonempty ∧
        U.fieldDeg F ≤ D0_of d ∧
        (∀ P ∈ Pstar, E.coordField P = F ∧ U.coordFieldPt E.b (E.phi P) = F) ∧
        (δ / 2) * (1 - δ) ^ (D0_of d * s) *
            (((E.goodIntegral.card : ℝ) - 12) / (2 : ℝ) ^ (D0_of d).factorial) ≤
          (Pstar.card : ℝ) ∧
        (∀ (n : ℕ) (Ps : Fin n → E.Pt),
          (∀ i, Ps i ∈ Pstar) →
          ∀ i₀ : Fin n,
            U.rootDisc F +
              placeWeight (U.placeW F)
                (((U.cuspPlaces F E.b ∪
                    Finset.univ.biUnion (fun i => U.contactPlaces F (E.phi (Ps i)))) \
                  U.placesDiv6 F)) ≤
            C_ell_param d δ * (1 + U.hParam E.b + U.hP2 (E.phi (Ps i₀)))))
    (d : ℕ) (hd : 1 ≤ d) (U : EllipticUniverse d)
    (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) :
    ∃ M_star : ℕ, 1 ≤ M_star ∧
      ∀ (s : ℕ) (E : EllipticInstance U s),
        (E.goodIntegral.card : ℝ) ≤
          12 + (2 * (2 : ℝ) ^ (D0_of d).factorial / δ) * (M_star : ℝ) *
            ((1 - δ) ^ (D0_of d * s))⁻¹ := by
  classical
  let n : ℕ := n_ell_of d δ
  have hn_pos : 0 < n := by unfold n n_ell_of; omega
  have hn_ge : 16 * C_ell_param d δ ≤ (n : ℝ) - 1 := by
    have h1 : (Nat.ceil (16 * C_ell_param d δ) : ℝ) + 1 = (n : ℝ) := by
      dsimp only [n, n_ell_of]; push_cast; ring
    have h2 : 16 * C_ell_param d δ ≤ (Nat.ceil (16 * C_ell_param d δ) : ℝ) := Nat.le_ceil _
    linarith
  obtain ⟨C_n, D_gen, B_exc, inZn, inG, hL, hA, truncCount, _,
      hMasterRaw, hCancel, hSpread, hGenSlice⟩ := U.rawMasterXn n hn_pos
  let H₀ : ℕ := 8 * C_n + n
  let M_gen : ℕ := 3 * (nNorth (D0_of d) (H₀ : ℚ)) ^ 2 + 3 * D_gen
  have hfib_exists : ∀ b : U.Param, ∃ M_fib : ℕ,
      ∀ (F : U.FieldId) (Q : Finset U.P2Pt),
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
    fun b => (prop_5_3_fixed_fiber_proved d hd U b δ hδ0 hδ1 n (le_refl n)).2
  let M_fib_fn : U.Param → ℕ := fun b => Classical.choose (hfib_exists b)
  let M_star : ℕ := max 1 (max M_gen (B_exc.sup M_fib_fn))
  refine ⟨M_star, le_max_left _ _, ?_⟩
  intro s E
  by_cases hN : E.goodIntegral.card ≤ 12
  · have h12 : (E.goodIntegral.card : ℝ) ≤ 12 := by exact_mod_cast hN
    have h1d : 0 < 1 - δ := by linarith
    have hnonneg : 0 ≤ (2 * (2 : ℝ) ^ (D0_of d).factorial / δ) * (M_star : ℝ) *
        ((1 - δ) ^ (D0_of d * s))⁻¹ := by positivity
    linarith
  · push Not at hN
    obtain ⟨F, Pstar, hPstar_sub, _, _, hF_deg, hPstar_F, hPstar_card, hPstar_contact⟩ :=
      hProp34 hd U E hN δ hδ0 hδ1
    let Q : Finset U.P2Pt := Pstar.image E.phi
    have hQ_card : Q.card = Pstar.card :=
      Finset.card_image_of_injective Pstar E.phi_inj
    have hQ_prop : ∀ q ∈ Q, U.onSmoothFiber E.b q ∧ U.degP2 q ≤ D0_of d ∧ U.coordFieldPt E.b q = F := by
      intro q hq
      obtain ⟨P, hP, rfl⟩ := Finset.mem_image.mp hq
      exact ⟨E.phi_on_fiber P (hPstar_sub hP), E.phi_deg_le P (hPstar_sub hP), (hPstar_F P hP).2⟩
    have hQ_contact : ∀ (Qs : Fin n → U.P2Pt), (∀ i, Qs i ∈ Q) → ∀ i₀ : Fin n,
        U.rootDisc F +
          placeWeight (U.placeW F)
            (((U.cuspPlaces F E.b ∪
                Finset.univ.biUnion (fun i => U.contactPlaces F (Qs i))) \
              U.placesDiv6 F)) ≤
        C_ell_param d δ * (1 + U.hParam E.b + U.hP2 (Qs i₀)) := by
      intro Qs hQs i₀
      have hpre : ∀ i : Fin n, ∃ P ∈ Pstar, E.phi P = Qs i := fun i => Finset.mem_image.mp (hQs i)
      choose Ps hPs_mem hPs_eq using hpre
      have h := hPstar_contact n Ps hPs_mem i₀
      simpa [hPs_eq] using h
    have hQ_le_Mstar : Q.card ≤ M_star := by
      by_cases hb : E.b ∈ B_exc
      · have hfib := Classical.choose_spec (hfib_exists E.b) F Q hF_deg hQ_prop hQ_contact
        have hsup : M_fib_fn E.b ≤ B_exc.sup M_fib_fn := Finset.le_sup hb
        have hle : B_exc.sup M_fib_fn ≤ M_star :=
          (le_max_right M_gen _).trans (le_max_right 1 _)
        exact hfib.trans (hsup.trans hle)
      · let Q_low := Q.filter (fun q => 1 + U.hParam E.b + U.hP2 q ≤ (H₀ : ℝ))
        let Q_high := Q.filter (fun q => ¬ (1 + U.hParam E.b + U.hP2 q ≤ (H₀ : ℝ)))
        have hsplit : Q.card = Q_low.card + Q_high.card :=
          (Finset.card_filter_add_card_filter_not _).symm
        have hlow : Q_low.card ≤ 3 * (nNorth (D0_of d) (H₀ : ℚ)) ^ 2 := by
          apply U.northcottP2 (H₀ : ℚ) Q_low
          intro q hq
          have hqQ := (Finset.mem_filter.mp hq).1
          have hqH := (Finset.mem_filter.mp hq).2
          have hb0 := U.hParam_nonneg E.b
          refine ⟨(hQ_prop q hqQ).2.1, ?_⟩
          have hcast : ((H₀ : ℚ) : ℝ) = (H₀ : ℝ) := by norm_cast
          rw [hcast]
          linarith
        have hhigh_inZn : ∀ (Qs : Fin n → U.P2Pt), (∀ i, Qs i ∈ Q_high) → inZn E.b Qs := by
          intro Qs hQs
          by_contra hnotZ
          have hQs_Q : ∀ i, Qs i ∈ Q := fun i => (Finset.mem_filter.mp (hQs i)).1
          have hm_raw := hMasterRaw F E.b Qs hF_deg
            (fun i => ⟨(hQ_prop (Qs i) (hQs_Q i)).1, (hQ_prop (Qs i) (hQs_Q i)).2.2⟩) hnotZ
          have hm_cancel := hCancel E.b Qs
          have hm_spread := hSpread F E.b Qs
          have hm : (1 / 8 : ℝ) * ∑ i : Fin n, (U.hParam E.b + U.hP2 (Qs i)) ≤
              U.rootDisc F +
              placeWeight (U.placeW F)
                (((U.cuspPlaces F E.b ∪ Finset.univ.biUnion (fun i => U.contactPlaces F (Qs i))) \
                  U.placesDiv6 F)) +
              (C_n : ℝ) := by linarith
          let Hfun : Fin n → ℝ := fun i => 1 + U.hParam E.b + U.hP2 (Qs i)
          obtain ⟨i_min, i_max, _, _, hsum_ge⟩ := sum_ge_max_add_mul_min hn_pos Hfun
          have hcont := hQ_contact Qs hQs_Q i_min
          have hsum_eq : ∑ i : Fin n, (U.hParam E.b + U.hP2 (Qs i)) =
              (∑ i : Fin n, Hfun i) - (n : ℝ) := by
            have h1 : ∑ i : Fin n, Hfun i =
                (n : ℝ) + ∑ i : Fin n, (U.hParam E.b + U.hP2 (Qs i)) := by
              simp only [Hfun, add_assoc, Finset.sum_add_distrib, Finset.sum_const,
                Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
            linarith
          have hHmin_pos : 0 ≤ Hfun i_min := by
            have hb0 := U.hParam_nonneg E.b
            have hq0 := U.hP2_nonneg (Qs i_min)
            dsimp only [Hfun]; linarith
          have hC_pos : 0 ≤ C_ell_param d δ := by unfold C_ell_param; positivity
          have hmax_gt : (H₀ : ℝ) < Hfun i_max := by
            have h := (Finset.mem_filter.mp (hQs i_max)).2
            push Not at h
            exact h
          have h2 : 16 * C_ell_param d δ * Hfun i_min ≤ ((n : ℝ) - 1) * Hfun i_min :=
            mul_le_mul_of_nonneg_right hn_ge hHmin_pos
          have hH0_cast : (H₀ : ℝ) = 8 * (C_n : ℝ) + (n : ℝ) := by
            dsimp only [H₀]; push_cast; ring
          nlinarith
        obtain ⟨hZ_sub_G, hw_notG, hSlice⟩ := hGenSlice E.b hb
        have hhigh : Q_high.card ≤ 3 * D_gen :=
          grid_of_slice_bound hw_notG hSlice Q_high
            (fun q hq => (hQ_prop q (Finset.mem_filter.mp hq).1).1)
            (fun Qs hQs => hZ_sub_G Qs (hhigh_inZn Qs hQs))
        have hle_gen : Q.card ≤ M_gen := by omega
        exact hle_gen.trans ((le_max_left M_gen _).trans (le_max_right 1 _))
    -- Step 3: Invert Proposition 3.4 lower bound
    have hPstar_le : (Pstar.card : ℝ) ≤ (M_star : ℝ) := by
      rw [← hQ_card]; exact_mod_cast hQ_le_Mstar
    have h1d_pos : 0 < (1 - δ) ^ (D0_of d * s) := pow_pos (by linarith) _
    have h2fac_pos : (0 : ℝ) < (2 : ℝ) ^ (D0_of d).factorial := by positivity
    have hcomb : (δ / 2) * (1 - δ) ^ (D0_of d * s) *
        (((E.goodIntegral.card : ℝ) - 12) / (2 : ℝ) ^ (D0_of d).factorial) ≤ (M_star : ℝ) :=
      hPstar_card.trans hPstar_le
    have hinv_pos : 0 < (2 * (2 : ℝ) ^ (D0_of d).factorial / δ) * ((1 - δ) ^ (D0_of d * s))⁻¹ := by
      positivity
    have hmul_le := mul_le_mul_of_nonneg_left hcomb (le_of_lt hinv_pos)
    have hcancel :
        (2 * (2 : ℝ) ^ (D0_of d).factorial / δ) * ((1 - δ) ^ (D0_of d * s))⁻¹ *
          ((δ / 2) * (1 - δ) ^ (D0_of d * s) *
            (((E.goodIntegral.card : ℝ) - 12) / (2 : ℝ) ^ (D0_of d).factorial)) =
        (E.goodIntegral.card : ℝ) - 12 := by
      field_simp [ne_of_gt hδ0, ne_of_gt h1d_pos, ne_of_gt h2fac_pos]
    rw [hcancel] at hmul_le
    have hrearr : (2 * (2 : ℝ) ^ (D0_of d).factorial / δ) * ((1 - δ) ^ (D0_of d * s))⁻¹ * (M_star : ℝ) =
        (2 * (2 : ℝ) ^ (D0_of d).factorial / δ) * (M_star : ℝ) * ((1 - δ) ^ (D0_of d * s))⁻¹ := by
      ring
    linarith

/-- Proof of **Theorem 1.1** (Rank-free effective uniform boundedness for minimal elliptic
integral points), parametrized on Proposition 3.4 and the elementary `(1 - δ)^{-R} ≤ exp(2 δ R)`
bound from Lemma 2.3. -/
theorem thm_1_1_elliptic_proved
    (hExpInv : ∀ (δ : ℝ), 0 < δ → δ < 1 / 2 → ∀ (R : ℕ),
      ((1 - δ) ^ R)⁻¹ ≤ Real.exp (2 * δ * (R : ℝ)))
    (hProp34 : ∀ {d s : ℕ} (_hd : 1 ≤ d) (U : EllipticUniverse d) (E : EllipticInstance U s)
      (_hN : 12 < E.goodIntegral.card) (δ : ℝ) (_hδ0 : 0 < δ) (_hδ1 : δ < 1 / 2),
      ∃ (F : U.FieldId) (Pstar : Finset E.Pt),
        Pstar ⊆ E.goodIntegral ∧
        Disjoint Pstar E.torsion23 ∧
        Pstar.Nonempty ∧
        U.fieldDeg F ≤ D0_of d ∧
        (∀ P ∈ Pstar, E.coordField P = F ∧ U.coordFieldPt E.b (E.phi P) = F) ∧
        (δ / 2) * (1 - δ) ^ (D0_of d * s) *
            (((E.goodIntegral.card : ℝ) - 12) / (2 : ℝ) ^ (D0_of d).factorial) ≤
          (Pstar.card : ℝ) ∧
        (∀ (n : ℕ) (Ps : Fin n → E.Pt),
          (∀ i, Ps i ∈ Pstar) →
          ∀ i₀ : Fin n,
            U.rootDisc F +
              placeWeight (U.placeW F)
                (((U.cuspPlaces F E.b ∪
                    Finset.univ.biUnion (fun i => U.contactPlaces F (E.phi (Ps i)))) \
                  U.placesDiv6 F)) ≤
            C_ell_param d δ * (1 + U.hParam E.b + U.hP2 (E.phi (Ps i₀)))))
    (d : ℕ) (hd : 1 ≤ d) (ε : ℝ) (hε : 0 < ε)
    (U : EllipticUniverse d) :
    ∃ (C_ell B_ell : ℝ), 1 ≤ C_ell ∧ 1 ≤ B_ell ∧
      (∀ (s : ℕ) (E : EllipticInstance U s),
        (E.minIntegral.card : ℝ) ≤ (E.goodIntegral.card : ℝ) ∧
        (E.goodIntegral.card : ℝ) ≤ C_ell * Real.exp (ε * (s : ℝ))) ∧
      (∀ (E : EllipticInstance U 0),
        (E.minIntegral.card : ℝ) ≤ (E.goodIntegral.card : ℝ) ∧
        (E.goodIntegral.card : ℝ) ≤ B_ell) := by
  have hD0_pos : (0 : ℝ) < (D0_of d : ℝ) := by
    unfold D0_of
    have : 0 < 72 * d := by omega
    exact_mod_cast this
  let δ : ℝ := min (1 / 4) (ε / (2 * (D0_of d : ℝ)))
  have hδ0 : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ1 : δ < 1 / 2 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have h2D0δ : 2 * (D0_of d : ℝ) * δ ≤ ε := by
    have hle : δ ≤ ε / (2 * (D0_of d : ℝ)) := min_le_right _ _
    have hmul := mul_le_mul_of_nonneg_left hle (by positivity : (0 : ℝ) ≤ 2 * (D0_of d : ℝ))
    rwa [mul_div_cancel₀ _ (by positivity)] at hmul
  obtain ⟨M_s, hMs_pos, hMs_bound⟩ := elliptic_Mstar_bound hProp34 d hd U δ hδ0 hδ1
  obtain ⟨M_0, hM0_pos, hM0_bound⟩ :=
    elliptic_Mstar_bound hProp34 d hd U (1 / 4) (by norm_num) (by norm_num)
  let C_ell : ℝ := 12 + (2 * (2 : ℝ) ^ (D0_of d).factorial / δ) * (M_s : ℝ)
  let B_ell : ℝ := 12 + (2 * (2 : ℝ) ^ (D0_of d).factorial / (1 / 4 : ℝ)) * (M_0 : ℝ)
  have hC_ge1 : 1 ≤ C_ell := by
    dsimp only [C_ell]
    have hnn : 0 ≤ (2 * (2 : ℝ) ^ (D0_of d).factorial / δ) * (M_s : ℝ) := by positivity
    linarith
  have hB_ge1 : 1 ≤ B_ell := by
    dsimp only [B_ell]
    have hnn : 0 ≤ (2 * (2 : ℝ) ^ (D0_of d).factorial / (1 / 4 : ℝ)) * (M_0 : ℝ) := by positivity
    linarith
  refine ⟨C_ell, B_ell, hC_ge1, hB_ge1, ?_, ?_⟩
  · intro s E
    refine ⟨by exact_mod_cast Finset.card_le_card E.min_subset_good, ?_⟩
    have hb := hMs_bound s E
    have hexp_inv : ((1 - δ) ^ (D0_of d * s))⁻¹ ≤ Real.exp (ε * (s : ℝ)) := by
      calc
        ((1 - δ) ^ (D0_of d * s))⁻¹ ≤ Real.exp (2 * δ * ((D0_of d * s : ℕ) : ℝ)) :=
          hExpInv δ hδ0 hδ1 (D0_of d * s)
        _ ≤ Real.exp (ε * (s : ℝ)) := by
          apply Real.exp_le_exp.mpr
          push_cast
          have hs0 : (0 : ℝ) ≤ (s : ℝ) := Nat.cast_nonneg s
          nlinarith
    have hexp_ge1 : 1 ≤ Real.exp (ε * (s : ℝ)) := Real.one_le_exp (by positivity)
    have hterm_nn : 0 ≤ (2 * (2 : ℝ) ^ (D0_of d).factorial / δ) * (M_s : ℝ) := by positivity
    calc
      (E.goodIntegral.card : ℝ)
          ≤ 12 + (2 * (2 : ℝ) ^ (D0_of d).factorial / δ) * (M_s : ℝ) *
              ((1 - δ) ^ (D0_of d * s))⁻¹ := hb
      _ ≤ 12 * Real.exp (ε * (s : ℝ)) +
            (2 * (2 : ℝ) ^ (D0_of d).factorial / δ) * (M_s : ℝ) * Real.exp (ε * (s : ℝ)) := by
            have h1 : (12 : ℝ) ≤ 12 * Real.exp (ε * (s : ℝ)) := by linarith
            have h2 := mul_le_mul_of_nonneg_left hexp_inv hterm_nn
            linarith
      _ = C_ell * Real.exp (ε * (s : ℝ)) := by dsimp only [C_ell]; ring
  · intro E
    refine ⟨by exact_mod_cast Finset.card_le_card E.min_subset_good, ?_⟩
    have hb := hM0_bound 0 E
    simpa [B_ell] using hb

/-! ## Corollaries 5.4, 5.5, and 5.6 -/

/-- Helper: elementary integer majorant `exp t ≤ 3^{⌈t⌉}` for `t ≥ 0`. -/
lemma exp_le_three_pow_ceil (t : ℝ) (_ht : 0 ≤ t) :
    Real.exp t ≤ (3 : ℝ) ^ (Nat.ceil t) := by
  have he3 : Real.exp 1 ≤ 3 := by
    have h := Real.exp_one_lt_d9
    linarith
  calc
    Real.exp t ≤ Real.exp (Nat.ceil t : ℝ) := Real.exp_le_exp.mpr (Nat.le_ceil t)
    _ = (Real.exp 1) ^ (Nat.ceil t) := by rw [← Real.exp_nat_mul, mul_one]
    _ ≤ (3 : ℝ) ^ (Nat.ceil t) := pow_le_pow_left₀ (le_of_lt (Real.exp_pos 1)) he3 _

/-- Proof of **Corollary 5.4** (Minimal Weierstrass integral points and Buzzard's question). -/
theorem cor_5_4_buzzard_proved
    (hThm11 : ∀ (d : ℕ) (_hd : 1 ≤ d) (ε : ℝ) (_hε : 0 < ε) (U : EllipticUniverse d),
      ∃ (C_ell B_ell : ℝ), 1 ≤ C_ell ∧ 1 ≤ B_ell ∧
        (∀ (s : ℕ) (E : EllipticInstance U s),
          (E.minIntegral.card : ℝ) ≤ (E.goodIntegral.card : ℝ) ∧
          (E.goodIntegral.card : ℝ) ≤ C_ell * Real.exp (ε * (s : ℝ))) ∧
        (∀ (E : EllipticInstance U 0),
          (E.minIntegral.card : ℝ) ≤ (E.goodIntegral.card : ℝ) ∧
          (E.goodIntegral.card : ℝ) ≤ B_ell))
    (d : ℕ) (hd : 1 ≤ d) (U : EllipticUniverse d) :
    ∃ B_eff : ℝ, 1 ≤ B_eff ∧
      ∀ (E : EllipticInstance U 0), (E.minIntegral.card : ℝ) ≤ B_eff := by
  obtain ⟨_, B_ell, _, hB1, _, hB0⟩ := hThm11 d hd 1 one_pos U
  exact ⟨B_ell, hB1, fun E => (hB0 E).1.trans (hB0 E).2⟩

/-- Proof of **Corollary 5.5** (Uniform and subexponential bounds for Mordell's equation —
explicit transfer from ANY Theorem 1.1 constant, non-rescalable). -/
theorem cor_5_5_mordell_proved
    (d : ℕ) (_hd : 1 ≤ d) (ε : ℝ) (hε : 0 < ε)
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
        (E.goodIntegral.card : ℝ) ≤ 8 * C_ell1) := by
  refine ⟨?_, ?_, ?_⟩
  · intro k_val hndiv
    have hrem : k_val % 6 ≠ 0 := fun h => hndiv (Nat.dvd_of_mod_eq_zero h)
    have hlt : k_val % 6 < 6 := Nat.mod_lt k_val (by decide)
    omega
  · intro C_ell hC1 hCs s s6 s' hs' E
    have hb := hCs s' E
    have hs'_cast : (s' : ℝ) ≤ (s : ℝ) + (s6 : ℝ) + 2 * (d : ℝ) := by exact_mod_cast hs'
    have hexp_le : Real.exp (ε * (s' : ℝ)) ≤
        Real.exp (2 * (d : ℝ) * ε) * Real.exp (ε * ((s : ℝ) + (s6 : ℝ))) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      nlinarith
    have h3 := exp_le_three_pow_ceil (2 * (d : ℝ) * ε) (by positivity)
    have hC0 : 0 ≤ C_ell := by linarith
    have hexp_pos : 0 ≤ Real.exp (ε * ((s : ℝ) + (s6 : ℝ))) := le_of_lt (Real.exp_pos _)
    calc
      (E.goodIntegral.card : ℝ) ≤ C_ell * Real.exp (ε * (s' : ℝ)) := hb
      _ ≤ C_ell * (Real.exp (2 * (d : ℝ) * ε) * Real.exp (ε * ((s : ℝ) + (s6 : ℝ)))) :=
          mul_le_mul_of_nonneg_left hexp_le hC0
      _ ≤ C_ell * ((3 : ℝ) ^ (Nat.ceil (2 * (d : ℝ) * ε)) * Real.exp (ε * ((s : ℝ) + (s6 : ℝ)))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h3 hexp_pos) hC0
      _ = C_ell * (3 : ℝ) ^ (Nat.ceil (2 * (d : ℝ) * ε)) * Real.exp (ε * ((s : ℝ) + (s6 : ℝ))) := by
          ring
  · intro C_ell1 hC1 hCs s' hs' E
    have hb := hCs s' E
    have he2 : Real.exp 2 ≤ 8 := by
      have h1 : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
      have hsq : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
        rw [← Real.exp_add]; norm_num
      have hp : 0 ≤ Real.exp 1 := le_of_lt (Real.exp_pos 1)
      nlinarith
    have hs'_le : Real.exp (1 * (s' : ℝ)) ≤ Real.exp 2 := by
      apply Real.exp_le_exp.mpr
      have : (s' : ℝ) ≤ 2 := by exact_mod_cast hs'
      linarith
    have hC0 : 0 ≤ C_ell1 := by linarith
    calc
      (E.goodIntegral.card : ℝ) ≤ C_ell1 * Real.exp (1 * (s' : ℝ)) := hb
      _ ≤ C_ell1 * 8 := mul_le_mul_of_nonneg_left (hs'_le.trans he2) hC0
      _ = 8 * C_ell1 := by ring

/-- Proof of **Corollary 5.6** (Rank-free uniform bounds across all twist families). -/
theorem cor_5_6_twists_proved
    (hThm11 : ∀ (d : ℕ) (_hd : 1 ≤ d) (ε : ℝ) (_hε : 0 < ε) (U : EllipticUniverse d),
      ∃ (C_ell B_ell : ℝ), 1 ≤ C_ell ∧ 1 ≤ B_ell ∧
        (∀ (s : ℕ) (E : EllipticInstance U s),
          (E.minIntegral.card : ℝ) ≤ (E.goodIntegral.card : ℝ) ∧
          (E.goodIntegral.card : ℝ) ≤ C_ell * Real.exp (ε * (s : ℝ))) ∧
        (∀ (E : EllipticInstance U 0),
          (E.minIntegral.card : ℝ) ≤ (E.goodIntegral.card : ℝ) ∧
          (E.goodIntegral.card : ℝ) ≤ B_ell))
    (d : ℕ) (hd : 1 ≤ d) (ε : ℝ) (hε : 0 < ε)
    (U : EllipticUniverse d) :
    ∃ C_ell : ℝ, 1 ≤ C_ell ∧
      ∀ (s : ℕ) (E : EllipticInstance U s),
        (E.minIntegral.card : ℝ) ≤ (E.goodIntegral.card : ℝ) ∧
        (E.goodIntegral.card : ℝ) ≤ C_ell * Real.exp (ε * (s : ℝ)) := by
  obtain ⟨C_ell, _, hC1, _, hCs, _⟩ := hThm11 d hd ε hε U
  exact ⟨C_ell, hC1, hCs⟩

end SubexpSUnit.Proofs
