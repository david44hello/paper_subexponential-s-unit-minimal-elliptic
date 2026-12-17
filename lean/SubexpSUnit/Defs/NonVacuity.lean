-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
import SubexpSUnit.Defs.Premises
import Mathlib.Tactic.Positivity

/-!
# Positive Non-Vacuity Witnesses for Core Definitions and External Interfaces

Constructs explicit inhabited witnesses for the custom structures in `SubexpSUnit.Defs.Core`
and `SubexpSUnit.Defs.Premises`, including a positive 13-point `EllipticInstance` witness
(exercising `12 < goodIntegral.card` in Proposition 3.4), a nonempty `UnitSolutionSet`
witness (exercising `sols.Nonempty` in Lemma 6.1), a `j = 0` (`ordA1 = ⊤`) witness for
`LocalPrimeDescentData`, and witnesses for `MahlerMeasureInput`, `P2ChartData`, `BinaryForm`,
and `PlaceValSystem`. These abstract witnesses certify structural non-vacuity only (not
realization by all intended arithmetic instances).
-/

namespace SubexpSUnit

open scoped BigOperators

/-- Explicit witness for `LocalNormSystem` (single-place trivial system over `ℚ`). -/
def witnessLocalNormSystem : LocalNormSystem Unit ℚ where
  deg := 1
  deg_pos := one_pos
  places := {()}
  localDeg := fun _ => 1
  absVal := fun _ _ => 1
  absVal_nonneg := fun _ _ => zero_le_one
  absVal_mul := fun _ _ _ => (mul_one 1).symm

/-- Explicit witness for `VojtaOutput`. -/
def witnessVojtaOutput :
    VojtaOutput Unit (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 1) 1 (1 / 2) where
  inZ := fun _ => False
  C := 1
  C_pos := Nat.one_pos
  vojta_bound := fun _ _ _ => by norm_num

/-- Explicit witness for `MahlerMeasureInput` (single algebraic number `0` with minimal polynomial `X`). -/
noncomputable def witnessMahlerMeasureInput :
    MahlerMeasureInput Unit (fun _ => 1) (fun _ => 0) where
  minPoly := fun _ => Polynomial.X
  minPoly_ne_zero := fun _ => Polynomial.X_ne_zero
  minPoly_natDegree_le := fun _ => by simp
  minPoly_coeff_bound := fun _ D H _ _ hH0 j => by
    rw [Polynomial.coeff_X]
    split_ifs
    · have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ D := one_le_pow₀ (by norm_num)
      have h2 : (1 : ℝ) ≤ Real.exp ((D : ℝ) * H) := Real.one_le_exp (by positivity)
      simp only [Int.cast_one, abs_one]
      nlinarith
    · simp only [Int.cast_zero, abs_zero]
      positivity
  root_inj_card := fun f _ S hS => by
    by_cases hE : S = ∅
    · simp [hE]
    · obtain ⟨a, ha⟩ := Finset.nonempty_iff_ne_empty.mpr hE
      have hf : f = Polynomial.X := (hS a ha).symm
      rw [hf, Polynomial.natDegree_X]
      simpa using Finset.card_le_univ S

/-- Explicit witness for `P2ChartData`. -/
def witnessP2ChartData : P2ChartData Unit Unit (fun _ => 1) (fun _ => 0) (fun _ => 1) (fun _ => 0) where
  chart := fun _ => 0
  coord1 := fun _ => ()
  coord2 := fun _ => ()
  deg_coord1 := fun _ => le_refl 1
  deg_coord2 := fun _ => le_refl 1
  h_coord1 := fun _ => le_refl 0
  h_coord2 := fun _ => le_refl 0
  chart_inj := fun _ _ _ _ _ => rfl

/-- Explicit witness for `HadamardLatticeData` (`d_F = 1`, `ℚ`). -/
def witnessHadamardLatticeData : HadamardLatticeData where
  dF := 1
  dF_pos := Nat.one_pos
  absDisc := 1
  absDisc_pos := one_pos
  normI := 1
  normI_pos := one_pos
  prodM := 1
  prodM_pos := one_pos
  h := 0
  height_eq := by simp
  hadamard_sq := by norm_num

/-- Explicit witness for `HomogeneousContactData`. -/
def witnessHomogeneousContactData : HomogeneousContactData Unit where
  degForm := 1
  l1Norm := 1
  l1Norm_pos := one_pos
  height := 0
  w := fun _ => 0
  w_nonneg := fun _ => le_refl 0
  contactSet := ∅
  localOrder := fun _ => 1
  localOrder_nonneg := fun _ => zero_le_one
  localOrder_ge_one := fun _ _ => le_refl 1
  product_formula_bound := by simp

/-- Explicit witness for `LocalPrimeDescentData` at `j = 0` (`A_1 = 0`, so `ordA1 = ⊤`, `ordB1 = 0`). -/
def witnessLocalPrimeDescentData : LocalPrimeDescentData where
  ordA1 := ⊤
  ordB1 := (0 : ℤ)
  ordAb := ⊤
  ordBb := (0 : ℤ)
  ordDelta1 := 0
  ordDeltab := 0
  ordMu := 0
  minimal_A1_or_B1 := Or.inr (by decide)
  ordAb_nonneg := le_top
  ordBb_nonneg := le_refl _
  ordDeltab_zero := rfl
  ordDelta1_nonneg := le_refl 0
  scale_A := by simp
  scale_B := by simp
  scale_Delta := by decide

/-- Explicit witness for `BinaryForm ℚ 3` (`X³ - Y³`). -/
def witnessBinaryForm : BinaryForm ℚ 3 where
  coeff := fun j => if j = 0 then 1 else if j = 3 then -1 else 0
  nonzero := ⟨0, by simp⟩

/-- Explicit witness for `PlaceValSystem` (trivial discrete valuation on `ℚ`). -/
def witnessPlaceValSystem : PlaceValSystem ℚ Unit where
  ord := fun _ x => if x = 0 then ⊤ else (0 : ℤ)
  ord_zero := fun _ => by simp
  ord_ne_zero := fun _ x hx => ⟨0, by simp [hx]⟩
  ord_mul := fun _ x y => by
    by_cases hx : x = 0 <;> by_cases hy : y = 0 <;> simp [hx, hy]
  ord_add_ge := fun _ x y => by
    by_cases hxy : x + y = 0
    · simp [hxy]
    · by_cases hx : x = 0
      · have hy : y ≠ 0 := by intro h; exact hxy (by simp [hx, h])
        simp [hx, hy]
      · simp [hx, hxy]
  ord_one := fun _ => by simp
  ord_neg := fun _ x => by by_cases hx : x = 0 <;> simp [hx]

/-- Explicit positive witness for `EllipticUniverse d` (`d ≥ 1`) with 13 points in `P2Pt`,
supporting a positive 13-point `EllipticInstance` (`12 < goodIntegral.card`). -/
noncomputable def witnessEllipticUniverse (d : ℕ) (hd : 1 ≤ d) : EllipticUniverse d where
  Param := Unit
  P2Pt := Fin 13
  Place := Unit
  FieldId := Unit
  hParam := fun _ => 0
  hParam_nonneg := fun _ => le_refl 0
  hP2 := fun _ => 0
  hP2_nonneg := fun _ => le_refl 0
  degP2 := fun _ => 1
  northcottP2 := fun Htilde S _ => by
    have hS : S.card ≤ 13 := by
      simpa using (Finset.card_le_univ S)
    have hD0 : 72 ≤ D0_of d := by
      unfold D0_of
      omega
    have hpow : 1 ≤ (2 * 2 ^ D0_of d * 3 ^ (Nat.ceil ((D0_of d : ℚ) * Htilde)) + 1) ^ (D0_of d + 1) :=
      Nat.pow_pos (by omega)
    have hN : 72 ≤ nNorth (D0_of d) Htilde := by
      unfold nNorth
      exact le_trans hD0 (Nat.le_mul_of_pos_right _ hpow)
    nlinarith
  onSmoothFiber := fun _ _ => True
  coordFieldPt := fun _ _ => ()
  fieldDeg := fun _ => 1
  rootDisc := fun _ => 0
  placeW := fun _ _ => 0
  placeW_nonneg := fun _ _ => le_refl 0
  cuspPlaces := fun _ _ => ∅
  contactPlaces := fun _ _ => ∅
  placesDiv6 := fun _ => ∅
  rawMasterXn := fun n _ =>
    ⟨1, 5, ∅, fun _ _ => False, fun _ _ => False,
      fun _ _ => 0, fun _ _ => 0, fun _ _ _ => 0,
      Nat.one_pos,
      fun _ _ _ _ _ _ => by norm_num,
      fun _ _ => by simp,
      fun _ _ _ => by simp [placeWeight],
      fun _ _ => ⟨fun _ h => h, ⟨fun _ => 0, fun _ => trivial, id⟩,
        fun _ _ _ _ S hS => by
          have hcard : S.card ≤ 13 := by simpa using Finset.card_le_univ S
          omega⟩⟩
  rawFixedFiberVA := fun n _ _ =>
    ⟨1, 1, 5, fun _ => False, fun _ => False,
      fun _ => 0, fun _ => 0, fun _ _ => 0,
      Nat.one_pos, Nat.one_pos, by norm_num,
      fun _ _ _ _ _ => by norm_num,
      fun _ => by simp,
      fun _ _ => by simp [placeWeight],
      fun _ h => h,
      ⟨fun _ => 0, fun _ => trivial, id⟩,
      fun _ _ _ _ S hS => by
        have hcard : S.card ≤ 13 := by simpa using Finset.card_le_univ S
        omega⟩

/-- Explicit positive 13-point witness for `EllipticInstance`, exercising `12 < goodIntegral.card`
in Proposition 3.4 and Theorem 1.1. -/
noncomputable def witnessEllipticInstance (d : ℕ) (hd : 1 ≤ d) (s : ℕ) :
    EllipticInstance (witnessEllipticUniverse d hd) s where
  Pt := Fin 13
  minIntegral := Finset.univ
  goodIntegral := Finset.univ
  min_subset_good := Finset.Subset.refl _
  torsion23 := ∅
  torsion23_card := Nat.zero_le 12
  b := ()
  phi := id
  phi_inj := Function.injective_id
  phi_on_fiber := fun _ _ => trivial
  phi_deg_le := fun _ _ => by
    change 1 ≤ D0_of d
    unfold D0_of
    omega
  coordField := fun _ => ()
  coordField_eq := fun _ _ => rfl
  coordField_deg_le := fun _ _ => by
    change 1 ≤ D0_of d
    unfold D0_of
    omega
  subfieldPool := ({()} : Finset Unit)
  subfieldPool_card := by
    change ({()} : Finset Unit).card ≤ 2 ^ (D0_of d).factorial
    rw [Finset.card_singleton]
    exact Nat.one_le_pow _ 2 (by decide)
  coordField_mem := fun _ _ => Finset.mem_singleton_self ()
  ramPlaces := fun _ => ∅
  ram_cusp_bound := fun _ _ _ => by
    change (0 : ℝ) + placeWeight (fun _ => 0) (∅ ∪ ∅) ≤
      (3 * (D0_of d : ℝ) * ((D0_of d : ℝ) + 1) + 5) * (1 + 0 + 0)
    simp only [placeWeight, Finset.union_empty, Finset.sum_empty, add_zero]
    positivity
  contact_cost := fun _ _ => by
    change placeWeight (fun _ => 0) ∅ ≤ (1 : ℝ) + 0 + 0
    simp [placeWeight]
  badPool := fun _ => ∅
  badPool_card := fun _ => Nat.zero_le _
  prime_descent_mem := fun _ _ _ => Finset.empty_subset _

/-- Explicit positive witness for `UnitUniverse d` (`d ≥ 1`). -/
noncomputable def witnessUnitUniverse (d : ℕ) (hd : 1 ≤ d) : UnitUniverse d where
  Elem := Unit
  Place := Unit
  FieldId := Unit
  h := fun _ => 0
  h_nonneg := fun _ => le_refl 0
  deg := fun _ => 1
  northcottP1 := fun Htilde S _ => by
    have hS : S.card ≤ 1 := by simpa using (Finset.card_le_univ S)
    have hN : 1 ≤ nNorth d Htilde := by
      unfold nNorth
      exact Nat.mul_pos (by omega) (Nat.pow_pos (by omega))
    omega
  coordFieldElem := fun _ => ()
  fieldDeg := fun _ => 1
  rootDisc := fun _ => 0
  placeW := fun _ _ => 0
  placeW_nonneg := fun _ _ => le_refl 0
  contactPlaces := fun _ _ => ∅
  rawVojtaP1 := fun n _ =>
    ⟨1, 1, fun _ => False, fun _ => False,
      fun _ => 0, fun _ => 0, fun _ _ => 0,
      Nat.one_pos,
      fun _ _ _ _ _ => by norm_num,
      fun _ => by simp,
      fun _ _ => by simp [placeWeight],
      fun _ h => h,
      ⟨fun _ => (), id⟩,
      fun _ _ _ _ S _ => by simpa using Finset.card_le_univ S⟩

/-- Explicit positive (nonempty) witness for `UnitSolutionSet`, exercising `sols.Nonempty`
in Lemma 6.1 and Theorem 1.2. -/
noncomputable def witnessUnitSolutionSet (d : ℕ) (hd : 1 ≤ d) (r : ℕ) :
    UnitSolutionSet (witnessUnitUniverse d hd) r where
  sols := ({()} : Finset Unit)
  deg_le := fun _ _ => hd
  coordField := fun _ => ()
  coordField_eq := fun _ _ => rfl
  coordField_deg_le := fun _ _ => hd
  subfieldPool := ({()} : Finset Unit)
  subfieldPool_card := by
    change ({()} : Finset Unit).card ≤ 2 ^ d.factorial
    rw [Finset.card_singleton]
    exact Nat.one_le_pow _ 2 (by decide)
  coordField_mem := fun _ _ => Finset.mem_singleton_self ()
  hadamard_bound := fun _ _ => by
    change (0 : ℝ) ≤ Real.log (d : ℝ) + 2 * ((d : ℝ) - 1) * 0
    have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    have hlog : 0 ≤ Real.log (d : ℝ) := Real.log_nonneg hd1
    linarith
  contact_cost := fun _ _ => by
    change placeWeight (fun _ => 0) ∅ ≤ 3 * (1 + (0 : ℝ))
    simp [placeWeight]
  valSpace := fun _ => ℚ
  valSpace_rank := fun _ => by
    rw [Module.finrank_self]
    omega
  valVec := fun _ _ => 0
  valProj := fun _ _ => 0
  valProj_iff := fun _ _ _ => by
    change () ∈ (∅ : Finset Unit) ↔ (0 : ℚ × ℚ) ≠ 0
    simp

/-- Explicit witness confirming `12 < (witnessEllipticInstance d hd s).goodIntegral.card`. -/
lemma witnessEllipticInstance_gt_12 (d : ℕ) (hd : 1 ≤ d) (s : ℕ) :
    12 < (witnessEllipticInstance d hd s).goodIntegral.card := by
  change 12 < (Finset.univ : Finset (Fin 13)).card
  decide

/-- Explicit witness confirming `(witnessUnitSolutionSet d hd r).sols.Nonempty`. -/
lemma witnessUnitSolutionSet_nonempty (d : ℕ) (hd : 1 ≤ d) (r : ℕ) :
    (witnessUnitSolutionSet d hd r).sols.Nonempty :=
  ⟨(), Finset.mem_singleton_self ()⟩

end SubexpSUnit
