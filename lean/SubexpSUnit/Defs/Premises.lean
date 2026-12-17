-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
import SubexpSUnit.Defs.Core

/-!
# Explicit External Inputs and Number-Field / Geometric Interfaces

All external results enter transparently as explicit hypothesis structures below (zero custom
declarations outside Lean's standard foundations). We strictly separate:
1. **UNREFEREED external input**: Premise `(V_A)` (`[OAI26, Theorem A]`, effective truncated
   Vojta inequality, December 2026 preprint, commit `0a7d702ba75db81ba09de7600adeefcd637588c1`).
   Every invocation in `EllipticUniverse` and `UnitUniverse` supplies the raw pre-cancellation
   Vojta inequality separately from height cancellation and the 1D slice bound; the paper's
   height-cancellation and `n`-dimensional grid-elimination steps are proved inside Lean.
2. **REFEREED external inputs**: Classical published results from `[BG06, Prop. 1.6.6 & Lem. 1.6.7]`,
   `[Sil09]`, `[Ser79]`, `[AD09]`, `[Hir64]`, `[Vil89]`, `[BM97]`, `[Kol07]`, classical 1D
   cubic Bézout, and Dirichlet's `S`-unit theorem.
-/

namespace SubexpSUnit

open scoped BigOperators

/-! ## 1. UNREFEREED External Input: Premise `(V_A)` (`[OAI26, Theorem A]`) -/

/-- Abstract output of Premise `(V_A)` (`[OAI26, Theorem A]`, UNREFEREED preprint) on a
smooth projective integral pair `(X, D)` over `K_0` with big line bundle `A`,
difference height functions `hL`, `hA`, root-discriminant `rootDisc`, truncated
counting function `truncCount`, degree bound `d'`, and rational tolerance `η > 0`.

Produces a subset `Z` (`inZ`) and a positive integer `C ≥ 1` such that every point `x ∉ Z`
with `[K_0(x) : K_0] ≤ d'` satisfies
`hL x ≤ rootDisc x + truncCount x + (η : ℝ) * hA x + (C : ℝ)`. -/
structure VojtaOutput (Pt : Type*)
    (hL hA rootDisc truncCount : Pt → ℝ) (degPt : Pt → ℕ)
    (d' : ℕ) (η : ℚ) where
  inZ : Pt → Prop
  C : ℕ
  C_pos : 0 < C
  vojta_bound : ∀ x : Pt, ¬ inZ x → degPt x ≤ d' →
    hL x ≤ rootDisc x + truncCount x + (η : ℝ) * hA x + (C : ℝ)

/-! ## 2. Number-Field, Projective-Height, and Northcott / Hadamard Interfaces -/

/-- Refereed external input `[BG06, Proposition 1.6.6 and Lemma 1.6.7]` (Mahler measure &
minimal polynomial coefficient bound): an algebraic number `α` of degree `≤ D` and height `≤ H`
is a root of a nonzero integer polynomial of degree `≤ D` whose coefficients satisfy
`|a_j| ≤ 2^D * exp(D * H)`. -/
structure MahlerMeasureInput (α : Type*) (degOf : α → ℕ) (heightOf : α → ℝ) where
  minPoly : α → Polynomial ℤ
  minPoly_ne_zero : ∀ a, minPoly a ≠ 0
  minPoly_natDegree_le : ∀ a, (minPoly a).natDegree ≤ degOf a
  minPoly_coeff_bound : ∀ a (D : ℕ) (H : ℝ),
    degOf a ≤ D → heightOf a ≤ H → 0 ≤ H →
    ∀ j, |(minPoly a).coeff j| ≤ (2 : ℝ) ^ D * Real.exp ((D : ℝ) * H)
  /-- Distinct elements with the same nonzero minimal polynomial correspond to distinct roots
  (at most `natDegree` many). -/
  root_inj_card : ∀ (f : Polynomial ℤ), f ≠ 0 →
    ∀ (S : Finset α), (∀ a ∈ S, minPoly a = f) → S.card ≤ f.natDegree

/-- Three affine charts covering `ℙ²(ℚ̄)` with coordinate height and degree bounds. -/
structure P2ChartData (P2Pt Alg : Type*)
    (degP2 : P2Pt → ℕ) (hP2 : P2Pt → ℝ)
    (degAlg : Alg → ℕ) (hAlg : Alg → ℝ) where
  chart : P2Pt → Fin 3
  coord1 : P2Pt → Alg
  coord2 : P2Pt → Alg
  deg_coord1 : ∀ Q, degAlg (coord1 Q) ≤ degP2 Q
  deg_coord2 : ∀ Q, degAlg (coord2 Q) ≤ degP2 Q
  h_coord1 : ∀ Q, hAlg (coord1 Q) ≤ hP2 Q
  h_coord2 : ∀ Q, hAlg (coord2 Q) ≤ hP2 Q
  chart_inj : ∀ Q₁ Q₂,
    chart Q₁ = chart Q₂ → coord1 Q₁ = coord1 Q₂ → coord2 Q₁ = coord2 Q₂ → Q₁ = Q₂

/-- Lattice-discriminant data for Lemma 2.5 (Discriminant of the coordinate field):
for a number field `F` of degree `d_F ≥ 1` and a point with sum of factor heights `h`,
recording the Minkowski-embedding Hadamard bound and height decomposition
`d_F * h = log N(I) + ∑ log M_σ`. -/
structure HadamardLatticeData where
  dF : ℕ
  dF_pos : 0 < dF
  absDisc : ℝ
  absDisc_pos : 0 < absDisc
  normI : ℝ
  normI_pos : 0 < normI
  prodM : ℝ
  prodM_pos : 0 < prodM
  h : ℝ
  height_eq : (dF : ℝ) * h = Real.log normI + Real.log prodM
  hadamard_sq :
    absDisc * normI ^ (-2 * ((dF : ℤ) - 1)) ≤
      (dF : ℝ) ^ dF * prodM ^ (2 * (dF - 1))

/-! ## 3. Elliptic Curve, Hesse Pencil, and `X_n` Geometric Interfaces (Sections 3–5) -/

/-- Product-formula & archimedean `ℓ₁`-norm contact cost data for Lemma 3.1. -/
structure HomogeneousContactData (Pl : Type*) where
  degForm : ℕ
  l1Norm : ℝ
  l1Norm_pos : 0 < l1Norm
  height : ℝ
  w : Pl → ℝ
  w_nonneg : ∀ v, 0 ≤ w v
  contactSet : Finset Pl
  localOrder : Pl → ℝ
  localOrder_nonneg : ∀ v, 0 ≤ localOrder v
  localOrder_ge_one : ∀ v ∈ contactSet, 1 ≤ localOrder v
  product_formula_bound :
    ∑ v ∈ contactSet, localOrder v * w v ≤ (degForm : ℝ) * height + Real.log l1Norm

/-- Local valuation descent data for Lemma 3.3 at an unramified prime `v ∤ 6`, `v ∉ T_b(F)`.
Uses `WithTop ℤ` for `ordA1, ordB1, ordAb, ordBb` so vanishing coefficients at `j = 0`
(`A_1 = 0`, `ordA1 = ⊤`) or `j = 1728` (`B_1 = 0`, `ordB1 = ⊤`) are handled faithfully. -/
structure LocalPrimeDescentData where
  ordA1 : WithTop ℤ
  ordB1 : WithTop ℤ
  ordAb : WithTop ℤ
  ordBb : WithTop ℤ
  ordDelta1 : ℤ
  ordDeltab : ℤ
  ordMu : ℤ
  minimal_A1_or_B1 : ordA1 < (4 : ℤ) ∨ ordB1 < (6 : ℤ)
  ordAb_nonneg : (0 : WithTop ℤ) ≤ ordAb
  ordBb_nonneg : (0 : WithTop ℤ) ≤ ordBb
  ordDeltab_zero : ordDeltab = 0
  ordDelta1_nonneg : 0 ≤ ordDelta1
  scale_A : ordAb = ((4 * ordMu : ℤ) : WithTop ℤ) + ordA1
  scale_B : ordBb = ((6 * ordMu : ℤ) : WithTop ℤ) + ordB1
  scale_Delta : ordDeltab = 12 * ordMu + ordDelta1

/-- Refereed classical 1D Bézout bound on a smooth plane cubic `E_b ⊂ ℙ²` (`b³ ≠ 1`):
a homogeneous polynomial of degree `D` not vanishing identically on `E_b` has at most `3 D`
pairwise projectively distinct zeros on `E_b`. -/
structure CubicBezout1D (K : Type*) [Field K] (b : K) (hb : b ^ 3 ≠ 1) where
  evalOn : ∀ (D : ℕ) (g : MvPolynomial (Fin 3) K),
    (∀ m ∈ g.support, m 0 + m 1 + m 2 = D) →
    (∃ Q : HessePoint K b,
      MvPolynomial.eval (fun i : Fin 3 => match i with | ⟨0,_⟩ => Q.x | ⟨1,_⟩ => Q.y | ⟨2,_⟩ => Q.z) g ≠ 0) →
    ∀ (S : Finset (HessePoint K b)),
      (∀ p ∈ S, ∀ q ∈ S, p.projEq q → p = q) →
      (∀ Q ∈ S,
        MvPolynomial.eval (fun i : Fin 3 => match i with | ⟨0,_⟩ => Q.x | ⟨1,_⟩ => Q.y | ⟨2,_⟩ => Q.z) g = 0) →
      S.card ≤ 3 * D

/-- Unified arithmetic-geometry universe for Theorem 1.1 over varying number fields `[K:ℚ] ≤ d`.
Raw Premise `(V_A)` (`[OAI26, Theorem A]`, UNREFEREED) is kept strictly separated from height
cancellation, contact spreading, and `n`-dimensional grid elimination (which is proved inside
Lean from the 1-variable slice bound `HasSliceBoundOn`). Constants depend ONLY on `(d, ε)` / `d`. -/
structure EllipticUniverse (d : ℕ) where
  Param : Type
  P2Pt : Type
  Place : Type
  [decEqPlace : DecidableEq Place]
  FieldId : Type
  [decEqFieldId : DecidableEq FieldId]
  hParam : Param → ℝ
  hParam_nonneg : ∀ b, 0 ≤ hParam b
  hP2 : P2Pt → ℝ
  hP2_nonneg : ∀ Q, 0 ≤ hP2 Q
  degP2 : P2Pt → ℕ
  /-- Northcott upper bound on `ℙ²(ℚ̄)` of degree `≤ D_0` and height `≤ H̃` (Lemma 2.7(2)). -/
  northcottP2 : ∀ (Htilde : ℚ) (S : Finset P2Pt),
    (∀ Q ∈ S, degP2 Q ≤ D0_of d ∧ hP2 Q ≤ (Htilde : ℝ)) →
    S.card ≤ 3 * (nNorth (D0_of d) Htilde) ^ 2
  onSmoothFiber : Param → P2Pt → Prop
  coordFieldPt : Param → P2Pt → FieldId
  fieldDeg : FieldId → ℕ
  rootDisc : FieldId → ℝ
  placeW : FieldId → Place → ℝ
  placeW_nonneg : ∀ F v, 0 ≤ placeW F v
  cuspPlaces : FieldId → Param → Finset Place
  contactPlaces : FieldId → P2Pt → Finset Place
  placesDiv6 : FieldId → Finset Place
  /-- Raw Premise `(V_A)` (`[OAI26, Theorem A]`, UNREFEREED) on the resolved `n`-fold Hesse
  fiber product `(X̃_n, D̃_n, A_n)` with `η = 1/8` and `d' = D_0`, together with separate
  Segre-cancellation data, spreading contact bound, and 1-variable cubic slice bound off the
  finite exceptional base locus `B_exc`. Does NOT assume the `n`-dimensional grid bound or
  post-cancellation inequality. -/
  rawMasterXn : ∀ (n : ℕ), 0 < n →
    ∃ (C_n D_gen : ℕ) (B_exc : Finset Param)
      (inZn inG : Param → (Fin n → P2Pt) → Prop)
      (hL hA : Param → (Fin n → P2Pt) → ℝ)
      (truncCount : FieldId → Param → (Fin n → P2Pt) → ℝ),
      0 < C_n ∧
      -- Raw Premise (V_A) inequality (pre-cancellation)
      (∀ (F : FieldId) (b : Param) (Qs : Fin n → P2Pt),
        fieldDeg F ≤ D0_of d →
        (∀ i, onSmoothFiber b (Qs i) ∧ coordFieldPt b (Qs i) = F) →
        ¬ inZn b Qs →
        hL b Qs ≤ rootDisc F + truncCount F b Qs + (1 / 8 : ℝ) * hA b Qs + (C_n : ℝ)) ∧
      -- Separate Segre height cancellation (Lemma 4.4(2))
      (∀ (b : Param) (Qs : Fin n → P2Pt),
        hL b Qs - (1 / 8 : ℝ) * hA b Qs = (1 / 8 : ℝ) * ∑ i : Fin n, (hParam b + hP2 (Qs i))) ∧
      -- Separate spreading contact bound (Lemma 4.5)
      (∀ (F : FieldId) (b : Param) (Qs : Fin n → P2Pt),
        truncCount F b Qs ≤
          placeWeight (placeW F)
            ((cuspPlaces F b ∪ Finset.univ.biUnion (fun i => contactPlaces F (Qs i))) \
              placesDiv6 F)) ∧
      -- Exceptional locus containment & generic 1-variable slice bound (Lemma 5.1 + 1D Bézout)
      (∀ (b : Param), b ∉ B_exc →
        (∀ Qs, inZn b Qs → inG b Qs) ∧
        (∃ w : Fin n → P2Pt, (∀ i, onSmoothFiber b (w i)) ∧ ¬ inG b w) ∧
        HasSliceBoundOn (onSmoothFiber b) (inG b) (3 * D_gen))
  /-- Raw Premise `(V_A)` (`[OAI26, Theorem A]`, UNREFEREED) on a fixed smooth fiber `E_b^n`
  with `η = 1/4` and `d' = D_0`, separated from fiber Segre cancellation and 1D slice bound. -/
  rawFixedFiberVA : ∀ (n : ℕ) (b : Param), 0 < n →
    ∃ (C_b' U_b D_b' : ℕ)
      (inZb inGb : (Fin n → P2Pt) → Prop)
      (hLb hAb : (Fin n → P2Pt) → ℝ)
      (truncCount : FieldId → (Fin n → P2Pt) → ℝ),
      0 < C_b' ∧ 0 < U_b ∧ hParam b < (U_b : ℝ) ∧
      -- Raw Premise (V_A) inequality (pre-cancellation)
      (∀ (F : FieldId) (Qs : Fin n → P2Pt),
        fieldDeg F ≤ D0_of d →
        (∀ i, onSmoothFiber b (Qs i) ∧ coordFieldPt b (Qs i) = F) →
        ¬ inZb Qs →
        hLb Qs ≤ rootDisc F + truncCount F Qs + (1 / 4 : ℝ) * hAb Qs + (C_b' : ℝ)) ∧
      -- Separate fiber Segre cancellation (Proposition 5.3 Step 1)
      (∀ (Qs : Fin n → P2Pt),
        hLb Qs - (1 / 4 : ℝ) * hAb Qs = (1 / 4 : ℝ) * ∑ i : Fin n, hP2 (Qs i)) ∧
      -- Separate smooth-model contact bound (Proposition 5.3 Step 2)
      (∀ (F : FieldId) (Qs : Fin n → P2Pt),
        truncCount F Qs ≤
          placeWeight (placeW F)
            ((cuspPlaces F b ∪ Finset.univ.biUnion (fun i => contactPlaces F (Qs i))) \
              placesDiv6 F)) ∧
      -- Containment + nontriviality + 1-variable slice bound
      (∀ Qs, inZb Qs → inGb Qs) ∧
      (∃ w : Fin n → P2Pt, (∀ i, onSmoothFiber b (w i)) ∧ ¬ inGb w) ∧
      HasSliceBoundOn (onSmoothFiber b) inGb (3 * D_b')

attribute [instance] EllipticUniverse.decEqPlace EllipticUniverse.decEqFieldId

/-- Finite sample of good-place `S`-integral points and locally minimal integral points on an
elliptic curve `E/K` (`[K:ℚ] ≤ d`, `#S = s`) with Hesse descent data. -/
structure EllipticInstance {d : ℕ} (U : EllipticUniverse d) (s : ℕ) where
  Pt : Type
  [decEqPt : DecidableEq Pt]
  minIntegral : Finset Pt
  goodIntegral : Finset Pt
  min_subset_good : minIntegral ⊆ goodIntegral
  torsion23 : Finset Pt
  torsion23_card : torsion23.card ≤ 12
  b : U.Param
  phi : Pt → U.P2Pt
  phi_inj : Function.Injective phi
  phi_on_fiber : ∀ P ∈ goodIntegral, U.onSmoothFiber b (phi P)
  phi_deg_le : ∀ P ∈ goodIntegral, U.degP2 (phi P) ≤ D0_of d
  coordField : Pt → U.FieldId
  coordField_eq : ∀ P ∈ goodIntegral, coordField P = U.coordFieldPt b (phi P)
  coordField_deg_le : ∀ P ∈ goodIntegral, U.fieldDeg (coordField P) ≤ D0_of d
  subfieldPool : Finset U.FieldId
  subfieldPool_card : subfieldPool.card ≤ 2 ^ (D0_of d).factorial
  coordField_mem : ∀ P ∈ goodIntegral, coordField P ∈ subfieldPool
  ramPlaces : U.FieldId → Finset U.Place
  ram_cusp_bound : ∀ P ∈ goodIntegral, P ∉ torsion23 →
    U.rootDisc (coordField P) +
      placeWeight (U.placeW (coordField P))
        (ramPlaces (coordField P) ∪ U.cuspPlaces (coordField P) b) ≤
      (3 * (D0_of d : ℝ) * ((D0_of d : ℝ) + 1) + 5) *
        (1 + U.hParam b + U.hP2 (phi P))
  contact_cost : ∀ P ∈ goodIntegral,
    placeWeight (U.placeW (coordField P)) (U.contactPlaces (coordField P) (phi P)) ≤
      1 + U.hParam b + U.hP2 (phi P)
  badPool : U.FieldId → Finset U.Place
  badPool_card : ∀ F, (badPool F).card ≤ D0_of d * s
  prime_descent_mem : ∀ P ∈ goodIntegral, P ∉ torsion23 →
    (U.contactPlaces (coordField P) (phi P) \
      (ramPlaces (coordField P) ∪ U.cuspPlaces (coordField P) b ∪
        U.placesDiv6 (coordField P))) ⊆ badPool (coordField P)

attribute [instance] EllipticInstance.decEqPt

/-! ## 4. Unit, `S`-Unit, and Thue–Mahler Universe (Section 6) -/

/-- Unified arithmetic universe for Theorem 1.2 over varying number fields `[K:ℚ] ≤ d`.
Raw Premise `(V_A)` on `(ℙ¹_ℚ)^n` (`η = 1/2`, `d' = d`) is kept strictly separate from height
cancellation and the 1-variable root slice bound (`HasSliceBoundOn`). -/
structure UnitUniverse (d : ℕ) where
  Elem : Type
  [decEqElem : DecidableEq Elem]
  Place : Type
  [decEqPlace : DecidableEq Place]
  FieldId : Type
  [decEqFieldId : DecidableEq FieldId]
  h : Elem → ℝ
  h_nonneg : ∀ u, 0 ≤ h u
  deg : Elem → ℕ
  northcottP1 : ∀ (Htilde : ℚ) (S : Finset Elem),
    (∀ u ∈ S, deg u ≤ d ∧ h u ≤ (Htilde : ℝ)) →
    S.card ≤ nNorth d Htilde
  coordFieldElem : Elem → FieldId
  fieldDeg : FieldId → ℕ
  rootDisc : FieldId → ℝ
  placeW : FieldId → Place → ℝ
  placeW_nonneg : ∀ F v, 0 ≤ placeW F v
  contactPlaces : FieldId → Elem → Finset Place
  /-- Raw Premise `(V_A)` (`[OAI26, Theorem A]`, UNREFEREED) on `(ℙ¹_ℚ)^n` with `S_0 = {∞}`,
  `η = 1/2`, `d' = d`, separated from Segre height cancellation and 1-variable slice bound. -/
  rawVojtaP1 : ∀ (n : ℕ), 0 < n →
    ∃ (C_unit D_max : ℕ)
      (inZ inG : (Fin n → Elem) → Prop)
      (hL hA : (Fin n → Elem) → ℝ)
      (truncCount : FieldId → (Fin n → Elem) → ℝ),
      0 < C_unit ∧
      -- Raw Premise (V_A) inequality (pre-cancellation)
      (∀ (F : FieldId) (us : Fin n → Elem),
        fieldDeg F ≤ d →
        (∀ i, coordFieldElem (us i) = F) →
        ¬ inZ us →
        hL us ≤ rootDisc F + truncCount F us + (1 / 2 : ℝ) * hA us + (C_unit : ℝ)) ∧
      -- Separate Segre height cancellation (`L = A = O(1,...,1)`)
      (∀ (us : Fin n → Elem),
        hL us - (1 / 2 : ℝ) * hA us = (1 / 2 : ℝ) * ∑ i : Fin n, h (us i)) ∧
      -- Separate boundary contact count
      (∀ (F : FieldId) (us : Fin n → Elem),
        truncCount F us ≤
          placeWeight (placeW F) (Finset.univ.biUnion (fun i => contactPlaces F (us i)))) ∧
      -- Containment + nontriviality + 1-variable slice bound
      (∀ us, inZ us → inG us) ∧
      (∃ w : Fin n → Elem, ¬ inG w) ∧
      HasSliceBoundOn (fun _ => True) inG D_max

attribute [instance] UnitUniverse.decEqElem UnitUniverse.decEqPlace UnitUniverse.decEqFieldId

/-- A finite sample of solutions `u ∈ K \ {0, 1}` to `(u, 1 - u) ∈ (a, b) Γ` where
`[K:ℚ] ≤ d` and `dim_ℚ(Γ ⊗ ℚ) ≤ r`. -/
structure UnitSolutionSet {d : ℕ} (U : UnitUniverse d) (r : ℕ) where
  sols : Finset U.Elem
  deg_le : ∀ u ∈ sols, U.deg u ≤ d
  coordField : U.Elem → U.FieldId
  coordField_eq : ∀ u ∈ sols, coordField u = U.coordFieldElem u
  coordField_deg_le : ∀ u ∈ sols, U.fieldDeg (coordField u) ≤ d
  subfieldPool : Finset U.FieldId
  subfieldPool_card : subfieldPool.card ≤ 2 ^ d.factorial
  coordField_mem : ∀ u ∈ sols, coordField u ∈ subfieldPool
  hadamard_bound : ∀ u ∈ sols,
    U.rootDisc (coordField u) ≤ Real.log (d : ℝ) + 2 * ((d : ℝ) - 1) * U.h u
  contact_cost : ∀ u ∈ sols,
    placeWeight (U.placeW (coordField u)) (U.contactPlaces (coordField u) u) ≤
      3 * (1 + U.h u)
  valSpace : U.FieldId → Type
  [addCommGroupVal : ∀ F, AddCommGroup (valSpace F)]
  [moduleVal : ∀ F, Module ℚ (valSpace F)]
  [finDimVal : ∀ F, FiniteDimensional ℚ (valSpace F)]
  valSpace_rank : ∀ F, Module.finrank ℚ (valSpace F) ≤ r + 1
  valVec : ∀ (F : U.FieldId), U.Elem → valSpace F
  valProj : ∀ (F : U.FieldId), U.Place → (valSpace F →ₗ[ℚ] ℚ × ℚ)
  valProj_iff : ∀ u ∈ sols, ∀ v : U.Place,
    v ∈ U.contactPlaces (coordField u) u ↔
      valProj (coordField u) v (valVec (coordField u) u) ≠ 0

attribute [instance] UnitSolutionSet.addCommGroupVal UnitSolutionSet.moduleVal
  UnitSolutionSet.finDimVal

end SubexpSUnit
