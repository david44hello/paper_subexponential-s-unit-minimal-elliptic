-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.FieldTheory.IntermediateField.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Defs

/-!
# Core Definitions for Subexponential S-Unit Counts and Uniform Elliptic Integral Points

This module defines the fundamental mathematical objects, explicit constants, heights,
place-weight functionals, Hesse-pencil algebraic forms, Picard intersection lattice,
and binary-form local defects used across the formalization.
-/

namespace SubexpSUnit

open scoped BigOperators

/-! ## Section 2: Heights, Segre Presentations, Place Weights, and Effective Constants -/

/-- A multiplicative local-norm system over a finite set of places `M` with local degrees `n_v`
and global degree `d_F > 0`. -/
structure LocalNormSystem (ι K : Type*) [CommMonoidWithZero K] where
  deg : ℝ
  deg_pos : 0 < deg
  places : Finset ι
  localDeg : ι → ℝ
  absVal : ι → K → ℝ
  absVal_nonneg : ∀ v x, 0 ≤ absVal v x
  absVal_mul : ∀ v x y, absVal v (x * y) = absVal v x * absVal v y

/-- A basepoint-free global generating presentation evaluated at a point: at every place in `M`,
at least one section has strictly positive local norm. -/
def IsBasepointFree {ι K α : Type*} [CommMonoidWithZero K] [Fintype α]
    (L : LocalNormSystem ι K) (s : α → K) : Prop :=
  ∀ v ∈ L.places, ∃ i : α, 0 < L.absVal v (s i)

/-- The absolute logarithmic l_infinity Weil height of a generating presentation `s`. -/
noncomputable def presentationHeight {ι K α : Type*} [CommMonoidWithZero K]
    [Fintype α] [Nonempty α] (L : LocalNormSystem ι K) (s : α → K) : ℝ :=
  (1 / L.deg) *
    ∑ v ∈ L.places, L.localDeg v *
      Real.log (Finset.univ.sup' Finset.univ_nonempty (fun i => L.absVal v (s i)))

/-- Ordered Segre product of two presentations. -/
def segreProd {K α β : Type*} [Mul K] (s : α → K) (t : β → K) : α × β → K :=
  fun p => s p.1 * t p.2

/-- Ordered k-fold Segre power of a presentation. -/
def segrePow {K α : Type*} [CommMonoid K] (k : ℕ) (s : α → K) : (Fin k → α) → K :=
  fun f => ∏ j : Fin k, s (f j)

/-- Difference height attached to a pair of presentations `(sM, sN)` for `M ⊗ N⁻¹`. -/
noncomputable def diffPresentationHeight {ι K α β : Type*} [CommMonoidWithZero K]
    [Fintype α] [Nonempty α] [Fintype β] [Nonempty β]
    (L : LocalNormSystem ι K) (sM : α → K) (sN : β → K) : ℝ :=
  presentationHeight L sM - presentationHeight L sN

/-- Normalized place weight `w(B) = ∑_{v ∈ B} w_v`. -/
def placeWeight {β : Type*} (w : β → ℝ) (B : Finset β) : ℝ :=
  ∑ v ∈ B, w v

/-- Effective Northcott integer constant `N_North(D, H̃) = D (2 · 2^D · 3^{⌈D H̃⌉} + 1)^{D+1}`. -/
def nNorth (D : ℕ) (Htilde : ℚ) : ℕ :=
  D * (2 * 2 ^ D * 3 ^ (Nat.ceil ((D : ℚ) * Htilde)) + 1) ^ (D + 1)

/-- Degree bound `D_0 := 72 d` for the Hesse twist extension. -/
def D0_of (d : ℕ) : ℕ := 72 * d

/-- Explicit contact constant `C(d, δ) := 3 D_0 (D_0 + 1) + 5 + 2 / δ`. -/
noncomputable def C_ell_param (d : ℕ) (δ : ℝ) : ℝ :=
  3 * (D0_of d : ℝ) * ((D0_of d : ℝ) + 1) + 5 + 2 / δ

/-- Product dimension `n := ⌈16 C(d, δ)⌉ + 1` for the elliptic fiber power. -/
noncomputable def n_ell_of (d : ℕ) (δ : ℝ) : ℕ :=
  Nat.ceil (16 * C_ell_param d δ) + 1

/-- Product dimension `n := 2 ⌈2 (d - 1) + 6 / δ⌉ + 2` for `(ℙ¹)^n`. -/
noncomputable def n_unit_of (d : ℕ) (δ : ℝ) : ℕ :=
  2 * Nat.ceil (2 * ((d : ℝ) - 1) + 6 / δ) + 2

/-! ## Section 3: Hesse Pencil Cubic, Short Weierstrass Transformation, and Descent -/

/-- The Hesse cubic form `F_b(x, y, z) = x³ + y³ + z³ - 3 b x y z`. -/
def hesseCubic {K : Type*} [CommRing K] (b x y z : K) : K :=
  x ^ 3 + y ^ 3 + z ^ 3 - 3 * b * x * y * z

/-- Short Weierstrass parameter `a = (4/3)(b³ - 1)` of the Hesse-to-Weierstrass map. -/
def hesseScaleA {K : Type*} [Field K] (b : K) : K :=
  (4 / 3 : K) * (b ^ 3 - 1)

/-- Short Weierstrass coefficient `A_b = -b(b³ + 8)/3`. -/
def hesseWeierstrassA {K : Type*} [Field K] (b : K) : K :=
  -(b * (b ^ 3 + 8)) / 3

/-- Short Weierstrass coefficient `B_b = 2(b⁶ - 20 b³ - 8)/27`. -/
def hesseWeierstrassB {K : Type*} [Field K] (b : K) : K :=
  2 * (b ^ 6 - 20 * b ^ 3 - 8) / 27

/-- Discriminant `Δ_b = -16(4 A_b³ + 27 B_b²)` of the Hesse short Weierstrass model. -/
def shortWeierstrassDisc {K : Type*} [CommRing K] (A B : K) : K :=
  -16 * (4 * A ^ 3 + 27 * B ^ 2)

/-- `j`-invariant `1728 * (4 A³) / (4 A³ + 27 B²)` of a short Weierstrass model. -/
def shortWeierstrassJ {K : Type*} [Field K] (A B : K) : K :=
  1728 * (4 * A ^ 3) / (4 * A ^ 3 + 27 * B ^ 2)

/-- Linear change of coordinates `(x, y, z) ↦ (X, Y, W)` sending the Hesse cubic to short Weierstrass form. -/
def hesseToW {K : Type*} [Field K] (b x y z : K) : K := x + y + b * z
def hesseToX {K : Type*} [Field K] (b x y z : K) : K :=
  hesseScaleA b * z - b ^ 2 * hesseToW b x y z
def hesseToY {K : Type*} [Field K] (b x y _z : K) : K :=
  hesseScaleA b * (x - y)

/-- Projective equivalence `[x₁ : y₁ : z₁] = [x₂ : y₂ : z₂]` in `ℙ²(K)`. -/
def ProjEqP2 {K : Type*} [Field K] (p q : K × K × K) : Prop :=
  ∃ lam : K, lam ≠ 0 ∧ q.1 = lam * p.1 ∧ q.2.1 = lam * p.2.1 ∧ q.2.2 = lam * p.2.2

/-- A point on the Hesse curve `E_b` in homogeneous coordinates `[x : y : z]` (nonzero triple). -/
structure HessePoint (K : Type*) [CommRing K] (b : K) where
  x : K
  y : K
  z : K
  ne_zero : x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0
  on_curve : hesseCubic b x y z = 0

/-- Projective equivalence of two homogeneous points on `E_b`. -/
def HessePoint.projEq {K : Type*} [Field K] {b : K} (p q : HessePoint K b) : Prop :=
  ProjEqP2 (p.x, p.y, p.z) (q.x, q.y, q.z)

/-- Single-coordinate slice bound on an `n`-fold product over a domain `Dom`:
whenever a predicate `inG` fails on some value of coordinate `i` (with all other coordinates
in `Dom`), at most `D` elements of `S ⊆ Dom` satisfy `inG` in that slice. -/
def HasSliceBoundOn {X : Type*} {n : ℕ} (Dom : X → Prop)
    (inG : (Fin n → X) → Prop) (D : ℕ) : Prop :=
  ∀ (i : Fin n) (base : Fin n → X),
    (∀ j, Dom (base j)) →
    (∃ y : X, Dom y ∧ ¬ inG (Function.update base i y)) →
    ∀ (S : Finset X), (∀ y ∈ S, Dom y ∧ inG (Function.update base i y)) → S.card ≤ D

/-- Distinguished identity point `O = [1 : -1 : 0]` on `E_b`. -/
def hesseOrigin {K : Type*} [CommRing K] [Nontrivial K] (b : K) : HessePoint K b where
  x := 1
  y := -1
  z := 0
  ne_zero := Or.inl one_ne_zero
  on_curve := by
    unfold hesseCubic
    ring

/-! ## Section 4: Hesse Surface Picard Lattice and Intersection Pairing -/

/-- Element of the Picard lattice `Pic(H) = ℤ·J ⊕ (⊕_{a=1}^8 ℤ·E_a) ⊕ ℤ·E_9` of `H = Bl_9(ℙ²)`,
where `E_9 = O_H` is the zero section. -/
structure HessePic where
  coeffJ : ℤ
  coeffE : Fin 8 → ℤ
  coeffO : ℤ
  deriving DecidableEq

namespace HessePic

def zero : HessePic := ⟨0, fun _ => 0, 0⟩
def add (p q : HessePic) : HessePic :=
  ⟨p.coeffJ + q.coeffJ, fun a => p.coeffE a + q.coeffE a, p.coeffO + q.coeffO⟩
def neg (p : HessePic) : HessePic :=
  ⟨-p.coeffJ, fun a => -p.coeffE a, -p.coeffO⟩
def sub (p q : HessePic) : HessePic := add p (neg q)
def smul (c : ℤ) (p : HessePic) : HessePic :=
  ⟨c * p.coeffJ, fun a => c * p.coeffE a, c * p.coeffO⟩

instance : Zero HessePic := ⟨zero⟩
instance : Add HessePic := ⟨add⟩
instance : Neg HessePic := ⟨neg⟩
instance : Sub HessePic := ⟨sub⟩
instance : SMul ℤ HessePic := ⟨smul⟩

/-- Exact intersection pairing on `Pic(Bl_9(ℙ²))`: `J² = 1`, `J·E_a = 0`, `E_a·E_b = -δ_{ab}`. -/
def inter (p q : HessePic) : ℤ :=
  p.coeffJ * q.coeffJ - (∑ a : Fin 8, p.coeffE a * q.coeffE a) - p.coeffO * q.coeffO

def classJ : HessePic := ⟨1, fun _ => 0, 0⟩
def classO : HessePic := ⟨0, fun _ => 0, 1⟩
def classSumE8 : HessePic := ⟨0, fun _ => 1, 0⟩
/-- Fiber class `B = 3 J - ∑_{a=1}^8 E_a - O_H`. -/
def classB : HessePic := ⟨3, fun _ => -1, -1⟩
/-- Canonical class `K_H = -B`. -/
def classK : HessePic := neg classB
/-- Positivity class `N_H = 8 O_H + 7 B - J`. -/
def classN : HessePic := add (add (smul 8 classO) (smul 7 classB)) (neg classJ)
/-- Explicit Riemann-Roch class `R_1 = 116 J - 41 ∑_{a=1}^8 E_a`. -/
def classR1 : HessePic := ⟨116, fun _ => -41, 0⟩

end HessePic

/-! ## Section 5: Multihomogeneous Polynomials on `E_b^n` and `(ℙ¹)^n` -/

/-- Variable index for `n` projective plane factors `(x^(i), y^(i), z^(i))`. -/
abbrev P2Var (n : ℕ) := Fin n × Fin 3

/-- Variable index for `n` projective line factors `(X_i, Y_i)`. -/
abbrev P1Var (n : ℕ) := Fin n × Fin 2

/-- A polynomial `G ∈ R[X_1, Y_1; ...; X_n, Y_n]` has multidegree bounded by `D : Fin n → ℕ`
if every monomial in its support has `deg(X_i) + deg(Y_i) = D i` for every `i`. -/
def IsMultihomogP1 {R : Type*} [CommSemiring R] {n : ℕ}
    (D : Fin n → ℕ) (G : MvPolynomial (P1Var n) R) : Prop :=
  ∀ m ∈ G.support, ∀ i : Fin n, m (i, 0) + m (i, 1) = D i

/-- A polynomial `G ∈ R[x^(1),y^(1),z^(1); ...; x^(n),y^(n),z^(n)]` has multidegree `D : Fin n → ℕ`
if every monomial in its support has `deg(x^(i)) + deg(y^(i)) + deg(z^(i)) = D i`. -/
def IsMultihomogP2 {R : Type*} [CommSemiring R] {n : ℕ}
    (D : Fin n → ℕ) (G : MvPolynomial (P2Var n) R) : Prop :=
  ∀ m ∈ G.support, ∀ i : Fin n, m (i, 0) + m (i, 1) + m (i, 2) = D i

/-- Evaluation of a polynomial in `P1Var n` at an `n`-tuple of projective representatives `(X_i, Y_i)`. -/
noncomputable def evalP1 {R : Type*} [CommRing R] {n : ℕ}
    (G : MvPolynomial (P1Var n) R) (pts : Fin n → R × R) : R :=
  MvPolynomial.eval (fun v : P1Var n => if v.2 = 0 then (pts v.1).1 else (pts v.1).2) G

/-- Evaluation of a polynomial in `P2Var n` at an `n`-tuple of projective plane representatives. -/
noncomputable def evalP2 {R : Type*} [CommRing R] {n : ℕ}
    (G : MvPolynomial (P2Var n) R) (pts : Fin n → R × R × R) : R :=
  MvPolynomial.eval (fun v : P2Var n =>
    match v.2 with
    | ⟨0, _⟩ => (pts v.1).1
    | ⟨1, _⟩ => (pts v.1).2.1
    | ⟨2, _⟩ => (pts v.1).2.2) G

/-- A polynomial in `P2Var n` is in Hesse normal form if every monomial has `deg(x^(i)) ≤ 2`. -/
def IsHesseReduced {R : Type*} [CommSemiring R] {n : ℕ}
    (G : MvPolynomial (P2Var n) R) : Prop :=
  ∀ m ∈ G.support, ∀ i : Fin n, m (i, 0) ≤ 2

/-! ## Section 6: Binary Forms, Local Defects, and Projective Equivalence -/

/-- A binary form of degree `m` over `K`, represented by coefficients `c_j` of `X^{m-j} Y^j`. -/
structure BinaryForm (K : Type*) [Zero K] (m : ℕ) where
  coeff : Fin (m + 1) → K
  nonzero : ∃ j, coeff j ≠ 0

/-- Evaluation `F(x, y) = ∑_{j=0}^m c_j x^{m-j} y^j` of a degree-`m` binary form. -/
def BinaryForm.eval {K : Type*} [CommRing K] {m : ℕ}
    (F : BinaryForm K m) (x y : K) : K :=
  ∑ j : Fin (m + 1), F.coeff j * x ^ (m - j.val) * y ^ j.val

/-- Projective equivalence `[x₁ : y₁] = [x₂ : y₂]` on nonzero pairs in `K × K`. -/
def ProjEq {K : Type*} [Field K] (p q : K × K) : Prop :=
  ∃ lam : K, lam ≠ 0 ∧ q.1 = lam * p.1 ∧ q.2 = lam * p.2

/-- A discrete valuation system on finite places `M_K^0` of a field `K`, taking values in `WithTop ℤ`
(where `⊤` represents `ord_v(0) = +∞`). -/
structure PlaceValSystem (K : Type*) [Field K] (Pl : Type*) where
  ord : Pl → K → WithTop ℤ
  ord_zero : ∀ v, ord v 0 = ⊤
  ord_ne_zero : ∀ v x, x ≠ 0 → ∃ z : ℤ, ord v x = z
  ord_mul : ∀ v x y, ord v (x * y) = ord v x + ord v y
  ord_add_ge : ∀ v x y, min (ord v x) (ord v y) ≤ ord v (x + y)
  ord_one : ∀ v, ord v 1 = 0
  ord_neg : ∀ v x, ord v (-x) = ord v x

/-- Local valuation `v(F) = min_{0 ≤ j ≤ m} ord_v(c_j)` of a binary form (as a finite integer). -/
noncomputable def BinaryForm.placeVal {K Pl : Type*} [Field K] {m : ℕ}
    (V : PlaceValSystem K Pl) (v : Pl) (F : BinaryForm K m) : WithTop ℤ :=
  Finset.univ.inf' Finset.univ_nonempty (fun j => V.ord v (F.coeff j))

/-- Local valuation `v(x, y) = min(ord_v(x), ord_v(y))` of a pair `(x, y)`. -/
def pairVal {K Pl : Type*} [Field K] (V : PlaceValSystem K Pl) (v : Pl) (x y : K) : WithTop ℤ :=
  min (V.ord v x) (V.ord v y)

/-- The Thue-Mahler defect-zero condition `Δ_v(F; [x:y]) = 0` at a place `v`, i.e.,
`F(x,y) ≠ 0` and `ord_v(F(x,y)) = v(F) + m * v(x,y)`. -/
def DefectZeroAt {K Pl : Type*} [Field K] {m : ℕ}
    (V : PlaceValSystem K Pl) (F : BinaryForm K m) (v : Pl) (x y : K) : Prop :=
  F.eval x y ≠ 0 ∧ V.ord v (F.eval x y) = F.placeVal V v + m • pairVal V v x y

/-- `S`-integral element: `ord_v(x) ≥ 0` for all `v ∉ S`. -/
def IsSIntegral {K Pl : Type*} [Field K] (V : PlaceValSystem K Pl)
    (S : Finset Pl) (x : K) : Prop :=
  ∀ v : Pl, v ∉ S → (0 : WithTop ℤ) ≤ V.ord v x

/-- `S`-unit: `x ≠ 0` and `ord_v(x) = 0` for all `v ∉ S`. -/
def IsSUnit {K Pl : Type*} [Field K] (V : PlaceValSystem K Pl)
    (S : Finset Pl) (x : K) : Prop :=
  x ≠ 0 ∧ ∀ v : Pl, v ∉ S → V.ord v x = 0

end SubexpSUnit
