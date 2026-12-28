import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.Data.Finsupp.Defs
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Algebra.Algebra.Rat

/-!
# Flat residues on a curve over a function field (definitions and the kernel interface)

Setting. `C ⊆ K ⊆ L`: `K` is a function field over its constants `C`, and `L` is the function field
of a curve over `K` (`K` algebraically closed in `L`). `X ∈ L` is a separating transcendental
over `K`, and `∂X : Derivation K L L` with `∂X X = 1` is differentiation in `X`. A relative
differential `g dX ∈ Ω[L/K]` is represented by its coefficient `g ∈ L`; it is relatively exact when
`g = ∂X f`.

The Gauss–Manin connection is computed with lifts: `δ i : Derivation C L L` with `δ i X = 0` that
map `K` into `K` and restrict to a spanning family of `Der_C(K)`. Since `δ i X = 0`, the Lie
derivative of `g dX` along `δ i` is `(δ i g) dX`, so the class of `g dX` is **flat** when every
`δ i g` is relatively exact.

Places of `L/K` are the valuation subrings of `L` that contain `K` and are not all of `L`.
A coefficient `g` **has residue `r`** at a place `v` when, for some uniformizer `π` and some `f`,
`(g − ∂X f − r · ∂X π / π) / ∂X π ∈ v`: up to an exact form, `g dX` is `r dπ/π` plus a form that is
regular at `v`. Residue `0` everywhere is the second kind.

**The relation step.** A degree-zero divisor `D` (finitely many places, integer coefficients) is
the residue divisor of a flat class exactly when its class lies in the constant part modulo torsion.
"If" is elementary (logarithmic derivatives of units, and pull-backs of third-kind forms of constant
curves). "Only if" is Manin's theorem of the kernel. `MKICurve0` states it for curves whose
Jacobian has no constant part, read off the Gauss–Manin connection: if no second-kind class is flat
(apart from exact ones), every flat residue divisor has a principal positive multiple.

`MKICurve0` is an interface (a `Prop`); nothing here assumes it. RischTragerBronstein's
`Manin.MKT` (elliptic curves `y² = x³ + Ax + B` over `K(X)` with `d/dX` and non-constant `j`) is its
case `C = K`, one derivation, after two algebraic facts about RTB's `Manin.mu`: its Gauss–Manin
vector is that of the third-kind form with residues `R − O`, and for `β ≠ 0` the kernel of
`Manin.muP` is exactly the coboundaries.
-/

namespace VerifiedRisch.FlatResidue

variable {C K L : Type*} [Field C] [Field K] [Field L] [Algebra C K] [Algebra K L] [Algebra C L]
  [IsScalarTower C K L]

/-- A place of `L/K`: a valuation subring containing `K`, not all of `L`. -/
def IsPlace (v : ValuationSubring L) : Prop :=
  (∀ k : K, algebraMap K L k ∈ v) ∧ v ≠ ⊤

/-- `π` is a uniformizer at `v`: it lies in the maximal ideal and divides every element of it. -/
def IsUnif (v : ValuationSubring L) (π : L) : Prop :=
  π ≠ 0 ∧ v.valuation π < 1 ∧ ∀ x : L, v.valuation x < 1 → ∃ y ∈ v, x = π * y

/-- `u` has order `n` at `v`: `u = πⁿ w` with `π` a uniformizer and `w` a unit of `v`. -/
def OrdEq (v : ValuationSubring L) (u : L) (n : ℤ) : Prop :=
  ∃ π, IsUnif v π ∧ ∃ w : L, v.valuation w = 1 ∧ u = π ^ n * w

variable (C) in
/-- `g dX` has residue `r` at `v`, up to a relatively exact form. -/
def HasResidue (dX : Derivation K L L) (v : ValuationSubring L) (g : L) (r : C) : Prop :=
  ∃ π, IsUnif v π ∧ ∃ f : L,
    (g - dX f - algebraMap C L r * dX π / π) / dX π ∈ v

/-- `g dX` is relatively exact. -/
def RelExact (dX : Derivation K L L) (g : L) : Prop :=
  ∃ f : L, g = dX f

/-- The class of `g dX` is flat for the Gauss–Manin connection along every lift `δ i`. -/
def IsFlat {ι : Type*} (dX : Derivation K L L) (δ : ι → Derivation C L L) (g : L) : Prop :=
  ∀ i, RelExact dX (δ i g)

/-- The data of a curve over a function field, with a spanning family of lifted derivations. -/
structure CurveData (C K L : Type*) [Field C] [Field K] [Field L] [Algebra C K] [Algebra K L]
    [Algebra C L] [IsScalarTower C K L] where
  /-- The index type of the derivations of `K` over `C`. -/
  ι : Type*
  [fintype : Fintype ι]
  /-- A separating transcendental of `L/K`. -/
  X : L
  /-- Differentiation in `X`. -/
  dX : Derivation K L L
  dX_X : dX X = 1
  /-- Lifts of a spanning family of `Der_C(K)`, killing `X`. -/
  δ : ι → Derivation C L L
  δ_X : ∀ i, δ i X = 0
  δ_K : ∀ i (k : K), δ i (algebraMap K L k) ∈ Set.range (algebraMap K L)
  /-- The restrictions span `Der_C(K)` over `K`. -/
  spans : ∀ d : Derivation C K K, ∃ a : ι → K, ∀ k : K,
    algebraMap K L (d k) = ∑ i, algebraMap K L (a i) * δ i (algebraMap K L k)
  /-- `K` is finitely generated over `C`, and `C` is algebraically closed in `K`. -/
  fg_K : (⊤ : IntermediateField C K).FG
  closed_C : ∀ x : K, IsAlgebraic C x → x ∈ Set.range (algebraMap C K)
  /-- `L` is finitely generated over `K`, `X` is transcendental over `K`, `L/K(X)` is algebraic, and
  `K` is algebraically closed in `L`. -/
  fg_L : (⊤ : IntermediateField K L).FG
  X_transc : Transcendental K X
  alg_over_X : Algebra.IsAlgebraic (IntermediateField.adjoin K {X}) L
  closed_K : ∀ x : L, IsAlgebraic K x → x ∈ Set.range (algebraMap K L)

attribute [instance] CurveData.fintype

/-- No flat second-kind class except exact ones: the Jacobian has no constant part
(`W = 0` in the Gauss–Manin computation). -/
def NoFlatSecondKind (Z : CurveData C K L) : Prop :=
  ∀ g : L, IsFlat Z.dX Z.δ g → (∀ v : ValuationSubring L, IsPlace (K := K) v →
    HasResidue C Z.dX v g 0) → RelExact Z.dX g

/-- `D` is the residue divisor of a flat class. -/
def FlatResidueDivisor (Z : CurveData C K L) (D : ValuationSubring L →₀ ℤ) : Prop :=
  ∃ g : L, IsFlat Z.dX Z.δ g ∧
    ∀ v : ValuationSubring L, IsPlace (K := K) v → HasResidue C Z.dX v g (D v : C)

/-- Some positive multiple of `D` is the divisor of a function. -/
def MulPrincipal (D : ValuationSubring L →₀ ℤ) : Prop :=
  ∃ N : ℕ, 0 < N ∧ ∃ u : L, u ≠ 0 ∧
    ∀ v : ValuationSubring L, IsPlace (K := K) v → OrdEq v u (N * D v)

/-- **Manin's theorem of the kernel, trace-zero form, as an interface.** On a curve with no flat
second-kind class, every flat residue divisor supported on places has a principal positive
multiple. -/
def MKICurve0 [CharZero C] (Z : CurveData C K L) : Prop :=
  NoFlatSecondKind Z → ∀ D : ValuationSubring L →₀ ℤ,
    (∀ v ∈ D.support, IsPlace (K := K) v) → FlatResidueDivisor Z D → MulPrincipal (K := K) D

omit [Algebra C K] [IsScalarTower C K L] in
/-- **Logarithmic derivatives are flat**: when each lift commutes with `∂X`, the class of
`(∂X u / u) dX` is flat, with `δ i (∂X u / u) = ∂X (δ i u / u)`. -/
theorem isFlat_logDeriv {ι : Type*} (dX : Derivation K L L) (δ : ι → Derivation C L L)
    (hcomm : ∀ i (x : L), δ i (dX x) = dX (δ i x)) (u : L) :
    IsFlat dX δ (dX u / u) := by
  intro i
  refine ⟨δ i u / u, ?_⟩
  rw [Derivation.leibniz_div, Derivation.leibniz_div, hcomm]
  simp only [smul_eq_mul]
  ring

/-- **Rational vectors in a kernel over a field with a `ℚ`-basis.** A rational vector `q` is in the
kernel of `B` over `F` iff it is in the kernel of every `ℚ`-coordinate matrix of `B`. This turns the
`ℚ`-rational part of a residue space into linear algebra over `ℚ`. -/
theorem rat_mulVec_eq_zero_iff {F : Type*} [Field F] [CharZero F] {ι m n : Type*}
    [Fintype n] (b : Module.Basis ι ℚ F) (B : Matrix m n F) (q : n → ℚ) :
    B.mulVec (fun j ↦ (q j : F)) = 0 ↔
      ∀ k i, ∑ j, b.repr (B k j) i * q j = 0 := by
  have key : ∀ k, b.repr ((B.mulVec fun j ↦ (q j : F)) k) = ∑ j, q j • b.repr (B k j) := by
    intro k
    simp only [Matrix.mulVec, dotProduct, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [mul_comm, ← Rat.smul_def, map_smul]
  constructor
  · intro h k i
    have := congrArg (fun v ↦ b.repr (v k) i) h
    simp only [Pi.zero_apply, map_zero, Finsupp.coe_zero] at this
    rw [key, Finsupp.coe_finsetSum, Finset.sum_apply] at this
    simpa [mul_comm] using this
  · intro h
    funext k
    apply b.repr.injective
    rw [key, Pi.zero_apply, map_zero]
    ext i
    rw [Finsupp.coe_finsetSum, Finset.sum_apply]
    simpa [mul_comm] using h k i

end VerifiedRisch.FlatResidue
