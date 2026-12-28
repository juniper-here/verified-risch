import VerifiedRisch.EllRelStep
import RischTragerBronstein.Mixed.KECodes

/-!
# Relations among points on an elliptic curve over `C(s₁, …, s_q)`, modulo the constants

`TF C q` is the computable field `C(s₁)(s₂)…(s_q)` (`RFC.RatFuncC` iterated over a computable field
`C` of characteristic `0`): any tower of exponentials and logarithms over `C(x)` is such a field once
its generators are read as independent transcendentals. `relTower q a b r p` decides the relations
among the points `p₁, …, pᵣ` of `y² = x³ + a x + b` over `TF C q`, **modulo the points that descend to
the constants**: at each level, if the curve (lifted to a polynomial model in the top variable) is not
constant up to scaling, the relations are the kernel of the exact Gram matrix; otherwise the points
descend to the level below; at the constants every combination counts.

**`relTower_spec`**: `m ∈ span (relTower q a b r p)` iff some positive multiple of `∑ mᵢ Pᵢ` lies in
`HTower q a b`, the subgroup of points that descend to `C` (`0` once a level is not constant up to
scaling). The torsion test is the case of one point.
-/

open Polynomial WeierstrassCurve WeierstrassCurve.Affine

namespace VerifiedRisch.EllRelTower

set_option linter.unusedSectionVars false

open FFHeight EllRelStep Curves.MT

variable (C : Type) [Field C] [DecidableEq C] [CharZero C]

/-- The fields `C(s₁)…(s_k)` with their structure. -/
@[reducible] def TB : ℕ → Σ T : Type, CompF T
  | 0 => ⟨C, ⟨inferInstance, inferInstance, inferInstance⟩⟩
  | k + 1 =>
    letI := (TB k).2.fld
    letI := (TB k).2.deq
    letI := (TB k).2.cz
    ⟨RFC.RatFuncC (TB k).1, ⟨inferInstance, inferInstance, inferInstance⟩⟩

/-- **The field of level `k`.** -/
abbrev TF (k : ℕ) : Type := (TB C k).1

instance TF.field (k : ℕ) : Field (TF C k) := (TB C k).2.fld
instance TF.deq (k : ℕ) : DecidableEq (TF C k) := (TB C k).2.deq
instance TF.cz (k : ℕ) : CharZero (TF C k) := (TB C k).2.cz

/-- Codes of level `k + 1` over level `k`. -/
def frT (k : ℕ) (z : TF C (k + 1)) : Fr (TF C k) := RFC.canon (K := TF C k) z

/-- The embedding of level `k + 1` in `(level k)(X)`. -/
noncomputable abbrev algT (k : ℕ) : Algebra (TF C (k + 1)) (RatFunc (TF C k)) :=
  (RFC.toRFHom (K := TF C k)).toAlgebra

lemma hfrT (k : ℕ) (z : TF C (k + 1)) :
    Fr.ok (frT C k z) ∧ Fr.val (frT C k z) = RFC.toRFHom (K := TF C k) z := by
  obtain ⟨h0, -, -, hv⟩ := RFC.canon_spec (K := TF C k) z
  exact ⟨h0, hv.symm⟩

/-- **The relation procedure on the tower.** -/
def relTower : (k : ℕ) → TF C k → TF C k → (r : ℕ) → (Fin r → Option (TF C k × TF C k)) →
    List (Fin r → ℚ)
  | 0 => relBase
  | k + 1 => relStep (frT C k) (relTower k)

/-- **The subgroup of points that descend to the constants** (`0` once a level is not constant up
to scaling). -/
noncomputable def HTower : (k : ℕ) → (a b : TF C k) → SubG a b
  | 0 => HBase
  | k + 1 =>
    letI := algT C k
    HStep (frT C k) (hfrT C k) (HTower k)

/-- **The relation procedure is correct at every level.** -/
theorem relTower_spec : ∀ k, RelSpec (relTower C k) (HTower C k)
  | 0 => relBase_spec
  | k + 1 => by
    let _ := algT C k
    exact relStep_spec (frT C k) (hfrT C k) (relTower C k) (HTower C k) (relTower_spec k)

end VerifiedRisch.EllRelTower
