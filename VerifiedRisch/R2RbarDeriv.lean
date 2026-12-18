import VerifiedRisch.R2RbarVal
import VerifiedRisch.R2InfMBound
import VerifiedRisch.R2RbarBasis
import VerifiedRisch.R2RedBounds
import VerifiedRisch.R2RedProj
import VerifiedRisch.R2ElDeriv

/-!
# The derivation on `R̄` (W4, part 6)

For `t′ = w` with `deg w ≤ 1`, `O_∞` is stable under the derivation (`intInf_deriv`), and so is
`(1/t) O_∞`, because `(1/t)′ = −(w/t)(1/t)` with `w/t` integral at infinity. So the derivation
induces `rbarDeriv` on `R̄`.
-/

open Polynomial Differential

set_option linter.unusedSectionVars false

namespace VerifiedRisch.R2

variable {K : Type*} [Field K] [Differential K] [CharZero K]
  {F : Type*} [Field F] [Algebra K[X] F] [FaithfulSMul K[X] F] [IsFractionRing K[X] F]
  {L : Type*} [CommRing L] [IsReduced L] [IsArtinianRing L] [Differential L] [Algebra K[X] L]
  [FaithfulSMul K[X] L] [NzUnit K L] [Algebra F L]
  [IsScalarTower K[X] F L] [FiniteDimensional F L] [Algebra.IsSeparable F L]
  [Algebra K L] [IsScalarTower K K[X] L]
  (w : K[X]) (hD : ∀ p : K[X], (algebraMap K[X] L p)′ = algebraMap K[X] L (implicitDeriv w p))
  (hw : w.natDegree ≤ 1)

include hD in
lemma tE_deriv : (tE K L)′ = algebraMap K[X] L w := by
  rw [tE, hD, implicitDeriv_X]

include hD hw in
/-- `(1/t)′ = −(w/t)(1/t)`. -/
lemma zO_deriv : ((zO K L : oInf K L) : L)′ =
    -(algebraMap K[X] L w * Ring.inverse (tE K L)) * (zO K L : L) := by
  have h1 : ((zO K L : oInf K L) : L) = Ring.inverse (tE K L) := zMap_X
  rw [h1, deriv_ringInverse tE_isUnit, tE_deriv w hD]
  ring

omit [Differential K] [CharZero K] [Differential L] [IsReduced L] [IsArtinianRing L]
  [FiniteDimensional F L] [Algebra.IsSeparable F L] in
/-- Elements of `F` integral at infinity are integral at infinity in `L`. -/
lemma intInf_algebraMap_of_mem_infRing {y : F} (hy : y ∈ infRing K F) :
    IntInf K L (algebraMap F L y) := by
  obtain ⟨a, b, hb, h⟩ := hy
  have hz : ∀ p : K[X], algebraMap F L (zMap K F p) = zMap K L p := fun p ↦
    zMap_map (algebraMap F L) (fun q ↦ (IsScalarTower.algebraMap_apply K[X] F L q).symm)
      tE_isUnit p
  refine ⟨b, hb, ?_⟩
  rw [mul_comm, ← hz, ← map_mul, h, hz]
  exact (isIntegral_algebraMap (R := K[X]) (A := AtInf L) (x := a) :
    IsIntegral K[X] (algebraMap K[X] (AtInf L) a))

variable (F) in
include F hD hw in
lemma wOverT_mem : algebraMap K[X] L w * Ring.inverse (tE K L) ∈ oInf K L := by
  have h1 := (poly_mul_mem_infRing_iff (E := F) w 1).2 (Or.inr (by exact_mod_cast hw))
  have h2 := intInf_algebraMap_of_mem_infRing (K := K) (L := L) h1
  have e : algebraMap K[X] L w * Ring.inverse (tE K L) =
      algebraMap F L (algebraMap K[X] F w * tE K F ^ (-1 : ℤ)) := by
    rw [map_mul, zpow_neg_one, tE_inv_tower, ← IsScalarTower.algebraMap_apply K[X] F L]
  rw [e]
  exact h2

variable (F) in
/-- The derivation on `O_∞`. -/
noncomputable def oDeriv : oInf K L →+ oInf K L where
  toFun x := ⟨(x : L)′, intInf_deriv_red F w hD hw x.2⟩
  map_zero' := Subtype.ext (by simp)
  map_add' x y := Subtype.ext (by simp)

variable (F) in
include hD hw in
lemma oDeriv_zO_mul (q : oInf K L) :
    oDeriv F w hD hw (q * zO K L) ∈ Ideal.span {zO K L} := by
  rw [Ideal.mem_span_singleton']
  refine ⟨⟨(q : L)′ - q * (algebraMap K[X] L w * Ring.inverse (tE K L)),
    sub_mem (intInf_deriv_red F w hD hw q.2) (mul_mem q.2 (wOverT_mem F w hD hw))⟩, Subtype.ext ?_⟩
  show ((q : L)′ - q * (algebraMap K[X] L w * Ring.inverse (tE K L))) * (zO K L : L) =
    ((q : L) * (zO K L : L))′
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, zO_deriv w hD hw]
  ring

variable (F) in
include hD hw in
lemma oDeriv_congr {a b : oInf K L}
    (h : Ideal.Quotient.mk (Ideal.span {zO K L}) a = Ideal.Quotient.mk (Ideal.span {zO K L}) b) :
    Ideal.Quotient.mk (Ideal.span {zO K L}) (oDeriv F w hD hw a) =
      Ideal.Quotient.mk (Ideal.span {zO K L}) (oDeriv F w hD hw b) := by
  rw [Ideal.Quotient.eq] at h ⊢
  rw [← map_sub]
  obtain ⟨q, hq⟩ := Ideal.mem_span_singleton'.1 h
  rw [← hq]
  exact oDeriv_zO_mul F w hD hw q

variable (F) in
/-- **The derivation of `R̄`**, induced by that of `O_∞`. -/
noncomputable def rbarDeriv : RBar K L → RBar K L := fun r ↦
  Ideal.Quotient.mk _ (oDeriv F w hD hw (Classical.choose (Ideal.Quotient.mk_surjective r)))

variable (F) in
include hD hw in
lemma rbarDeriv_mk (x : oInf K L) :
    rbarDeriv F w hD hw (Ideal.Quotient.mk _ x) = Ideal.Quotient.mk _ (oDeriv F w hD hw x) :=
  oDeriv_congr F w hD hw (Classical.choose_spec (Ideal.Quotient.mk_surjective
    (Ideal.Quotient.mk (Ideal.span {zO K L}) x)))

variable (F) in
include hD hw in
lemma rbarDeriv_add (x y : RBar K L) :
    rbarDeriv F w hD hw (x + y) = rbarDeriv F w hD hw x + rbarDeriv F w hD hw y := by
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
  rw [← map_add, rbarDeriv_mk F w hD hw, rbarDeriv_mk F w hD hw, rbarDeriv_mk F w hD hw,
    ← map_add, map_add]

variable (F) in
include hD hw in
/-- **Leibniz** on `R̄`. -/
lemma rbarDeriv_mul (x y : RBar K L) :
    rbarDeriv F w hD hw (x * y) = rbarDeriv F w hD hw x * y + x * rbarDeriv F w hD hw y := by
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
  rw [← map_mul, rbarDeriv_mk F w hD hw, rbarDeriv_mk F w hD hw, rbarDeriv_mk F w hD hw,
    ← map_mul, ← map_mul, ← map_add]
  congr 1
  refine Subtype.ext ?_
  show ((a : L) * b)′ = (a : L)′ * b + a * (b : L)′
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]; ring

include hD in
lemma deriv_algebraMap_K (a : K) : (algebraMap K L a)′ = algebraMap K L a′ := by
  have := hD (C a)
  rwa [algebraMap_C, implicitDeriv_C, algebraMap_C] at this

variable (F) in
include hD hw in
/-- **The derivation is a derivation over `K`'s**: `δ(a x) = a′ x + a δ x`. -/
lemma rbarDeriv_smul (a : K) (x : RBar K L) :
    rbarDeriv F w hD hw (a • x) = a′ • x + a • rbarDeriv F w hD hw x := by
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x
  have h1 : ∀ (c : K) (y : oInf K L), c • Ideal.Quotient.mk (Ideal.span {zO K L}) y =
      Ideal.Quotient.mk (Ideal.span {zO K L}) (c • y) := fun c y ↦ by
    rw [← Ideal.Quotient.mkₐ_eq_mk K, map_smul]
  rw [h1 a b, rbarDeriv_mk F w hD hw, rbarDeriv_mk F w hD hw, h1 a′ b, h1 a (oDeriv F w hD hw b),
    ← map_add]
  congr 1
  refine Subtype.ext ?_
  show (a • (b : L))′ = a′ • (b : L) + a • (b : L)′
  simp only [Algebra.smul_def, Derivation.leibniz, deriv_algebraMap_K w hD,
    Algebra.algebraMap_self, RingHom.id_apply]
  ring

end VerifiedRisch.R2
