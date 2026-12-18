import VerifiedRisch.R2InfVal
import VerifiedRisch.R2ConstField

/-!
# The ring at infinity and its residue algebra (W4, part 2)

`oInf K L`: the functions integral at infinity, a `K`-subalgebra of `L`. `RBar K L` is
`oInf / (1/t) oInf`.
-/

open Polynomial

set_option linter.unusedSectionVars false

namespace VerifiedRisch.R2

variable {K : Type*} [Field K] {L : Type*} [CommRing L] [Algebra K[X] L] [FaithfulSMul K[X] L]
  [NzUnit K L]
  [Algebra K L] [IsScalarTower K K[X] L]

lemma intInf_mul_intInf {x y : L} (hx : IntInf K L x) (hy : IntInf K L y) :
    IntInf K L (x * y) := by
  obtain ⟨s, hs, hx⟩ := hx
  obtain ⟨s', hs', hy⟩ := hy
  refine ⟨s * s', coeff_zero_mul_ne hs hs', ?_⟩
  have h1 : IsIntegral K[X] (toInf (zMap K L s * x)) := hx
  have h2 : IsIntegral K[X] (toInf (zMap K L s' * y)) := hy
  have e : toInf (zMap K L s * x) * toInf (zMap K L s' * y) =
      toInf (zMap K L (s * s') * (x * y)) := by
    show (zMap K L s * x) * (zMap K L s' * y) = zMap K L (s * s') * (x * y)
    rw [map_mul]; ring
  have h := h1.mul h2
  rw [e] at h
  exact h

variable (K L) in
/-- **The functions integral at infinity.** -/
def oInf : Subalgebra K L where
  carrier := {x | IntInf K L x}
  mul_mem' := intInf_mul_intInf
  one_mem' := intInf_of_isIntegral_K isIntegral_one
  add_mem' := intInf_add
  zero_mem' := intInf_zero
  algebraMap_mem' _ := intInf_of_isIntegral_K isIntegral_algebraMap

lemma mem_oInf {x : L} : x ∈ oInf K L ↔ IntInf K L x := Iff.rfl

lemma intInf_of_mem_infRing {f : L} (hf : f ∈ infRing K L) : IntInf K L f := by
  obtain ⟨a, b, hb, h⟩ := hf
  refine ⟨b, hb, ?_⟩
  rw [mul_comm, h]
  exact (isIntegral_algebraMap (R := K[X]) (A := AtInf L) (x := a) :
    IsIntegral K[X] (algebraMap K[X] (AtInf L) a))

variable (K L) in
/-- `1/t`, as an element of `oInf`. -/
noncomputable def zO : oInf K L := ⟨zMap K L X, intInf_of_mem_infRing (zMap_mem_infRing X)⟩

variable (K L) in
/-- **The residue algebra at infinity**, `O_∞ / (1/t) O_∞`. -/
abbrev RBar := oInf K L ⧸ Ideal.span {zO K L}

end VerifiedRisch.R2
