import VerifiedRisch.R2Ord0
import VerifiedRisch.R2SqfPart
import Mathlib.RingTheory.Discriminant
import VerifiedRisch.R2Det

/-!
# Round 2: traces and discriminants over the fraction field (milestone 2, step 4)

For an order `Ō ⊆ L` with an `A`-basis `b` whose image is an `F`-basis of `L` (`F` a field
between `A` and `L`), traces and the discriminant over `F` are the images of those over `A`
(`trace_coe`, `discr_coe`). `disc_eq`: the code's `disc` is Mathlib's discriminant of the basis
`1, θ, …, θ^(n-1)` of `K[t][θ]`.
-/

open Polynomial

set_option linter.unusedSectionVars false

namespace VerifiedRisch.R2

section General

variable {A F L : Type*} [CommRing A] [Field F] [Field L] [Algebra A F] [Algebra A L]
  [Algebra F L] [IsScalarTower A F L]
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Ob : Subalgebra A L} (b : Module.Basis ι A Ob)
  (B : Module.Basis ι F L) (hB : ∀ i, B i = (b i : L))
include hB

lemma repr_coe (x : Ob) (i : ι) : B.repr (x : L) i = algebraMap A F (b.repr x i) := by
  have hx : (x : L) = ∑ j, algebraMap A F (b.repr x j) • B j := by
    conv_lhs => rw [← b.sum_repr x]
    simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul, hB, algebraMap_smul]
  rw [hx, B.repr_sum_self]

lemma trace_coe (x : Ob) : Algebra.trace F L x = algebraMap A F (Algebra.trace A Ob x) := by
  rw [Algebra.trace_eq_matrix_trace B, Algebra.trace_eq_matrix_trace b,
    AddMonoidHom.map_trace (algebraMap A F)]
  congr 1
  ext i j
  rw [Matrix.map_apply, Algebra.leftMulMatrix_eq_repr_mul, Algebra.leftMulMatrix_eq_repr_mul,
    hB, ← repr_coe b B hB, Subalgebra.coe_mul]

lemma discr_coe : Algebra.discr F B = algebraMap A F (Algebra.discr A b) := by
  rw [Algebra.discr_def, Algebra.discr_def, RingHom.map_det]
  congr 1
  ext i j
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Algebra.traceMatrix_apply,
    Algebra.traceForm_apply, hB, ← Subalgebra.coe_mul, trace_coe b B hB]

end General

open GPoly Ech Round2

variable {α K : Type*} [Field K] [Differential K] {O : COps α} {M : CField α K O}
variable {L : Type*} [Field L] [Algebra K[X] L] [NoZeroSMulDivisors K[X] L] {θ : L} {k : ℕ}
variable {fs : Row α} (S : Setup M θ k fs)

/-- The basis `1, θ, …, θ^(n-1)` of `K[t][θ]`. -/
noncomputable def pbasis : Module.Basis (Fin (k + 1)) K[X] (Algebra.adjoin K[X] {θ}) :=
  obasis S good_ord0 _ (inv_ord0 S).span

lemma pbasis_apply (i : Fin (k + 1)) : (pbasis S i : L) = θ ^ (i : ℕ) := by
  rw [pbasis, obasis_apply, wv_ord0 i.2]

/-- **The code's discriminant** is the discriminant of `1, θ, …, θ^(n-1)`. -/
theorem disc_eq : toPoly M (disc O (k + 1) fs) = Algebra.discr K[X] (pbasis S) := by
  rw [disc, toPoly_detL, Algebra.discr_def]
  congr 1
  ext i j
  rw [Algebra.traceMatrix_apply, Algebra.traceForm_apply, pbasis, ← traceM_spec]
  rfl

end VerifiedRisch.R2
