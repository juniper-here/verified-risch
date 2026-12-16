import VerifiedRisch.TraceRad
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Trace
import Mathlib.RingTheory.Norm.Basic

/-!
# Traces and norms over `K[X]`, reduced mod `X`

For a `K[X]`-algebra `B` with a basis, the constant coefficients of traces and norms are traces
and determinants of the reduced multiplication matrices (`coeff_trace`, `coeff_norm`). So a
nilpotent element mod `X` has trace in `(X)`, a unit mod `X` has norm prime to `X`, and an
idempotent mod `X` that is not `0` mod `X` has trace `≡ d` with `d` a positive integer.
-/

open Polynomial

set_option linter.unusedSectionVars false

namespace VerifiedRisch.R2

variable {K : Type*} [Field K] {B : Type*} [CommRing B] [Algebra K[X] B] {n : ℕ}
  (b : Module.Basis (Fin n) K[X] B)

local notation "aX" => algebraMap K[X] B X

/-- Multiplication matrices, reduced mod `X`. -/
noncomputable def redMat : B →+* Matrix (Fin n) (Fin n) K :=
  (constantCoeff (R := K)).mapMatrix.comp (Algebra.leftMulMatrix b).toRingHom

lemma redMat_apply (x : B) : redMat b x = (Algebra.leftMulMatrix b x).map constantCoeff := rfl

lemma redMat_X_mul (y : B) : redMat b (aX * y) = 0 := by
  rw [map_mul, redMat_apply b aX, AlgHom.commutes, Matrix.algebraMap_eq_diagonal,
    Matrix.diagonal_map (map_zero _)]
  simp

lemma coeff_trace (x : B) : (Algebra.trace K[X] B x).coeff 0 = (redMat b x).trace := by
  rw [Algebra.trace_eq_matrix_trace b, redMat_apply, TraceRad.trace_map_ringHom,
    constantCoeff_apply]

lemma coeff_norm (x : B) : (Algebra.norm K[X] x).coeff 0 = (redMat b x).det := by
  rw [Algebra.norm_eq_matrix_det b, redMat_apply, ← constantCoeff_apply, RingHom.map_det]
  rfl

include b in
/-- **Nilpotent mod `X` gives trace in `(X)`.** -/
lemma coeff_trace_of_pow (x y : B) (N : ℕ) (h : x ^ N = aX * y) :
    (Algebra.trace K[X] B x).coeff 0 = 0 := by
  rw [coeff_trace]
  have hn : IsNilpotent (redMat b x) := ⟨N, by rw [← map_pow, h, redMat_X_mul]⟩
  exact (Matrix.isNilpotent_trace_of_isNilpotent hn).eq_zero

include b in
/-- **A unit mod `X` has norm prime to `X`.** -/
lemma coeff_norm_ne_zero (U V W : B) (h : U * V = 1 + aX * W) :
    (Algebra.norm K[X] U).coeff 0 ≠ 0 := by
  rw [coeff_norm]
  have : redMat b U * redMat b V = 1 := by rw [← map_mul, h, map_add, redMat_X_mul, map_one,
    add_zero]
  intro h0
  have := congrArg Matrix.det this
  rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at this
  exact zero_ne_one this

include b in
/-- **An idempotent mod `X` has an integer trace mod `X`**, positive unless it is `0` mod `X`. -/
lemma coeff_trace_idem [CharZero K] (E W : B) (h : E * E = E + aX * W) (hE : redMat b E ≠ 0) :
    ∃ d : ℕ, 0 < d ∧ (Algebra.trace K[X] B E).coeff 0 = d := by
  rw [coeff_trace]
  set M := redMat b E
  have hM : M * M = M := by rw [← map_mul, h, map_add, redMat_X_mul, add_zero]
  have hid : IsIdempotentElem (Matrix.toLin' M) := by
    unfold IsIdempotentElem
    rw [Module.End.mul_eq_comp, ← Matrix.toLin'_mul, hM]
  refine ⟨Module.finrank K (LinearMap.range (Matrix.toLin' M)), ?_, ?_⟩
  · rw [Nat.pos_iff_ne_zero]
    intro h0
    have htr : LinearMap.trace K _ (Matrix.toLin' M) = 0 := by
      rw [(LinearMap.IsIdempotentElem.isProj_range _ hid).trace, h0, Nat.cast_zero]
    exact hE (Matrix.toLin'.injective (by
      rw [(LinearMap.IsIdempotentElem.trace_eq_zero_iff hid).1 htr, map_zero]))
  · rw [← Matrix.trace_toLin'_eq, (LinearMap.IsIdempotentElem.isProj_range _ hid).trace]

/-- **Zero mod `X`**: if the reduced matrix of `x` is `0`, then `x ∈ X B`. -/
lemma exists_X_mul_of_redMat (x : B) (h : redMat b x = 0) : ∃ y, x = aX * y := by
  have hq : ∀ i j, X ∣ Algebra.leftMulMatrix b x i j := fun i j ↦ by
    rw [X_dvd_iff]
    have := congrFun (congrFun h i) j
    rwa [redMat_apply, Matrix.map_apply, constantCoeff_apply] at this
  choose q hq using hq
  have hxb : ∀ j, x * b j = aX * ∑ i, q i j • b i := fun j ↦ by
    conv_lhs => rw [← b.sum_repr (x * b j)]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Algebra.leftMulMatrix_eq_repr_mul, hq, Algebra.smul_def, Algebra.smul_def, map_mul]
    ring
  refine ⟨∑ j, b.repr 1 j • ∑ i, q i j • b i, ?_⟩
  conv_lhs => rw [← mul_one x, ← b.sum_repr 1, Finset.mul_sum]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [mul_smul_comm, hxb, mul_smul_comm]

end VerifiedRisch.R2
