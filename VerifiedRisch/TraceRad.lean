import VerifiedRisch.TraceNil
import VerifiedRisch.Round2Crit
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.RingTheory.Nilpotent.Lemmas
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Trace.Defs
import Mathlib.Algebra.CharP.Algebra

/-!
# The radical is the kernel of the trace form (milestone 2, step 4d)

* `pow_eq_zero_of_trace_pow`: over a reduced `ℚ`-algebra, an `n × n` matrix whose positive
  powers all have trace zero has `Mⁿ = 0` (each residue field has characteristic zero,
  `isNilpotent_of_trace_pow`).
* **`mem_rad_iff_trace`**: for a ring `O` with a finite basis over `A` and `p ∈ A` with `A/(p)`
  reduced and a `ℚ`-algebra (`p` squarefree in `K[t]`, `K ⊇ ℚ`), `x` is in the radical of `pO`
  if and only if `Tr(x y) ∈ (p)` for every `y ∈ O`. This makes the radical computable: a kernel
  of the trace form modulo `p`.
-/

open Polynomial Matrix

namespace VerifiedRisch.TraceRad

variable {n : ℕ}

/-- Over a field of characteristic zero. -/
lemma pow_eq_zero_field {F : Type*} [Field F] [CharZero F] (M : Matrix (Fin n) (Fin n) F)
    (h : ∀ k, 1 ≤ k → (M ^ k).trace = 0) : M ^ n = 0 := by
  have hf : IsNilpotent (Matrix.toLinAlgEquiv' M) := by
    refine TraceNil.isNilpotent_of_trace_pow _ fun k hk ↦ ?_
    rw [← map_pow, LinearMap.trace_eq_matrix_trace F (Pi.basisFun F (Fin n)),
      LinearMap.toMatrix_eq_toMatrix', show toLinAlgEquiv' (M ^ k) = toLin' (M ^ k) from rfl,
      LinearMap.toMatrix'_toLin']
    exact h k hk
  have hM : IsNilpotent M := by
    obtain ⟨k, hk⟩ := hf
    exact ⟨k, Matrix.toLinAlgEquiv'.injective (by rw [map_pow, hk, map_zero])⟩
  have hc' : M.charpoly = X ^ n := by
    have := (Matrix.isNilpotent_charpoly_sub_pow_of_isNilpotent hM).eq_zero
    rwa [sub_eq_zero, Fintype.card_fin] at this
  have := Matrix.aeval_self_charpoly M
  rwa [hc', map_pow, aeval_X] at this

/-- The trace commutes with mapping the entries. -/
lemma trace_map_ringHom {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (M : Matrix (Fin n) (Fin n) R) : (M.map φ).trace = φ M.trace := by
  simp [Matrix.trace, map_sum]

lemma map_pow_ringHom {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (M : Matrix (Fin n) (Fin n) R) (k : ℕ) : (M ^ k).map φ = (M.map φ) ^ k := by
  rw [← RingHom.mapMatrix_apply, map_pow, RingHom.mapMatrix_apply]

/-- **Over a reduced `ℚ`-algebra**, positive powers with trace zero give `Mⁿ = 0`. -/
lemma pow_eq_zero_reduced {R : Type*} [CommRing R] [IsReduced R] [Algebra ℚ R]
    (M : Matrix (Fin n) (Fin n) R) (h : ∀ k, 1 ≤ k → (M ^ k).trace = 0) : M ^ n = 0 := by
  ext i j
  rw [Matrix.zero_apply]
  have hmem : (M ^ n) i j ∈ nilradical R := by
    rw [nilradical_eq_sInf, Submodule.mem_sInf]
    intro P hP
    have : Ideal.IsPrime P := hP
    let φ : R →+* FractionRing (R ⧸ P) :=
      (algebraMap (R ⧸ P) (FractionRing (R ⧸ P))).comp (Ideal.Quotient.mk P)
    have hφ : ∀ r, φ r = 0 → r ∈ P := by
      intro r hr
      have := IsFractionRing.injective (R ⧸ P) (FractionRing (R ⧸ P))
        (show algebraMap _ _ (Ideal.Quotient.mk P r) = algebraMap _ _ 0 by rw [map_zero]; exact hr)
      exact Ideal.Quotient.eq_zero_iff_mem.1 this
    have : CharZero (FractionRing (R ⧸ P)) :=
      charZero_of_injective_ringHom (f := φ.comp (algebraMap ℚ R)) (RingHom.injective _)
    have hk : ∀ k, 1 ≤ k → ((M.map φ) ^ k).trace = 0 := by
      intro k hk
      rw [← map_pow_ringHom, trace_map_ringHom, h k hk, map_zero]
    have h2 := congrFun (congrFun (pow_eq_zero_field (M.map φ) hk) i) j
    rw [← map_pow_ringHom] at h2
    exact hφ _ h2
  rw [nilradical_eq_zero] at hmem
  exact hmem

variable {A O : Type*} [CommRing A] [CommRing O] [Algebra A O]

/-- **The radical of `p O` is the kernel of the trace form modulo `p`.** -/
theorem mem_rad_iff_trace (b : Module.Basis (Fin n) A O) (p : A)
    [IsReduced (A ⧸ Ideal.span {p})] [Algebra ℚ (A ⧸ Ideal.span {p})] (x : O) :
    x ∈ (Ideal.span {algebraMap A O p}).radical ↔
      ∀ y, Algebra.trace A O (x * y) ∈ Ideal.span {p} := by
  set q := Ideal.Quotient.mk (Ideal.span {p})
  set Mb := Algebra.leftMulMatrix b
  have hq : q p = 0 := Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span rfl)
  constructor
  · rintro ⟨N, hN⟩ y
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 hN
    rw [Algebra.trace_eq_matrix_trace b, ← Ideal.Quotient.eq_zero_iff_mem, ← trace_map_ringHom]
    apply IsReduced.eq_zero
    apply Matrix.isNilpotent_trace_of_isNilpotent
    refine ⟨N, ?_⟩
    rw [← map_pow_ringHom, ← map_pow, mul_pow, ← hc,
      show c * algebraMap A O p * y ^ N = algebraMap A O p * (c * y ^ N) by ring, map_mul,
      AlgHom.commutes]
    ext i j
    simp [Matrix.algebraMap_eq_diagonal, Matrix.diagonal_mul]
  · intro h
    have hQ : ((Mb x).map q) ^ n = 0 := by
      refine pow_eq_zero_reduced _ fun k hk ↦ ?_
      obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' hk
      rw [← map_pow_ringHom, trace_map_ringHom, ← map_pow, ← Algebra.trace_eq_matrix_trace b,
        pow_succ', Ideal.Quotient.eq_zero_iff_mem]
      exact h _
    refine ⟨n, ?_⟩
    rw [← b.sum_repr (x ^ n)]
    refine Ideal.sum_mem _ fun i _ ↦ ?_
    have hc : b.repr (x ^ n) i ∈ Ideal.span {p} := by
      rw [← mul_one (x ^ n), ← Algebra.leftMulMatrix_mulVec_repr b, Matrix.mulVec, dotProduct]
      refine Ideal.sum_mem _ fun j _ ↦ Ideal.mul_mem_right _ _ ?_
      rw [← Ideal.Quotient.eq_zero_iff_mem]
      have := congrFun (congrFun hQ i) j
      rw [← map_pow_ringHom, ← map_pow Mb] at this
      simpa [Matrix.map_apply] using this
    obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.1 hc
    rw [← ha, mul_comm, mul_smul, Algebra.smul_def p]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)

end VerifiedRisch.TraceRad
