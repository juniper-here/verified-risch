import VerifiedRisch.R2DerivSpan
import VerifiedRisch.R2Decide
import VerifiedRisch.ParLevel

/-!
# Integrands with unknown constants on a curve over a level

`curvePe` follows `decideL` with several integrands `gⱼ` at once: `derivSpan` on the traceless parts of the `gⱼ` and of the
logarithmic derivatives of the covering logarithms, then the level below (`peF`) on what is left of their traces.
-/

open Polynomial Differential

set_option linter.unusedSectionVars false

namespace VerifiedRisch.R2

section Away

variable {R A : Type*} [CommRing R] [CommRing A] (φ : R →+* A) (e : R)


lemma awayInt_zero : AwayInt φ e (0 : A) := ⟨0, by simpa using φ.isIntegralElem_zero⟩

lemma AwayInt.add {x y : A} (hx : AwayInt φ e x) (hy : AwayInt φ e y) : AwayInt φ e (x + y) := by
  obtain ⟨N, hN⟩ := hx
  obtain ⟨M, hM⟩ := hy
  have hp : ∀ M, φ.IsIntegralElem (φ e ^ M) := fun M ↦ by rw [← map_pow]; exact φ.isIntegralElem_map
  refine ⟨N + M, ?_⟩
  have h1 : φ e ^ (N + M) * x = φ e ^ M * (φ e ^ N * x) := by ring
  have h2 : φ e ^ (N + M) * y = φ e ^ N * (φ e ^ M * y) := by ring
  rw [mul_add, h1, h2]
  exact RingHom.IsIntegralElem.add φ (RingHom.IsIntegralElem.mul φ ((hp M)) hN)
    (RingHom.IsIntegralElem.mul φ ((hp N)) hM)

lemma AwayInt.mul_map {x : A} (hx : AwayInt φ e x) (c : R) : AwayInt φ e (φ c * x) := by
  obtain ⟨N, hN⟩ := hx
  refine ⟨N, ?_⟩
  rw [show φ e ^ N * (φ c * x) = φ c * (φ e ^ N * x) by ring]
  exact RingHom.IsIntegralElem.mul φ φ.isIntegralElem_map hN

lemma awayInt_sum (n : ℕ) (c : ℕ → R) (g : ℕ → A) (hg : ∀ j < n, AwayInt φ e (g j)) :
    AwayInt φ e (∑ j ∈ Finset.range n, φ (c j) * g j) := by
  induction n with
  | zero => simpa using awayInt_zero φ e
  | succ n ih =>
    rw [Finset.sum_range_succ]
    exact AwayInt.add φ e (ih fun j hj ↦ hg j (by omega)) (AwayInt.mul_map φ e (hg n (by omega)) _)

end Away


section Core

variable {K : Type} [Field K] [Differential K] [CharZero K] {F L : Type} [Field F] [Differential F]
  [CharZero F] [Field L] [Differential L] [Algebra F L] [DifferentialAlgebra F L]
  [FiniteDimensional F L]

omit [Differential F] [Differential L] [CharZero F] [DifferentialAlgebra F L] in
lemma ntr_alg_mul (a : F) (y : L) : ntr F (algebraMap F L a * y) = a * ntr F y := by
  rw [ntr, ntr, ← Algebra.smul_def, map_smul, smul_eq_mul]; ring

omit [Differential F] [Differential L] [CharZero F] [DifferentialAlgebra F L] in
lemma ntr_add (x y : L) : ntr F (x + y) = ntr F x + ntr F y := by
  rw [ntr, ntr, ntr, map_add, mul_add]

omit [Differential F] [Differential L] [CharZero F] [DifferentialAlgebra F L] in
lemma ntr_sum {ι : Type*} (s : Finset ι) (f : ι → L) :
    ntr F (∑ i ∈ s, f i) = ∑ i ∈ s, ntr F (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ntr]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ntr_add, ih]

omit [Differential F] [Differential L] [CharZero F] [DifferentialAlgebra F L] in
lemma ntr_neg (x : L) : ntr F (-x) = -ntr F x := by rw [ntr, ntr, map_neg, mul_neg]

end Core

section Split

variable {K : Type} [Field K] [Differential K] [CharZero K] {F L : Type} [Field F] [Differential F]
  [CharZero F] [Field L] [Differential L] [Algebra F L] [DifferentialAlgebra F L]
  [FiniteDimensional F L] [Algebra K[X] L] [FaithfulSMul K[X] L] [Algebra K L]
  [IsScalarTower K K[X] L] [Algebra K[X] F] [IsFractionRing K[X] F] [IsScalarTower K[X] F L]

/-- **An integrand `Σ xⱼ gⱼ` with constant `xⱼ` is elementary** exactly when, for some constants `cᵢ`, its traceless part is a
derivative plus `Σ cᵢ` times the traceless logarithmic derivatives of the covering logarithms, and what is left of the traces is
elementary below. -/
theorem elem_split (w : K[X])
    (hD : ∀ p : K[X], (algebraMap K[X] L p)′ = algebraMap K[X] L (implicitDeriv w p))
    (hconst : ∀ a : F, a′ = 0 → ∃ c : K, a = algebraMap K[X] F (C c))
    (hcF : ∀ c : K, c′ = 0 → (algebraMap K[X] F (C c))′ = 0)
    (hcl : ∀ x : L, IsIntegral K x → ∃ c : K, x = algebraMap K[X] L (C c))
    {e : K[X]} (he : e ≠ 0) (hnorm : ∀ p : K[X], Irreducible p → ¬ p ∣ e → ¬ p ∣ implicitDeriv w p)
    {r : ℕ} {us : ℕ → L} (hus : LogCover K e r us) (n : ℕ) (g : ℕ → L)
    (hg : ∀ j < n, AwayInt (algebraMap K[X] L) e (g j)) (x : ℕ → K) (hx : ∀ j < n, (x j)′ = 0) :
    HasElementaryIntegral (∑ j ∈ Finset.range n, algebraMap K[X] L (C (x j)) * g j) ↔
      ∃ c : ℕ → K, (∀ i < r, (c i)′ = 0) ∧
        (∃ Z : L, Z′ = ∑ j ∈ Finset.range n, algebraMap K[X] L (C (x j)) * traceless F (g j) -
          ∑ i ∈ Finset.range r, algebraMap K[X] L (C (c i)) *
            traceless F (Differential.logDeriv (us i))) ∧
        HasElementaryIntegral (∑ j ∈ Finset.range n, algebraMap K[X] F (C (x j)) * ntr F (g j) -
          ∑ i ∈ Finset.range r, algebraMap K[X] F (C (c i)) *
            ntr F (Differential.logDeriv (us i))) := by
  have hAF : ∀ c : K, algebraMap K[X] L (C c) = algebraMap F L (algebraMap K[X] F (C c)) :=
    fun c ↦ IsScalarTower.algebraMap_apply _ _ _ _
  set f : L := ∑ j ∈ Finset.range n, algebraMap K[X] L (C (x j)) * g j with hf
  have htl : traceless F f = ∑ j ∈ Finset.range n, algebraMap K[X] L (C (x j)) *
      traceless F (g j) := by
    rw [hf, traceless_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [hAF, traceless_mul]
  have hnt : ntr F f = ∑ j ∈ Finset.range n, algebraMap K[X] F (C (x j)) * ntr F (g j) := by
    rw [hf, ntr_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [hAF, ntr_alg_mul]
  have hus0 : ∀ i < r, us i ≠ 0 := hus.1
  constructor
  · intro hel
    have haway : AwayInt (algebraMap K[X] L) e f := awayInt_sum _ e n _ g hg
    obtain ⟨Z, c, hc, hZ⟩ := exists_primitive (F := F) w hD hconst hcl he hnorm hus haway hel
    refine ⟨c, hc, ⟨Z, ?_⟩, ?_⟩
    · rw [← htl, hZ]; ring
    · have := hasElementaryIntegral_rest hel r (fun i ↦ algebraMap K[X] F (C (c i))) us
        (fun i hi ↦ hcF _ (hc i hi)) hus0
      rwa [hnt] at this
  · rintro ⟨c, hc, ⟨Z, hZ⟩, hrest⟩
    have hcL : ∀ i < r, (algebraMap K[X] L (C (c i)))′ = 0 := fun i hi ↦ by
      rw [hD, implicitDeriv_C, hc i hi, C_0, map_zero]
    have key : f = Z′ + ∑ i ∈ Finset.range r, algebraMap K[X] L (C (c i)) *
          Differential.logDeriv (us i) +
        algebraMap F L (ntr F f - ∑ i ∈ Finset.range r, algebraMap K[X] F (C (c i)) *
          ntr F (Differential.logDeriv (us i))) := by
      have e1 : f = traceless F f + algebraMap F L (ntr F f) := by rw [traceless_eq]; ring
      have e2 : traceless F f = Z′ + ∑ i ∈ Finset.range r, algebraMap K[X] L (C (c i)) *
          traceless F (Differential.logDeriv (us i)) := by rw [htl, hZ]; ring
      rw [map_sub, map_sum]
      simp only [map_mul, ← hAF]
      conv_lhs => rw [e1, e2]
      simp only [traceless_eq, mul_sub, Finset.sum_sub_distrib]
      ring
    have : CharZero L := charZero_of_injective_algebraMap (algebraMap F L).injective
    rw [key]
    refine ((hasElementaryIntegral_of_deriv Z).add (HasElementaryIntegral.sum _ _ fun i hi ↦ ?_)).add
      (by rw [hnt]; exact hrest.over_ext L)
    have hi' := Finset.mem_range.1 hi
    exact (hasElementaryIntegral_logDeriv (hus0 i hi')).const_mul _ (hcL i hi')

end Split

end VerifiedRisch.R2
