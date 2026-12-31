import VerifiedRisch.ExtLevel
import VerifiedRisch.NewConst

/-!
# Square roots

`irreducible_sqrt`, `noNewAlg_sqrt`: `K(√a)` is an extension of `K` without new constants when `a` is not a constant times a square.
`not_const_mul_sq`: an element of `K(t)` of odd degree is not.
-/

open Polynomial Differential

namespace VerifiedRisch

section Sqrt

variable {α K : Type} [Field K] [Differential K] {O : COps α} (M : CField α K O) (a : α)

/-- `Z² − a`. -/
def sqrtC (O : COps α) (a : α) : GPoly α := [O.neg a, O.zero, O.one]

lemma toPoly_sqrtC : GPoly.toPoly M (sqrtC O a) = X ^ 2 - C (M.sem a) := by
  simp [sqrtC, M.sem_neg, M.sem_one, M.sem_zero]
  ring

lemma monic_sqrt : (GPoly.toPoly M (sqrtC O a)).Monic := toPoly_sqrtC M a ▸ monic_X_pow_sub_C _ two_ne_zero

variable {M a} (h : ∀ c b : K, c′ = 0 → c * b ^ 2 ≠ M.sem a)
include h

lemma irreducible_sqrt : Irreducible (GPoly.toPoly M (sqrtC O a)) := by
  rw [toPoly_sqrtC]
  exact X_pow_sub_C_irreducible_of_prime Nat.prime_two fun b hb ↦ h 1 b (Derivation.map_one_eq_zero _) (by rw [one_mul, hb])

lemma noNewAlg_sqrt [CharZero K] [Fact (Irreducible (GPoly.toPoly M (sqrtC O a)))] [Fact (GPoly.toPoly M (sqrtC O a)).Monic] :
    NoNewAlg M (sqrtC O a) := by
  set F := GPoly.toPoly M (sqrtC O a) with hF
  have hFe : F = X ^ 2 - C (M.sem a) := toPoly_sqrtC M a
  have hd : F.natDegree = 2 := by rw [hFe, natDegree_X_pow_sub_C]
  intro x hx
  set y : AL M (sqrtC O a) := AdjoinRoot.root F with hy
  have hy2 : y ^ 2 = algebraMap K _ (M.sem a) := by
    have h1 : aeval y F = 0 := by rw [hy, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
    rw [hFe, map_sub, map_pow, aeval_X, aeval_C] at h1
    exact sub_eq_zero.1 h1
  -- `1` and `y` are independent
  have hli : ∀ u v : K, algebraMap K _ u + algebraMap K _ v * y = 0 → u = 0 ∧ v = 0 := fun u v h0 ↦ by
    have h1 := alg_min_poly M (sqrtC O a) (C v * X + C u) (by
      rw [← hF, hd]; exact lt_of_le_of_lt natDegree_linear_le one_lt_two) (by
      rw [← AdjoinRoot.aeval_eq]
      simpa [add_comm] using h0)
    exact ⟨by simpa using congrArg (coeff · 0) h1, by simpa using congrArg (coeff · 1) h1⟩
  obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective x
  obtain ⟨v, u, hvu⟩ := exists_eq_X_add_C_of_natDegree_le_one (p := p %ₘ F) (by
    have := natDegree_modByMonic_lt p (Fact.out : F.Monic) fun h1 ↦ by rw [h1, natDegree_one] at hd; omega
    omega)
  have hp : AdjoinRoot.mk F p = algebraMap K _ u + algebraMap K _ v * y := by
    rw [← AdjoinRoot.mk_eq_mk.2 (dvd_sub_comm.1 (by
      rw [show p - p %ₘ F = F * (p /ₘ F) by rw [← sub_eq_iff_eq_add'.2 (modByMonic_add_div p F).symm]]
      exact dvd_mul_right _ _) : F ∣ p %ₘ F - p), hvu, ← AdjoinRoot.aeval_eq, ← hy]
    simp [add_comm]
  rw [hp] at hx ⊢
  -- the coefficient of `y` in the derivative
  have hyd : 2 * y * y′ = algebraMap K _ (M.sem a)′ := by
    rw [← deriv_algebraMap, ← hy2, Derivation.leibniz_pow]; simp; ring
  have h1 : algebraMap K _ (2 * v′ * M.sem a + v * (M.sem a)′) + algebraMap K _ (2 * u′) * y = 0 := by
    rw [map_add, deriv_algebraMap, Derivation.leibniz, deriv_algebraMap, smul_eq_mul, smul_eq_mul] at hx
    simp only [map_add, map_mul, map_ofNat, ← hyd, ← hy2]
    linear_combination 2 * y * hx
  have h2 := (hli _ _ h1).1
  have hv : v = 0 := by
    by_contra hv
    refine h (v ^ 2 * M.sem a) v⁻¹ ?_ (by field_simp)
    rw [Derivation.leibniz, Derivation.leibniz_pow]
    simp only [smul_eq_mul, nsmul_eq_mul]
    push_cast
    linear_combination v * h2
  exact ⟨u, by rw [hv, map_zero, zero_mul, add_zero]⟩

end Sqrt

lemma not_const_mul_sq {K : Type*} [Field K] {x : RatFunc K} (hx : Odd x.intDegree) (c : K) (b : RatFunc K) : algebraMap K (RatFunc K) c * b ^ 2 ≠ x := by
  rintro rfl
  by_cases hc : c = 0
  · simp [hc] at hx
  by_cases hb : b = 0
  · simp [hb] at hx
  rw [RatFunc.algebraMap_eq_C, RatFunc.intDegree_mul (by simpa using hc) (pow_ne_zero _ hb), RatFunc.intDegree_C, pow_two, RatFunc.intDegree_mul hb hb, zero_add] at hx
  exact (Int.not_odd_iff_even.2 ⟨_, rfl⟩) hx

lemma not_const_mul_sq_ratFunc {K : Type*} [Field K] [Differential K] {W : K[X]} (hW : NoNewConst W) {x : RatFunc K} (hx : Odd x.intDegree) :
    letI := ratFuncOfDeriv W
    ∀ c b : RatFunc K, c′ = 0 → c * b ^ 2 ≠ x := by
  intro c b hc
  obtain ⟨c, rfl⟩ := hW c hc
  exact not_const_mul_sq hx c b

/-- The code of `t + c` has odd degree. -/
lemma odd_degree_linear {α K : Type*} [Field K] [Differential K] {O : COps α} (M : CField α K O) (c : α) :
    Odd (GFrac.sem M ([c, O.one], [O.one])).intDegree := by
  have h : GFrac.sem M ([c, O.one], [O.one]) = algebraMap K[X] (RatFunc K) (X + C (M.sem c)) := by
    simp [GFrac.sem, M.sem_one, add_comm]
  rw [h, RatFunc.intDegree_polynomial, natDegree_X_add_C]
  exact odd_one

/-- `v′ = q v` has no solution `v ≠ 0` in `K(x)`, `x′ = 1`, for a constant `q ≠ 0`. -/
lemma logDeriv_ne_const {K : Type*} [Field K] [Differential K] (hK : ∀ a : K, a′ = 0) {q : K} (hq : q ≠ 0) :
    letI := ratFuncOfDeriv (1 : K[X])
    ∀ v : RatFunc K, v ≠ 0 → Differential.logDeriv v ≠ algebraMap K (RatFunc K) q := by
  let _ := ratFuncOfDeriv (1 : K[X])
  intro v hv h
  have hD : ∀ p : K[X], (algebraMap K[X] (RatFunc K) p)′ = algebraMap K[X] (RatFunc K) (derivative p) := fun p ↦ by
    rw [ratFuncOfDeriv_algebraMap]
    congr 1
    rw [implicitDeriv, Derivation.add_apply, Derivation.smul_apply, one_smul]
    rw [show Differential.mapCoeffs p = 0 from Polynomial.ext fun i ↦ by rw [Differential.coeff_mapCoeffs, hK, coeff_zero], zero_add]
    rfl
  have hn : v.num ≠ 0 := RatFunc.num_ne_zero hv
  have hd := v.denom_ne_zero
  have hn' := RatFunc.algebraMap_ne_zero hn
  have hd' := RatFunc.algebraMap_ne_zero hd
  have h1 : derivative v.num * v.denom - v.num * derivative v.denom = C q * (v.num * v.denom) := by
    apply RatFunc.algebraMap_injective K
    rw [← RatFunc.num_div_denom v, Differential.logDeriv_div _ _ hn' hd', Differential.logDeriv, Differential.logDeriv, hD, hD,
      div_sub_div _ _ hn' hd', div_eq_iff (mul_ne_zero hn' hd')] at h
    simp only [map_sub, map_mul, RatFunc.algebraMap_C, ← RatFunc.algebraMap_eq_C]
    exact h
  have h2 : (derivative v.num * v.denom - v.num * derivative v.denom).degree < (v.num * v.denom).degree := by
    refine (degree_sub_le _ _).trans_lt (max_lt ?_ ?_)
    · rw [degree_mul, degree_mul]
      exact WithBot.add_lt_add_right (degree_ne_bot.2 hd) (degree_derivative_lt hn)
    · rw [degree_mul, degree_mul]
      exact WithBot.add_lt_add_left (degree_ne_bot.2 hn) (degree_derivative_lt hd)
  rw [h1, degree_C_mul hq] at h2
  exact lt_irrefl _ h2

/-- **`exp x` over an algebraic extension of `K(x)`** brings no new constants, `K` a field of constants. -/
lemma noNewConst_exp_x {K : Type} [Field K] [Differential K] [CharZero K] (hK : ∀ a : K, a′ = 0) {W : K[X]} (hW : W = 1) : letI := ratFuncOfDeriv W
    ∀ (L : Type) [Field L] [Differential L] [Algebra (RatFunc K) L] [DifferentialAlgebra (RatFunc K) L] [FiniteDimensional (RatFunc K) L],
      NoNewConst (C (1 : L) * X) := by
  subst hW
  let _ := ratFuncOfDeriv (1 : K[X])
  intro L _ _ _ _ _
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap (RatFunc K) L).injective
  refine noNewConst_exp_iff _ |>.2 fun m y hm hy h ↦ ?_
  have h1 := trace_logDeriv (K := RatFunc K) y hy
  rw [show y′ / y = algebraMap (RatFunc K) L (algebraMap K (RatFunc K) (m : K)) by simpa [Differential.logDeriv] using h, Algebra.trace_algebraMap] at h1
  refine logDeriv_ne_const hK (q := (Module.finrank (RatFunc K) L : K) * m)
    (mul_ne_zero (Nat.cast_ne_zero.2 Module.finrank_pos.ne') (Int.cast_ne_zero.2 hm)) _ (Algebra.norm_ne_zero_iff.2 hy) ?_
  rw [Differential.logDeriv, ← h1]
  simp

end VerifiedRisch
