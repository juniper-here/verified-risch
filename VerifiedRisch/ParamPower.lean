import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Inverse
import RischTragerBronstein.Differential.Constants

/-!
# Power series in a parameter over a differential field

`E` is a differential field of characteristic 0. `E⟦X⟧` has two derivations that commute: `Ser.D` acts on each coefficient, so that the parameter `X` is
a constant, and `Ser.T` is `d/dX`. A linear equation `T G = A G + B` has one solution for each constant coefficient (`Ser.solve`, `Ser.solve_unique`), and
this gives the exponential (`Ser.exists_exp`) and the logarithm (`Ser.exists_log`) of a series.
-/

open PowerSeries Differential Finset

noncomputable section

namespace VerifiedRisch.Ser

variable {E : Type*} [Field E] [Differential E]

/-- The derivation on each coefficient. -/
def D : E⟦X⟧ →+ E⟦X⟧ where
  toFun F := .mk fun n ↦ (coeff n F)′
  map_zero' := by ext n; simp
  map_add' F G := by ext n; simp

@[simp] theorem coeff_D (F : E⟦X⟧) (n : ℕ) : coeff n (D F) = (coeff n F)′ := coeff_mk n fun n ↦ (coeff n F)′

theorem D_mul (F G : E⟦X⟧) : D (F * G) = F * D G + G * D F := by
  ext n
  rw [coeff_D, map_add, mul_comm G, coeff_mul, coeff_mul, coeff_mul, map_sum, ← sum_add_distrib]
  refine sum_congr rfl fun p _ ↦ ?_
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, coeff_D, coeff_D]; ring

/-- `d/dX`. -/
abbrev T (F : E⟦X⟧) : E⟦X⟧ := PowerSeries.derivative F

omit [Differential E] in
theorem T_mul (F G : E⟦X⟧) : T (F * G) = F * T G + G * T F := by
  rw [T, Derivation.leibniz, smul_eq_mul, smul_eq_mul]

/-- The two derivations commute. -/
theorem T_D (F : E⟦X⟧) : T (D F) = D (T F) := by
  ext n
  rw [PowerSeries.coeff_derivative, coeff_D, coeff_D, PowerSeries.coeff_derivative, Derivation.leibniz, smul_eq_mul, smul_eq_mul,
    show ((n : E) + 1)′ = 0 by simp, mul_zero, zero_add, mul_comm]

section Solve

variable [CharZero E]

/-- The coefficients of the solution of `T G = A G + B`. -/
def solveCoeff (A B : E⟦X⟧) (g : E) : ℕ → E
  | 0 => g
  | n + 1 => ((∑ i : Fin (n + 1), coeff (n - i) A * solveCoeff A B g i) + coeff n B) / (n + 1)

/-- The solution of `T G = A G + B` with the constant coefficient `g`. -/
def solve (A B : E⟦X⟧) (g : E) : E⟦X⟧ := .mk (solveCoeff A B g)

omit [Differential E] [CharZero E] in
theorem solve_zero (A B : E⟦X⟧) (g : E) : constantCoeff (solve A B g) = g := by
  rw [← coeff_zero_eq_constantCoeff_apply, solve, coeff_mk, solveCoeff]

omit [Differential E] in
theorem solve_eq (A B : E⟦X⟧) (g : E) : T (solve A B g) = A * solve A B g + B := by
  ext n
  rw [PowerSeries.coeff_derivative, map_add, coeff_mul, solve, coeff_mk, solveCoeff, div_mul_cancel₀ _ (Nat.cast_add_one_ne_zero n)]
  congr 1
  rw [Fin.sum_univ_eq_sum_range (fun i ↦ coeff (n - i) A * solveCoeff A B g i), ← Finset.Nat.sum_antidiagonal_swap,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp

omit [Differential E] in
/-- A series with `T G = A G` and the constant coefficient `0` is `0`. -/
theorem eq_zero_of_T {A G : E⟦X⟧} (h : T G = A * G) (h0 : constantCoeff G = 0) : G = 0 := by
  ext n
  rw [map_zero]
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | n
    · rwa [coeff_zero_eq_constantCoeff_apply]
    have h1 := congrArg (coeff n) h
    rw [PowerSeries.coeff_derivative, coeff_mul, sum_eq_zero fun p hp ↦ by
      rw [ih p.2 (by have := Finset.mem_antidiagonal.1 hp; omega), mul_zero]] at h1
    exact (mul_eq_zero.1 h1).resolve_right (Nat.cast_add_one_ne_zero n)

/-- **The exponential of a series**: for `g′ = u₀′ g` there is a series `G` over `g` with `G′ = U′ G` in both derivations. -/
theorem exists_exp (U : E⟦X⟧) {g : E} (hg : g′ = (constantCoeff U)′ * g) :
    ∃ G : E⟦X⟧, constantCoeff G = g ∧ D G = D U * G ∧ T G = T U * G := by
  have h1 := solve_eq (T U) 0 g
  rw [add_zero] at h1
  refine ⟨_, solve_zero (T U) 0 g, ?_, h1⟩
  generalize hG : solve (T U) 0 g = G at h1
  have h0 : constantCoeff G = g := hG ▸ solve_zero _ _ _
  refine sub_eq_zero.1 (eq_zero_of_T (A := T U) ?_ ?_)
  · rw [T, map_sub, ← T, ← T, T_D, h1, D_mul, T_mul, T_D, h1]; ring
  · rw [map_sub, map_mul, ← coeff_zero_eq_constantCoeff_apply, coeff_D, ← coeff_zero_eq_constantCoeff_apply (D U), coeff_D,
      coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply, h0, hg, sub_self]

/-- **The logarithm of a series**: for `g′ = u₀′ / u₀` there is a series `G` over `g` with `U G′ = U′` in both derivations. -/
theorem exists_log {U : E⟦X⟧} (hU : constantCoeff U ≠ 0) {g : E} (hg : g′ = logDeriv (constantCoeff U)) :
    ∃ G : E⟦X⟧, constantCoeff G = g ∧ U * D G = D U ∧ U * T G = T U := by
  have hi : U * U⁻¹ = 1 := PowerSeries.mul_inv_cancel U hU
  have h1 := solve_eq 0 (T U * U⁻¹) g
  rw [zero_mul, zero_add] at h1
  refine ⟨_, solve_zero 0 (T U * U⁻¹) g, ?_, by rw [h1, mul_left_comm, hi, mul_one]⟩
  generalize hG : solve 0 (T U * U⁻¹) g = G at h1
  have h0 : constantCoeff G = g := hG ▸ solve_zero _ _ _
  replace h1 : U * T G = T U := by rw [h1, mul_left_comm, hi, mul_one]
  refine sub_eq_zero.1 (eq_zero_of_T (A := T U * U⁻¹) ?_ ?_)
  · have h2 := congrArg D h1
    rw [D_mul] at h2
    rw [T, map_sub, ← T, ← T, T_mul, T_D, T_D, ← h2, ← h1]
    linear_combination (T G * D U - T G * U * D G) * hi
  · rw [map_sub, map_mul, ← coeff_zero_eq_constantCoeff_apply (D G), coeff_D, ← coeff_zero_eq_constantCoeff_apply (D U), coeff_D,
      coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply, h0, hg, logDeriv, mul_div_cancel₀ _ hU, sub_self]

omit [Differential E] in
/-- **The roots of a series**, each over a root of the constant coefficient. -/
theorem exists_root {U : E⟦X⟧} {n : ℕ} (hn : n ≠ 0) (hU : constantCoeff U ≠ 0) {g : E} (hg : g ^ n = constantCoeff U) :
    ∃ G : E⟦X⟧, constantCoeff G = g ∧ G ^ n = U := by
  have hi : U * U⁻¹ = 1 := PowerSeries.mul_inv_cancel U hU
  have hn' : (C (n : E) : E⟦X⟧) * C (n : E)⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ (Nat.cast_ne_zero.2 hn), map_one]
  have h1 := solve_eq (C (n : E)⁻¹ * (T U * U⁻¹)) 0 g
  rw [add_zero] at h1
  refine ⟨_, solve_zero (C (n : E)⁻¹ * (T U * U⁻¹)) 0 g, ?_⟩
  generalize hG : solve (C (n : E)⁻¹ * (T U * U⁻¹)) 0 g = G at h1
  have h0 : constantCoeff G = g := hG ▸ solve_zero _ _ _
  refine sub_eq_zero.1 (eq_zero_of_T (A := T U * U⁻¹) ?_ (by rw [map_sub, map_pow, h0, hg, sub_self]))
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  have h2 : T (G ^ (m + 1)) = C ((m + 1 : ℕ) : E) * G ^ m * T G := by
    rw [T, Derivation.leibniz_pow, Nat.add_sub_cancel, smul_eq_mul, nsmul_eq_mul, map_natCast]; ring
  rw [T, map_sub, ← T, ← T, Nat.succ_eq_add_one, h2, h1]
  linear_combination (G ^ (m + 1) * T U * U⁻¹) * hn' + T U * hi

end Solve

end VerifiedRisch.Ser
