import VerifiedRisch.NormMono
import VerifiedRisch.StepNonElem
import VerifiedRisch.StepComplete
import VerifiedRisch.ExpShape

/-!
# Integration over `C(x)`, the base level

`K(x)` with `x′ = 1`, over a field of constants `K` (every `a : K` has `a′ = 0`). This level is
not covered by `ktOps`: `x` is a primitive but not the logarithm of anything in `K`, so the last
step of `primIntegrate` (integrate a constant in `K`) does not apply. Here it is replaced by the
term-wise antiderivative of a polynomial with constant coefficients.

`xIntegrate`:
1. step 1.5 (`normalPart`, with `η = 1`): `f = g′ + (log part)′ + q(x)`, or "not elementary";
2. `∫ q = Σ qᵢ xⁱ⁺¹ / (i + 1)` (`polyInt`).

`xIntegrate_spec`: every answer is correct. `xIntegrate_ne_none`: it always answers.
-/

universe u

open Polynomial Differential

namespace VerifiedRisch

variable {α : Type*}

/-- `x′ = 1`, as a code. -/
def xW (O : COps α) : GPoly α := [O.one]

/-- `Σ qᵢ xⁱ / (n + i + 1)`, the coefficients of the antiderivative from degree `n` on. -/
def polyIntAux (O : COps α) : ℕ → GPoly α → GPoly α
  | _, [] => []
  | n, a :: p => O.mul a (O.inv (O.natCast (n + 1))) :: polyIntAux O (n + 1) p

/-- The antiderivative of a polynomial with constant coefficients. -/
def polyInt (O : COps α) (q : GPoly α) : GPoly α := O.zero :: polyIntAux O 0 q

/-- **Integration over `K(x)`**, `K` a field of constants. -/
def xIntegrate (O : COps α) (f : GFrac α) : Option (IntResult (GFrac α)) :=
  if GPoly.isZero O f.2 then some (.elem (O.nmonomial (xW O)).zero []) else
  match normalPart O (xW O) f.1 f.2 (liftC O O.one) with
  | none => none
  | some none => some .nonElem
  | some (some (g, logs, q)) => some (.elem ((O.nmonomial (xW O)).add g (polyInt O q, [O.one])) logs)

variable {O : COps α} {K : Type u} [Field K] [Differential K] (M : CField α K O)

lemma toPoly_xW : GPoly.toPoly M (xW O) = 1 := by simp [xW, M.sem_one]

lemma toPoly_xW' : GPoly.toPoly M (xW O) = C (1 : K) + C 0 * X := by
  rw [toPoly_xW, C_1, C_0, zero_mul, add_zero]

variable [CharZero K]

lemma derivative_polyIntAux (n : ℕ) (p : GPoly α) :
    derivative (X ^ (n + 1) * GPoly.toPoly M (polyIntAux O n p)) = X ^ n * GPoly.toPoly M p := by
  induction p generalizing n with
  | nil => simp [polyIntAux]
  | cons a p ih =>
    simp only [polyIntAux, GPoly.toPoly_cons, M.sem_mul, M.sem_inv, M.sem_natCast]
    rw [show X ^ (n + 1) * (C (M.sem a * ((n + 1 : ℕ) : K)⁻¹) +
        X * GPoly.toPoly M (polyIntAux O (n + 1) p)) = C (M.sem a * ((n + 1 : ℕ) : K)⁻¹) *
        X ^ (n + 1) + X ^ (n + 1 + 1) * GPoly.toPoly M (polyIntAux O (n + 1) p) by ring,
      derivative_add, ih, derivative_C_mul_X_pow, Nat.add_sub_cancel]
    have hn : ((n + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.2 n.succ_ne_zero
    rw [inv_mul_cancel_right₀ hn]
    ring

lemma derivative_polyInt (q : GPoly α) :
    derivative (GPoly.toPoly M (polyInt O q)) = GPoly.toPoly M q := by
  have h := derivative_polyIntAux M 0 q
  simp only [zero_add, pow_one, pow_zero, one_mul] at h
  simpa [polyInt, M.sem_zero] using h

/-- Over a field of constants, `(∫ q)′ = q` in `K(x)`. -/
lemma polyInt_deriv (hK : ∀ a : K, a′ = 0) (q : GPoly α) :
    letI := ratFuncOfDeriv (GPoly.toPoly M (xW O))
    (algebraMap K[X] (RatFunc K) (GPoly.toPoly M (polyInt O q)))′ =
      algebraMap K[X] (RatFunc K) (GPoly.toPoly M q) := by
  rw [ratFuncOfDeriv_algebraMap, toPoly_xW, implicitDeriv_one_of_trivial hK, derivative_polyInt]

/-- `K(x)` has no new constants. -/
lemma xConst (hK : ∀ a : K, a′ = 0) :
    letI := ratFuncOfDeriv (GPoly.toPoly M (xW O))
    ∀ a : RatFunc K, a′ = 0 → a ∈ Set.range (algebraMap K (RatFunc K)) := by
  rw [toPoly_xW]
  exact fun a ↦ (ratFunc_constants hK a).1

include M in
/-- **`xIntegrate` always answers.** -/
theorem xIntegrate_ne_none (hK : ∀ a : K, a′ = 0) (f : GFrac α) : xIntegrate O f ≠ none := by
  obtain ⟨A, D⟩ := f
  unfold xIntegrate
  split_ifs with hD0
  · simp
  have hD : GPoly.toPoly M D ≠ 0 := fun h ↦ hD0 ((GPoly.isZero_iff M D).2 h)
  have hn := normalPart_ne_none M (xW O) A D (liftC O O.one) 1
    (by rw [toPoly_xW, C_1]) (xConst M hK) hD
  split
  · exact absurd ‹_› hn
  · simp
  · simp

/-- **Correctness of `xIntegrate`.** -/
theorem xIntegrate_spec (hK : ∀ a : K, a′ = 0) (f : GFrac α) {r : IntResult (GFrac α)}
    (h : xIntegrate O f = some r) :
    letI := ratFuncOfDeriv (GPoly.toPoly M (xW O))
    IntSpec (GFrac.sem M) (GPoly.toPoly (CField.nmonomial M (xW O))) (GFrac.sem M f) r := by
  let _ := ratFuncOfDeriv (GPoly.toPoly M (xW O))
  have _ := differentialAlgebra_ratFuncOfDeriv (GPoly.toPoly M (xW O))
  obtain ⟨A, D⟩ := f
  unfold xIntegrate at h
  split_ifs at h with hD0
  · simp only [Option.some.injEq] at h
    subst h
    have hD : GPoly.toPoly M D = 0 := (GPoly.isZero_iff M D).1 hD0
    simp only [IntSpec, List.map_nil, holds_nil_iff]
    simp [GFrac.sem, hD, COps.nmonomial, COps.monomial]
  split at h
  · simp at h
  · rename_i hnp
    simp only [Option.some.injEq] at h
    subst h
    exact normalPart_nonElem M _ A D _ 1 (by rw [toPoly_xW, C_1]) (xConst M hK) hnp
  rename_i g logs q hnp
  simp only [Option.some.injEq] at h
  subst h
  simp only [IntSpec]
  have hθ : logDeriv (GFrac.sem M (liftC O O.one)) = algebraMap K (RatFunc K) 0 := by
    rw [sem_liftC, M.sem_one, map_one, logDeriv_one, map_zero]
  have H1 := normalPart_sound M _ A D (liftC O O.one) 1 0 (toPoly_xW' M) hθ hnp
  have H2 := holds_deriv (algebraMap K[X] (RatFunc K) (GPoly.toPoly M (polyInt O q)))
  have H := holds_add H1 H2
  have hadd : ∀ a b, GFrac.sem M ((O.nmonomial (xW O)).add a b) = GFrac.sem M a + GFrac.sem M b :=
    (CField.nmonomial M (xW O)).sem_add
  convert H using 1
  · rw [polyInt_deriv M hK]; ring
  · rw [hadd]
    simp [GFrac.sem, M.sem_one]
  · simp

end VerifiedRisch
