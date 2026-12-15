import VerifiedRisch.Tower
import VerifiedRisch.NewConst
import VerifiedRisch.IntTotal

/-!
# Checking a new tower level (step 1.7, D4)

`newLevelOk P exp u` decides, with the procedures of the level below, whether adjoining
`t = log u` (`exp = false`) or `t = exp u` gives a genuine new level, that is one that adds no
new constants (and, for a logarithm, `u ≠ 0`):

* `log u`: `u ≠ 0` and `y′ = u′/u` has no solution in `K` (a Risch equation, `rdeSolve`);
* `exp u`: no `n u′` with `n ≠ 0` is a logarithmic derivative in `K` (`logDerivRel` with no
  `wᵢ`).

`newLevelOk_iff`: the check is exact. `Level.ext?` adjoins the level when the check passes,
so a tower is now built from codes alone; `Level.ext?_eq_none_log` and
`Level.ext?_eq_none_exp` say exactly when it refuses. A refused `log u` is `c` plus a constant
for some `c` in the field; a refused `exp u` has a power that is an element of the field times a
constant. Rewriting the input in those cases is not done here.
-/

open Polynomial Differential

namespace VerifiedRisch

variable {α : Type*}

/-- **Is `t = log u` or `t = exp u` a genuine new level?** -/
def newLevelOk (P : RischOps α) (exp : Bool) (u : α) : Bool :=
  if exp then (P.logDerivRel (P.O.deriv u) []).isNone
  else !P.O.isZero u && (match rdeSolve P P.O.zero (logCoef P.O u) with
    | some none => true
    | _ => false)

variable {P : RischOps α} {K : Type} [Field K] [Differential K] [CharZero K]
  (R : RischField K P)

lemma toPoly_ktW_log (u : α) :
    GPoly.toPoly R.M (ktW P.O false (ktEta P.O false u)) = C (logDeriv (R.M.sem u)) := by
  simp [ktW, ktEta, sem_logCoef]

lemma toPoly_ktW_exp' (u : α) :
    GPoly.toPoly R.M (ktW P.O true (ktEta P.O true u)) = C (R.M.sem u)′ * X := by
  simp only [ktW, ktEta, ↓reduceIte, GPoly.toPoly_cons, GPoly.toPoly_nil, R.M.sem_zero,
    R.M.sem_deriv, C_0, mul_zero, add_zero, zero_add]
  ring

/-- The log check: `u ≠ 0` and `u′/u` is not a derivative. -/
theorem newLevelOk_log_iff (u : α) :
    newLevelOk P false u = true ↔ R.M.sem u ≠ 0 ∧ ∀ y : K, y′ ≠ logDeriv (R.M.sem u) := by
  have hz : P.O.isZero u = false ↔ R.M.sem u ≠ 0 := by
    rw [Ne, ← R.M.isZero_iff, Bool.not_eq_true]
  have hrde : (match rdeSolve P P.O.zero (logCoef P.O u) with
      | some none => true | _ => false) = true ↔ ∀ y : K, y′ ≠ logDeriv (R.M.sem u) := by
    constructor
    · intro h y
      split at h
      · rename_i hr
        have := rdeSolve_none R hr y
        rwa [R.M.sem_zero, zero_mul, add_zero, sem_logCoef] at this
      · simp at h
    · intro h
      have hne := rdeSolve_ne_none P P.O.zero (logCoef P.O u)
      split
      · rfl
      · rename_i hr
        exfalso
        cases hx : rdeSolve P P.O.zero (logCoef P.O u) with
        | none => exact hne hx
        | some r =>
          cases r with
          | none => exact hr hx
          | some y =>
            have := rdeSolve_some R hx
            rw [R.M.sem_zero, zero_mul, add_zero, sem_logCoef] at this
            exact h _ this
  simp only [newLevelOk, Bool.false_eq_true, ite_false, Bool.and_eq_true, Bool.not_eq_true']
  rw [hz, hrde]

/-- The exp check: no `n u′`, `n ≠ 0`, is a logarithmic derivative. -/
theorem newLevelOk_exp_iff (u : α) :
    newLevelOk P true u = true ↔
      ∀ (m : ℤ) (y : K), m ≠ 0 → y ≠ 0 → logDeriv y ≠ m * (R.M.sem u)′ := by
  have hspec := R.logDerivRel_spec (P.O.deriv u) [] (by simp)
  simp only [newLevelOk, ite_true, Option.isNone_iff_eq_none]
  cases hl : P.logDerivRel (P.O.deriv u) [] with
  | none =>
    simp only [hl, Option.map_none, LogDerivRelSpec, true_iff] at hspec ⊢
    intro m y hm hy hld
    refine hspec m [] y ⟨hm, rfl, hy, ?_⟩
    simp [hld, R.M.sem_deriv]
  | some r =>
    obtain ⟨n, cs, v⟩ := r
    simp only [hl, Option.map_some, LogDerivRelSpec, IsLogDerivRel] at hspec
    obtain ⟨hn, hlen, hv, hrel⟩ := hspec
    obtain rfl : cs = [] := List.eq_nil_of_length_eq_zero (by simpa using hlen)
    simp only [reduceCtorEq, false_iff, not_forall, not_not]
    refine ⟨n, R.M.sem v, hn, hv, ?_⟩
    simp only [List.map_nil, combo_nil_left, add_zero, R.M.sem_deriv] at hrel
    exact hrel.symm

/-- **The check is exact**: it passes iff `Level.ext`'s hypotheses hold. -/
theorem newLevelOk_iff (exp : Bool) (u : α) :
    newLevelOk P exp u = true ↔ (exp = false → R.M.sem u ≠ 0) ∧
      NoNewConst (GPoly.toPoly R.M (ktW P.O exp (ktEta P.O exp u))) := by
  cases exp
  · rw [newLevelOk_log_iff R, toPoly_ktW_log R, noNewConst_prim_iff]
    simp
  · rw [newLevelOk_exp_iff R, toPoly_ktW_exp' R, noNewConst_exp_iff]
    simp

/-- **A checked tower step**: adjoin `t = log u` or `t = exp u` when it is a genuine level. -/
noncomputable def Level.ext? (L : Level) (exp : Bool) (u : L.α) : Option Level :=
  if h : newLevelOk L.P exp u = true then
    some (L.ext exp u ((newLevelOk_iff L.R exp u).1 h).1 ((newLevelOk_iff L.R exp u).1 h).2)
  else none

/-- `log u` is refused exactly when `u = 0` or `log u` is an element of the field plus a
constant (`y′ = u′/u` for some `y`). -/
theorem Level.ext?_eq_none_log (L : Level) (u : L.α) :
    L.ext? false u = none ↔ L.R.M.sem u = 0 ∨ ∃ y : L.K, y′ = logDeriv (L.R.M.sem u) := by
  unfold Level.ext?
  rw [dite_eq_right_iff]
  constructor
  · intro h
    by_contra hc
    push Not at hc
    exact absurd (h ((newLevelOk_log_iff L.R u).2 hc)) (by simp)
  · intro h hok
    obtain ⟨hu, hy⟩ := (newLevelOk_log_iff L.R u).1 hok
    rcases h with h | ⟨y, h⟩
    · exact absurd h hu
    · exact absurd h (hy y)

/-- `exp u` is refused exactly when some `n u′` with `n ≠ 0` is a logarithmic derivative
(`(exp u)ⁿ / y` is then a constant). -/
theorem Level.ext?_eq_none_exp (L : Level) (u : L.α) :
    L.ext? true u = none ↔
      ∃ (m : ℤ) (y : L.K), m ≠ 0 ∧ y ≠ 0 ∧ logDeriv y = m * (L.R.M.sem u)′ := by
  unfold Level.ext?
  rw [dite_eq_right_iff]
  constructor
  · intro h
    by_contra hc
    push Not at hc
    exact absurd (h ((newLevelOk_exp_iff L.R u).2 fun m y hm hy ↦ hc m y hm hy)) (by simp)
  · rintro ⟨m, y, hm, hy, hl⟩ hok
    exact absurd hl ((newLevelOk_exp_iff L.R u).1 hok m y hm hy)

/-- A level made by `Level.ext?` is the one made by `Level.ext`. -/
theorem Level.ext?_isSome (L : Level) (exp : Bool) (u : L.α) :
    (L.ext? exp u).isSome = newLevelOk L.P exp u := by
  unfold Level.ext?
  split_ifs with h <;> simp_all

end VerifiedRisch
