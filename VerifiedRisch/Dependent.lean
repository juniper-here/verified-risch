import VerifiedRisch.KerGen
import VerifiedRisch.TowerCheck
import VerifiedRisch.Realize

/-!
# A logarithm or exponential that is not new

When `newLevelOk` refuses `log u` or `exp u`, the relation behind the refusal expresses it by the
level below:

* `logIn P u = some y`: `y′ = u′/u`, so `log u = y + c` with a constant `c`;
* `expIn P u = some (n, v)`: `v′ = n u′ v`, `n ≠ 0`, so `(exp u)ⁿ = c v` with a constant `c ≠ 0`.
  `n = 1` whenever `exp u` itself is in the field up to a constant (`expIn_ne_one`).

Both hold for the logarithm and exponential of every realization (`Realization.log_cases`,
`Realization.exp_cases`). So each `log u`, `u ≠ 0`, is a new level or is rewritten, and each
`exp u` is a new level, is rewritten (`n = 1`), or is a proper root of an element of the field.
-/

open Polynomial Differential

namespace VerifiedRisch

variable {α : Type*}

/-- An element with the derivative of `log u`. -/
def logIn (P : RischOps α) (u : α) : Option α :=
  match rdeSolve P P.O.zero (logCoef P.O u) with
  | some r => r
  | none => none

/-- A power `n ≠ 0` of `exp u` that is an element `v` of the field up to a constant, with `n = 1`
if possible. -/
def expIn (P : RischOps α) (u : α) : Option (ℤ × α) :=
  match kerGen P (P.O.neg (P.O.deriv u)) with
  | some v => some (1, v)
  | none => (P.logDerivRel (P.O.deriv u) []).map fun r ↦ (r.1, r.2.2)

variable {P : RischOps α} {K : Type} [Field K] [Differential K] [CharZero K]
  (R : RischField K P)

lemma logIn_some {u y : α} (h : logIn P u = some y) : (R.M.sem y)′ = logDeriv (R.M.sem u) := by
  unfold logIn at h
  split at h
  · rename_i r hr
    subst h
    have := rdeSolve_some R hr
    rwa [R.M.sem_zero, zero_mul, add_zero, sem_logCoef] at this
  · simp at h

omit [CharZero K] in
lemma logDeriv_eq_iff {y : K} (hy : y ≠ 0) (a : K) : logDeriv y = a ↔ y′ + -a * y = 0 := by
  rw [Differential.logDeriv, div_eq_iff hy, neg_mul, add_neg_eq_zero]

lemma expIn_some {u : α} {n : ℤ} {v : α} (h : expIn P u = some (n, v)) :
    n ≠ 0 ∧ R.M.sem v ≠ 0 ∧ logDeriv (R.M.sem v) = n * (R.M.sem u)′ := by
  have hker := kerGen_spec R (P.O.neg (P.O.deriv u))
  have hspec := R.logDerivRel_spec (P.O.deriv u) [] (by simp)
  unfold expIn at h
  split at h
  · rename_i w hw
    rw [hw, R.M.sem_neg, R.M.sem_deriv] at hker
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨one_ne_zero, hker.1, ?_⟩
    rw [Int.cast_one, one_mul, logDeriv_eq_iff hker.1]
    exact (hker.2 _).2 ⟨1, by simp, (one_mul _).symm⟩
  cases hl : P.logDerivRel (P.O.deriv u) [] with
  | none => simp [hl] at h
  | some r =>
    obtain ⟨n, cs, v⟩ := r
    simp only [hl, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp only [hl, Option.map_some, LogDerivRelSpec, IsLogDerivRel] at hspec
    obtain ⟨hn, hlen, hv, hrel⟩ := hspec
    obtain rfl : cs = [] := List.eq_nil_of_length_eq_zero (by simpa using hlen)
    simp only [List.map_nil, combo_nil_left, add_zero, R.M.sem_deriv] at hrel
    exact ⟨hn, hv, hrel.symm⟩

/-- An answer with `n ≠ 1` means that `exp u` itself is not in the field, up to a constant. -/
theorem expIn_ne_one {u : α} {n : ℤ} {v : α} (h : expIn P u = some (n, v)) (hn : n ≠ 1) {y : K}
    (hy : y ≠ 0) : logDeriv y ≠ (R.M.sem u)′ := by
  have hker := kerGen_spec R (P.O.neg (P.O.deriv u))
  unfold expIn at h
  split at h
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    exact absurd h.1.symm hn
  · rename_i hw
    rw [hw, R.M.sem_neg, R.M.sem_deriv] at hker
    exact fun hl ↦ hy (hker _ ((logDeriv_eq_iff hy _).1 hl))

include R in
/-- `log u` is a new level exactly when it is not in the field up to a constant. -/
theorem newLevelOk_log_iff_logIn {u : α} (hu : R.M.sem u ≠ 0) :
    newLevelOk P false u = true ↔ logIn P u = none := by
  rw [newLevelOk_log_iff R]
  refine ⟨fun h ↦ ?_, fun h ↦ ⟨hu, fun y ↦ ?_⟩⟩
  · cases hl : logIn P u with
    | none => rfl
    | some y => exact absurd (logIn_some R hl) (h.2 _)
  · have hr : rdeSolve P P.O.zero (logCoef P.O u) = some none := by
      unfold logIn at h
      split at h
      · rename_i hr; rw [hr, h]
      · rename_i hr; exact absurd hr (rdeSolve_ne_none P _ _)
    have := rdeSolve_none R hr y
    rwa [R.M.sem_zero, zero_mul, add_zero, sem_logCoef] at this

include R in
/-- `exp u` is a new level exactly when none of its powers is in the field up to a constant. -/
theorem newLevelOk_exp_iff_expIn (u : α) : newLevelOk P true u = true ↔ expIn P u = none := by
  constructor
  · intro h
    cases he : expIn P u with
    | none => rfl
    | some r =>
      obtain ⟨hn, hv, hl⟩ := expIn_some R (n := r.1) (v := r.2) he
      exact absurd hl ((newLevelOk_exp_iff R u).1 h _ _ hn hv)
  · intro h
    unfold expIn at h
    split at h
    · simp at h
    · simpa [newLevelOk] using h

section Real

universe v

variable {E : Type v} [Field E] [Differential E] {L : Level} (ρ : Realization L E) (u : L.α)

/-- **Every logarithm**: a new level, or an element of the field plus a constant. -/
theorem Realization.log_cases (hu : L.R.M.sem u ≠ 0) {τ : E}
    (hτ : τ′ = logDeriv (ρ.hom (L.R.M.sem u))) :
    match logIn L.P u with
    | none => newLevelOk L.P false u = true ∧ ρ.IsNew false u τ
    | some y => (τ - ρ.hom (L.R.M.sem y))′ = 0 := by
  cases h : logIn L.P u with
  | none => exact ⟨(newLevelOk_log_iff_logIn L.R hu).2 h, by simpa [Realization.IsNew] using hτ⟩
  | some y =>
    dsimp only
    rw [map_sub, ρ.deriv, logIn_some L.R h, hτ, Differential.logDeriv, Differential.logDeriv,
      map_div₀, ρ.deriv, sub_self]

/-- **Every exponential**: a new level, or a power of it is an element of the field times a
constant. -/
theorem Realization.exp_cases {τ : E} (h0 : τ ≠ 0) (hτ : τ′ = (ρ.hom (L.R.M.sem u))′ * τ) :
    match expIn L.P u with
    | none => newLevelOk L.P true u = true ∧ ρ.IsNew true u τ
    | some (n, v) => n ≠ 0 ∧ ∃ c : E, c ≠ 0 ∧ c′ = 0 ∧ τ ^ n = c * ρ.hom (L.R.M.sem v) := by
  cases h : expIn L.P u with
  | none =>
    exact ⟨(newLevelOk_exp_iff_expIn L.R _).2 h, by simpa [Realization.IsNew] using ⟨h0, hτ⟩⟩
  | some r =>
    obtain ⟨n, v⟩ := r
    obtain ⟨hn, hv, hl⟩ := expIn_some L.R h
    have hv' : ρ.hom (L.R.M.sem v) ≠ 0 := by simpa using hv
    refine ⟨hn, τ ^ n / ρ.hom (L.R.M.sem v), div_ne_zero (zpow_ne_zero _ h0) hv', ?_,
      (div_mul_cancel₀ _ hv').symm⟩
    have hd : logDeriv (τ ^ n / ρ.hom (L.R.M.sem v)) = 0 := by
      rw [logDeriv_div _ _ (zpow_ne_zero _ h0) hv', logDeriv_zpowZ]
      have h1 : logDeriv τ = ρ.hom (L.R.M.sem u)′ := by
        rw [Differential.logDeriv, hτ, mul_div_cancel_right₀ _ h0, ρ.deriv]
      have h2 : logDeriv (ρ.hom (L.R.M.sem v)) = ρ.hom (logDeriv (L.R.M.sem v)) := by
        rw [Differential.logDeriv, Differential.logDeriv, map_div₀, ρ.deriv]
      rw [h1, h2, hl, map_mul, map_intCast, sub_self]
    exact (logDeriv_eq_zero _).1 hd

end Real

end VerifiedRisch
