import VerifiedRisch.XField
import VerifiedRisch.Base
import VerifiedRisch.HoldsElem

/-!
# Exp/log towers over `ℚ(x)`: the complete decision (step 1.8)

A `Level` is a differential field `K` (characteristic zero, all constants rational) with
executable procedures `P` and the proofs `R` that they meet the interface. Levels are built
from the base `ℚ(x)` (`Level.base`) by adjoining `t = log u` or `t = exp u` (`Level.ext`) under
two conditions:

* `K(t)` has no new constants (`t` is a monomial of a reduced tower);
* at a logarithmic level, `u ≠ 0`.

DESIGN D7's third condition, that `t`'s own `η` is in `K`'s class, always holds (`ktEta_ok`), and
the constants stay rational (`ratc`, carried from level to level).

`Level.decide`: on every level, `integrate` decides elementary integrability, with an
antiderivative when there is one. `integrate` is an ordinary total Lean function (no `partial`,
no fuel), so it halts in finite time on every input, and it never gives up.
-/

open Polynomial Differential

namespace VerifiedRisch

/-- A level of a tower: a field with correct procedures, all of whose constants are rational. -/
structure Level where
  α : Type
  K : Type
  [field : Field K]
  [diff : Differential K]
  [char : CharZero K]
  P : RischOps α
  R : RischField K P
  ratc : ∀ c : K, c′ = 0 → ∃ q : ℚ, c = q

attribute [instance] Level.field Level.diff Level.char

/-- **The complete decision on a level.** `integrate f` returns an elementary antiderivative
(`elem g logs`: `f = g′ + Σ` log terms) if and only if `f` has one, and `nonElem` otherwise. -/
theorem Level.decide (L : Level) (f : L.α) :
    IntSpec L.R.M.sem (GPoly.toPoly L.R.M) (L.R.M.sem f) (L.P.integrate f) :=
  L.R.integrate_spec f

/-- An `elem` answer is an elementary antiderivative, and `nonElem` means there is none. -/
theorem Level.decide_iff (L : Level) (f : L.α) :
    HasElementaryIntegral (L.R.M.sem f) ↔ L.P.integrate f ≠ .nonElem := by
  have h := L.decide f
  constructor
  · intro he hn
    rw [hn] at h
    exact h he
  · intro hn
    cases hr : L.P.integrate f with
    | nonElem => exact absurd hr hn
    | elem g logs =>
      rw [hr] at h
      exact hasElementaryIntegral_of_holds h

/-- The base level `ℚ(x)`, `x′ = 1`. -/
noncomputable def Level.base : Level where
  α := GFrac ℚ
  K := RatFunc ℚ
  diff := ratFuncOfDeriv (GPoly.toPoly ratRischField.M (xW ratOps.O))
  P := xOps ratOps
  R := xField ratRischField rat_deriv (fun c _ ↦ ⟨c, rfl⟩) trivial
  ratc c hc := by
    obtain ⟨q, rfl⟩ := xConst ratRischField.M rat_deriv c hc
    exact ⟨q, eq_ratCast _ q⟩

/-- `t`'s own `η` (`u′/u`, or `u′`) is always in `K`'s class: it is a log derivative or a
derivative. -/
lemma ktEta_ok {α : Type*} {P : RischOps α} {K : Type} [Field K] [Differential K] [CharZero K]
    (R : RischField K P) (exp : Bool) (u : α) : R.ldrOk (R.M.sem (ktEta P.O exp u)) := by
  cases exp
  · rw [show ktEta P.O false u = logCoef P.O u from rfl, sem_logCoef]
    exact R.ldrOk_logDeriv _
  · rw [show ktEta P.O true u = P.O.deriv u from rfl, R.M.sem_deriv]
    exact R.ldrOk_deriv _

/-- **Theorem A, as a step of a tower.** Adjoin `t = log u` (`exp = false`) or `t = exp u`. -/
noncomputable def Level.ext (L : Level) (exp : Bool) (u : L.α)
    (hu : exp = false → L.R.M.sem u ≠ 0)
    (hconst : letI := ratFuncOfDeriv (GPoly.toPoly L.R.M (ktW L.P.O exp (ktEta L.P.O exp u)))
      ∀ a : RatFunc L.K, a′ = 0 → a ∈ Set.range (algebraMap L.K (RatFunc L.K))) : Level where
  α := GFrac L.α
  K := RatFunc L.K
  diff := ratFuncOfDeriv (GPoly.toPoly L.R.M (ktW L.P.O exp (ktEta L.P.O exp u)))
  P := ktOps L.P exp u
  R := ktField L.R exp u hu hconst (fun _ ↦ L.ratc) (ktEta_ok L.R exp u)
  ratc c hc := by
    let _ := ratFuncOfDeriv (GPoly.toPoly L.R.M (ktW L.P.O exp (ktEta L.P.O exp u)))
    have _ := differentialAlgebra_ratFuncOfDeriv
      (GPoly.toPoly L.R.M (ktW L.P.O exp (ktEta L.P.O exp u)))
    obtain ⟨k, rfl⟩ := hconst c hc
    rw [deriv_algebraMap] at hc
    have hk : k′ = 0 := (algebraMap L.K (RatFunc L.K)).injective (by rw [hc, map_zero])
    obtain ⟨q, rfl⟩ := L.ratc k hk
    exact ⟨q, map_ratCast _ q⟩

end VerifiedRisch
