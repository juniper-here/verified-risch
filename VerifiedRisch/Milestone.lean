import VerifiedRisch.TowerCheck
import VerifiedRisch.NfField
import VerifiedRisch.CurveLevel
import VerifiedRisch.CurveEis

/-!
# Milestone 1: the decision on towers over a curve (step 1.12)

The milestone's class (`InClass`): the bottom is `ℚ(x)`, `ℚ(θ)(x)` for a number field `ℚ(θ)`, or a
curve `ℚ(θ)(x)(y)`, `F(x, y) = 0`, that stays irreducible over the algebraic closure of `ℚ(θ)`;
above it, any number of genuine `exp` and `log` levels (`Level.ext?`, whose check is exact:
`newLevelOk_iff`).

`milestone`: on every level of the class, for every element `f`, `integrate f` returns an
elementary antiderivative if and only if `f` has one (`elem g logs`, with `f = g′ + Σ` log terms),
and `nonElem` exactly when `∫ f` is not elementary. `integrate` is an ordinary total Lean function
(no `partial`, no fuel), so it halts on every input, and its two answers are the only results: it
never gives up.

`Level.curve?` builds the curve level from codes: it checks the curve's shape and, as a sufficient
test for absolute irreducibility, Eisenstein's criterion at a given point (`eisCheck`).
-/

open Polynomial CPoly Differential

namespace VerifiedRisch

open CurveBar

/-- **The milestone's class of towers.** -/
inductive InClass : Level → Prop
  | base : InClass Level.base
  | nf (f : CPoly ℚ) [Fact (Irreducible (toPoly f))] : InClass (Level.baseNf f)
  | curve (f : CPoly ℚ) [Fact (Irreducible (toPoly f))] (C0 : Curves.CurveProb (NFC.NF f))
      (hS : C0.shapeOK = true) (habs : AbsIrr f C0) : InClass (curveLevel hS habs)
  | ext {L L' : Level} (exp : Bool) (u : L.α) : InClass L → L.ext? exp u = some L' → InClass L'

/-- **Milestone 1.** On every tower of the class, `integrate` decides elementary integrability:
an `elem` answer is an elementary antiderivative, and `nonElem` holds exactly when there is none. -/
theorem milestone {L : Level} (_hL : InClass L) (f : L.α) :
    IntSpec L.R.M.sem (GPoly.toPoly L.R.M) (L.R.M.sem f) (L.P.integrate f) ∧
      (HasElementaryIntegral (L.R.M.sem f) ↔ L.P.integrate f ≠ .nonElem) :=
  ⟨L.decide f, L.decide_iff f⟩

/-- **A checked curve level**: the curve's shape, and Eisenstein's criterion at `c`. -/
noncomputable def Level.curve? (f : CPoly ℚ) [Fact (Irreducible (toPoly f))]
    (C0 : Curves.CurveProb (NFC.NF f)) (c : NFC.NF f) : Option Level :=
  if h : C0.shapeOK = true ∧ eisCheck C0 c = true then
    some (curveLevel h.1 (absIrr_of_eisCheck h.1 c h.2))
  else none

/-- A curve level made by `Level.curve?` is in the class. -/
theorem Level.curve?_inClass (f : CPoly ℚ) [Fact (Irreducible (toPoly f))]
    (C0 : Curves.CurveProb (NFC.NF f)) (c : NFC.NF f) {L : Level}
    (h : Level.curve? f C0 c = some L) : InClass L := by
  unfold Level.curve? at h
  split_ifs at h with hc
  cases h
  exact InClass.curve f C0 hc.1 _

/-- `Level.curve?` refuses exactly when the shape check or Eisenstein's criterion fails. -/
theorem Level.curve?_eq_none (f : CPoly ℚ) [Fact (Irreducible (toPoly f))]
    (C0 : Curves.CurveProb (NFC.NF f)) (c : NFC.NF f) :
    Level.curve? f C0 c = none ↔ ¬ (C0.shapeOK = true ∧ eisCheck C0 c = true) := by
  unfold Level.curve?
  split_ifs with hc <;> simp [hc]

end VerifiedRisch
