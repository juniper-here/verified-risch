import VerifiedRisch.ParLevel

/-!
# Examples: elementary integration with prescribed extra terms

`elemModCode f ωs` looks for constants `d` with `f − Σ dⱼ ωⱼ` elementary. On `ℚ(x)(exp x)`:

* `∫ (eˣ/x² − d eˣ/x)` is elementary for `d = 1` (`−eˣ/x`);
* `∫ (eˣ/x − d eˣ/(x + 1))` is not elementary for any constant `d` (`no_exp_shift`, from
  `ParLevel.elemMod_single_eq_none` on the checked level `ℚ(x)(exp x)`).

On `ℚ(x)(log x)`:

* `∫ (1/log² x − d/log x)` is elementary for `d = 1` (`−x/log x`);
* `∫ (x/log x − d/log x)` for no `d`.

On `ℚ(x)(log x)(log log x)`: `∫ (log log x − d/log x)` is elementary for `d = −1` (`x log log x`).

With other constants, on `ℚ(√2)(x)(exp (√2 x))`: `∫ (t/x² − d t/x)` is elementary for `d = √2`.
-/

namespace VerifiedRisch.Examples.ParElem

open VerifiedRisch CPoly Polynomial Differential

/-- `elemModCode` answers with the constants `cs`. -/
private def givesMod {α : Type} (P : RischOps α) (pe : List α → List (List α)) (f : α)
    (ωs cs : List α) : Bool :=
  match elemModCode P pe f ωs with
  | none => false
  | some (ds, _) => ds.length == cs.length &&
      (ds.zip cs).all fun p ↦ P.O.isZero (P.O.add p.1 (P.O.neg p.2))

section Rat

private abbrev Q1 := GFrac ℚ
private def X0 : RischOps Q1 := xOps ratOps
private def x1 : Q1 := ([0, 1], [1])
private def o1 : Q1 := ([1], [1])

private def E : RischOps (GFrac Q1) := ktOps X0 true x1
private def peE : List (GFrac Q1) → List (List (GFrac Q1)) := ktPe X0 (xPe ratOps) true x1
private def L : RischOps (GFrac Q1) := ktOps X0 false x1
private def peL : List (GFrac Q1) → List (List (GFrac Q1)) := ktPe X0 (xPe ratOps) false x1

/-- `a t`. -/
private def tm (a : Q1) : GFrac Q1 := ([([], [1]), a], [o1])

/-- `a/t`. -/
private def tinv (a : Q1) : GFrac Q1 := ([a], [([], [1]), o1])

theorem exp_div_sq :
    givesMod E peE (tm ([1], [0, 0, 1])) [tm ([1], [0, 1])] [([o1], [o1])] = true := by
  native_decide

theorem inv_log_sq :
    givesMod L peL ([o1], [([], [1]), ([], [1]), o1]) [tinv o1] [([o1], [o1])] = true := by
  native_decide

theorem x_div_log : (elemModCode L peL (tinv x1) [tinv o1]).isNone = true := by native_decide

private theorem newE : newLevelOk ParLevel.base.P true x1 = true := by
  change newLevelOk X0 true x1 = true
  native_decide

/-- The checked level `ℚ(x)(exp x)`. -/
private noncomputable def EL : ParLevel :=
  ParLevel.base.ext true x1 ((newLevelOk_iff ParLevel.base.R true x1).1 newE).1
    ((newLevelOk_iff ParLevel.base.R true x1).1 newE).2

/-- **`∫ (eˣ/x − d eˣ/(x + 1))` is not elementary, for every constant `d`.** -/
theorem no_exp_shift (d : EL.K) (hd : d′ = 0) :
    ¬ HasElementaryIntegral (EL.R.M.sem (tm ([1], [0, 1])) -
      d * EL.R.M.sem (tm ([1], [1, 1]))) := by
  refine (EL.elemMod_single_eq_none _ _).1 ?_ d hd
  refine (ParLevel.elemMod_ext ParLevel.base true x1 _ _ _ _).trans ?_
  change elemModCode E peE (tm ([1], [0, 1])) [tm ([1], [1, 1])] = none
  exact Option.isNone_iff_eq_none.1 (by native_decide)

section LogLog

/-- `log x` in `ℚ(x)(log x)`. -/
private def lg : GFrac Q1 := ([([], [1]), o1], [o1])

/-- `ℚ(x)(log x)(log log x)`. -/
private def LL : RischOps (GFrac (GFrac Q1)) := ktOps L false lg
private def peLL : List (GFrac (GFrac Q1)) → List (List (GFrac (GFrac Q1))) := ktPe L peL false lg

/-- `c + b t`, `t = log log x`. -/
private def lin1 (c b : GFrac Q1) : GFrac (GFrac Q1) := ([c, b], [([o1], [o1])])

theorem new_loglog : newLevelOk L false lg = true := by native_decide

/-- `∫ (log log x − d/log x)` for `d = −1`: it is `x log log x`. -/
theorem loglog : givesMod LL peLL (lin1 ([], [o1]) ([o1], [o1])) [lin1 (tinv o1) ([], [o1])]
    [lin1 ([([-1], [1])], [o1]) ([], [o1])] = true := by
  native_decide

end LogLog

end Rat

section Sqrt2

private def f2 : CPoly ℚ := [-2, 0, 1]
private instance : Fact (Irreducible (toPoly f2)) := ⟨Kron.irredQ_sound f2 (by decide +kernel)⟩
private abbrev A1 := GFrac (NFK.NF f2)

/-- `√2 x`. -/
private def u : A1 := ([0, Nf.theta f2], [1])

/-- `a t`. -/
private def tm2 (a : A1) : GFrac A1 := ([([], [1]), a], [([1], [1])])

theorem exp_sqrt2 :
    givesMod (ktOps (xOps (Nf.nfOps f2)) true u)
      (ktPe (xOps (Nf.nfOps f2)) (xPe (Nf.nfOps f2)) true u) (tm2 ([1], [0, 0, 1]))
      [tm2 ([1], [0, 1])] [([([Nf.theta f2], [1])], [([1], [1])])] = true := by
  native_decide

end Sqrt2

end VerifiedRisch.Examples.ParElem
