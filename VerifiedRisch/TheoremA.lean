import VerifiedRisch.IntTotal
import VerifiedRisch.KtIntRoots
import VerifiedRisch.KtSpec
import VerifiedRisch.LdrKtComplete
import VerifiedRisch.PrimIntegrateSpec
import VerifiedRisch.ExpIntegrateSpec

/-!
# Theorem A: `K(t)` is a `RischField` (step 1.8)

`ktOps P exp u` runs every procedure of the interface over `K(t)`, for `t = log u`
(`exp = false`) or `t = exp u` (`exp = true`), from `K`'s procedures `P`. `ktField` proves them
correct: if `K` is a `RischField`, so is `K(t)`, under DESIGN D7's hypotheses:

* `K(t)` has no new constants (`t` is a monomial in a reduced tower);
* `t`'s own `η` (`u′/u`, or `u′`) is in `K`'s class `ldrOk`;
* at a logarithmic level, `u ≠ 0` and the constants of `K` are rational numbers.

Integration at the new level never gives up (`primIntegrate_ne_none`, `expIntegrate_ne_none`),
so `integrate` is total: the fallback in `ktOps` is never used.
-/

open Polynomial Differential

universe u

namespace VerifiedRisch

variable {α : Type*}

/-- `t′`'s coefficient: `u′/u` at a log level, `u′` at an exp level. -/
def ktEta (O : COps α) (exp : Bool) (u : α) : α := if exp then O.deriv u else logCoef O u

/-- **The procedures over `K(t)`**, `t = log u` or `t = exp u`. -/
def ktOps (P : RischOps α) (exp : Bool) (u : α) : RischOps (GFrac α) where
  O := P.O.monomial (ktW P.O exp (ktEta P.O exp u))
  integrate f := (if exp then expIntegrate P u f else primIntegrate P u f).getD .nonElem
  prde a bs := prdeKt P exp (ktEta P.O exp u) a bs
  logDerivRel f ws := ldrKt P exp (ktEta P.O exp u) f ws
  intRoots := ktIntRoots P
  ratRoots := ktRatRoots P
  ratNull := ktRatNull P

variable {P : RischOps α} {K : Type u} [Field K] [Differential K] [CharZero K]
  (R : RischField K P)

/-- Integration over `K(t)` meets its specification. -/
theorem ktIntegrate_spec (exp : Bool) (u : α) (hu : exp = false → R.M.sem u ≠ 0)
    (hconst : letI := ratFuncOfDeriv (GPoly.toPoly R.M (ktW P.O exp (ktEta P.O exp u)))
      ∀ a : RatFunc K, a′ = 0 → a ∈ Set.range (algebraMap K (RatFunc K)))
    (f : GFrac α) :
    letI := ratFuncOfDeriv (GPoly.toPoly R.M (ktW P.O exp (ktEta P.O exp u)))
    IntSpec (GFrac.sem R.M) (GPoly.toPoly (CField.monomial R.M (ktW P.O exp (ktEta P.O exp u))))
      (GFrac.sem R.M f) ((ktOps P exp u).integrate f) := by
  cases exp
  · obtain ⟨r, hr⟩ := Option.ne_none_iff_exists'.mp (primIntegrate_ne_none R u hconst f)
    rw [show (ktOps P false u).integrate f = (primIntegrate P u f).getD .nonElem from rfl, hr]
    exact primIntegrate_spec R u (hu rfl) hconst f hr
  · obtain ⟨r, hr⟩ := Option.ne_none_iff_exists'.mp (expIntegrate_ne_none R u hconst f)
    rw [show (ktOps P true u).integrate f = (expIntegrate P u f).getD .nonElem from rfl, hr]
    exact expIntegrate_spec R u hconst f hr

lemma monomial_sem (w : GPoly α) :
    letI := ratFuncOfDeriv (GPoly.toPoly R.M w)
    (CField.monomial R.M w).sem = GFrac.sem R.M := rfl

/-- The log-derivative test over `K(t)`, in the interface's form. -/
theorem ktLdr_spec (exp : Bool) (u : α)
    (hconst : letI := ratFuncOfDeriv (GPoly.toPoly R.M (ktW P.O exp (ktEta P.O exp u)))
      ∀ a : RatFunc K, a′ = 0 → a ∈ Set.range (algebraMap K (RatFunc K)))
    (hratc : exp = false → ∀ c : K, c′ = 0 → ∃ q : ℚ, c = q)
    (hη : R.ldrOk (R.M.sem (ktEta P.O exp u))) (f : GFrac α) (ws : List (GFrac α)) :
    letI := ratFuncOfDeriv (GPoly.toPoly R.M (ktW P.O exp (ktEta P.O exp u)))
    (∀ w ∈ ws, IsE (RatFunc K) ((CField.monomial R.M (ktW P.O exp (ktEta P.O exp u))).sem w)) →
    LogDerivRelSpec ((CField.monomial R.M (ktW P.O exp (ktEta P.O exp u))).sem f)
      (ws.map (CField.monomial R.M (ktW P.O exp (ktEta P.O exp u))).sem)
      (((ktOps P exp u).logDerivRel f ws).map fun r ↦
        (r.1, r.2.1, (CField.monomial R.M (ktW P.O exp (ktEta P.O exp u))).sem r.2.2)) :=
  by
  intro hws
  rw [monomial_sem] at hws ⊢
  rw [show (ktOps P exp u).logDerivRel f ws = ldrKt P exp (ktEta P.O exp u) f ws from rfl]
  exact ldrKt_spec R exp _ f ws hconst hratc hη hws

/-- **Theorem A.** If `K` is a `RischField`, so is `K(t)` for `t = log u` or `t = exp u`, when
`K(t)` has no new constants, `t`'s `η` is in `K`'s class, and (log level) `u ≠ 0` and the
constants of `K` are rational. -/
noncomputable def ktField (exp : Bool) (u : α) (hu : exp = false → R.M.sem u ≠ 0)
    (hconst : letI := ratFuncOfDeriv (GPoly.toPoly R.M (ktW P.O exp (ktEta P.O exp u)))
      ∀ a : RatFunc K, a′ = 0 → a ∈ Set.range (algebraMap K (RatFunc K)))
    (hratc : exp = false → ∀ c : K, c′ = 0 → ∃ q : ℚ, c = q)
    (hη : R.ldrOk (R.M.sem (ktEta P.O exp u))) :
    letI := ratFuncOfDeriv (GPoly.toPoly R.M (ktW P.O exp (ktEta P.O exp u)))
    RischField (RatFunc K) (ktOps P exp u) :=
  letI := ratFuncOfDeriv (GPoly.toPoly R.M (ktW P.O exp (ktEta P.O exp u)))
  { M := CField.monomial R.M (ktW P.O exp (ktEta P.O exp u))
    integrate_spec := ktIntegrate_spec R exp u hu hconst
    prde_spec := prdeKt_spec R exp _ hconst hη
    ldrOk := IsE (RatFunc K)
    ldrOk_add := fun _ _ ↦ isE_add
    ldrOk_qsmul := fun q _ ↦ isE_qsmul q
    ldrOk_deriv := isE_deriv
    ldrOk_logDeriv := isE_logDeriv
    logDerivRel_spec := ktLdr_spec R exp u hconst hratc hη
    intRoots_spec := ktIntRoots_spec R _ hconst
    ratRoots_spec := ktRatRoots_spec R _
    ratNull_spec := ktRatNull_spec R _ }

end VerifiedRisch
