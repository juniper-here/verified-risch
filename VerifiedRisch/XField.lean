import VerifiedRisch.NormMono
import VerifiedRisch.TheoremA
import VerifiedRisch.XIntegrate

/-!
# The base level `C(x)` is a `RischField`

`xOps P` runs every procedure of the interface over `K(x)`, `x′ = 1`, for a field of constants
`K` with procedures `P`. Integration is `xIntegrate`; the other procedures are the ones of
`ktOps` with `t′ = η = 1` (they never use that `t` is a logarithm). `xField` proves them correct
when every element of `K` is a constant (as for `K = ℚ`: DESIGN D7, "for x over ℚ: no
condition"), and `1` is in `K`'s class `ldrOk`.
-/

open Polynomial Differential

universe u

namespace VerifiedRisch

variable {α : Type*}

/-- **The procedures over `K(x)`.** -/
def xOps (P : RischOps α) : RischOps (GFrac α) where
  O := P.O.nmonomial (xW P.O)
  integrate f := (xIntegrate P.O f).getD .nonElem
  prde a bs := prdeKt P false P.O.one a bs
  logDerivRel f ws := ldrKt P false P.O.one f ws
  intRoots := ktIntRoots P
  ratRoots := ktRatRoots P
  cRoots := ktCRoots P
  ratNull := ktRatNull P

variable {P : RischOps α} {K : Type u} [Field K] [Differential K] [CharZero K]
  (R : RischField K P)

lemma ktW_one : ktW P.O false P.O.one = xW P.O := rfl

/-- Integration over `K(x)` meets its specification. -/
theorem xOps_integrate_spec (hK : ∀ a : K, a′ = 0) (f : GFrac α) :
    letI := ratFuncOfDeriv (GPoly.toPoly R.M (xW P.O))
    IntSpec (GFrac.sem R.M) (GPoly.toPoly (CField.nmonomial R.M (xW P.O)))
      (GFrac.sem R.M f) ((xOps P).integrate f) := by
  obtain ⟨r, hr⟩ := Option.ne_none_iff_exists'.mp (xIntegrate_ne_none R.M hK f)
  rw [show (xOps P).integrate f = (xIntegrate P.O f).getD .nonElem from rfl, hr]
  exact xIntegrate_spec R.M hK f hr

/-- **The base level.** If `K` is a `RischField` whose elements are all constants, and `1` is in
its class `ldrOk`, then `K(x)` with `x′ = 1` is a `RischField`. -/
noncomputable def xField (hK : ∀ a : K, a′ = 0)
    (h1 : R.ldrOk 1) :
    letI := ratFuncOfDeriv (GPoly.toPoly R.M (xW P.O))
    RischField (RatFunc K) (xOps P) :=
  letI := ratFuncOfDeriv (GPoly.toPoly R.M (xW P.O))
  have hη : R.ldrOk (R.M.sem P.O.one) := by rw [R.M.sem_one]; exact h1
  { M := CField.nmonomial R.M (xW P.O)
    integrate_spec := xOps_integrate_spec R hK
    prde_spec := prdeKt_spec R false P.O.one (xConst R.M hK) hη
    ldrOk := IsEC (RatFunc K)
    ldrOk_add := fun _ _ ↦ isEC_add
    ldrOk_csmul := fun c _ hc ↦ isEC_csmul c hc
    ldrOk_deriv := isEC_deriv
    ldrOk_logDeriv := isEC_logDeriv
    logDerivRel_spec := fun f ws hws ↦ by
      rw [monomial_sem] at hws ⊢
      exact ldrKt_spec R false P.O.one f ws (xConst R.M hK) hη hws
    intRoots_spec := ktIntRoots_spec R _ (xConst R.M hK)
    ratRoots_spec := ktRatRoots_spec R _
    cRoots_spec := ktCRoots_spec R _ (xConst R.M hK)
    ratNull_spec := ktRatNull_spec R _ }

end VerifiedRisch
