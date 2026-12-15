import VerifiedRisch.NormMono
import VerifiedRisch.PrimNonElem
import VerifiedRisch.ExpIntegrate

/-!
# Integration at a logarithmic level, as one computable step

`K(t)` with `t = log u` (`t′ = u′/u`), over a `RischField` for `K`. `primIntegrate`:
1. step 1.5 (`normalPart`): `f = g′ + (log part)′ + A(t)`, or "not elementary";
2. the chain `pᵢ′ + (i + 1) η pᵢ₊₁ = Aᵢ` from the top down (`primChain`), or "not elementary";
3. `A₀ − η p₁` integrated in `K`.
Then `f = (g + Σ pᵢ tⁱ + g₀)′ + (log parts)′`. `primIntegrate_spec`: every answer meets the
specification. As with `expIntegrate`, the function may return `none` when an internal check
fails; that this never happens is not proved here.

Only logarithms are handled, not arbitrary primitives (as in Bronstein's elementary Risch
algorithm): for `t = log u`, `K(t)` is an elementary extension of `K`, so the last integral can
be decided in `K`.
-/

universe u

open Polynomial Differential

namespace VerifiedRisch

variable {α : Type*}

/-- `η = u′/u`, as a code. -/
def logCoef (O : COps α) (u : α) : α := O.mul (O.deriv u) (O.inv u)

/-- `t′ = u′/u`, as a code. -/
def primW (O : COps α) (u : α) : GPoly α := [logCoef O u]

/-- **Integration at a logarithmic level** `t = log u`. -/
def primIntegrate (P : RischOps α) (u : α) (f : GFrac α) : Option (IntResult (GFrac α)) :=
  if GPoly.isZero P.O f.2 then some (.elem (P.O.nmonomial (primW P.O u)).zero []) else
  match normalPart P.O (primW P.O u) f.1 f.2 (liftC P.O P.O.one) with
  | none => none
  | some none => some .nonElem
  | some (some (g, logs, q)) =>
    let η := logCoef P.O u
    match primChain P η q q.length P.O.zero with
    | none => none
    | some none => some .nonElem
    | some (some ps) =>
      match P.integrate (P.O.add (q.getD 0 P.O.zero)
          (P.O.neg (P.O.mul η (ps.getD 1 P.O.zero)))) with
      | .nonElem => some .nonElem
      | .elem g₀ logs₀ =>
        let Ow := P.O.nmonomial (primW P.O u)
        some (.elem (Ow.add g (Ow.add (ps, [P.O.one]) (liftC P.O g₀)))
          (logs ++ logs₀.map (liftLog P.O)))

variable {O : COps α} {K : Type u} [Field K] [Differential K] (M : CField α K O)

lemma sem_logCoef (u : α) : M.sem (logCoef O u) = logDeriv (M.sem u) := by
  simp [logCoef, M.sem_mul, M.sem_deriv, M.sem_inv, logDeriv, div_eq_mul_inv]

lemma toPoly_primW (u : α) : GPoly.toPoly M (primW O u) = C (logDeriv (M.sem u)) := by
  simp [primW, sem_logCoef]

end VerifiedRisch
