import VerifiedRisch.AlgLevel

/-!
# A computable model of `K[y]/(p)` for a given `p`

`algM M Fc` models `AdjoinRoot (toPoly Fc)`. When the polynomial is already given as a field
element `p` (for the curve, `FX f C0`; for `γ`, `RL f C0 r`), `adjoinVia M Pc p hP` models
`AdjoinRoot p` itself through codes `Pc` with `toPoly Pc = p`, so no change of type is needed.
-/

open Polynomial Differential

namespace VerifiedRisch

variable {α : Type*} {O : COps α} {K : Type*} [Field K] [Differential K] [CharZero K]
  (M : CField α K O)

variable (Pc : GPoly α) (p : K[X]) [Fact (Irreducible p)] [Fact p.Monic]
  (hP : GPoly.toPoly M Pc = p)

include hP in
/-- **The computable model of `K[y]/(p)`**, through codes `Pc` of `p`. -/
noncomputable def adjoinVia : CField (GPoly α) (AdjoinRoot p) (O.algExt Pc) :=
  M.algVia Pc p.natDegree (by rw [hP]; exact Fact.out) (by rw [hP])
    (Irreducible.natDegree_pos Fact.out) (AdjoinRoot.mk p) (by rw [hP, AdjoinRoot.mk_self])
    (fun q hq h0 ↦ by
      subst hP
      exact alg_min_poly M Pc _ hq h0)
    (fun Q ↦ by
      subst hP
      exact algDeriv_mk M Pc Q)

lemma adjoinVia_sem (a : GPoly α) :
    (adjoinVia M Pc p hP).sem a = AdjoinRoot.mk p (GPoly.toPoly M a) := rfl

end VerifiedRisch
