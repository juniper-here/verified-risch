import VerifiedRisch.PrimIntegrate
import VerifiedRisch.ExpIntegrate
import VerifiedRisch.StepComplete

/-!
# Integration at a log or exp level never gives up

The only places `primIntegrate` and `expIntegrate` can answer `none` (gave up) are the normal
part (`normalPart_ne_none`, `expNormalPart_ne_none`), the linear solver behind the Risch
equations in `K` (`linSolve_ne_none`), and a malformed solution of the solver, which cannot
happen (`linSolve_length`). So, when `K(t)` has no new constants, both always answer:
`primIntegrate_ne_none`, `expIntegrate_ne_none`.
-/

open Polynomial Differential

namespace VerifiedRisch

variable {α : Type*}

/-- A solution of `linSolve` has one entry per unknown. -/
lemma linSolve_length (O : COps α) {m : ℕ} {rows : List (List α)} {ds : List α}
    (h : linSolve O m rows = some (some ds)) : ds.length = m := by
  unfold linSolve at h
  split at h
  · simp only [Option.some.injEq] at h; rw [← h]; simp
  · simp at h

lemma rdeSolve_ne_none (P : RischOps α) (a b : α) : rdeSolve P a b ≠ none := by
  unfold rdeSolve
  dsimp only
  have := linSolve_ne_none P.O (P.prde a [b]).1.length (P.prde a [b]).2
  split <;> simp_all

lemma limSolve_ne_none (P : RischOps α) (b w : α) : limSolve P b w ≠ none := by
  unfold limSolve
  dsimp only
  have := linSolve_ne_none P.O ((P.prde P.O.zero [b, w]).1.length + 1) (P.prde P.O.zero [b, w]).2
  split
  · simp
  · rename_i h; simpa using linSolve_length P.O h
  · simp
  · simp_all

lemma primChain_ne_none (P : RischOps α) (η : α) (Λ : GPoly α) (n : ℕ) (yt : α) :
    primChain P η Λ n yt ≠ none := by
  induction n generalizing yt with
  | zero => simp [primChain]
  | succ n ih =>
    simp only [primChain]
    have := limSolve_ne_none P (P.O.add (Λ.getD (n + 1) P.O.zero)
      (P.O.neg (P.O.mul (P.O.mul (P.O.natCast (n + 2)) η) yt))) (P.O.mul (P.O.natCast (n + 2)) η)
    split
    · rename_i y e _
      intro h
      exact ih y (Option.map_eq_none_iff.mp h)
    · simp
    · simp_all

lemma expRdes_ne_none (P : RischOps α) (u : α) (Λ : GPoly α) (k : ℕ) (m : ℕ) (j : ℕ) :
    expRdes P u Λ k j m ≠ none := by
  induction m generalizing j with
  | zero => simp [expRdes]
  | succ m ih =>
    simp only [expRdes]
    have h1 := ih (j + 1)
    have h2 := rdeSolve_ne_none P (expCoef P.O u j k) (Λ.getD j P.O.zero)
    split
    · simp_all
    · simp
    · split_ifs
      · simp
      · split <;> simp_all

variable {P : RischOps α} {K : Type*} [Field K] [Differential K] [CharZero K]
  (R : RischField K P)

/-- **Integration at `t = log u` never gives up**, when `K(t)` has no new constants. -/
theorem primIntegrate_ne_none (u : α)
    (hconst : letI := ratFuncOfDeriv (GPoly.toPoly R.M (primW P.O u))
      ∀ a : RatFunc K, a′ = 0 → a ∈ Set.range (algebraMap K (RatFunc K)))
    (f : GFrac α) : primIntegrate P u f ≠ none := by
  unfold primIntegrate
  split_ifs with hz
  · simp
  have hD : GPoly.toPoly R.M f.2 ≠ 0 := fun h ↦ hz ((GPoly.isZero_iff R.M f.2).mpr h)
  have hn := normalPart_ne_none R.M (primW P.O u) f.1 f.2 (liftC P.O P.O.one) _
    (toPoly_primW R.M u) hconst hD
  split
  · exact absurd ‹_› hn
  · simp
  · rename_i g logs q _
    dsimp only
    have hc := primChain_ne_none P (logCoef P.O u) q q.length P.O.zero
    split
    · simp_all
    · simp
    · split <;> simp

/-- **Integration at `t = exp u` never gives up**, when `K(t)` has no new constants. -/
theorem expIntegrate_ne_none (u : α)
    (hconst : letI := ratFuncOfDeriv (GPoly.toPoly R.M (expW P.O u))
      ∀ a : RatFunc K, a′ = 0 → a ∈ Set.range (algebraMap K (RatFunc K)))
    (f : GFrac α) : expIntegrate P u f ≠ none := by
  unfold expIntegrate
  split_ifs with hz
  · simp
  have hD : GPoly.toPoly R.M f.2 ≠ 0 := fun h ↦ hz ((GPoly.isZero_iff R.M f.2).mpr h)
  have hn := expNormalPart_ne_none R.M (expW P.O u) f.1 f.2 (tC P.O) _
    (toPoly_expW R.M u) hconst hD
  split
  · exact absurd ‹_› hn
  · simp
  · rename_i g logs q v k _
    dsimp only
    have hc := expRdes_ne_none P u (GPoly.add P.O (GPoly.mul P.O q (GPoly.monomial P.O k P.O.one)) v)
      k (GPoly.add P.O (GPoly.mul P.O q (GPoly.monomial P.O k P.O.one)) v).length 0
    split
    · simp_all
    · simp
    · split <;> simp

end VerifiedRisch
