import VerifiedRisch.NormMono
import VerifiedRisch.NormalPart
import RischTragerBronstein.Computable.GSplitX

/-!
# The exponential case of step 1.5: splitting off `t`

At an exponential level `K(t)`, `t′ = e t`, the prime `t` is special: Hermite reduction cannot
lower its multiplicity. `expNormalPart` first writes `D = t ^ k d₁` with `t ∤ d₁` and
`A / D = u / d₁ + v / t ^ k` (RTB's `GPoly.expSplit`), then runs `normalPart` on `u / d₁`.

`expNormalPart_sound`: on success, `A / D − (q + v / t ^ k) = g′ + (log part)′` in the sense of
`Holds`. The remainder `q + v / t ^ k` is a Laurent polynomial in `t`, left for the
Risch-differential-equation steps (1.6–1.8).
-/

universe u

open Polynomial Differential

namespace VerifiedRisch

variable {α : Type*} (O : COps α)

/-- Step 1.5 at an exponential level: split off `t ^ k`, then Hermite reduction and the residue
log part on the rest. Returns `(g, logs, q, v, k)`; the Laurent remainder is `q + v / t ^ k`. -/
def expNormalPart (w A D : GPoly α) (θ : GFrac α) :
    Option (Option (GFrac α × List (LogTerm (GFrac α)) × GPoly α × GPoly α × ℕ)) :=
  let sp := GPoly.expSplit O A D
  match normalCore O w sp.1 sp.2.2.2 with
  | none => none
  | some (g, q, b₀, s, r) =>
    -- `t ∤ s` (always true; checked so that the "not elementary" answer needs no proof of it)
    if (GPoly.splitX O s).1 != 0 then none else
    if GPoly.residueCheck O w b₀ s then
      some (some (g, residueLogCodes O s r θ, q, sp.2.1, sp.2.2.1))
    else some none

section Semantics

variable {O} {K : Type u} [Field K] [Differential K] (M : CField α K O)

/-- **Soundness of `expNormalPart`.** -/
theorem expNormalPart_sound [CharZero K] (w A D : GPoly α) (θ : GFrac α) (η e : K)
    (hw : GPoly.toPoly M w = C η + C e * X)
    (hθ : letI := ratFuncOfDeriv (GPoly.toPoly M w)
      logDeriv (GFrac.sem M θ) = algebraMap K (RatFunc K) e)
    (hD : GPoly.toPoly M D ≠ 0)
    {g : GFrac α} {logs : List (LogTerm (GFrac α))} {q v : GPoly α} {k : ℕ}
    (h : expNormalPart O w A D θ = some (some (g, logs, q, v, k))) :
    letI := ratFuncOfDeriv (GPoly.toPoly M w)
    Holds (GFrac.sem M (A, D) - (algebraMap K[X] (RatFunc K) (GPoly.toPoly M q) +
        algebraMap K[X] (RatFunc K) (GPoly.toPoly M v) / RatFunc.X ^ k)) (GFrac.sem M g)
      (logs.map fun l ↦ ⟨GPoly.toPoly (CField.nmonomial M w) l.R,
        GPoly.toPoly (CField.nmonomial M w) l.C, GPoly.toPoly (CField.nmonomial M w) l.S⟩) := by
  let _ := ratFuncOfDeriv (GPoly.toPoly M w)
  set sp := GPoly.expSplit O A D with hsp
  simp only [expNormalPart, ← hsp] at h
  split at h
  · simp at h
  · rename_i g' q' b₀ s r hcore
    by_cases hX : ((GPoly.splitX O s).1 != 0) = true
    · simp [hX] at h
    by_cases ht : GPoly.residueCheck O w b₀ s = true
    swap; · simp [hX, ht] at h
    simp only [hX, ht, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h
    have hn : normalPart O w sp.1 sp.2.2.2 θ = some (some (g', residueLogCodes O s r θ, q')) := by
      simp [normalPart, hcore, ht]
    have hs := normalPart_sound M w sp.1 sp.2.2.2 θ η e hw hθ hn
    obtain ⟨hA, hDk, -⟩ := GPoly.expSplit_spec M A D hD
    rw [← hsp] at hA hDk
    have hd₁ : GPoly.toPoly M sp.2.2.2 ≠ 0 := fun h0 ↦ hD (by rw [hDk, h0, mul_zero])
    have hd₁' : algebraMap K[X] (RatFunc K) (GPoly.toPoly M sp.2.2.2) ≠ 0 :=
      RatFunc.algebraMap_ne_zero hd₁
    have hX : (RatFunc.X : RatFunc K) ^ sp.2.2.1 ≠ 0 := pow_ne_zero _ RatFunc.X_ne_zero
    have heq : GFrac.sem M (A, D) - (algebraMap K[X] (RatFunc K) (GPoly.toPoly M q') +
        algebraMap K[X] (RatFunc K) (GPoly.toPoly M sp.2.1) / RatFunc.X ^ sp.2.2.1) =
        GFrac.sem M (sp.1, sp.2.2.2) - algebraMap K[X] (RatFunc K) (GPoly.toPoly M q') := by
      simp only [GFrac.sem]
      rw [← hA, hDk]
      simp only [map_add, map_mul, map_pow, RatFunc.algebraMap_X]
      generalize algebraMap K[X] (RatFunc K) (GPoly.toPoly M sp.2.2.2) = d at hd₁' ⊢
      generalize (RatFunc.X : RatFunc K) ^ sp.2.2.1 = x at hX ⊢
      field_simp
      ring
    rw [heq]
    exact hs

end Semantics

end VerifiedRisch
