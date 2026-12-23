import VerifiedRisch.R2AbhCurve
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed

/-!
# Abhyankar, part A4: a root of a monic polynomial over `K[t]` gives a curve

`TCurve.ofRoot`: if `y` is a root of a monic `G ∈ K[t][Y]`, the minimal polynomial `F` of `y` over
`K[t]` makes `(t, y)` a curve (`CurveData`), and `F ∣ G`. Gauss's lemma is Mathlib's
`minpoly.isIntegrallyClosed_dvd` (`K[t]` is integrally closed), so no `RatFunc K` is involved.
-/

open Polynomial Curves

namespace VerifiedRisch.R2

variable {K : Type*} [Field K] {L : Type*} [Field L] [Algebra K[X] L] [FaithfulSMul K[X] L]
  [Algebra K L] [IsScalarTower K K[X] L]

lemma map_aeval_t' (P : K[X][X]) (v : L) :
    (P.map (aeval (algebraMap K[X] L X)).toRingHom).eval v = aeval v P := by
  rw [eval_map, aeval_def]; congr 1; exact RingHom.ext aeval_t'

/-- **A root of a monic polynomial over `K[t]` is a curve.** -/
theorem TCurve.ofRoot (G : K[X][X]) (hG : G.Monic) (y : L) (hy : aeval y G = 0) :
    ∃ T : TCurve K L, T.S.y = y ∧ T.S.F ∣ G := by
  have hint : IsIntegral K[X] y := ⟨G, hG, by rwa [aeval_def] at hy⟩
  refine ⟨⟨⟨algebraMap K[X] L X, y, minpoly K[X] y, ?_, minpoly.monic hint, ?_, ?_⟩, rfl⟩, rfl,
    minpoly.isIntegrallyClosed_dvd hint hy⟩
  · rw [transcendental_iff_injective]
    intro p q h
    simp only [aeval_t'] at h
    exact FaithfulSMul.algebraMap_injective K[X] L h
  · intro G₂ hlt hev
    rw [map_aeval_t'] at hev
    exact eq_zero_of_dvd_of_natDegree_lt (minpoly.isIntegrallyClosed_dvd hint hev) hlt
  · rw [map_aeval_t']; exact minpoly.aeval K[X] y

end VerifiedRisch.R2
