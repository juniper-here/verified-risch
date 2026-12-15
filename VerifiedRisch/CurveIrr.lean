import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.FieldTheory.Minpoly.Field

/-!
# An irreducible curve is minimal for its points

`curve_irr'`: if `x` is transcendental over `C` and `y` is a root of `F(x, Y)` with `F ∈ C[x][Y]`
monic and irreducible, then no nonzero `G` of smaller degree in `Y` has `G(x, y) = 0`. (Gauss's
lemma makes `F` irreducible over `C(x)`, so it is the minimal polynomial of `y` there.)
-/

open Polynomial

namespace VerifiedRisch

variable {C L : Type*} [Field C] [Field L] [Algebra C L]

/-- `C(x) → L`, `x ↦ x`, for `x` transcendental over `C`. -/
noncomputable def ratFuncAt (x : L) (htr : Transcendental C x) : RatFunc C →+* L :=
  RatFunc.liftRingHom (aeval x : C[X] →ₐ[C] L).toRingHom fun p hp ↦ by
    refine mem_nonZeroDivisors_of_ne_zero ?_
    intro h0
    exact htr ⟨p, nonZeroDivisors.ne_zero hp, h0⟩

lemma ratFuncAt_algebraMap (x : L) (htr : Transcendental C x) (p : C[X]) :
    ratFuncAt x htr (algebraMap C[X] (RatFunc C) p) = aeval x p :=
  RatFunc.liftRingHom_algebraMap _ _ p

/-- **An irreducible monic curve is minimal for its points.** -/
theorem curve_irr' (x y : L) (htr : Transcendental C x) (F : C[X][X]) (hF : F.Monic)
    (hirr : Irreducible F) (hy : (F.map (aeval x).toRingHom).eval y = 0) :
    ∀ G : C[X][X], G.natDegree < F.natDegree → (G.map (aeval x).toRingHom).eval y = 0 → G = 0 := by
  intro G hG hGy
  set j := ratFuncAt x htr
  let _ : Algebra (RatFunc C) L := j.toAlgebra
  set φ := algebraMap C[X] (RatFunc C)
  have hmap : ∀ Q : C[X][X], aeval y (Q.map φ) = (Q.map (aeval x).toRingHom).eval y := by
    intro Q
    rw [aeval_def, eval₂_map, eval_map]
    congr 1
    exact RingHom.ext fun p ↦ ratFuncAt_algebraMap x htr p
  have hF' : Irreducible (F.map φ) := hF.irreducible_iff_irreducible_map_fraction_map.1 hirr
  have hFm : (F.map φ).Monic := hF.map φ
  have hroot : aeval y (F.map φ) = 0 := by rw [hmap]; exact hy
  have hint : IsIntegral (RatFunc C) y := ⟨_, hFm, by rwa [← aeval_def]⟩
  have hmin : minpoly (RatFunc C) y = F.map φ :=
    (minpoly.eq_of_irreducible_of_monic hF' hroot hFm).symm
  by_contra hG0
  have hG0' : G.map φ ≠ 0 := by
    rwa [Ne, Polynomial.map_eq_zero_iff (IsFractionRing.injective C[X] (RatFunc C))]
  have hle := minpoly.degree_le_of_ne_zero (RatFunc C) y hG0' (by rw [hmap]; exact hGy)
  have hinj := IsFractionRing.injective C[X] (RatFunc C)
  rw [hmin, degree_map_eq_of_injective hinj, degree_map_eq_of_injective hinj] at hle
  have := natDegree_le_natDegree hle
  omega

end VerifiedRisch
