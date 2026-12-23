import RischTragerBronstein.Computable.EuclidDegree
import RischTragerBronstein.Algebraic.SupBivar

/-!
# Reducing a common denominator by the gcd of its numerators (N7b, step 5)

Round 2's basis `Bⱼ/D` need not have a minimal denominator. For RTB's cover polynomial
`disc · D · det`, the roots of `D` must lie among those of `disc`, which holds when `D` and all
the entries of all `Bⱼ` have no common factor. `gcdAllC` is the (executable) gcd of `D` and a list
of polynomials, `redBy g p = p / g`.

* `gcdAllC_dvd`, `dvd_gcdAllC`: it divides all, and every common divisor divides it;
* `toPoly_redBy`: exact division;
* `coprime_red`: after dividing by `g` there is no common non-unit divisor.
-/

open Polynomial

namespace Curves

open CPoly

section Gcd

variable {F : Type*} [Field F] [DecidableEq F]

/-- The gcd of `D` and a list of polynomials. -/
def gcdAllC (D : CPoly F) (es : List (CPoly F)) : CPoly F :=
  es.foldl (fun g p ↦ trim (egcd g p).1) (trim D)

/-- Exact quotient `p / g`. -/
def redBy (g p : CPoly F) : CPoly F := (divMod p g).1

/-- The invariant of the gcd fold: `a` is a gcd of `D` and the processed list `pre`. -/
def GcdInv (D : CPoly F) (pre : List (CPoly F)) (a : CPoly F) : Prop :=
  toPoly a ∣ toPoly D ∧ (∀ e ∈ pre, toPoly a ∣ toPoly e) ∧
    ∀ h : F[X], h ∣ toPoly D → (∀ e ∈ pre, h ∣ toPoly e) → h ∣ toPoly a

lemma gcdFold_inv (D : CPoly F) : ∀ (es pre : List (CPoly F)) (a : CPoly F),
    GcdInv D pre a → GcdInv D (pre ++ es) (es.foldl (fun g p ↦ trim (egcd g p).1) a) := by
  intro es
  induction es with
  | nil => intro pre a ha; simpa using ha
  | cons p es ih =>
    intro pre a ha
    simp only [List.foldl_cons]
    obtain ⟨h1, h2, h3⟩ := ha
    have hg := egcd_dvd a p
    have step : GcdInv D (pre ++ [p]) (trim (egcd a p).1) := by
      refine ⟨?_, ?_, ?_⟩
      · rw [toPoly_trim]; exact hg.1.trans h1
      · intro e he
        rw [toPoly_trim]
        rcases List.mem_append.1 he with he | he
        · exact hg.1.trans (h2 e he)
        · rw [List.mem_singleton.1 he]; exact hg.2
      · intro h hD hall
        rw [toPoly_trim]
        exact dvd_egcd a p (h3 h hD fun e he ↦ hall e (List.mem_append_left _ he))
          (hall p (List.mem_append_right _ (List.mem_singleton_self p)))
    have := ih (pre ++ [p]) _ step
    simpa using this

lemma gcdAllC_inv (D : CPoly F) (es : List (CPoly F)) : GcdInv D es (gcdAllC D es) := by
  have := gcdFold_inv D es [] (trim D) ⟨by rw [toPoly_trim], by simp, fun h hD _ ↦ by
    rw [toPoly_trim]; exact hD⟩
  simpa [gcdAllC] using this

/-- Exact division. -/
lemma toPoly_redBy {g p : CPoly F} (hg : toPoly g ≠ 0) (h : toPoly g ∣ toPoly p) :
    toPoly (redBy g p) * toPoly g = toPoly p := by
  have hs := divMod_spec p g
  have hr := divMod_degree_lt p g hg
  have hd : toPoly g ∣ toPoly (divMod p g).2 := by
    have : toPoly (divMod p g).2 = toPoly p - toPoly (divMod p g).1 * toPoly g := by
      rw [hs]; ring
    rw [this]
    exact dvd_sub h (dvd_mul_left _ _)
  have h0 : toPoly (divMod p g).2 = 0 := by
    by_contra hne
    exact absurd (Polynomial.degree_le_of_dvd hd hne) (not_le.2 hr)
  rw [redBy]
  linear_combination -hs - h0

/-- **After dividing by the gcd nothing common is left.** -/
lemma coprime_red {D : CPoly F} {es : List (CPoly F)} (hD : toPoly D ≠ 0)
    {h : F[X]} (hh : h ∣ toPoly (redBy (gcdAllC D es) D))
    (hes : ∀ e ∈ es, h ∣ toPoly (redBy (gcdAllC D es) e)) : IsUnit h := by
  obtain ⟨g1, g2, g3⟩ := gcdAllC_inv D es
  set g := gcdAllC D es with hgdef
  have hg0 : toPoly g ≠ 0 := fun h0 ↦ hD (zero_dvd_iff.1 (h0 ▸ g1))
  have e1 := toPoly_redBy hg0 g1
  have hdiv : h * toPoly g ∣ toPoly g := by
    refine g3 _ ?_ fun e he ↦ ?_
    · rw [← e1]; exact mul_dvd_mul_right hh _
    · rw [← toPoly_redBy hg0 (g2 e he)]; exact mul_dvd_mul_right (hes e he) _
  have : h * toPoly g ∣ 1 * toPoly g := by rwa [one_mul]
  exact isUnit_of_dvd_one ((mul_dvd_mul_iff_right hg0).1 this)

end Gcd

end Curves
