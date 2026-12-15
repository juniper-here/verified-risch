import VerifiedRisch.NfRoots
import VerifiedRisch.Base

/-!
# Rational coordinates in a number field

An element `x` of `NF f = ℚ[y]/(f)` is stored as its remainder modulo `f`, a list of `deg f`
rational coefficients: its coordinates in the basis `1, θ, θ², …` (`coord`). A rational
combination `Σ qⱼ xⱼ` has the combined coordinates (`toPoly_lin`), so it vanishes exactly when
every coordinate does (`ratLin_eq_zero_iff`). This turns the two rational questions of the
interface into questions over `ℚ`:

* `nfRatNull`: the rational null space of a matrix over `NF f`, from `ℚ`'s (`nfRatNull_spec`);
* `nfRatRoots`: the rational roots of a polynomial over `NF f`, from `ℚ`'s (`nfRatRoots_spec`).
-/

open Polynomial CPoly

namespace VerifiedRisch.Nf

variable (f : CPoly ℚ) [hf : Fact (Irreducible (toPoly f))]

/-- The `k`-th rational coordinate of `x` in the basis `1, θ, θ², …`. -/
def coord (k : ℕ) (x : NFK.NF f) : ℚ := x.1.getD k 0

/-- The stored remainder of `x` is the one polynomial of degree `< deg f` that maps to `x`. -/
lemma rep_eq (x : NFK.NF f) (p : ℚ[X]) (hp : p.degree < (toPoly f).degree)
    (h : NFK.toAR f x = AdjoinRoot.mk (toPoly f) p) : toPoly x.1 = p := by
  rw [NFK.toAR, AdjoinRoot.mk_eq_mk] at h
  exact sub_eq_zero.mp (Polynomial.eq_zero_of_dvd_of_degree_lt h
    (lt_of_le_of_lt (Polynomial.degree_sub_le _ _) (max_lt (NFK.degree_val f x) hp)))

lemma eq_zero_iff (x : NFK.NF f) : x = 0 ↔ toPoly x.1 = 0 := by
  constructor
  · rintro rfl
    have h0 : (0 : ℚ[X]).degree < (toPoly f).degree := by
      rw [Polynomial.degree_zero]
      exact bot_lt_iff_ne_bot.mpr (Polynomial.degree_ne_bot.mpr (f_ne_zero f))
    exact rep_eq f 0 0 h0 (by rw [NFK.toAR_zero, map_zero])
  · intro h
    apply NFK.toAR_injective f
    rw [NFK.toAR_zero, NFK.toAR, h, map_zero]

lemma natDegree_lt_length : (toPoly f).natDegree < f.length := by
  by_contra hle
  push Not at hle
  have := Polynomial.leadingCoeff_ne_zero.mpr (f_ne_zero f)
  rw [Polynomial.leadingCoeff, coeff_toPoly, List.getD_eq_default _ _ hle] at this
  exact this rfl

omit hf in
lemma coord_eq_coeff (k : ℕ) (x : NFK.NF f) : coord f k x = (toPoly x.1).coeff k :=
  (coeff_toPoly _ _).symm

lemma coeff_eq_zero_of_le (x : NFK.NF f) {k : ℕ} (hk : f.length ≤ k) : (toPoly x.1).coeff k = 0 := by
  apply Polynomial.coeff_eq_zero_of_degree_lt
  refine lt_of_lt_of_le (NFK.degree_val f x) ?_
  rw [Polynomial.degree_eq_natDegree (f_ne_zero f)]
  exact_mod_cast (natDegree_lt_length f).le.trans hk

lemma coord_zero (k : ℕ) : coord f k 0 = 0 := by
  rw [coord_eq_coeff, (eq_zero_iff f 0).mp rfl, Polynomial.coeff_zero]

/-- `x = 0` exactly when its first `f.length` coordinates vanish. -/
lemma eq_zero_iff_coord (x : NFK.NF f) : x = 0 ↔ ∀ k < f.length, coord f k x = 0 := by
  rw [eq_zero_iff]
  constructor
  · intro h k _; rw [coord_eq_coeff, h, Polynomial.coeff_zero]
  · intro h; ext k
    rw [Polynomial.coeff_zero]
    by_cases hk : k < f.length
    · rw [← coord_eq_coeff]; exact h k hk
    · exact coeff_eq_zero_of_le f x (not_lt.mp hk)

lemma toAR_ratCast_mk (q : ℚ) :
    NFK.toAR f (q : NFK.NF f) = AdjoinRoot.mk (toPoly f) (C q) := by
  rw [NFK.toAR_ratCast, AdjoinRoot.mk_C, eq_ratCast]

/-- The coordinates of a rational combination are the combined coordinates. -/
lemma toPoly_lin (N : ℕ) (q : ℕ → ℚ) (x : ℕ → NFK.NF f) :
    toPoly (∑ j ∈ Finset.range N, (q j : NFK.NF f) * x j).1 =
      ∑ j ∈ Finset.range N, C (q j) * toPoly (x j).1 := by
  apply rep_eq
  · rw [Polynomial.degree_eq_natDegree (f_ne_zero f), ← Polynomial.mem_degreeLT]
    refine Submodule.sum_mem _ fun j _ ↦ ?_
    rw [← Polynomial.smul_eq_C_mul]
    refine Submodule.smul_mem _ _ ?_
    rw [Polynomial.mem_degreeLT, ← Polynomial.degree_eq_natDegree (f_ne_zero f)]
    exact NFK.degree_val f (x j)
  · have e : ∀ y, NFK.toAR f y = NFK.toARHom f y := fun _ ↦ rfl
    rw [e, map_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_mul, map_mul, ← e, ← e, toAR_ratCast_mk]
    rfl

/-- **A rational combination vanishes exactly when every coordinate does.** -/
theorem ratLin_eq_zero_iff (N : ℕ) (q : ℕ → ℚ) (x : ℕ → NFK.NF f) :
    ∑ j ∈ Finset.range N, (q j : NFK.NF f) * x j = 0 ↔
      ∀ k < f.length, ∑ j ∈ Finset.range N, q j * coord f k (x j) = 0 := by
  rw [eq_zero_iff_coord]
  refine forall₂_congr fun k _ ↦ ?_
  rw [coord_eq_coeff, toPoly_lin, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul, coord_eq_coeff]

end VerifiedRisch.Nf
