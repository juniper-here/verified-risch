import VerifiedRisch.R2InfRde
import VerifiedRisch.IndNorm
import VerifiedRisch.LdrBasic

/-!
# Step 7 proofs: the residue bound `Bi`

`le_ratRootBound_ind`: at a root `e` of `q` (in any extension), a rational `r` with
`a(e) = r b(e)` is at most `ratRootBound (indNorm q a b)`: the minimal polynomial of `e` divides
`q` and `a − r b`, so `r` is a root of the indicial norm, hence of its constant part.
-/

open Polynomial Differential

namespace VerifiedRisch.R2

variable {α K : Type*} [Field K] [Differential K] [CharZero K] {P : RischOps α}

lemma le_foldr_max_ceil (l : List ℚ) (r : ℚ) (hr : r ∈ l) :
    r ≤ ((l.map fun r ↦ (⌈r⌉).toNat).foldr max 0 : ℕ) := by
  induction l with
  | nil => simp at hr
  | cons x l ih =>
    simp only [List.map_cons, List.foldr_cons, Nat.cast_max]
    rcases List.mem_cons.1 hr with rfl | h
    · exact le_max_of_le_left ((Int.le_ceil r).trans (by exact_mod_cast Int.self_le_toNat _))
    · exact le_max_of_le_right (ih h)

/-- **Every rational root is bounded** by `ratRootBound`. -/
theorem le_ratRootBound (R : RischField K P) (p : GPoly α) (hp : GPoly.toPoly R.M p ≠ 0)
    (r : ℚ) (he : (GPoly.toPoly R.M p).eval (r : K) = 0) : r ≤ ratRootBound P p := by
  have hdeg : (GPoly.toPoly R.M p).natDegree < p.length :=
    (natDegree_lt_iff_degree_lt hp).mpr (GPoly.degree_toPoly_lt R.M p)
  obtain ⟨h1, -, h3⟩ := constPart_spec R.M p.length p hp hdeg
  have hmem := (R.ratRoots_spec _ h1 r).mpr (h3 _ (deriv_ratCast r) he)
  exact le_foldr_max_ceil _ r hmem

/-- **The residue bound at the roots of `q`**: if `e` (in any extension of `K`) is a root of `q`
with `a(e) = r b(e)`, `r` rational, then `r ≤ ratRootBound (indNorm q a b)`. -/
theorem le_ratRootBound_ind (R : RischField K P) (q a b : GPoly α)
    (hq : (GPoly.toPoly R.M q).Monic) (hc : IsCoprime (GPoly.toPoly R.M a) (GPoly.toPoly R.M q))
    {K' : Type*} [Field K'] [Algebra K K'] (e : K')
    (he : ((GPoly.toPoly R.M q).map (algebraMap K K')).eval e = 0) (r : ℚ)
    (h : ((GPoly.toPoly R.M a).map (algebraMap K K')).eval e =
      r * ((GPoly.toPoly R.M b).map (algebraMap K K')).eval e) :
    r ≤ ratRootBound P (indNorm P.O q a b) := by
  have hint : IsIntegral K e := ⟨_, hq, by rwa [eval₂_eq_eval_map]⟩
  refine le_ratRootBound R _ (indNorm_ne_zero R.M q a b hq hc) r
    (indNorm_eval_eq_zero R.M q a b hq (r : K) (minpoly K e) (minpoly.irreducible hint)
      (minpoly.dvd K e (by rwa [aeval_def, eval₂_eq_eval_map])) (minpoly.dvd K e ?_))
  rw [aeval_def, eval₂_eq_eval_map, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_C,
    eval_sub, eval_mul, eval_C, h, map_ratCast, sub_self]

end VerifiedRisch.R2
