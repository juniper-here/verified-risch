import RischTragerBronstein.Computable.RatRoots

/-!
# Integer roots of a rational polynomial

`ratIntRoots p` lists exactly the integer roots of a nonzero `p ∈ ℚ[x]`: it keeps the integers
among the rational root candidates of `ratRootsQ` (rational root theorem, from
RischTragerBronstein) that are roots. `ratIntRoots_spec`: membership is equivalent to being a root.
This is the base case of the interface operation `intRoots`.
-/

namespace VerifiedRisch

open Polynomial

/-- Horner evaluation of a coefficient list. -/
def evalList : List ℚ → ℚ → ℚ
  | [], _ => 0
  | a :: p, x => a + x * evalList p x

lemma evalList_eq (p : List ℚ) (x : ℚ) : evalList p x = (CPoly.toPoly p).eval x := by
  induction p with
  | nil => simp [evalList]
  | cons a p ih => simp [evalList, ih]

/-- The integer roots of `p`. -/
def ratIntRoots (p : List ℚ) : List ℤ :=
  ((CPoly.ratRootsQ p).filter fun q ↦ q.den = 1 ∧ evalList p q = 0).map (·.num)

theorem ratIntRoots_spec (p : List ℚ) (hp : CPoly.toPoly p ≠ 0) (n : ℤ) :
    n ∈ ratIntRoots p ↔ (CPoly.toPoly p).eval (n : ℚ) = 0 := by
  simp only [ratIntRoots, List.mem_map, List.mem_filter, decide_eq_true_eq, evalList_eq]
  constructor
  · rintro ⟨q, ⟨-, hd, hq⟩, rfl⟩
    rwa [Rat.coe_int_num_of_den_eq_one hd]
  · intro h
    exact ⟨n, ⟨CPoly.ratRootsQ_spec p _ hp h, by simp, h⟩, by simp⟩

end VerifiedRisch
