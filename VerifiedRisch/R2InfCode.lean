import VerifiedRisch.R2NormCode

/-!
# Round 2 at infinity: the code (milestone 2, step 4e)

With `z = 1/t` and `deg f_j ≤ m (n - j)`, `η = z^m θ` is a root of the monic
`Yⁿ + Σ g_j(z) Y^j` over `K[z]`, `g_j(z) = z^(m(n-j)) f_j(1/z)` (`infFs`). Round 2 at the prime
`z` (`infBasis`) then gives a basis of the elements integral at infinity, over `K[z]` localized
at `z`.
-/

namespace VerifiedRisch.R2

open GPoly Ech

variable {α : Type*} (O : COps α)

/-- The reflection `t^N p(1/t)` (for `deg p ≤ N`). -/
def revPad (N : ℕ) (p : GPoly α) : GPoly α := (List.range (N + 1)).map fun i ↦ p.getD (N - i) O.zero

/-- A bound above the lengths of the `f_j`. -/
def mInf (fs : Row α) : ℕ := (fs.map List.length).foldr max 0

/-- The least `m` with `deg f_j ≤ m (n - j)` for all `j`. -/
def mC (n : ℕ) (fs : Row α) : ℕ := ((List.range n).map fun j ↦ ((ent j fs).length - 1 + (n - j - 1)) / (n - j)).foldr max 0

/-- The curve of `η = θ / t^m` over `K[z]`: `g_j(z) = z^(m(n-j)) f_j(1/z)`. -/
def infFs (n : ℕ) (fs : Row α) : Row α := mkRow n fun j ↦ revPad O (mC n fs * (n - j)) (ent j fs)

/-- **Round 2 at infinity**: an order of the curve of `η` over `K[z]`, maximal at `z`. -/
def infBasis (n : ℕ) (fs : Row α) : Option (Ord α) :=
  let gs := infFs O n fs
  loop O n gs (tPoly O) (disc O n gs).length (ord0 O n)

end VerifiedRisch.R2
