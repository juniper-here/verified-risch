import VerifiedRisch.Check.Reduce
import VerifiedRisch.Check.Rewrite

/-!
# The antiderivative checker

`check F f` is a computable test. If it returns `true`, then `F` has derivative `f` at every
real `x` where `F` and `f` are good (`Expr.Good`: divisors and `log` arguments nonzero, root
arguments positive). This is `hasDerivAt_of_check`.

The test differentiates `F` symbolically, applies the `exp`/`log` rewrite `Expr.rw` to `F′` and
`f`, writes `F′ − f` as a quotient of polynomials in the
atoms (`x`, and the `exp`, `log` and root subterms), uses `r ^ q = u` for each root, and checks
that the numerator collapses to zero. It is sound for every input. It is not complete: it
answers `false` when `F′ − f` is zero only through identities it does not use, such as
`exp (log a) = a`, `log 4 = 2 log 2`, or `exp (x / 2) = √(exp x)`.
-/

namespace VerifiedRisch.Check

open Expr

/-- The atom table for a pair of expressions. -/
def table (F f : Expr) : List Expr := (var :: (atoms (rw (D F)) ++ atoms (rw f))).dedup

/-- Does `F` have derivative `f`? `fuel` bounds the passes that use the root relations. -/
def check (F f : Expr) (fuel : ℕ := 4) : Bool :=
  match toRF (table F f) (rw (D F)), toRF (table F f) (rw f) with
  | some r₁, some r₂ => Poly.isZero (reduce (rels (table F f)) fuel
      (Poly.add (Poly.mul r₁.1 r₂.2) (Poly.neg (Poly.mul r₂.1 r₁.2))))
  | _, _ => false

theorem good_table {F f : Expr} {x : ℝ} (hF : Good F x) (hf : Good f x) :
    ∀ a ∈ table F f, Good a x := by
  intro a ha
  simp only [table, List.mem_dedup, List.mem_cons, List.mem_append] at ha
  rcases ha with rfl | ha | ha
  · trivial
  · exact good_of_mem_atoms (rw_sound _ x (good_D F x hF)).1 ha
  · exact good_of_mem_atoms (rw_sound f x hf).1 ha

/-- **Soundness.** If `check F f` succeeds, `F′ = f` wherever `F` and `f` are good. -/
theorem hasDerivAt_of_check {F f : Expr} {fuel : ℕ} (h : check F f fuel = true) {x : ℝ}
    (hF : Good F x) (hf : Good f x) : HasDerivAt (fun y => eval F y) (eval f x) x := by
  have hD := hasDerivAt_D F x hF
  suffices eval (D F) x = eval f x by rwa [this] at hD
  have hA := good_table hF hf
  unfold check at h
  split at h
  · next r₁ r₂ h₁ h₂ =>
    obtain ⟨g₁, r₁⟩ := rw_sound _ x (good_D F x hF)
    obtain ⟨g₂, r₂⟩ := rw_sound f x hf
    obtain ⟨hd₁, he₁⟩ := eval_toRF _ x g₁ h₁
    obtain ⟨hd₂, he₂⟩ := eval_toRF _ x g₂ h₂
    rw [← r₁, ← r₂]
    have hz := eval_eq_zero_of_reduce (fun r hr => relOK_of_mem_rels hA hr) fuel
      (Poly.eval_eq_zero_of_isZero h (val _ x))
    simp only [Poly.eval_add, Poly.eval_neg, Poly.eval_mul] at hz
    rw [he₁, he₂, div_eq_div_iff hd₁ hd₂]
    linarith
  · simp at h

end VerifiedRisch.Check
