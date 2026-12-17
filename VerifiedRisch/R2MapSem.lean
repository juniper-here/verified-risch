import VerifiedRisch.R2Sem

/-!
# The same codes with a second semantics (milestone 2, T2f, decision D1)

For a field homomorphism `ι : K →+* K'` that commutes with the derivations, the same codes `α`,
the same operations `O` and the semantics `ι ∘ M.sem` form a `CField α K' O` (`CField.mapEmb`):
`ι` is injective, so the zero test is still right. Every generic theorem about computed codes
then speaks about `K'` with no new code lemma; `rsem_mapEmb` and `toPoly_mapEmb` say that a row
denotes the mapped vector.
-/

open Polynomial Differential

set_option linter.unusedSectionVars false

namespace VerifiedRisch

variable {α K K' : Type*} [Field K] [Differential K] [Field K'] [Differential K'] {O : COps α}

/-- **The same codes over `K'`**: the semantics is `ι ∘ M.sem`. -/
def _root_.CField.mapEmb (M : CField α K O) (ι : K →+* K') (hι : ∀ x, ι x′ = (ι x)′) :
    CField α K' O where
  sem a := ι (M.sem a)
  sem_zero := by rw [M.sem_zero, map_zero]
  sem_one := by rw [M.sem_one, map_one]
  sem_add a b := by rw [M.sem_add, map_add]
  sem_neg a := by rw [M.sem_neg, map_neg]
  sem_mul a b := by rw [M.sem_mul, map_mul]
  sem_inv a := by rw [M.sem_inv, map_inv₀]
  sem_deriv a := by rw [M.sem_deriv, hι]
  sem_natCast n := by rw [M.sem_natCast, map_natCast]
  isZero_iff a := by rw [M.isZero_iff, map_eq_zero_iff ι ι.injective]

variable (M : CField α K O) (ι : K →+* K') (hι : ∀ x, ι x′ = (ι x)′)

lemma _root_.CField.mapEmb_sem (a : α) : (M.mapEmb ι hι).sem a = ι (M.sem a) := rfl

/-- A code polynomial denotes the mapped polynomial. -/
lemma toPoly_mapEmb (p : GPoly α) :
    GPoly.toPoly (M.mapEmb ι hι) p = (GPoly.toPoly M p).map ι := by
  induction p with
  | nil => simp
  | cons a p ih =>
    simp only [GPoly.toPoly_cons, ih, Polynomial.map_add, Polynomial.map_mul, map_C, map_X,
      CField.mapEmb_sem]

open Ech in
/-- A row denotes the mapped vector. -/
lemma rsem_mapEmb (r : Row α) (j : ℕ) :
    rsem (M.mapEmb ι hι) r j = (rsem M r j).map ι := by
  simp only [rsem, toPoly_mapEmb]

section Setup

open Ech R2

variable {L' : Type*} [Field L'] [Algebra K'[X] L'] {θ' : L'} {k : ℕ} {fs : Row α}

/-- **A `Setup` over `K'`**: the same codes `fs`, the same degree `k + 1`, and `θ'` a root of the
mapped equation with powers independent over `K'[X]` (for instance the root in `K'(t)[X]/(p)`
when the curve stays irreducible over `K'(t)`, `R2AbsIrr`). -/
theorem Setup.mapEmb {L : Type*} [Field L] [Algebra K[X] L] {θ : L} (S : Setup M θ k fs)
    (hθ' : θ' ^ (k + 1) = -∑ j ∈ Finset.range (k + 1),
      algebraMap K'[X] L' (rsem (M.mapEmb ι hι) fs j) * θ' ^ j)
    (hli' : LinearIndependent K'[X] fun j : Fin (k + 1) ↦ θ' ^ (j : ℕ)) :
    Setup (M.mapEmb ι hι) θ' k fs where
  hfs j hj := by rw [rsem_mapEmb, S.hfs j hj, Polynomial.map_zero]
  hθ := hθ'
  hli := hli'

end Setup

end VerifiedRisch
