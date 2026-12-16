import VerifiedRisch.R2ResIdealOK
import VerifiedRisch.R2ResInv

/-!
# The order of the inverse residue ideal (milestone 2, step 6e, bridge T2g, part 2)

`ordIs_idInv_resIdeal`: the code `idInv (resIdeal …)` stands for `(Ō : J_r)`, and along every
finite branch `β` it has order `−f β`, where `f β = ord_β D` if `g = G − r D′` vanishes at `β`
and `0` otherwise. This puts together the code facts (`resIdeal_ok`, `fracI_resIdeal`), the
orders of `J_r` (`ordIs_resIdeal`), the description of `(Ō : J)` by orders (`mem_idInv_iff`) and
the witness reaching the bound (`exists_inv_witness`).
-/

open Polynomial HahnSeries Curves Differential IntermediateField

namespace VerifiedRisch.R2

set_option linter.unusedSectionVars false

open GPoly Ech Round2

variable {α K : Type*} [Field K] [CharZero K] [Differential K] {O : COps α} {M : CField α K O}
variable {L : Type*} [Field L] [CharZero L] [Algebra K[X] L] [FaithfulSMul K[X] L]
  [NoZeroSMulDivisors K[X] L] [Algebra K L] [IsScalarTower K K[X] L] {θ : L} {k : ℕ}
  {fs : Row α} (S : Setup M θ k fs)
variable {K' : Type*} [Field K'] [CharZero K'] [Algebra K K']
variable (Ob : Subalgebra K[X] L)
  (hOF : ∀ x ∈ Ob, x ∈ K⟮(S.curve fs).x⟯⟮(S.curve fs).y⟯)
  (hreg : ∀ v : K⟮(S.curve fs).x⟯⟮(S.curve fs).y⟯, (v : L) ∈ Ob ↔ RegAll K' v)
variable {o : Ord α} (G : Good M k o) (hO : ∀ x, x ∈ Ob ↔ x ∈ ordOf M θ k o)

include G hO in
/-- **The order of `(Ō : J_r)`**: along every finite branch `β`, the code
`idInv (resIdeal D G r (n) one)` has order `−f β`, with `f β = ord_β D` where `g = G − r D′`
vanishes and `0` elsewhere. Needs `one` to code `1`, `D` squarefree, a nonzero residue polynomial
`R` vanishing at every branch value of `G/D′` above a root of `D`, and `ord_β D ≤ N`. -/
theorem ordIs_idInv_resIdeal {one : Row α} (hone : (elt S G Ob hO (rsem M one) : L) = 1)
    (D : GPoly α) (hD : toPoly M D ≠ 0) (Gr : Row α) (r : α) (R : K[X]) (hR : R ≠ 0)
    (hc : IsCoprime (toPoly M D) (derivative (toPoly M D)))
    (hroot : ∀ β : Br (S.curve fs) K', evA β.a (toPoly M D) = 0 →
      evA (bev S Ob hOF hreg β (elt S G Ob hO (rsem M Gr)) /
        evA β.a (derivative (toPoly M D))) R = 0)
    (g d : K⟮(S.curve fs).x⟯⟮(S.curve fs).y⟯)
    (hg : g = toFF S Ob hOF (elt S G Ob hO (rsem M Gr) -
      algebraMap K[X] Ob (C (M.sem r) * derivative (toPoly M D))))
    (hd : d = toFF S Ob hOF (algebraMap K[X] Ob (toPoly M D)))
    (hdN : ∀ β : Br (S.curve fs) K', β.ord d ≤ β.N) (β0 : Br (S.curve fs) K') :
    OrdIs S β0 (fracI M S G Ob hO (idInv O (k + 1) (table O (k + 1) fs o)
        (resIdeal O (k + 1) (table O (k + 1) fs o) D Gr r (k + 1) one)))
      (-(open Classical in if g = 0 ∨ 0 < β0.ord g then β0.ord d else 0)) := by
  classical
  obtain ⟨hJ, hl, hJd, hq⟩ := resIdeal_ok M (k := k) (table O (k + 1) fs o) hD Gr r (k + 1) one
  have hd0 : d ≠ 0 := by
    rw [hd]; intro h
    have h1 : algebraMap K[X] L (toPoly M D) = 0 := congrArg Subtype.val h
    exact hD ((FaithfulSMul.algebraMap_injective K[X] L) (h1.trans (map_zero _).symm))
  have hf : ∀ β : Br (S.curve fs) K', OrdIs S β (fracI M S G Ob hO
      (resIdeal O (k + 1) (table O (k + 1) fs o) D Gr r (k + 1) one))
      (if g = 0 ∨ 0 < β.ord g then β.ord d else 0) := fun β ↦ by
    rw [fracI_resIdeal S G Ob hO hone D Gr r k]
    have hgL : (g : L) = (elt S G Ob hO (rsem M Gr) : L) -
        algebraMap K[X] L (C (M.sem r) * derivative (toPoly M D)) := by
      rw [hg]; rfl
    have hdL : (d : L) = algebraMap K[X] L (toPoly M D) := by rw [hd]; rfl
    rw [← hgL, ← hdL]
    exact ordIs_resIdeal S Ob G hO hOF hreg β (by rw [hg]; exact (elt S G Ob hO (rsem M Gr) -
        algebraMap K[X] Ob (C (M.sem r) * derivative (toPoly M D))).2)
      (by rw [hd]; exact (algebraMap K[X] Ob (toPoly M D)).2) hd0 (hdN β)
  have hmem := mem_idInv_iff S G Ob hO hreg hJ hl hJd hq _ hf
  refine ⟨fun y hy hy0 ↦ (hmem y).1 hy β0 hy0, ?_⟩
  obtain ⟨x, hx0, hxall, hx0eq⟩ := exists_inv_witness S Ob hOF hreg G hO
    (elt S G Ob hO (rsem M Gr)) (toPoly M D) hD (M.sem r) R hR hc hroot g d hg hd hdN β0
  exact ⟨x, (hmem x).2 fun β _ ↦ hxall β, hx0, hx0eq⟩

end VerifiedRisch.R2
