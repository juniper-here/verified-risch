import VerifiedRisch.R2RbarVal
import VerifiedRisch.R2ToW
import VerifiedRisch.R2ElSpec
import VerifiedRisch.R2PrimEltSpec

/-!
# The structure constants of `R̄` for any basis (W4, part 9)

`resTable` solves with `solve`, which needs the rows of the order in echelon form (`Good`);
`normBasis_spec` does not give that for the normalized basis. `resTableG` computes the same
constants with `toW` (adjugate), which needs only a nonzero determinant, and
`resTableG_isTable` proves it is the table of `R̄`.
-/

open Polynomial Differential

set_option linter.unusedSectionVars false

namespace VerifiedRisch.R2

open GPoly Ech Round2


variable {α K : Type*} [Field K] [Differential K] [CharZero K] {O : COps α} {M : CField α K O}

variable {F : Type*} [Field F] [Algebra K[X] F] [FaithfulSMul K[X] F]
  {L : Type*} [CommRing L] [Algebra K[X] L] [FaithfulSMul K[X] L] [NzUnit K L]
  [Algebra F L] [IsScalarTower K[X] F L] [Algebra K L] [IsScalarTower K K[X] L]
  {θ : L} {k : ℕ} {fs : Row α}

local notation "tp" => GPoly.toPoly M

/-- **`resTableG` is the multiplication table of `R̄`** in the basis `w̄ᵢ`. -/
theorem resTableG_isTable (S : Setup M θ k fs) {o : Ord α} (es : List ℤ)
    (hl : o.2.length = k + 1) (hs : ∀ r ∈ o.2, rsem M r ∈ supp (k + 1)) (hd : tp o.1 ≠ 0)
    (hdet : (matOf M (k + 1) o.2).det ≠ 0)
    (N : ND K F L (k + 1)) (hb : ∀ i : Fin (k + 1), N.b i = wv M θ k o i)
    (he : ∀ i : Fin (k + 1), N.e i = es.getD i 0) :
    IsTable M (k + 1) N.rbarBasis (resTableG O (k + 1) fs o es) := by
  intro i j l
  have hwt : ∀ m : Fin (k + 1), N.wt m = algebraMap F L (tE K F ^ es.getD m 0) * wv M θ k o m := fun m ↦ by
    rw [ND.wt, hb, he]
  have hel : ∀ m : Fin (k + 1), ElOk M k (o.1, o.2.getD m []) := fun m ↦
    ⟨hd, hs _ (by rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _)⟩
  obtain ⟨hok, hesem⟩ := elMul_spec M θ k fs S.hfs S.hθ _ _ (hel i) (hel j)
  obtain ⟨hh, hq⟩ := toW_spec' M (θ := θ) hl hs hd hdet _ hok
  set q := toW O (k + 1) o (elMul O (k + 1) fs (o.1, o.2.getD i []) (o.1, o.2.getD j []))
    with hqdef
  have hwe : ∀ m : ℕ, esem M θ k (o.1, o.2.getD m []) = wv M θ k o m := fun m ↦ by
    rw [esem, wv, mul_comm]
  rw [hesem, hwe, hwe, Finset.sum_range] at hq
  have hh' := alg_ne_zero (L := L) hh
  have hmap : ∀ p, algebraMap F L (algebraMap K[X] F p) = algebraMap K[X] L p := fun p ↦
    (IsScalarTower.algebraMap_apply K[X] F L p).symm
  set aF := algebraMap K[X] F with haF
  have haFq : aF (tp q.1) ≠ 0 := fun h0 ↦
    hh ((map_eq_zero_iff _ (FaithfulSMul.algebraMap_injective K[X] F)).1 h0)
  set u : L := algebraMap F L (aF (tp q.1))⁻¹ with hu
  have hu1 : u * algebraMap K[X] L (tp q.1) = 1 := by
    rw [hu, ← hmap, ← map_mul, inv_mul_cancel₀ haFq, map_one]
  have hprod : wv M θ k o i * wv M θ k o j =
      u * ∑ m : Fin (k + 1), algebraMap K[X] L (rsem M q.2 m) * wv M θ k o m := by
    rw [← hq]
    calc wv M θ k o i * wv M θ k o j = wv M θ k o i * wv M θ k o j *
          (u * algebraMap K[X] L (tp q.1)) := by rw [hu1, mul_one]
      _ = _ := by ring
  set cT : Fin (k + 1) → F := fun m ↦
    aF (rsem M q.2 m) * tE K F ^ (es.getD i 0 + es.getD j 0 - es.getD m 0) / aF (tp q.1)
    with hcT
  set y : oInf K L := ⟨N.wt i, N.wt_mem i⟩ * ⟨N.wt j, N.wt_mem j⟩ with hy
  have hsum : (y : L) = ∑ m, algebraMap F L (cT m) * N.wt m := by
    simp only [hy, Subalgebra.coe_mul, hwt]
    have : algebraMap F L (tE K F ^ es.getD i 0) * wv M θ k o i *
        (algebraMap F L (tE K F ^ es.getD j 0) * wv M θ k o j) =
        algebraMap F L (tE K F ^ (es.getD i 0 + es.getD j 0)) *
          (wv M θ k o i * wv M θ k o j) := by
      rw [zpow_add₀ tE_ne_zero, map_mul]; ring
    rw [this, hprod, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hs2 : tE K F ^ (es.getD i 0 + es.getD j 0) = tE K F ^ (es.getD i 0 + es.getD j 0 -
        es.getD m 0) * tE K F ^ es.getD m 0 := by
      rw [← zpow_add₀ tE_ne_zero]; congr 1; ring
    simp only [hcT, div_eq_mul_inv, map_mul, hmap, ← hu]
    rw [hs2, map_mul]; ring
  obtain ⟨c, hc, hyc⟩ := N.coords y.2
  have hcc : c = cT := N.coords_unique (hyc.symm.trans hsum)
  subst hcc
  have hrepr := N.repr_mk hc hsum l
  have hprodk : N.rbarBasis i * N.rbarBasis j = Ideal.Quotient.mk _ y := by
    rw [N.rbarBasis_apply, N.rbarBasis_apply, ← map_mul]
  rw [hprodk, hrepr]
  have hl' : (((resTableG O (k + 1) fs o es).getD i []).getD j []).getD l O.zero =
      valInf O (ent l q.2) q.1 (es.getD i 0 + es.getD j 0 - es.getD l 0) := by
    simp only [resTableG]
    rw [getD_map_range _ _ _ i.2, getD_map_range _ _ _ j.2, getD_map_range _ _ _ l.2]
  rw [hl']
  exact sem_valInf_div (E := F) M (ent l q.2) q.1 _ hh (hc l)

end VerifiedRisch.R2
