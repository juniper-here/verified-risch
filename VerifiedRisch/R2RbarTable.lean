import VerifiedRisch.R2RbarBasis
import VerifiedRisch.R2AnsCode
import VerifiedRisch.R2Table
import VerifiedRisch.R2PrimEltSpec

/-!
# The structure constants of `R̄` (W4, part 4)

`sem_valInf`: the code `valInf p [1] a` computes the value at infinity of `p t^a`.
-/

open Polynomial Differential

set_option linter.unusedSectionVars false

namespace VerifiedRisch.R2

open GPoly Ech

variable {α K : Type*} [Field K] [Differential K] {O : COps α} (M : CField α K O)
variable {E : Type*} [Field E] [Algebra K[X] E] [FaithfulSMul K[X] E]

local notation "tp" => GPoly.toPoly M

/-- **`valInf p [1] a` is the value at infinity of `p t^a`.** -/
lemma sem_valInf (p : GPoly α) (a : ℤ)
    (hmem : algebraMap K[X] E (tp p) * tE K E ^ a ∈ infRing K E) :
    M.sem (valInf O p [O.one] a) = infVal K (algebraMap K[X] E (tp p) * tE K E ^ a) := by
  by_cases hp : tp p = 0
  · have : degZ O p < 0 := by rw [degZ_of_eq M p hp]; omega
    simp only [valInf, this, ↓reduceIte, hp, map_zero, zero_mul, M.sem_zero]
    simpa using (infVal_zMap (K := K) (E := E) 0).symm
  · have h1 : algebraMap K[X] E (tp p) * tE K E ^ (-(-a)) ∈ infRing K E := by
      rwa [neg_neg]
    have h2 := ((poly_mul_mem_infRing_iff (tp p) (-a)).1 h1).resolve_left hp
    obtain ⟨N, hN⟩ : ∃ N : ℕ, -a = N := ⟨(-a).toNat, by omega⟩
    have ha : a = -(N : ℤ) := by omega
    have hd : degZ O p = (tp p).natDegree := degZ_of_ne M p hp
    have hone : degZ O [O.one] = 0 := by
      have := degZ_of_ne M [O.one] (by rw [toPoly_one (M := M)]; exact one_ne_zero)
      rw [this, toPoly_one (M := M)]; simp
    have hnd : (tp p).natDegree ≤ N := by exact_mod_cast hN ▸ h2
    rw [ha, infVal_poly_mul hnd]
    have hd0 : ¬ degZ O p < 0 := by rw [hd]; omega
    simp only [valInf, hd0, ↓reduceIte, hone]
    rw [hd]
    by_cases hdN : (tp p).natDegree = N
    · have : ((tp p).natDegree : ℤ) + -(N : ℤ) = 0 := by omega
      simp only [this, ↓reduceIte]
      rw [M.sem_mul, M.sem_inv, sem_lcP M p, sem_lcP M [O.one], toPoly_one (M := M),
        leadingCoeff_one, inv_one, mul_one, ← hdN, coeff_natDegree]
    · have : ¬ (((tp p).natDegree : ℤ) + -(N : ℤ) = 0) := by omega
      simp only [this, ↓reduceIte, M.sem_zero]
      exact (coeff_eq_zero_of_natDegree_lt (by omega)).symm

section Table

variable {F : Type*} [Field F] [Algebra K[X] F] [FaithfulSMul K[X] F]
  {L : Type*} [CommRing L] [Algebra K[X] L] [FaithfulSMul K[X] L] [NzUnit K L]
  [Algebra F L] [IsScalarTower K[X] F L] [Algebra K L] [IsScalarTower K K[X] L]
  {θ : L} {k : ℕ} {fs : Row α}

/-- **`resTable` is the multiplication table of `R̄`** in the basis `w̄ᵢ`. -/
theorem resTable_isTable (S : Setup M θ k fs) {o : Ord α} (G : Good M k o) (es : List ℤ)
    (N : ND K F L (k + 1)) (hb : ∀ i : Fin (k + 1), N.b i = wv M θ k o i)
    (he : ∀ i : Fin (k + 1), N.e i = es.getD i 0)
    (hint : ∀ x, x ∈ ordOf M θ k o ↔ IsIntegral K[X] x) :
    IsTable M (k + 1) N.rbarBasis (resTable O (k + 1) fs o es) := by
  intro i j l
  have hwt : ∀ m : Fin (k + 1), N.wt m = algebraMap F L (tE K F ^ es.getD m 0) * wv M θ k o m := fun m ↦ by
    rw [ND.wt, hb, he]
  have hmem : ∀ m : Fin (k + 1), wv M θ k o m ∈ ordOf M θ k o := fun m ↦
    Submodule.subset_span ⟨m, rfl⟩
  have hprod := table_spec S G i.2 j.2
    ((hint _).2 (((hint _).1 (hmem i)).mul ((hint _).1 (hmem j))))
  rw [Finset.sum_range] at hprod
  set T : Fin (k + 1) → GPoly α := fun m ↦ ent m (tab (table O (k + 1) fs o) i j) with hT
  set cT : Fin (k + 1) → F := fun m ↦
    algebraMap K[X] F (tp (T m)) * tE K F ^ (es.getD i 0 + es.getD j 0 - es.getD m 0) with hcT
  set y : oInf K L := ⟨N.wt i, N.wt_mem i⟩ * ⟨N.wt j, N.wt_mem j⟩ with hy
  have hsum : (y : L) = ∑ m, algebraMap F L (cT m) * N.wt m := by
    simp only [hy, Subalgebra.coe_mul, hwt, hcT]
    have : algebraMap F L (tE K F ^ es.getD i 0) * wv M θ k o i *
        (algebraMap F L (tE K F ^ es.getD j 0) * wv M θ k o j) =
        algebraMap F L (tE K F ^ (es.getD i 0 + es.getD j 0)) *
          (wv M θ k o i * wv M θ k o j) := by
      rw [zpow_add₀ tE_ne_zero, map_mul]; ring
    rw [this, hprod, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply K[X] F L]
    have e : tE K F ^ (es.getD i 0 + es.getD j 0) = tE K F ^ (es.getD i 0 + es.getD j 0 -
        es.getD m 0) * tE K F ^ es.getD m 0 := by
      rw [← zpow_add₀ tE_ne_zero]; congr 1; ring
    rw [e, map_mul]; ring
  obtain ⟨c, hc, hyc⟩ := N.coords y.2
  have hcc : c = cT := N.coords_unique (hyc.symm.trans hsum)
  subst hcc
  have hrepr := N.repr_mk hc hsum l
  have hprodk : N.rbarBasis i * N.rbarBasis j = Ideal.Quotient.mk _ y := by
    rw [N.rbarBasis_apply, N.rbarBasis_apply, ← map_mul]
  rw [hprodk, hrepr]
  have hl : (((resTable O (k + 1) fs o es).getD i []).getD j []).getD l O.zero =
      valInf O (ent l (tab (table O (k + 1) fs o) i j)) [O.one]
        (es.getD i 0 + es.getD j 0 - es.getD l 0) := by
    simp only [resTable]
    rw [getD_map_range _ _ _ i.2, getD_map_range _ _ _ j.2, getD_map_range _ _ _ l.2]
  rw [hl, sem_valInf M (E := F) _ _ (hc l)]

end Table

end VerifiedRisch.R2
