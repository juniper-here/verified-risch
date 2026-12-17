import VerifiedRisch.R2IdealInv

/-!
# Fractional ideals as lattices in the powers of `θ` (milestone 2, step 6b)

`idLat o I` writes the ideal `I` of the order `o` as a lattice `(d, N)` in the powers of `θ`, the
input of `normLat`. `ordOf_idLat`: it spans `fracI I`; `li_idLat`: its basis is free when the
rows of `I` have nonzero determinant.
-/

open Polynomial Submodule

set_option linter.unusedSectionVars false

namespace VerifiedRisch.R2

open GPoly Ech Round2

variable {α K : Type*} [Field K] [Differential K] {O : COps α} {M : CField α K O}
variable {L : Type*} [Field L] [Algebra K[X] L] [NoZeroSMulDivisors K[X] L] {θ : L} {k : ℕ}

omit [NoZeroSMulDivisors K[X] L] in
lemma ev_mkRow_ent (r : Row α) :
    ev M θ (k + 1) (mkRow (k + 1) fun l ↦ ent l r) = ev M θ (k + 1) r := by
  simp only [ev_eq_evF]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [rsem_mkRow]
  simp only [Finset.mem_range.1 hj, ↓reduceIte]
  rfl

omit [NoZeroSMulDivisors K[X] L] in
lemma ev_lcomb (n : ℕ) (c : Row α) (rs : List (Row α)) :
    ev M θ n (lcomb O c rs) = ∑ m ∈ Finset.range rs.length,
      algebraMap K[X] L (rsem M c m) * ev M θ n (rs.getD m []) := by
  simp only [ev_eq_evF, rsem_eq_sum_getD, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum,
    map_mul, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

variable {fs : Row α} (S : Setup M θ k fs) {o : Ord α} (G : Good M k o)
  (Ob : Subalgebra K[X] L) (hO : ∀ x, x ∈ Ob ↔ x ∈ ordOf M θ k o)

lemma coe_eltSum (c : ℕ → K[X]) : (elt S G Ob hO c : L) =
    ∑ m ∈ Finset.range (k + 1), algebraMap K[X] L (c m) * wv M θ k o m := by
  simp only [elt, AddSubmonoidClass.coe_finsetSum, SetLike.val_smul, obasis_apply]
  simp only [Algebra.smul_def]
  exact Fin.sum_univ_eq_sum_range (fun m ↦ algebraMap K[X] L (c m) * wv M θ k o m) (k + 1)

lemma rsem_nil : rsem M ([] : Row α) = 0 := funext fun j ↦ by simp [rsem, ent]

/-- The basis vectors of `idLat o I` are those of `fracI I`. -/
lemma wv_idLat (I : Idl α) (i : ℕ) :
    wv M θ k (idLat O (k + 1) o I) i = fsem M S G Ob hO I.1 (rsem M (I.2.getD i [])) := by
  have hd : algebraMap K[X] L (toPoly M o.1) ≠ 0 :=
    (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective K[X] L)).2 G.d0
  have key : ∀ c : Row α, ev M θ (k + 1) (mkRow (k + 1) fun l ↦ ent l (lcomb O c o.2)) =
      algebraMap K[X] L (toPoly M o.1) * (elt S G Ob hO (rsem M c) : L) := by
    intro c
    rw [ev_mkRow_ent, ev_lcomb, coe_eltSum, Finset.mul_sum, G.length]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [wv_eq_inv]
    field_simp
  rw [wv_eq_inv, fsem_apply, idLat]
  dsimp only
  rw [toPoly_mul, map_mul, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getD_eq_getElem?_getD]
  rcases h : I.2[i]? with _ | c
  · simp only [Option.map_none, Option.getD_none, rsem_nil, elt_zero, ZeroMemClass.coe_zero,
      mul_zero]
    simp [ev_eq_evF, rsem, ent]
  · simp only [Option.map_some, Option.getD_some, key]
    field_simp

/-- **`idLat` spans the ideal.** -/
theorem ordOf_idLat (I : Idl α) (hl : I.2.length = k + 1) :
    ordOf M θ k (idLat O (k + 1) o I) = fracI M S G Ob hO I := by
  rw [ordOf, fracI_eq_span]
  congr 1
  ext x
  simp only [Set.mem_range, Set.mem_ofPred_eq, wv_idLat S G Ob hO]
  constructor
  · rintro ⟨i, rfl⟩
    refine ⟨_, ?_, rfl⟩
    rw [List.getD_eq_getElem _ _ (by rw [hl]; exact i.2)]
    exact List.getElem_mem _
  · rintro ⟨r, hr, rfl⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hr
    exact ⟨⟨i, hl ▸ hi⟩, by simp [List.getElem?_eq_getElem hi]⟩

include S G Ob hO in
/-- **`idLat`'s basis is free** when the rows of `I` have nonzero determinant. -/
theorem li_idLat {I : Idl α} (hI : RowsOK M (k + 1) I) (hd : toPoly M I.1 ≠ 0)
    (hq : (matOf M (k + 1) I.2).det ≠ 0) :
    LinearIndependent K[X] fun i : Fin (k + 1) ↦ wv M θ k (idLat O (k + 1) o I) i := by
  refine Fintype.linearIndependent_iff.2 fun g hg ↦ ?_
  set v : ℕ → K[X] := ∑ i : Fin (k + 1), g i • rsem M (I.2.getD i [])
  have hmem : ∀ i : Fin (k + 1), rsem M (I.2.getD i []) ∈ supp (k + 1) := fun i j hj ↦ by
    rw [List.getD_eq_getElem?_getD]
    rcases h : I.2[(i : ℕ)]? with _ | c
    · simp [rsem, ent]
    · exact hI c (List.mem_of_getElem? h) j hj
  have hv : v ∈ supp (k + 1) := Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (hmem i)
  have h1 : fsem M S G Ob hO I.1 v = 0 := by
    rw [map_sum]
    simpa [wv_idLat S G Ob hO] using hg
  have hb : algebraMap K[X] L (toPoly M I.1) ≠ 0 :=
    (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective K[X] L)).2 hd
  have h2 : elt S G Ob hO v = 0 := by
    rw [fsem_apply, mul_eq_zero] at h1
    rcases h1 with h1 | h1
    · exact absurd (inv_eq_zero.1 h1) hb
    · exact Subtype.ext h1
  have h3 : v = 0 := by rw [← crd_elt S G Ob hO hv, h2, ← elt_zero S G Ob hO,
    crd_elt S G Ob hO (zero_mem _)]
  have h4 : Matrix.vecMul g (matOf M (k + 1) I.2) = 0 := by
    funext j
    have := congrFun h3 j
    simpa [v, Matrix.vecMul, dotProduct, matOf, Finset.sum_apply, mul_comm] using this
  exact congrFun (Matrix.eq_zero_of_vecMul_eq_zero hq h4)

end VerifiedRisch.R2
