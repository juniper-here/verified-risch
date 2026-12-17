import VerifiedRisch.R2NormSemL

/-!
# A basis normal at infinity: the reduced rows (milestone 2, step 4e)

After `nrmT`, row `i` is `Σ_k U_ik [R_k | N_W,k]`. `wv_rel`: the new basis is `w'_i = Σ_k U_ik w_k`.
`rsem_rel`: its left half is `R'_ij = Σ_k U_ik R_kj`.
-/

open Polynomial

set_option linter.unusedSectionVars false

namespace VerifiedRisch.R2

open GPoly Ech

variable {α K : Type*} [Field K] [Differential K] {O : COps α} {M : CField α K O}
variable {L : Type*} [CommRing L] [IsReduced L] [Algebra K[X] L] [NzUnit K L] {θ : L} {k : ℕ}

lemma getD_map_lt {β γ : Type*} (l : List β) (f : β → γ) (d : γ) (d' : β) {i : ℕ} (hi : i < l.length) :
    (l.map f).getD i d = f (l.getD i d') := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hi]

variable {NW P rows : List (Row α)} (hlen : rows.length = k + 1) (hP : P.length = k + 1)
  (U : Matrix (Fin (k + 1)) (Fin (k + 1)) K[X])
  (hU : ∀ m : Fin (k + 1), rsem M (rw' rows m) =
    ∑ k' : Fin (k + 1), U m k' • rsem M (rw' (augRows O (k + 1) NW P) k'))

include hP hU in
lemma rsem_rel (i j : Fin (k + 1)) :
    rsem M (rows.getD i []) j = ∑ k', U i k' * (matOf M (k + 1) NW * (matOf M (k + 1) P).adjugate) k' j := by
  have := congrFun (hU i) j
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at this
  rw [this]
  refine Finset.sum_congr rfl fun k' _ ↦ ?_
  rw [rsem_aug_left M hP]

include hlen hU in
lemma wv_rel (dW : GPoly α) (i : Fin (k + 1)) :
    wv M θ k (dW, rows.map fun r ↦ mkRow (k + 1) fun l ↦ ent (k + 1 + l) r) i =
      ∑ k', U i k' • wv M θ k (dW, NW) k' := by
  have hw : ∀ (o : Ord α) (i : ℕ), wv M θ k o i = Ring.inverse (algebraMap K[X] L (toPoly M o.1)) *
      ∑ l ∈ Finset.range (k + 1), algebraMap K[X] L (rsem M (o.2.getD i []) l) * θ ^ l :=
    fun _ _ ↦ rfl
  simp_rw [hw, Algebra.smul_def, ← mul_assoc, mul_comm (algebraMap K[X] L (U i _)), mul_assoc,
    ← Finset.mul_sum]
  congr 1
  rw [getD_map_lt _ _ _ [] (by rw [hlen]; exact i.2)]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  have hl := Finset.mem_range.1 hl
  rw [rsem_mkRow]
  simp only [hl, ↓reduceIte]
  have := congrFun (hU i) (k + 1 + l)
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at this
  change algebraMap K[X] L (rsem M (rows.getD i []) (k + 1 + l)) * θ ^ l = _
  rw [this, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k' _ ↦ ?_
  rw [show k + 1 + l = k + 1 + (⟨l, hl⟩ : Fin (k + 1)) from rfl, rsem_aug_right, map_mul]
  ring

end VerifiedRisch.R2
