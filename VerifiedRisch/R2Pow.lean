import VerifiedRisch.R2Vec

/-!
# Round 2: products in `K[t][θ]` (milestone 2, step 4b)

`θ` is a root of `F = θ^n + f_{n-1} θ^{n-1} + ⋯ + f_0` (`f_j ∈ K[t]`) in a `K[t]`-algebra `L`; a
row `v` supported on `[0, n)` denotes `ev v = Σ_j v_j θ^j`. `ev_pmul`: `pmul` multiplies.
-/

open Polynomial

set_option linter.unusedSectionVars false

namespace VerifiedRisch.R2

open GPoly Ech

variable {α K : Type*} [Field K] [Differential K] {O : COps α} (M : CField α K O)

lemma sum_range_extend {β : Type*} [AddCommMonoid β] {f : ℕ → β} {N0 N : ℕ} (hN : N0 ≤ N)
    (hf : ∀ j, N0 ≤ j → f j = 0) : ∑ j ∈ Finset.range N, f j = ∑ j ∈ Finset.range N0, f j := by
  refine (Finset.sum_subset (Finset.range_subset_range.2 hN) fun j hj hj' ↦ hf j ?_).symm
  simpa using hj'

lemma rsem_of_length_le (r : Row α) {j : ℕ} (hj : r.length ≤ j) : rsem M r j = 0 := by
  simp [rsem, ent, List.getD_eq_getElem?_getD, List.getElem?_eq_none hj]

variable {L : Type*} [CommRing L] [Algebra K[X] L] (θ : L)

/-- `Σ_{j<n} v_j θ^j`. -/
noncomputable def ev (n : ℕ) (v : Row α) : L :=
  ∑ j ∈ Finset.range n, algebraMap K[X] L (rsem M v j) * θ ^ j

/-- The polynomial in `θ` a row denotes, whatever its length. -/
noncomputable def horner (v : Row α) : L :=
  ∑ j ∈ Finset.range v.length, algebraMap K[X] L (rsem M v j) * θ ^ j

lemma ev_rAdd (n : ℕ) (a b : Row α) : ev M θ n (rAdd O a b) = ev M θ n a + ev M θ n b := by
  simp [ev, rsem_rAdd, add_mul, Finset.sum_add_distrib]

lemma ev_rSmul (n : ℕ) (c : GPoly α) (a : Row α) :
    ev M θ n (rSmul O c a) = algebraMap K[X] L (toPoly M c) * ev M θ n a := by
  simp [ev, rsem_rSmul, Finset.mul_sum, mul_assoc]

lemma ev_rNeg (n : ℕ) (a : Row α) : ev M θ n (rNeg O a) = -ev M θ n a := by
  simp [ev, rsem_rNeg, Finset.sum_neg_distrib]

lemma horner_eq_ev {n : ℕ} (v : Row α) (hv : rsem M v ∈ supp n) :
    horner M θ v = ev M θ n v := by
  rw [horner, ev, ← sum_range_extend (N := v.length + n) (by omega)
      (fun j hj ↦ by rw [rsem_of_length_le M v hj, map_zero, zero_mul]),
    ← sum_range_extend (N0 := n) (N := v.length + n) (by omega)
      (fun j hj ↦ by rw [hv j hj, map_zero, zero_mul])]

lemma horner_cons (a : GPoly α) (r : Row α) :
    horner M θ (a :: r) = algebraMap K[X] L (toPoly M a) + θ * horner M θ r := by
  rw [horner, List.length_cons, Finset.sum_range_succ', horner, Finset.mul_sum]
  simp only [rsem_cons_succ, rsem_cons_zero, pow_zero, mul_one, pow_succ]
  rw [add_comm]; congr 1
  refine Finset.sum_congr rfl fun j _ ↦ by ring

variable {θ}
variable (k : ℕ) (fs : Row α) (hfs : rsem M fs ∈ supp (k + 1))
  (hθ : θ ^ (k + 1) = -∑ j ∈ Finset.range (k + 1), algebraMap K[X] L (rsem M fs j) * θ ^ j)
include hfs

lemma mulY_supp (v : Row α) : rsem M (mulY O (k + 1) fs v) ∈ supp (k + 1) := by
  intro j hj
  rw [mulY, rsem_rAdd, rsem_rNeg, rsem_rSmul]
  simp only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, hfs j hj, smul_zero, neg_zero, add_zero]
  cases j with
  | zero => omega
  | succ j => rw [rsem_cons_succ, rsem_take]; split_ifs <;> first | omega | rfl

include hθ

lemma ev_mulY (v : Row α) :
    ev M θ (k + 1) (mulY O (k + 1) fs v) = θ * ev M θ (k + 1) v := by
  rw [mulY, ev_rAdd, ev_rNeg, ev_rSmul]
  have h1 : ev M θ (k + 1) ([] :: v.take (k + 1 - 1)) =
      ∑ j ∈ Finset.range k, algebraMap K[X] L (rsem M v j) * θ ^ (j + 1) := by
    rw [ev, Finset.sum_range_succ']
    simp only [rsem_cons_succ, rsem_cons_zero, toPoly_nil, map_zero, zero_mul, add_zero,
      rsem_take, Nat.add_sub_cancel]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    simp [Finset.mem_range.1 hj]
  have h2 : (ev M θ (k + 1) fs) = -θ ^ (k + 1) := by rw [hθ, ev, neg_neg]
  rw [h1, h2, ev, Finset.mul_sum, Finset.sum_range_succ _ k]
  simp only [Nat.add_sub_cancel, rsem, mul_neg, neg_neg]
  rw [show θ * (algebraMap K[X] L (toPoly M (ent k v)) * θ ^ k) =
    algebraMap K[X] L (toPoly M (ent k v)) * θ ^ (k + 1) by ring]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ by ring

/-- **`pmul` multiplies** (for a reduced second factor). -/
theorem pmul_spec (r s : Row α) (hs : rsem M s ∈ supp (k + 1)) :
    rsem M (pmul O (k + 1) fs r s) ∈ supp (k + 1) ∧
      ev M θ (k + 1) (pmul O (k + 1) fs r s) = horner M θ r * ev M θ (k + 1) s := by
  induction r with
  | nil =>
    refine ⟨fun j _ ↦ by simp [pmul], by simp [pmul, horner, ev]⟩
  | cons a r ih =>
    obtain ⟨ih1, ih2⟩ := ih
    refine ⟨?_, ?_⟩
    · rw [pmul, rsem_rAdd, rsem_rSmul]
      exact add_mem (Submodule.smul_mem _ _ hs) (mulY_supp M k fs hfs _)
    · rw [pmul, ev_rAdd, ev_rSmul, ev_mulY M k fs hfs hθ _, ih2, horner_cons]
      ring

end VerifiedRisch.R2
