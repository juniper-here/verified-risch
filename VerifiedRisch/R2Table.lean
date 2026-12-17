import VerifiedRisch.R2Sem

/-!
# Round 2: the multiplication table is right (milestone 2, step 4b)

`table_spec`: when the order is closed under products, `w_i w_l = Σ_m tab(i, l)_m w_m`.
-/

open Polynomial

set_option linter.unusedSectionVars false

namespace VerifiedRisch.R2

open GPoly Ech

variable {α K : Type*} [Field K] [Differential K] {O : COps α} {M : CField α K O}
variable {L : Type*} [CommRing L] [Algebra K[X] L] [NzUnit K L] {θ : L} {k : ℕ}

lemma getD_map_of_nil {β : Type*} (f : β → β) (l : List β) (d : β) (hf : f d = d) (i : ℕ) :
    (l.map f).getD i d = f (l.getD i d) := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getD_eq_getElem?_getD]
  cases l[i]? <;> simp [hf]

lemma IsTri.smul {n j : ℕ} {L' : List (Row α)} (c : GPoly α) (hc : toPoly M c ≠ 0)
    (h : IsTri M n j L') : IsTri M n j (L'.map (rSmul O c)) := by
  induction L' generalizing j with
  | nil => exact h
  | cons r L' ih =>
    obtain ⟨h1, h2, h3⟩ := h
    refine ⟨fun i hi ↦ ?_, ?_, ih h3⟩
    · rw [rsem_rSmul, Pi.smul_apply, h1 i hi, smul_zero]
    · rw [rsem_rSmul, Pi.smul_apply, smul_eq_mul]; exact mul_ne_zero hc h2

lemma evF_sub (f g : ℕ → K[X]) : evF θ k (f - g) = evF θ k f - evF θ k g := by
  simp [evF, sub_mul, Finset.sum_sub_distrib]

lemma mem_ordOf_iff (o : Ord α) (x : L) :
    x ∈ ordOf M θ k o ↔ ∃ c : ℕ → K[X], x = ∑ m ∈ Finset.range (k + 1), c m • wv M θ k o m := by
  rw [ordOf, Submodule.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨c, rfl⟩
    refine ⟨fun i ↦ if h : i < k + 1 then c ⟨i, h⟩ else 0, ?_⟩
    rw [Finset.sum_range (fun i ↦ (if h : i < k + 1 then c ⟨i, h⟩ else 0) • wv M θ k o i)]
    simp [Fin.is_le]
  · rintro ⟨c, rfl⟩
    exact ⟨fun i ↦ c i, by rw [Finset.sum_range (fun i ↦ c i • wv M θ k o i)]⟩

lemma wv_mul_wv {fs : Row α} (S : Setup M θ k fs) {o : Ord α} (G : Good M k o) (i l : ℕ) :
    algebraMap K[X] L (toPoly M o.1) * (algebraMap K[X] L (toPoly M o.1) *
      (wv M θ k o i * wv M θ k o l)) =
      evF θ k (rsem M (pmul O (k + 1) fs (o.2.getD i []) (o.2.getD l []))) := by
  have hd' : IsUnit (algebraMap K[X] L (toPoly M o.1)) := NzUnit.isUnit_algebraMap G.d0
  have := (pmul_spec M k fs S.hfs S.hθ (o.2.getD i []) (o.2.getD l []) (rsem_getD_supp G l)).2
  rw [horner_eq_ev M θ _ (rsem_getD_supp G i)] at this
  change _ = ev M θ (k + 1) _
  rw [this, wv, wv]
  have h := Ring.mul_inverse_cancel _ hd'
  generalize Ring.inverse (algebraMap K[X] L (toPoly M o.1)) = u at h ⊢
  generalize algebraMap K[X] L (toPoly M o.1) = d at h ⊢
  generalize ev M θ (k + 1) (o.2.getD i []) = a
  generalize ev M θ (k + 1) (o.2.getD l []) = b
  linear_combination (a * b * (d * u + 1)) * h

/-- **The table**: `w_i w_l = Σ_m tab(i, l)_m w_m` when the order is closed under products. -/
theorem table_spec {fs : Row α} (S : Setup M θ k fs) {o : Ord α} (G : Good M k o) {i l : ℕ}
    (hi : i < k + 1) (hl : l < k + 1) (hmul : wv M θ k o i * wv M θ k o l ∈ ordOf M θ k o) :
    wv M θ k o i * wv M θ k o l = ∑ m ∈ Finset.range (k + 1),
      toPoly M (ent m (tab (table O (k + 1) fs o) i l)) • wv M θ k o m := by
  obtain ⟨c, hc⟩ := (mem_ordOf_iff o _).1 hmul
  have hL := G.length
  -- the target vector equals `Σ_m c_m (d N_m)`
  have hv : rsem M (pmul O (k + 1) fs (o.2.getD i []) (o.2.getD l [])) =
      ∑ m ∈ Finset.range (k + 1), c m • rsem M ((o.2.map (rSmul O o.1)).getD m []) := by
    have hsupp : ∑ m ∈ Finset.range (k + 1), c m • rsem M ((o.2.map (rSmul O o.1)).getD m []) ∈
        supp (k + 1) := Submodule.sum_mem _ fun m _ ↦ Submodule.smul_mem _ _ (by
          rw [getD_map_of_nil _ _ _ rfl, rsem_rSmul]
          exact Submodule.smul_mem _ _ (rsem_getD_supp G m))
    have h1 := (pmul_spec M k fs S.hfs S.hθ (o.2.getD i []) (o.2.getD l [])
      (rsem_getD_supp G l)).1
    refine sub_eq_zero.1 (S.evF_eq_zero (sub_mem h1 hsupp) ?_)
    rw [evF_sub, ← wv_mul_wv S G i l, hc, d_mul_sum_wv o G.d0 c, evF_sum, evF_sum, Finset.mul_sum,
      sub_eq_zero]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [getD_map_of_nil _ _ _ rfl, rsem_rSmul, ← one_smul K[X] (rsem M (o.2.getD m [])), smul_smul,
      mul_one]
    rw [show (toPoly M o.1 • rsem M (o.2.getD m [])) =
      ∑ x ∈ ({0} : Finset ℕ), toPoly M o.1 • rsem M (o.2.getD m []) by simp, evF_sum]
    simp only [Finset.sum_singleton, one_smul]
    ring
  have htab : tab (table O (k + 1) fs o) i l =
      solve O (o.2.map (rSmul O o.1)) (pmul O (k + 1) fs (o.2.getD i []) (o.2.getD l [])) := by
    have hi' : i < o.2.length := by omega
    have hl' : l < o.2.length := by omega
    simp [tab, table, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hi',
      List.getElem?_eq_getElem hl']
  rw [hc]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  rw [htab, solve_spec M _ (k + 1) _ c (IsTri.smul _ G.d0 G.tri) (by rw [List.length_map, hL]; exact hv)
    m (by rw [List.length_map]; simpa [hL] using hm)]

end VerifiedRisch.R2
