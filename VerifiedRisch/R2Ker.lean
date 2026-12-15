import VerifiedRisch.R2Vec

/-!
# Round 2: kernels modulo given moduli (milestone 2, step 4c)

`mem_kerMod`: the rows of `kerMod O m n Ms q` span exactly the vectors `c` supported on `[0, n)`
with `q_j ∣ Σ_i c_i M_ij` for every column `j < m`. The proof: the rows `[M_i | e_i]` and
`[q_j e_j | 0]` span the pairs `(u, c)` with `q_j ∣ u_j - (c M)_j` (`spanR_kerIn`); an echelon form
keeps the span, and in an echelon list the vectors that vanish on the first `m` columns are
spanned by the rows that do (`filter_spanR`).
-/

open Polynomial Submodule

set_option linter.unusedSectionVars false

namespace VerifiedRisch.R2

open GPoly Ech

variable {α K : Type*} [Field K] [Differential K] {O : COps α} (M : CField α K O)

/-- The pairs `(u, c)` with `u_j ≡ (c M)_j` modulo `q_j`. -/
noncomputable def pker (m n : ℕ) (Ms : List (Row α)) (q : ℕ → GPoly α) :
    Submodule K[X] (ℕ → K[X]) where
  carrier := {u | u ∈ supp (m + n) ∧ ∀ j < m,
    toPoly M (q j) ∣ u j - ∑ i ∈ Finset.range n, u (m + i) * toPoly M (mat Ms i j)}
  add_mem' {a b} ha hb := ⟨add_mem ha.1 hb.1, fun j hj ↦ by
    have := dvd_add (ha.2 j hj) (hb.2 j hj)
    convert this using 1
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]; ring⟩
  zero_mem' := ⟨zero_mem _, fun j _ ↦ by simp⟩
  smul_mem' c a ha := ⟨smul_mem _ c ha.1, fun j hj ↦ by
    have := Dvd.dvd.mul_left (ha.2 j hj) c
    convert this using 1
    simp only [Pi.smul_apply, smul_eq_mul, mul_sub, Finset.mul_sum]; ring_nf⟩

lemma spanR_kerIn (m n : ℕ) (Ms : List (Row α)) (q : ℕ → GPoly α) :
    spanR M (kerIn O m n Ms q) = pker M m n Ms q := by
  apply le_antisymm
  · rw [spanR_le_iff]
    intro r hr
    simp only [kerIn, List.mem_append, List.mem_map, List.mem_range] at hr
    rcases hr with ⟨i, hi, rfl⟩ | ⟨j0, hj0, rfl⟩
    · refine ⟨fun k hk ↦ by rw [rsem_mkRow, ite_eq_right_iff]; omega, fun j hj ↦ ?_⟩
      simp only [rsem_mkRow]
      rw [Finset.sum_eq_single i]
      · simp [hi, hj, M.sem_one, show j < m + n by omega]
      · intro b _ hb; simp [hb]
      · simp [hi]
    · refine ⟨fun k hk ↦ by rw [rsem_mkRow, ite_eq_right_iff]; omega, fun j hj ↦ ?_⟩
      simp only [rsem_mkRow]
      rw [Finset.sum_eq_zero (fun i _ ↦ by simp [show m + i ≠ j0 by omega])]
      by_cases h : j = j0
      · subst h; simp [show j < m + n by omega]
      · simp [h]
  · intro u ⟨hs, hd⟩
    choose! e he using hd
    have key : u = (∑ i ∈ Finset.range n, u (m + i) • rsem M (mkRow (m + n) fun j ↦
        if j < m then mat Ms i j else if j = m + i then [O.one] else [])) +
        ∑ j ∈ Finset.range m, e j • rsem M (mkRow (m + n) fun k ↦ if k = j then q j else []) := by
      funext k
      simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, rsem_mkRow,
        apply_ite (toPoly M), toPoly_nil]
      rcases lt_or_ge k (m + n) with hk | hk
      · simp only [hk, ite_true]
        rcases lt_or_ge k m with hkm | hkm
        · simp only [hkm, ite_true, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_range]
          linear_combination he k hkm
        · have h1 : ∀ j ∈ Finset.range m, e j * (if k = j then toPoly M (q j) else
              0) = 0 := fun j hj ↦ by
            simp [show k ≠ j by simp at hj; omega]
          rw [Finset.sum_eq_zero h1, Finset.sum_eq_single (k - m)]
          · rw [show m + (k - m) = k by omega]
            simp [show ¬ k < m by omega, M.sem_one]
          · intro b _ hb; simp [show ¬ k < m by omega, show k ≠ m + b by omega]
          · simp; omega
      · rw [hs k hk]
        simp [show ¬ k < m + n by omega]
    rw [key, kerIn, spanR_append]
    refine add_mem (mem_sup_left ?_) (mem_sup_right ?_)
    · exact (mem_spanR_map_range M _ _ _).2 ⟨_, rfl⟩
    · exact (mem_spanR_map_range M _ _ _).2 ⟨_, rfl⟩

lemma take_all_isZero (m : ℕ) (r : Row α) :
    (r.take m).all (GPoly.isZero O) = true ↔ rsem M r ∈ lowZero m := by
  rw [List.all_eq_true]
  constructor
  · intro h i hi
    simp only [rsem, ent, List.getD_eq_getElem?_getD]
    cases hr : r[i]? with
    | none => rfl
    | some a =>
      refine (isZero_iff M a).1 (h a ?_)
      rw [List.mem_iff_getElem?]
      exact ⟨i, by rw [List.getElem?_take]; simp [hi, hr]⟩
  · intro h a ha
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 ha
    rw [List.getElem?_take] at hi
    split_ifs at hi with him
    · have := h i him
      simp only [rsem, ent, List.getD_eq_getElem?_getD, hi, Option.getD_some] at this
      exact (isZero_iff M a).2 this

/-- In an echelon list, the vectors that vanish on the first `m` columns are spanned by the rows
that do. -/
lemma filter_spanR (m : ℕ) {j : ℕ} {L : List (Row α)} (hE : IsEch M j L) :
    spanR M L ⊓ lowZero m ≤ spanR M (L.filter fun r ↦ (r.take m).all (GPoly.isZero O)) := by
  induction L generalizing j with
  | nil => simp [spanR]
  | cons r L ih =>
    obtain ⟨c, -, h1, h2, h3⟩ := hE
    rintro v ⟨hv, hz⟩
    obtain ⟨x, hx, w, hw, rfl⟩ := mem_sup.1 hv
    obtain ⟨a, rfl⟩ := mem_span_singleton.1 hx
    have hwc : w ∈ lowZero (c + 1) := h3.spanR_le M hw
    by_cases hP : (r.take m).all (GPoly.isZero O) = true
    · have hr : rsem M r ∈ lowZero m := (take_all_isZero M m r).1 hP
      have hw' : w ∈ lowZero m := by
        have := sub_mem hz (smul_mem _ a hr)
        simpa using this
      simp only [List.filter_cons, hP, ite_true, spanR]
      exact add_mem (mem_sup_left (smul_mem _ _ (mem_span_singleton_self _)))
        (mem_sup_right (ih h3 ⟨hw, hw'⟩))
    · simp only [List.filter_cons, hP, Bool.false_eq_true, ite_false]
      have hcm : c < m := by
        by_contra hcm
        exact hP ((take_all_isZero M m r).2 fun i hi ↦ h1 i (by omega))
      have ha : a = 0 := by
        have h := hz c hcm
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hwc c (by omega), add_zero] at h
        exact (mul_eq_zero.1 h).resolve_right h2
      subst ha
      rw [zero_smul, zero_add] at hz ⊢
      exact ih h3 ⟨hw, hz⟩

/-- The shift by `m` columns. -/
def shiftL (m : ℕ) : (ℕ → K[X]) →ₗ[K[X]] (ℕ → K[X]) where
  toFun u i := u (i + m)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma spanR_map_drop (m : ℕ) (L : List (Row α)) :
    spanR M (L.map (List.drop m)) = (spanR M L).map (shiftL m) := by
  induction L with
  | nil => simp [spanR]
  | cons r L ih =>
    rw [List.map_cons, spanR, spanR, ih, Submodule.map_sup, Submodule.map_span,
      Set.image_singleton]
    have : shiftL m (rsem M r) = rsem M (r.drop m) := by
      funext i; exact (rsem_drop M m r i).symm
    rw [this]

/-- **The kernel modulo `q`.** -/
theorem mem_kerMod (m n : ℕ) (Ms : List (Row α)) (q : ℕ → GPoly α) (v : ℕ → K[X]) :
    v ∈ spanR M (kerMod O m n Ms q) ↔ v ∈ supp n ∧
      ∀ j < m, toPoly M (q j) ∣ ∑ i ∈ Finset.range n, v i * toPoly M (mat Ms i j) := by
  have hrows : ∀ r ∈ kerIn O m n Ms q, rsem M r ∈ supp (m + n) := fun r hr ↦
    ((spanR_le_iff M _ _).1 (spanR_kerIn M m n Ms q).le r hr).1
  have hspan := spanR_ech M (m + n) _ hrows
  rw [spanR_kerIn] at hspan
  have hE := isEch_ech M (m + n) (kerIn O m n Ms q)
  set L := ech O (m + n) (kerIn O m n Ms q)
  set F := L.filter fun r ↦ (r.take m).all (GPoly.isZero O)
  have hF : spanR M F = spanR M L ⊓ lowZero m := by
    refine le_antisymm (le_inf ?_ ?_) (filter_spanR M m hE)
    · rw [spanR_le_iff]; intro r hr; exact mem_spanR M L (List.mem_of_mem_filter hr)
    · rw [spanR_le_iff]; intro r hr
      exact (take_all_isZero M m r).1 (by simpa using (List.mem_filter.1 hr).2)
  rw [kerMod, spanR_map_drop, hF, hspan]
  constructor
  · rintro ⟨u, ⟨⟨hs, hd⟩, hz⟩, rfl⟩
    refine ⟨fun i hi ↦ hs _ (by omega), fun j hj ↦ ?_⟩
    have := hd j hj
    rw [hz j hj, zero_sub, dvd_neg] at this
    simpa [shiftL, add_comm] using this
  · rintro ⟨hs, hd⟩
    refine ⟨fun i ↦ if i < m then 0 else v (i - m), ⟨⟨fun i hi ↦ ?_, fun j hj ↦ ?_⟩,
      fun i hi ↦ by simp [hi]⟩, ?_⟩
    · simp only [show ¬ i < m by omega, ite_false]; exact hs _ (by omega)
    · simp only [hj, ite_true, zero_sub, dvd_neg, show ∀ i, ¬ m + i < m from fun i ↦ by omega,
        ite_false, Nat.add_sub_cancel_left]
      exact hd j hj
    · funext i; simp [shiftL]

end VerifiedRisch.R2
