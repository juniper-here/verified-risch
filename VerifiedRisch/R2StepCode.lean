import VerifiedRisch.R2MultU

/-!
# Round 2: what the step's tests and outputs are, as vectors (milestone 2, step 4b)

* `step_eq_none_iff`: `step` stops exactly when every vector in the span of `U` is divisible
  by `p`.
* `step_eq_some`: otherwise it returns `(p d, ech (U · N))`.
* `spanR_map_lcomb`: the rows `c · N` span the image of the span of `U` under `c ↦ Σ c_i N_i`.
-/

open Polynomial

set_option linter.unusedSectionVars false

namespace VerifiedRisch.R2

open GPoly Ech

variable {α K : Type*} [Field K] [Differential K] {O : COps α} (M : CField α K O)

lemma isZero_mod_iff (a pc : GPoly α) (hp : toPoly M pc ≠ 0) :
    GPoly.isZero O (divMod O a pc).2 = true ↔ toPoly M pc ∣ toPoly M a := by
  rw [isZero_iff M]
  constructor
  · intro h
    have := divMod_spec M a pc
    rw [h, add_zero] at this
    exact ⟨_, by rw [this, mul_comm]⟩
  · exact divMod_exact M a pc hp

/-- Vectors all of whose entries `p` divides. -/
def dvdSub (p : K[X]) : Submodule K[X] (ℕ → K[X]) where
  carrier := {v | ∀ j, p ∣ v j}
  add_mem' ha hb j := dvd_add (ha j) (hb j)
  zero_mem' _ := dvd_zero _
  smul_mem' c _ hv j := (hv j).mul_left c

lemma all_dvd_iff (U : List (Row α)) (pc : GPoly α) (hp : toPoly M pc ≠ 0) :
    (U.all fun c ↦ c.all fun a ↦ GPoly.isZero O (divMod O a pc).2) = true ↔
      ∀ v ∈ spanR M U, ∀ j, toPoly M pc ∣ v j := by
  simp only [List.all_eq_true, isZero_mod_iff M _ _ hp]
  constructor
  · intro h v hv
    refine (show spanR M U ≤ dvdSub (toPoly M pc) from (spanR_le_iff M _ _).2 ?_) hv
    intro r hr j
    show toPoly M pc ∣ toPoly M (ent j r)
    rw [ent, List.getD_eq_getElem?_getD]
    rcases lt_or_ge j r.length with hj | hj
    · rw [List.getElem?_eq_getElem hj, Option.getD_some]
      exact h r hr _ (List.getElem_mem hj)
    · rw [List.getElem?_eq_none hj]; simp
  · intro h c hc a ha
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ha
    have := h _ (mem_spanR M U hc) j
    simpa [rsem, ent, List.getD_eq_getElem?_getD, hj] using this

variable {n : ℕ} {fs : Row α}

lemma step_eq_none_iff (pc : GPoly α) (o : Ord α) (hp : toPoly M pc ≠ 0) :
    step O n fs pc o = none ↔ ∀ v ∈ spanR M (uRows O n fs pc o), ∀ j, toPoly M pc ∣ v j := by
  rw [← all_dvd_iff M _ pc hp, step]
  split_ifs with h <;> simp [h]

lemma step_eq_some {pc : GPoly α} {o o' : Ord α} (h : step O n fs pc o = some o') :
    o' = (GPoly.mul O pc o.1, ech O n ((uRows O n fs pc o).map fun c ↦ lcomb O c o.2)) := by
  rw [step] at h
  split_ifs at h
  exact (Option.some.inj h).symm

/-- A list is its own `getD` along `range`. -/
lemma map_range_getD {β : Type*} (l : List β) (d : β) :
    (List.range l.length).map (fun i ↦ l.getD i d) = l := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp [List.getD_eq_getElem?_getD, h2]

lemma mem_spanR_iff_sum (l : List (Row α)) (v : ℕ → K[X]) :
    v ∈ spanR M l ↔ ∃ c : ℕ → K[X], v = ∑ i ∈ Finset.range l.length, c i • rsem M (l.getD i []) := by
  conv_lhs => rw [← map_range_getD l []]
  exact mem_spanR_map_range M _ _ v

/-- `c ↦ Σ_{i<n} c_i N_i`. -/
noncomputable def comb (n : ℕ) (N : List (Row α)) : (ℕ → K[X]) →ₗ[K[X]] (ℕ → K[X]) where
  toFun c := ∑ i ∈ Finset.range n, c i • rsem M (N.getD i [])
  map_add' a b := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' a b := by simp [Finset.smul_sum, smul_smul]

lemma comb_apply (n : ℕ) (N : List (Row α)) (c : ℕ → K[X]) :
    comb M n N c = ∑ i ∈ Finset.range n, c i • rsem M (N.getD i []) := rfl

lemma spanR_map (f : Row α → Row α) (φ : (ℕ → K[X]) →ₗ[K[X]] (ℕ → K[X]))
    (hf : ∀ r, rsem M (f r) = φ (rsem M r)) (l : List (Row α)) :
    spanR M (l.map f) = (spanR M l).map φ := by
  induction l with
  | nil => simp [spanR]
  | cons r l ih =>
    rw [List.map_cons, spanR, spanR, ih, Submodule.map_sup, Submodule.map_span,
      Set.image_singleton, hf]

lemma spanR_map_lcomb (N : List (Row α)) (l : List (Row α)) :
    spanR M (l.map fun c ↦ lcomb O c N) = (spanR M l).map (comb M N.length N) :=
  spanR_map M _ _ (fun r ↦ by rw [rsem_eq_sum_getD, comb_apply]) l

end VerifiedRisch.R2
