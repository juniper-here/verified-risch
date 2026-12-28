import VerifiedRisch.ConstNull
import VerifiedRisch.Spec

/-!
# Spanning lists for conditions on constants

A parametric problem asks for all lists of constants `x₀, …, x_{m-1}` that make some combination
solvable. `SpanSpec M m adm Bs` says that the list `Bs` of constant vectors answers it: the
constants with `adm x` are exactly the constant combinations of `Bs`.

* `spanSpec_null`: the constant solutions of a linear system over `K` (`constNull`).
* `spanSpec_comp`: conditions are added one at a time. If `Bs` spans `adm` and `Cs` spans a second
  condition `P`, read on the combinations of `Bs`, then `Cs.map (vcomb O m Bs)` spans
  `adm x ∧ P x`.
* `prdeAdm`: the constants `c` for which `y′ + a y = Σ cᵢ bᵢ` has a solution (`prdeAdm_spec`, from
  the field's parametric Risch equation).
-/

open Polynomial Differential

namespace VerifiedRisch

variable {α : Type*}

/-- The combination `Σₗ γₗ Bsₗ` of vectors of length `m`. -/
def vcomb (O : COps α) (m : ℕ) (Bs : List (List α)) (γ : List α) : List α :=
  (List.range m).map fun j ↦ dotC O Bs.length γ (Bs.map fun β ↦ β.getD j O.zero)

section Semantics

variable {O : COps α} {K : Type*} [Field K] [Differential K] (M : CField α K O)

/-- **`Bs` spans the constants `x₀, …, x_{m-1}` with `adm x`.** -/
def SpanSpec (m : ℕ) (adm : (ℕ → K) → Prop) (Bs : List (List α)) : Prop :=
  (∀ v ∈ Bs, ∀ j, (vec M v j)′ = 0) ∧
    ∀ x : ℕ → K, (∀ j < m, (x j)′ = 0) →
      (adm x ↔ ∃ z : ℕ → K, (∀ l, (z l)′ = 0) ∧ ∀ j < m, x j = bval M Bs z j)

variable {M}

lemma deriv_mul_const {a b : K} (ha : a′ = 0) (hb : b′ = 0) : (a * b)′ = 0 := by
  rw [Derivation.leibniz, ha, hb, smul_zero, smul_zero, add_zero]

lemma deriv_const_mul {a : K} (ha : a′ = 0) (b : K) : (a * b)′ = a * b′ := by
  rw [Derivation.leibniz, ha, smul_zero, add_zero, smul_eq_mul]

lemma deriv_sum_const {ι : Type*} (s : Finset ι) (f : ι → K) (h : ∀ i ∈ s, (f i)′ = 0) :
    (∑ i ∈ s, f i)′ = 0 := by
  rw [map_sum]; exact Finset.sum_eq_zero h

lemma deriv_bval {Bs : List (List α)} (h : ∀ v ∈ Bs, ∀ j, (vec M v j)′ = 0) {z : ℕ → K}
    (hz : ∀ l, (z l)′ = 0) (j : ℕ) : (bval M Bs z j)′ = 0 :=
  deriv_sum_const _ _ fun l hl ↦ deriv_mul_const (hz l) <| by
    rw [List.getD_eq_getElem _ _ (Finset.mem_range.1 hl)]; exact h _ (List.getElem_mem _) j

lemma vec_vcomb (m : ℕ) (Bs : List (List α)) (γ : List α) (j : ℕ) :
    vec M (vcomb O m Bs γ) j = if j < m then bval M Bs (vec M γ) j else 0 := by
  unfold vec vcomb
  split_ifs with hj
  · rw [List.getD_eq_getElem _ _ (by simpa using hj), List.getElem_map, List.getElem_range,
      sem_dotC, dotN, bval]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    have hl' := Finset.mem_range.1 hl
    rw [getD_map_sem, getD_map_sem, vec, List.getD_eq_getElem (Bs.map _) _ (by simpa using hl'),
      List.getElem_map, List.getD_eq_getElem Bs _ hl']
  · rw [List.getD_eq_default _ _ (by simpa using hj), M.sem_zero]

/-- A combination of combinations. -/
lemma bval_vcomb (m : ℕ) (Bs Cs : List (List α)) (z : ℕ → K) (j : ℕ) (hj : j < m) :
    bval M (Cs.map (vcomb O m Bs)) z j = bval M Bs (bval M Cs z) j := by
  simp only [bval, List.length_map, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  rw [getD_map_nil _ _ _ (Finset.mem_range.1 hl), vec_vcomb, ite_eq_left hj, bval, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

lemma bval_congr (Bs : List (List α)) (z z' : ℕ → K) (h : ∀ l < Bs.length, z l = z' l) (j : ℕ) :
    bval M Bs z j = bval M Bs z' j :=
  Finset.sum_congr rfl fun l hl ↦ by rw [h l (Finset.mem_range.1 hl)]

/-- Changing the condition to an equivalent one. -/
lemma SpanSpec.congr {m : ℕ} {adm adm' : (ℕ → K) → Prop} {Bs : List (List α)}
    (h : SpanSpec M m adm Bs) (hh : ∀ x, (∀ j < m, (x j)′ = 0) → (adm' x ↔ adm x)) :
    SpanSpec M m adm' Bs :=
  ⟨h.1, fun x hx ↦ (hh x hx).trans (h.2 x hx)⟩

/-- **The constant solutions of a linear system.** -/
theorem spanSpec_null (m : ℕ) (rows : List (List α)) :
    SpanSpec M m (fun x ↦ ∀ ρ ∈ rows, rapp M m ρ x = 0) (constNull O m rows) := by
  obtain ⟨h1, h2, h3⟩ := constNull_spec M m rows
  refine ⟨h1, fun x hx ↦ ⟨h3 x hx, ?_⟩⟩
  rintro ⟨z, -, hz⟩ ρ hρ
  rw [rapp_congr M m ρ x _ hz, rapp_bval]
  refine Finset.sum_eq_zero fun l hl ↦ ?_
  rw [List.getD_eq_getElem _ _ (Finset.mem_range.1 hl), h2 _ (List.getElem_mem _) ρ hρ, mul_zero]

/-- **One more condition.** -/
theorem spanSpec_comp {m : ℕ} {adm P : (ℕ → K) → Prop} {Bs Cs : List (List α)}
    (hB : SpanSpec M m adm Bs)
    (hP : ∀ x y : ℕ → K, (∀ j < m, x j = y j) → (P x ↔ P y))
    (hC : SpanSpec M Bs.length (fun z ↦ P (bval M Bs z)) Cs) :
    SpanSpec M m (fun x ↦ adm x ∧ P x) (Cs.map (vcomb O m Bs)) := by
  refine ⟨fun v hv j ↦ ?_, fun x hx ↦ ⟨?_, ?_⟩⟩
  · obtain ⟨γ, hγ, rfl⟩ := List.mem_map.1 hv
    rw [vec_vcomb]
    split_ifs
    · exact deriv_bval hB.1 (hC.1 γ hγ) j
    · exact map_zero _
  · rintro ⟨ha, hPx⟩
    obtain ⟨z, hz, hzx⟩ := (hB.2 x hx).1 ha
    obtain ⟨w, hw, hwz⟩ := (hC.2 z fun l _ ↦ hz l).1 ((hP _ _ hzx).1 hPx)
    refine ⟨w, hw, fun j hj ↦ ?_⟩
    rw [bval_vcomb m Bs Cs w j hj, hzx j hj]
    exact bval_congr Bs _ _ hwz j
  · rintro ⟨w, hw, hwx⟩
    have hz := fun l ↦ deriv_bval hC.1 hw l
    have hx' : ∀ j < m, x j = bval M Bs (bval M Cs w) j := fun j hj ↦ by
      rw [hwx j hj, bval_vcomb m Bs Cs w j hj]
    exact ⟨(hB.2 x hx).2 ⟨_, hz, hx'⟩,
      (hP _ _ hx').2 ((hC.2 _ fun l _ ↦ hz l).2 ⟨w, hw, fun _ _ ↦ rfl⟩)⟩

lemma vec_take (n : ℕ) (v : List α) (j : ℕ) :
    vec M (v.take n) j = if j < n then vec M v j else 0 := by
  unfold vec
  split_ifs with hj
  · congr 1
    simp [List.getD_eq_getElem?_getD, hj]
  · rw [List.getD_eq_default _ _ (by simp; omega), M.sem_zero]

lemma vec_drop (n : ℕ) (v : List α) (j : ℕ) : vec M (v.drop n) j = vec M v (n + j) := by
  simp [vec, List.getD_eq_getElem?_getD]

/-- The first `n` entries of the solutions of a system in `n + k` unknowns: the constants that can
be completed to a solution. -/
theorem spanSpec_take {n k : ℕ} {adm : (ℕ → K) → Prop} {Bs : List (List α)}
    (h : SpanSpec M (n + k) adm Bs) :
    SpanSpec M n (fun x ↦ ∃ y : ℕ → K, (∀ j, (y j)′ = 0) ∧
      adm fun j ↦ if j < n then x j else y (j - n)) (Bs.map (List.take n)) := by
  have hvec := vec_take (M := M) n
  have hb : ∀ z j, j < n → bval M (Bs.map (List.take n)) z j = bval M Bs z j := fun z j hj ↦ by
    simp only [bval, List.length_map]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    rw [getD_map_nil _ _ _ (Finset.mem_range.1 hl), hvec, ite_eq_left hj]
  refine ⟨fun v hv j ↦ ?_, fun x hx ↦ ⟨?_, ?_⟩⟩
  · obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hv
    rw [hvec]
    split_ifs
    · exact h.1 w hw j
    · exact map_zero _
  · rintro ⟨y, hy, ha⟩
    obtain ⟨z, hz, hzx⟩ := (h.2 _ fun j _ ↦ by
      split_ifs with hj
      · exact hx j hj
      · exact hy _).1 ha
    refine ⟨z, hz, fun j hj ↦ ?_⟩
    have := hzx j (by omega)
    rw [ite_eq_left hj] at this
    rw [this, hb z j hj]
  · rintro ⟨z, hz, hzx⟩
    refine ⟨fun j ↦ bval M Bs z (j + n), fun j ↦ deriv_bval h.1 hz _, (h.2 _ fun j _ ↦ ?_).2
      ⟨z, hz, fun j _ ↦ ?_⟩⟩
    · split_ifs with hj
      · exact hx j hj
      · exact deriv_bval h.1 hz _
    · split_ifs with hj
      · rw [hzx j hj, hb z j hj]
      · change bval M Bs z (j - n + n) = _
        rw [Nat.sub_add_cancel (by omega)]

end Semantics

section Prde

/-- **The constants `c` for which `y′ + a y = Σ cᵢ bᵢ` has a solution in `K`.** -/
def prdeAdm (P : RischOps α) (a : α) (bs : List α) : List (List α) :=
  let hr := P.prde a bs
  (constNull P.O (bs.length + hr.1.length) hr.2).map (List.take bs.length)

variable {P : RischOps α} {K : Type*} [Field K] [Differential K] [CharZero K]
  (R : RischField K P)

/-- `Σ_{j<n} xⱼ bⱼ` for codes `bⱼ`. -/
noncomputable def lsum {O : COps α} (M : CField α K O) (bs : List α) (x : ℕ → K) : K :=
  ∑ j ∈ Finset.range bs.length, x j * M.sem (bs.getD j O.zero)

omit [CharZero K] in
lemma lsum_congr {O : COps α} (M : CField α K O) (bs : List α) (x y : ℕ → K)
    (h : ∀ j < bs.length, x j = y j) : lsum M bs x = lsum M bs y :=
  Finset.sum_congr rfl fun j hj ↦ by rw [h j (Finset.mem_range.1 hj)]

omit [CharZero K] in
lemma combo_ofFn {O : COps α} (M : CField α K O) (bs : List α) (x : ℕ → K) :
    combo ((List.range bs.length).map x) (bs.map M.sem) = lsum M bs x := by
  rw [combo_eq_dotN _ _ bs.length (by simp), dotN, lsum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj' := Finset.mem_range.1 hj
  rw [getD_map_sem, List.getD_eq_getElem _ _ (by simpa using hj'), List.getElem_map,
    List.getElem_range]

omit [CharZero K] in
lemma combo_row {O : COps α} (M : CField α K O) (ρ : List α) (n : ℕ) (xs : List K)
    (hx : xs.length = n) : combo (ρ.map M.sem) xs = rapp M n ρ fun j ↦ xs.getD j 0 := by
  rw [combo_eq_dotN _ _ n hx.le, dotN, rapp]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [getD_map_sem]

/-- The parametric Risch equation of the field, with the constants as functions. -/
theorem prde_iff (a : α) (bs : List α) (y : K) (x : ℕ → K) (hx : ∀ j < bs.length, (x j)′ = 0) :
    y′ + R.M.sem a * y = lsum R.M bs x ↔ ∃ d : ℕ → K, (∀ j, (d j)′ = 0) ∧
      y = lsum R.M (P.prde a bs).1 d ∧ ∀ ρ ∈ (P.prde a bs).2,
        rapp R.M (bs.length + (P.prde a bs).1.length) ρ
          (fun j ↦ if j < bs.length then x j else d (j - bs.length)) = 0 := by
  have h := R.prde_spec a bs y ((List.range bs.length).map x) (by simp) (by
    intro c hc
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hc
    exact hx j (List.mem_range.1 hj))
  rw [combo_ofFn] at h
  generalize P.prde a bs = hr at h ⊢
  obtain ⟨hs, rows⟩ := hr
  dsimp only at h ⊢
  have hget : ∀ (ds : List K) (d : ℕ → K), ds.length = hs.length →
      (∀ j < hs.length, ds.getD j 0 = d j) → ∀ j < bs.length + hs.length,
      ((List.range bs.length).map x ++ ds).getD j 0 =
        if j < bs.length then x j else d (j - bs.length) := by
    intro ds d hl hd j hj
    split_ifs with h1
    · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simpa using h1)]
      simp [h1]
    · rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by simpa using h1)]
      rw [← List.getD_eq_getElem?_getD]
      simpa using hd (j - bs.length) (by omega)
  rw [h]
  constructor
  · rintro ⟨ds, hl, hd, hy, hrows⟩
    rw [List.length_map] at hl
    refine ⟨fun j ↦ ds.getD j 0, fun j ↦ deriv_getD_eq_zero ds hd j, ?_, fun ρ hρ ↦ ?_⟩
    · rw [hy, combo_eq_dotN _ _ hs.length (by simp), dotN, lsum]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [getD_map_sem]
    · have := hrows _ (List.mem_map_of_mem hρ)
      rw [combo_row R.M ρ (bs.length + hs.length) _ (by simp [hl])] at this
      exact (rapp_congr R.M _ ρ _ _
        (hget ds (fun j ↦ ds.getD j 0) hl fun _ _ ↦ rfl)).symm.trans this
  · rintro ⟨d, hd, hy, hrows⟩
    refine ⟨(List.range hs.length).map d, by simp, ?_, ?_, ?_⟩
    · intro c hc
      obtain ⟨j, _, rfl⟩ := List.mem_map.1 hc
      exact hd j
    · rw [combo_ofFn, hy]
    · intro ρ hρ
      obtain ⟨ρ, hρ', rfl⟩ := List.mem_map.1 hρ
      rw [combo_row R.M ρ (bs.length + hs.length) _ (by simp)]
      refine (rapp_congr R.M _ ρ _ _ (hget _ d (by simp) fun j hj ↦ ?_)).trans (hrows ρ hρ')
      rw [List.getD_eq_getElem _ _ (by simpa using hj), List.getElem_map, List.getElem_range]

/-- **`prdeAdm` is exact.** -/
theorem prdeAdm_spec (a : α) (bs : List α) :
    SpanSpec R.M bs.length (fun x ↦ ∃ y : K, y′ + R.M.sem a * y = lsum R.M bs x)
      (prdeAdm P a bs) := by
  refine (spanSpec_take (spanSpec_null (M := R.M) (bs.length + (P.prde a bs).1.length)
    (P.prde a bs).2)).congr fun x hx ↦ ?_
  constructor
  · rintro ⟨y, hy⟩
    obtain ⟨d, hd, -, h⟩ := (prde_iff R a bs y x hx).1 hy
    exact ⟨d, hd, h⟩
  · rintro ⟨d, hd, h⟩
    exact ⟨_, (prde_iff R a bs _ x hx).2 ⟨d, hd, rfl, h⟩⟩

end Prde

end VerifiedRisch
