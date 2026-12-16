import VerifiedRisch.R2InfTop
import VerifiedRisch.PolyPrde

/-!
# The loop at infinity: lengths of forms

`FL N p`: every coefficient of `p` (a polynomial with form coefficients) is a form in the first
`N` parameters. The residual, `coefInf` and `addV` keep this bound; `addV_prefix` and
`polyOf_addY` describe what `addV` does.
-/

namespace VerifiedRisch.R2

open GPoly Ech

variable {α : Type*} {O : COps α}

/-- Every coefficient of `p` has length `≤ N`. -/
def FL (N : ℕ) (p : List (List α)) : Prop := ∀ l, (p.getD l []).length ≤ N

lemma FL_nil (N : ℕ) : FL N ([] : List (List α)) := fun l ↦ by simp

lemma FL_fpAdd {N : ℕ} {p q : List (List α)} (hp : FL N p) (hq : FL N q) :
    FL N (fpAdd O p q) := fun l ↦ by
  rw [getD_fpAdd, length_fAdd]; exact max_le (hp l) (hq l)

lemma FL_fpMul {N : ℕ} (A : GPoly α) {p : List (List α)} (hp : FL N p) :
    FL N (fpMul O A p) := fun k ↦ by
  by_cases hk : k < A.length + p.length
  · rw [fpMul, List.getD_eq_getElem _ _ (by simpa using hk), List.getElem_map, List.getElem_range]
    refine length_fSum_le _ _ fun u hu ↦ ?_
    simp only [List.mem_map, List.mem_range] at hu
    obtain ⟨i, -, rfl⟩ := hu
    rw [length_fSmul]; exact hp _
  · rw [List.getD_eq_default _ _ (by simp [fpMul]; omega)]; simp

lemma FL_fpDer {N : ℕ} (w0 w1 : α) {p : List (List α)} (hp : FL N p) :
    FL N (fpDer O w0 w1 p) := fun l ↦ by
  by_cases hl : l < p.length
  · rw [fpDer, List.getD_eq_getElem _ _ (by simpa using hl), List.getElem_map, List.getElem_range]
    exact length_dqForm_le w0 w1 p N hp l
  · rw [List.getD_eq_default _ _ (by simp [fpDer]; omega)]; simp

lemma FL_unit {N m : ℕ} (hm : m < N) : FL N [fUnit O m] := fun l ↦ by
  cases l with
  | zero => simp; omega
  | succ l => simp

lemma FL_foldl {N : ℕ} (f : ℕ → List (List α)) (s0 : List (List α)) (n : ℕ) (h0 : FL N s0)
    (hf : ∀ i < n, FL N (f i)) :
    FL N ((List.range n).foldl (fun s i ↦ fpAdd O s (f i)) s0) := by
  induction n with
  | zero => simpa
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    exact FL_fpAdd (ih fun i hi ↦ hf i (by omega)) (hf n (by omega))

variable (n : ℕ)

lemma FL_resid {N : ℕ} (w0 w1 : α) (EM : GPoly α × List (Row α)) (a b : GPoly α)
    (Gs : List (Row α)) (ys : List (List (List α))) (hG : Gs.length ≤ N)
    (hy : ∀ i, FL N (ys.getD i [])) (j : ℕ) : FL N ((resid O n w0 w1 EM a b Gs ys).getD j []) := by
  by_cases hj : j < n
  · rw [resid, List.getD_eq_getElem _ _ (by simpa using hj), List.getElem_map,
      List.getElem_range]
    refine FL_fpAdd (FL_fpMul _ (FL_fpAdd (FL_fpMul _ (FL_fpDer _ _ (hy j)))
      (FL_foldl _ _ _ (FL_nil N) fun i _ ↦ FL_fpMul _ (hy i))))
      (FL_fpAdd (FL_fpMul _ (hy j)) (FL_foldl _ _ _ (FL_nil N) fun m hm ↦ FL_fpMul _
        (FL_unit (by omega))))
  · rw [List.getD_eq_default _ _ (by simp [resid]; omega)]; exact FL_nil N

lemma length_coefInf_le {N : ℕ} (u : List α) (dE : ℕ) (R : List (List α)) (a L : ℤ)
    (hR : FL N R) : (coefInf O u dE R a L).length ≤ N := by
  refine length_fSum_le _ _ fun v hv ↦ ?_
  simp only [List.mem_map, List.mem_range] at hv
  obtain ⟨m, -, rfl⟩ := hv
  split_ifs
  · rw [length_fSmul]; exact hR m
  · simp

/-- The new coordinate `i` after `addV`. -/
def addY (e : List ℤ) (j : ℤ) (V : List (List α)) (ys : List (List (List α))) (i : ℕ) :
    List (List α) :=
  if 0 ≤ j + e.getD i 0 then
    fpAdd O (ys.getD i []) (List.replicate (j + e.getD i 0).toNat [] ++ [V.getD i []])
  else ys.getD i []

lemma addV_prefix (e : List ℤ) (j : ℤ) (V : List (List α)) (st : ISt α) (m : ℕ) :
    let st' := (List.range m).foldl (fun st i ↦
      let k := j + e.getD i 0
      if 0 ≤ k then
        { st with ys := st.ys.set i (fpAdd O (st.ys.getD i [])
            (List.replicate k.toNat [] ++ [V.getD i []])) }
      else { st with rows := st.rows ++ [V.getD i []] }) st
    st'.np = st.np ∧ st'.ys.length = st.ys.length ∧
      (∀ i, i < st.ys.length → st'.ys.getD i [] =
        if i < m then addY (O := O) e j V st.ys i else st.ys.getD i []) ∧
      st'.rows = st.rows ++ (((List.range m).filter fun i ↦ decide (j + e.getD i 0 < 0)).map
        fun i ↦ V.getD i []) := by
  induction m with
  | zero => simp
  | succ m ih =>
    obtain ⟨h1, h2, h3, h4⟩ := ih
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    set s := (List.range m).foldl _ st
    dsimp only
    split_ifs with hk <;> have hk' := hk <;> rw [List.getD_eq_getElem?_getD] at hk'
    · refine ⟨h1, by simp [h2], fun i hi ↦ ?_, by simp [h4, List.filter_append, hk']⟩
      rw [List.getD_eq_getElem?_getD, List.getElem?_set]
      by_cases him : m = i
      · subst him
        simp only [h2, hi, ite_true, Option.getD_some, Nat.lt_succ_self, addY, hk]
        rw [h3 m hi, ite_eq_right (by omega)]
      · rw [ite_eq_right him, ← List.getD_eq_getElem?_getD, h3 i hi]
        split_ifs <;> first | rfl | omega
    · refine ⟨h1, h2, fun i hi ↦ ?_, by simp [h4, List.filter_append,
      show j + e[m]?.getD 0 < 0 by omega]⟩
      rw [h3 i hi]
      split_ifs with a b b
      · rfl
      · omega
      · have : i = m := by omega
        subst this; rw [addY, ite_eq_right hk]
      · rfl

lemma FL_addY {N : ℕ} (e : List ℤ) (j : ℤ) (V : List (List α)) (ys : List (List (List α)))
    (hy : ∀ i, FL N (ys.getD i [])) (hV : ∀ i, (V.getD i []).length ≤ N) (i : ℕ) :
    FL N (addY (O := O) e j V ys i) := by
  unfold addY
  split_ifs
  · refine FL_fpAdd (hy i) fun l ↦ ?_
    rw [List.getD_eq_getElem?_getD]
    rcases Nat.lt_trichotomy l (j + e.getD i 0).toNat with h | h | h
    · rw [List.getElem?_append_left (by simpa using h)]; simp
    · subst h; simpa [← List.getD_eq_getElem?_getD] using hV i
    · have hl : (List.replicate (j + e.getD i 0).toNat ([] : List α) ++ [V.getD i []]).length ≤ l :=
        by simp only [List.length_append, List.length_replicate, List.length_singleton]; omega
      rw [List.getElem?_eq_none hl]; simp
  · exact hy i

section Sem

variable {K : Type*} [Field K] [Differential K] (M : CField α K O)

lemma polyOf_single (k : ℕ) (v : List α) (π : ℕ → K) :
    polyOf M (List.replicate k [] ++ [v]) π =
      Polynomial.C (VerifiedRisch.ev M v π) * Polynomial.X ^ k := by
  ext l
  rw [coeff_polyOf, Polynomial.coeff_C_mul_X_pow, List.getD_eq_getElem?_getD]
  rcases Nat.lt_trichotomy l k with h | h | h
  · rw [List.getElem?_append_left (by simpa using h), ite_eq_right (by omega)]; simp [h]
  · subst h; simp
  · have hl : (List.replicate k ([] : List α) ++ [v]).length ≤ l := by
      simp only [List.length_append, List.length_replicate, List.length_singleton]; omega
    rw [List.getElem?_eq_none hl, ite_eq_right (by omega)]; simp

lemma polyOf_addY (e : List ℤ) (j : ℤ) (V : List (List α)) (ys : List (List (List α))) (i : ℕ)
    (π : ℕ → K) : polyOf M (addY (O := O) e j V ys i) π = polyOf M (ys.getD i []) π +
      if 0 ≤ j + e.getD i 0 then Polynomial.C (VerifiedRisch.ev M (V.getD i []) π) *
        Polynomial.X ^ (j + e.getD i 0).toNat else 0 := by
  unfold addY
  split_ifs
  · rw [polyOf_fpAdd, polyOf_single]
  · rw [add_zero]

end Sem

end VerifiedRisch.R2
