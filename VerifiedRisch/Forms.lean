import VerifiedRisch.Spec
import Mathlib.Data.List.GetD

/-!
# Linear forms in constant parameters

A linear form `Σₚ λₚ πₚ` in parameters `πₚ` is kept as the list of codes `λₚ`; `ev M u π` is its
value. Also the dot product `dotC` of code lists.
-/

universe u

open Differential

namespace VerifiedRisch

variable {α : Type*} (O : COps α)

/-- The sum of two forms. -/
def fAdd : List α → List α → List α
  | [], v => v
  | a :: u, [] => a :: u
  | a :: u, b :: v => O.add a b :: fAdd u v

/-- A form times a scalar. -/
def fSmul (a : α) (u : List α) : List α := u.map (O.mul a)

/-- The derivative of a form (the parameters are constants). -/
def fDeriv (u : List α) : List α := u.map O.deriv

/-- The form `πᵢ`. -/
def fUnit (i : ℕ) : List α := List.replicate i O.zero ++ [O.one]

/-- A sum of forms. -/
def fSum (us : List (List α)) : List α := us.foldr (fAdd O) []

/-- `Σ aₖ xₖ` on codes, over the first `n` entries (missing entries count as `0`). -/
def dotC : ℕ → List α → List α → α
  | 0, _, _ => O.zero
  | n + 1, a, x => O.add (dotC n a x) (O.mul (a.getD n O.zero) (x.getD n O.zero))

section Lengths

variable {O}

lemma length_fAdd : ∀ u v : List α, (fAdd O u v).length = max u.length v.length
  | [], v => by simp [fAdd]
  | a :: u, [] => by simp [fAdd]
  | a :: u, b :: v => by simp [fAdd, length_fAdd u v, Nat.succ_max_succ]

@[simp] lemma length_fSmul (a : α) (u : List α) : (fSmul O a u).length = u.length := by
  simp [fSmul]

@[simp] lemma length_fDeriv (u : List α) : (fDeriv O u).length = u.length := by simp [fDeriv]

@[simp] lemma length_fUnit (i : ℕ) : (fUnit O i).length = i + 1 := by simp [fUnit]

lemma length_fSum_le (us : List (List α)) (N : ℕ) (h : ∀ u ∈ us, u.length ≤ N) :
    (fSum O us).length ≤ N := by
  induction us with
  | nil => simp [fSum]
  | cons u us ih =>
    simp only [fSum, List.foldr_cons] at ih ⊢
    rw [length_fAdd]
    exact max_le (h u (by simp)) (ih fun v hv ↦ h v (by simp [hv]))

end Lengths

section Semantics

variable {O} {K : Type u} [Field K] [Differential K] (M : CField α K O)

/-- The value of a form at the parameters `π`. -/
noncomputable def ev (u : List α) (π : ℕ → K) : K :=
  ∑ p ∈ Finset.range u.length, M.sem (u.getD p O.zero) * π p

lemma ev_eq_sum (u : List α) (π : ℕ → K) (N : ℕ) (hN : u.length ≤ N) :
    ev M u π = ∑ p ∈ Finset.range N, M.sem (u.getD p O.zero) * π p := by
  rw [ev, ← Finset.sum_range_add_sum_Ico _ hN, left_eq_add]
  refine Finset.sum_eq_zero fun p hp ↦ ?_
  rw [List.getD_eq_default _ _ (by simp at hp; omega), M.sem_zero, zero_mul]

@[simp] lemma ev_nil (π : ℕ → K) : ev M ([] : List α) π = 0 := by simp [ev]

lemma sem_getD_fAdd : ∀ (u v : List α) (p : ℕ),
    M.sem ((fAdd O u v).getD p O.zero) = M.sem (u.getD p O.zero) + M.sem (v.getD p O.zero)
  | [], v, p => by simp [fAdd, M.sem_zero]
  | a :: u, [], p => by simp [fAdd, M.sem_zero]
  | a :: u, b :: v, 0 => by simp [fAdd, M.sem_add]
  | a :: u, b :: v, p + 1 => by
    simp only [fAdd, List.getD_cons_succ]; exact sem_getD_fAdd u v p

lemma ev_fAdd (u v : List α) (π : ℕ → K) : ev M (fAdd O u v) π = ev M u π + ev M v π := by
  rw [ev_eq_sum M _ π (max u.length v.length) (length_fAdd u v).le,
    ev_eq_sum M u π (max u.length v.length) (le_max_left _ _),
    ev_eq_sum M v π (max u.length v.length) (le_max_right _ _), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [sem_getD_fAdd, add_mul]

lemma ev_fSmul (a : α) (u : List α) (π : ℕ → K) :
    ev M (fSmul O a u) π = M.sem a * ev M u π := by
  rw [ev, ev, length_fSmul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  rw [fSmul, List.getD_eq_getElem _ _ (by simpa using hp), List.getElem_map, M.sem_mul,
    List.getD_eq_getElem _ _ (by simpa using hp), mul_assoc]

lemma ev_fDeriv (u : List α) (π : ℕ → K) (hπ : ∀ p, (π p)′ = 0) :
    ev M (fDeriv O u) π = (ev M u π)′ := by
  rw [ev, ev, length_fDeriv, map_sum]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  rw [fDeriv, List.getD_eq_getElem _ _ (by simpa using hp), List.getElem_map, M.sem_deriv,
    List.getD_eq_getElem _ _ (by simpa using hp), Derivation.leibniz, hπ, smul_zero, zero_add,
    smul_eq_mul, mul_comm]

lemma ev_fUnit (i : ℕ) (π : ℕ → K) : ev M (fUnit O i) π = π i := by
  rw [ev, length_fUnit, Finset.sum_range_succ, Finset.sum_eq_zero fun p hp ↦ ?_, zero_add]
  · rw [fUnit, List.getD_eq_getElem _ _ (by simp), List.getElem_append_right (by simp)]
    simp [M.sem_one]
  · rw [fUnit, List.getD_eq_getElem _ _ (by simp at hp ⊢; omega),
      List.getElem_append_left (by simp at hp ⊢; omega)]
    simp [M.sem_zero]

lemma ev_fSum (us : List (List α)) (π : ℕ → K) :
    ev M (fSum O us) π = (us.map fun u ↦ ev M u π).sum := by
  induction us with
  | nil => simp [fSum]
  | cons u us ih => simp only [fSum, List.foldr_cons, List.map_cons, List.sum_cons] at ih ⊢; rw [ev_fAdd, ih]

lemma sum_map_range {β : Type*} [AddCommMonoid β] (f : ℕ → β) (n : ℕ) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]; simp

/-- `Σ_{k < n} aₖ xₖ`. -/
def dotN (n : ℕ) (a x : List K) : K := ∑ k ∈ Finset.range n, a.getD k 0 * x.getD k 0

lemma getD_map_sem (l : List α) (k : ℕ) : (l.map M.sem).getD k 0 = M.sem (l.getD k O.zero) := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getD_eq_getElem?_getD]
  cases l[k]? <;> simp [M.sem_zero]

lemma sem_dotC (n : ℕ) (a x : List α) :
    M.sem (dotC O n a x) = dotN n (a.map M.sem) (x.map M.sem) := by
  induction n with
  | zero => simp [dotC, dotN, M.sem_zero]
  | succ n ih =>
    rw [dotC, M.sem_add, M.sem_mul, ih, dotN, dotN, Finset.sum_range_succ, getD_map_sem,
      getD_map_sem]

omit [Differential K] in
/-- `combo` is `dotN` over any bound at least the length of the variables. -/
lemma combo_eq_dotN (a x : List K) (n : ℕ) (hn : x.length ≤ n) : combo a x = dotN n a x := by
  induction x generalizing a n with
  | nil => simp [combo, dotN]
  | cons y x ih =>
    cases a with
    | nil => simp [combo, dotN]
    | cons b a =>
      obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by simp at hn; omega⟩
      rw [combo_cons, ih a n (by simp at hn; omega), dotN, dotN, Finset.sum_range_succ']
      simp [add_comm]

end Semantics

section Const

variable {K : Type*} [Field K] [Differential K]

lemma deriv_getD_eq_zero (vs : List K) (h : ∀ v ∈ vs, v′ = 0) (p : ℕ) : (vs.getD p 0)′ = 0 := by
  rw [List.getD_eq_getElem?_getD]
  cases hp : vs[p]? with
  | none => simp
  | some v => exact h v (List.mem_of_getElem? hp)

end Const

end VerifiedRisch
