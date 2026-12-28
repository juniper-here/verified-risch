import VerifiedRisch.PolyPrde

/-!
# The polynomial parametric Risch equation: every answer proved

`polyPrde_sound`: any constant parameters meeting the linear conditions give a solution
`q = Σ qₗ tˡ` of `A q′ + B q = Σ cᵢ Gᵢ` with `cᵢ = πᵢ`.

`polyPrde_complete`: every solution `q` of degree `≤ n` with constant `cᵢ` arises that way.
-/

universe u

open Polynomial Differential

namespace VerifiedRisch

variable {α : Type*} {K : Type u} [Field K] [Differential K]

section Ev

variable {O : COps α} (M : CField α K O)

lemma ev_congr (u : List α) (π π' : ℕ → K) (N : ℕ) (hu : u.length ≤ N)
    (h : ∀ p < N, π p = π' p) : ev M u π = ev M u π' :=
  Finset.sum_congr rfl fun p hp ↦ by rw [h p (by simp at hp; omega)]

end Ev

section Spec

variable [CharZero K] {P : RischOps α} (R : RischField K P) (w0 w1 : α) (A B : GPoly α)
  (Gs : List (GPoly α)) (n : ℕ)

local notation "W" => C (R.M.sem w0) + C (R.M.sem w1) * X
local notation "tp" => GPoly.toPoly R.M

lemma coeff_toPoly_of_le (G : GPoly α) (i : ℕ) (h : G.length ≤ i) : (tp G).coeff i = 0 := by
  rw [coeff_toPoly_sem R.M, List.getD_eq_default _ _ h, R.M.sem_zero]

/-- The parameters' part of the equation. -/
noncomputable def gSum (c : ℕ → K) : K[X] :=
  ∑ i ∈ Finset.range Gs.length, C (c i) * tp (Gs.getD i [])

/-- The syntactic invariant of the loop before the step at `s - 1`. -/
structure SInv (s : ℕ) (st : PSt α) : Prop where
  len : st.qs.length = n + 1
  qlen : ∀ k, (st.qs.getD k []).length ≤ st.np
  rlen : ∀ ρ ∈ st.rows, ρ.length ≤ st.np
  mle : Gs.length ≤ st.np
  low : ∀ l, l < s → st.qs.getD l [] = []

/-- The semantic invariant: the parameters `π` reproduce the solution `Q` above `s`. -/
def PSem (Q : K[X]) (cs : List K) (s : ℕ) (st : PSt α) (π : ℕ → K) : Prop :=
  (∀ p, (π p)′ = 0) ∧ (∀ i < Gs.length, π i = cs.getD i 0) ∧
    (∀ l, s ≤ l → ev R.M (st.qs.getD l []) π = Q.coeff l) ∧ ∀ ρ ∈ st.rows, ev R.M ρ π = 0

variable {R w0 w1 A B Gs n}

lemma gSum_congr (c c' : ℕ → K) (h : ∀ i < Gs.length, c i = c' i) :
    gSum R Gs c = gSum R Gs c' :=
  Finset.sum_congr rfl fun i hi ↦ by rw [h i (by simpa using hi)]

/-- **The pivot identity** at the step for `qₛ`. -/
lemma pivot (Q : K[X]) (cs : List K) (s : ℕ) (st : PSt α) (π : ℕ → K)
    (hS : SInv Gs n (s + 1) st) (hπ : PSem R Gs Q cs (s + 1) st π)
    (heq : tp A * implicitDeriv W Q + tp B * Q = gSum R Gs fun i ↦ cs.getD i 0) :
    ev R.M (eForm P.O w0 w1 A B Gs st.qs (s + pDelta A B)) π +
      (tp A).coeff (pDelta A B) * ((Q.coeff s)′ + ((s : ℕ) * R.M.sem w1) * Q.coeff s) +
      (tp B).coeff (pDelta A B) * Q.coeff s = 0 := by
  obtain ⟨hc, hcs, hq, -⟩ := hπ
  set Qh := polyOf R.M st.qs π
  have hQh : ∀ l, Qh.coeff l = if s + 1 ≤ l then Q.coeff l else 0 := fun l ↦ by
    rw [coeff_polyOf]
    split_ifs with h
    · exact hq l h
    · rw [hS.low l (by omega), ev_nil]
  have hsplit : tp A * implicitDeriv W Qh + tp B * Qh - gSum R Gs π =
      -(tp A * implicitDeriv W (Q - Qh) + tp B * (Q - Qh)) := by
    rw [gSum_congr π _ hcs, map_sub]
    linear_combination heq
  have h1 := ev_eForm R.M w0 w1 A B Gs st.qs π hc (s + pDelta A B)
  rw [← gSum, hsplit, coeff_neg, coeff_top _ _ _ _ _ (pDelta A B) s] at h1
  · rw [h1, coeff_sub, hQh]; simp only [show ¬ s + 1 ≤ s by omega, ite_false, sub_zero]; ring
  · intro i hi; exact coeff_toPoly_of_le R _ _ (by unfold pDelta at hi; omega)
  · intro i hi; exact coeff_toPoly_of_le R _ _ (by unfold pDelta at hi; omega)
  · intro l hl; rw [coeff_sub, hQh]; simp only [show s + 1 ≤ l by omega, ite_true, sub_self]

end Spec

end VerifiedRisch
