import VerifiedRisch.R2InfLen
import VerifiedRisch.PolyPrdeSpec

/-!
# The loop at infinity: the invariants of a step

`IInv`: the shape of the state (coordinates and conditions are forms in the first `np`
parameters). `ISem`: the parameters `π` reproduce a true solution `y` above weighted degree `j`
and meet the conditions. `addV_sem`: adding the true top coefficients lowers `j` by one.
-/

open Polynomial Differential

set_option linter.unusedSectionVars false

namespace VerifiedRisch.R2

open GPoly Ech

variable {α K : Type*} [Field K] [Differential K] {O : COps α} (M : CField α K O) (n : ℕ)

/-- The shape of the state. -/
structure IInv (Gs : List (Row α)) (st : ISt α) : Prop where
  ylen : st.ys.length = n
  qlen : ∀ i, FL st.np (st.ys.getD i [])
  rlen : ∀ ρ ∈ st.rows, ρ.length ≤ st.np
  mle : Gs.length ≤ st.np

/-- The parameters `π` reproduce the true solution `y` (with constants `c`) above weighted
degree `j`, and meet the conditions. -/
def ISem (Gs : List (Row α)) (e : List ℤ) (y : ℕ → K[X]) (c : ℕ → K) (j : ℤ) (st : ISt α)
    (π : ℕ → K) : Prop :=
  (∀ p, (π p)′ = 0) ∧ (∀ m < Gs.length, π m = c m) ∧
    (∀ i < n, DegLe (y i - polyOf M (st.ys.getD i []) π) (j + e.getD i 0)) ∧
    ∀ ρ ∈ st.rows, VerifiedRisch.ev M ρ π = 0

lemma polyOf_congr {N : ℕ} (p : List (List α)) (hp : FL N p) (π π' : ℕ → K)
    (h : ∀ q < N, π q = π' q) : polyOf M p π = polyOf M p π' := by
  ext l; rw [coeff_polyOf, coeff_polyOf, ev_congr M _ π π' N (hp l) h]

/-- **Adding the true top coefficients.** If `V` evaluates to the coefficients of `tʲ` of the
remainder `y − Ŷ` (of weighted degree `≤ j`), then after `addV` the remainder has weighted degree
`≤ j − 1`, and the new conditions (coordinates that would need a negative power) hold. -/
lemma addV_sem (e : List ℤ) (j : ℤ) (V : List (List α)) (st : ISt α) (hlen : st.ys.length = n)
    (y : ℕ → K[X]) (π : ℕ → K)
    (hj : ∀ i < n, DegLe (y i - polyOf M (st.ys.getD i []) π) (j + e.getD i 0))
    (hV : ∀ i < n, VerifiedRisch.ev M (V.getD i []) π =
      cz (y i - polyOf M (st.ys.getD i []) π) (j + e.getD i 0))
    (hr : ∀ ρ ∈ st.rows, VerifiedRisch.ev M ρ π = 0) :
    (∀ i < n, DegLe (y i - polyOf M ((addV O n e j V st).ys.getD i []) π) (j - 1 + e.getD i 0)) ∧
      ∀ ρ ∈ (addV O n e j V st).rows, VerifiedRisch.ev M ρ π = 0 := by
  obtain ⟨-, -, h3, h4⟩ := addV_prefix (O := O) e j V st n
  refine ⟨fun i hi ↦ ?_, ?_⟩
  · have hys : (addV O n e j V st).ys.getD i [] = addY (O := O) e j V st.ys i := by
      have := h3 i (by omega); rw [ite_eq_left hi] at this; exact this
    rw [hys, polyOf_addY, ← sub_sub]
    intro l hl
    have hz := hj i hi
    split_ifs with h0
    · rw [coeff_sub, coeff_C_mul_X_pow]
      by_cases hle : (l : ℤ) = j + e.getD i 0
      · rw [ite_eq_left (by omega), hV i hi, cz, ite_eq_left h0,
          show (j + e.getD i 0).toNat = l by omega, sub_self]
      · rw [ite_eq_right (by omega), hz l (by omega), sub_zero]
    · rw [sub_zero]; exact hz l (by omega)
  · intro ρ hρ
    have h4' : (addV O n e j V st).rows = _ := h4
    rw [h4'] at hρ
    rcases List.mem_append.1 hρ with h | h
    · exact hr ρ h
    · simp only [List.mem_map, List.mem_filter, List.mem_range, decide_eq_true_eq] at h
      obtain ⟨i, ⟨hi, hneg⟩, rfl⟩ := h
      rw [hV i hi, cz, ite_eq_right (by omega)]

omit [Differential K] in
lemma addV_inv (Gs : List (Row α)) (e : List ℤ) (j : ℤ) (V : List (List α)) (st : ISt α)
    (hI : IInv n Gs st) (hV : ∀ i, (V.getD i []).length ≤ st.np) :
    IInv n Gs (addV O n e j V st) := by
  obtain ⟨h1, h2, h3, h4⟩ := addV_prefix (O := O) e j V st n
  have h3' : ∀ i < st.ys.length, (addV O n e j V st).ys.getD i [] =
      if i < n then addY (O := O) e j V st.ys i else st.ys.getD i [] := h3
  have h4' : (addV O n e j V st).rows = _ := h4
  have h1' : (addV O n e j V st).np = st.np := h1
  have h2' : (addV O n e j V st).ys.length = st.ys.length := h2
  refine ⟨by rw [h2', hI.ylen], fun i ↦ ?_, fun ρ hρ ↦ ?_, by rw [h1']; exact hI.mle⟩
  · rw [h1']
    by_cases hi : i < st.ys.length
    · rw [h3' i hi]
      split_ifs
      · exact FL_addY e j V st.ys hI.qlen hV i
      · exact hI.qlen i
    · rw [List.getD_eq_default _ _ (by omega)]; exact FL_nil _
  · rw [h1']
    rw [h4'] at hρ
    rcases List.mem_append.1 hρ with h | h
    · exact hI.rlen ρ h
    · simp only [List.mem_map] at h
      obtain ⟨i, -, rfl⟩ := h
      exact hV i

/-- **What the oracle at infinity must do.** For every right-hand side `Σ πₚ hₚ` (constant `π`)
and every solution `V ∈ Kⁿ` of `V′ + d V + f V = Σ πₚ hₚ` in the residue algebra (`d` the matrix
of its derivation), there are constants `μ` writing `V` in terms of the returned solutions and
meeting the returned conditions. -/
def OSpec (prdeR : α → List (List α) → List (List α) × List (List α)) (d : ℕ → ℕ → K) : Prop :=
  ∀ (f : α) (hs : List (List α)) (π : ℕ → K) (V : ℕ → K), (∀ p, (π p)′ = 0) →
    (∀ k < n, (V k)′ + ∑ i ∈ Finset.range n, d i k * V i + M.sem f * V k =
      ∑ p ∈ Finset.range hs.length, π p * M.sem ((hs.getD p []).getD k O.zero)) →
    ∃ μ : ℕ → K, (∀ l, (μ l)′ = 0) ∧
      (∀ k < n, V k = ∑ l ∈ Finset.range (prdeR f hs).1.length,
        μ l * M.sem (((prdeR f hs).1.getD l []).getD k O.zero)) ∧
      ∀ ρ ∈ (prdeR f hs).2, ∑ p ∈ Finset.range hs.length, π p * M.sem (ρ.getD p O.zero) +
        ∑ l ∈ Finset.range (prdeR f hs).1.length, μ l * M.sem (ρ.getD (hs.length + l) O.zero) = 0

end VerifiedRisch.R2
