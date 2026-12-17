import VerifiedRisch.R2RamFinal

/-!
# The specification of the ramified oracle (milestone 2, step 7)

`ramPrde_spec`: if `prdeS` meets `OSpec` for the diagonal blocks `C j l 0` and the coordinate
facts `RamFacts` hold (the embedding `ι` of `R̄` into the `E` levels is injective and
intertwines the derivations), then `ramPrde` meets `OSpec` for `R̄`'s derivation matrix `d`.
The proof is an induction on the levels (`ramStep_inv`) and Cramer's rule on the pivot columns
(`ramFinal_spec`).
-/

open Differential

namespace VerifiedRisch.R2

open Ech

variable {α K : Type*} [Field K] [Differential K] {O : COps α} {M : CField α K O}

/-- The level equations of `X = ι V` for a solution `V` in `R̄`. -/
theorem hlev_of_sol {n E : ℕ} {d : ℕ → ℕ → K} {iota : List (List α)}
    {C : List (List (List α))} {w1E : α} (F : RamFacts M n E d iota C w1E) (f : α)
    (hs : List (List α)) (π V : ℕ → K)
    (hV : ∀ k < n, (V k)′ + ∑ i ∈ Finset.range n, d i k * V i + M.sem f * V k =
      ∑ p ∈ Finset.range hs.length, π p * M.sem ((hs.getD p []).getD k O.zero)) :
    ∀ k < E, ∀ l < n, lev M n C (M.sem w1E) (fun a ↦ ∑ i ∈ Finset.range n, V i * ioS M iota i a)
        k l + M.sem f * (∑ i ∈ Finset.range n, V i * ioS M iota i (k * n + l)) =
      ∑ p ∈ Finset.range hs.length, π p *
        M.sem (((ramHs O n E iota hs).getD p []).getD (k * n + l) O.zero) := by
  intro k hk l hl
  have ha : k * n + l < n * E := by nlinarith
  rw [lev_sum]
  have h1 : ∀ m ∈ Finset.range n, ((V m)′ * ioS M iota m (k * n + l) +
      V m * lev M n C (M.sem w1E) (ioS M iota m) k l) =
      (V m)′ * ioS M iota m (k * n + l) +
      ∑ i ∈ Finset.range n, d m i * V m * ioS M iota i (k * n + l) := fun m hm ↦ by
    rw [← F.inter m (Finset.mem_range.1 hm) k hk l hl, Finset.mul_sum]
    exact congrArg _ (Finset.sum_congr rfl fun i _ ↦ by ring)
  rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_comm]
  have key : ∑ i ∈ Finset.range n, ((V i)′ + ∑ m ∈ Finset.range n, d m i * V m +
      M.sem f * V i) * ioS M iota i (k * n + l) =
      ∑ i ∈ Finset.range n, (∑ p ∈ Finset.range hs.length, π p *
        M.sem ((hs.getD p []).getD i O.zero)) * ioS M iota i (k * n + l) :=
    Finset.sum_congr rfl fun i hi ↦ by rw [hV i (Finset.mem_range.1 hi)]
  simp only [add_mul, Finset.sum_add_distrib, Finset.sum_mul] at key
  have hH : ∀ p ∈ Finset.range hs.length, π p *
      M.sem (((ramHs O n E iota hs).getD p []).getD (k * n + l) O.zero) =
      ∑ i ∈ Finset.range n, π p * M.sem ((hs.getD p []).getD i O.zero) *
        ioS M iota i (k * n + l) := fun p hp ↦ by
    rw [sem_ramHs _ _ _ _ _ (Finset.mem_range.1 hp) ha, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [Finset.sum_congr rfl hH, Finset.mul_sum]
  have e2 : ∑ i ∈ Finset.range n, M.sem f * (V i * ioS M iota i (k * n + l)) =
      ∑ i ∈ Finset.range n, M.sem f * V i * ioS M iota i (k * n + l) :=
    Finset.sum_congr rfl fun i _ ↦ by ring
  rw [e2]
  have hB : ∑ p ∈ Finset.range hs.length, ∑ i ∈ Finset.range n, π p *
      M.sem ((hs.getD p []).getD i O.zero) * ioS M iota i (k * n + l) =
      ∑ x ∈ Finset.range n, ∑ i ∈ Finset.range hs.length, π i *
      M.sem ((hs.getD i []).getD x O.zero) * ioS M iota x (k * n + l) := Finset.sum_comm
  linear_combination key - hB

lemma vs_init (k0 N p a : ℕ) :
    vs M (List.replicate k0 (List.replicate N O.zero)) p a = 0 := by
  simp only [vs, List.getD_eq_getElem?_getD, List.getElem?_replicate]
  split_ifs <;> simp [M.sem_zero]

/-- The fold over the first `k` levels keeps the invariant. -/
theorem ramFold_inv {n E k0 : ℕ} {C : List (List (List α))} {w1E f : α} {Hs : List (List α)}
    {prdeS : α → List (List α) → List (List α) × List (List α)} {π X : ℕ → K}
    (hπ : ∀ p, (π p)′ = 0) (hOS : OSpec M n prdeS (fun j l ↦ cc M C j l 0))
    (hlev : ∀ k < E, ∀ l < n, lev M n C (M.sem w1E) X k l + M.sem f * X (k * n + l) =
      ∑ p ∈ Finset.range k0, π p * M.sem ((Hs.getD p []).getD (k * n + l) O.zero)) :
    ∀ k ≤ E, FoldInv M n E k0 π X k ((List.range k).foldl
      (ramStep O n prdeS (n * E) w1E C f Hs k0 E)
      (List.replicate k0 (List.replicate (n * E) O.zero), [])) := by
  intro k
  induction k with
  | zero =>
    intro _
    refine ⟨by simp, fun p _ a _ ↦ vs_init _ _ _ _, fun p _ a ↦ vs_init _ _ _ _,
      fun p ↦ if p < k0 then π p else 0, fun p hp ↦ by simp [hp], fun p ↦ ?_,
      fun a _ ha ↦ absurd ha (Nat.not_lt_zero _), fun ρ hρ ↦ by simp at hρ⟩
    show (if p < k0 then π p else 0)′ = 0
    split_ifs
    · exact hπ p
    · simp
  | succ k ih =>
    intro hk
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    exact ramStep_inv hOS hlev k (by omega) _ (ih (by omega))

/-- **`ramPrde` meets the oracle specification** (in coordinates). -/
theorem ramPrde_spec {n E : ℕ} {d : ℕ → ℕ → K} {iota : List (List α)}
    {C : List (List (List α))} {w1E : α}
    {prdeS : α → List (List α) → List (List α) × List (List α)}
    (hOS : OSpec M n prdeS (fun j l ↦ cc M C j l 0)) (F : RamFacts M n E d iota C w1E) :
    OSpec M n (ramPrde O n prdeS E w1E iota C) d := by
  intro f hs π V hπ hV
  have hlev := hlev_of_sol F f hs π V hV
  have hfold := ramFold_inv (Hs := ramHs O n E iota hs) (k0 := hs.length) (f := f) hπ hOS
    (by simpa using hlev) E le_rfl
  obtain ⟨hk0, hsupp, hzero, c, hc0, hcd, hX, hcon⟩ := hfold
  exact ramFinal_spec F _ hk0 hzero c hc0 hcd
    (fun a ha ↦ hX a ha (Nat.div_lt_of_lt_mul ha)) hcon

end VerifiedRisch.R2
