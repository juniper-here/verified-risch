import VerifiedRisch.R2RamStep

/-!
# The end of the ramified oracle (milestone 2, step 7)

`ramFinal_spec`: from the invariant after all `E` levels (constants `c` with `ι V = Σₚ cₚ Xsₚ`),
`ramFinal` returns the solutions in `R̄`-coordinates (Cramer's rule on the pivot columns,
`R2RamCramer`) with `V = Σ_l c_{k0+l} vOf(Xs_{k0+l})`, and the conditions that the coordinates
off the pivots follow.
-/

open Differential

namespace VerifiedRisch.R2

open Ech

variable {α K : Type*} [Field K] [Differential K] {O : COps α} {M : CField α K O}

theorem ramFinal_spec {n E k0 : ℕ} {iota : List (List α)} {C : List (List (List α))}
    {d : ℕ → ℕ → K} {w1E : α} (F : RamFacts M n E d iota C w1E) {π V : ℕ → K}
    (st : List (List α) × List (List α)) (hk0 : k0 ≤ st.1.length)
    (hzero : ∀ p < k0, ∀ a, vs M st.1 p a = 0) (c : ℕ → K) (hc0 : ∀ p < k0, c p = π p)
    (hcd : ∀ p, (c p)′ = 0)
    (hX : ∀ a < n * E, ∑ i ∈ Finset.range n, V i * ioS M iota i a =
      ∑ p ∈ Finset.range st.1.length, c p * vs M st.1 p a)
    (hcon : ∀ ρ ∈ st.2, ρ.length ≤ st.1.length ∧
      ∑ p ∈ Finset.range st.1.length, c p * M.sem (ρ.getD p O.zero) = 0) :
    ∃ μ : ℕ → K, (∀ l, (μ l)′ = 0) ∧
      (∀ k < n, V k = ∑ l ∈ Finset.range (ramFinal O n (n * E) iota k0 st).1.length,
        μ l * M.sem (((ramFinal O n (n * E) iota k0 st).1.getD l []).getD k O.zero)) ∧
      ∀ ρ ∈ (ramFinal O n (n * E) iota k0 st).2,
        ∑ p ∈ Finset.range k0, π p * M.sem (ρ.getD p O.zero) +
        ∑ l ∈ Finset.range (ramFinal O n (n * E) iota k0 st).1.length,
          μ l * M.sem (ρ.getD (k0 + l) O.zero) = 0 := by
  obtain rfl : iota.length = n := F.len
  obtain ⟨m, hm⟩ : ∃ m, st.1.length = k0 + m := ⟨st.1.length - k0, by omega⟩
  obtain ⟨hPlen, hPN, hdet⟩ := pivots_spec (M := M) (N := iota.length * E) iota
    (fun V hV ↦ F.rank V hV)
  set P := pivots O iota (iota.length * E) with hP
  have hdet' : (minor (M := M) (n := iota.length) iota P).det ≠ 0 := hdet
  set vOf : List α → List α := fun X ↦ cramer O iota.length
    (iota.map fun row ↦ P.map fun a ↦ row.getD a O.zero) (P.map fun a ↦ X.getD a O.zero)
    with hvOf
  have hres1 : (ramFinal O iota.length (iota.length * E) iota k0 st).1 =
      (st.1.drop k0).map vOf := rfl
  have hlen1 : ((st.1.drop k0).map vOf).length = m := by simp [hm]
  have hw : ∀ p, ∀ j < iota.length, ∑ k ∈ Finset.range iota.length,
      M.sem ((vOf (st.1.getD p [])).getD k O.zero) * ioS M iota k (P.getD j 0) =
      vs M st.1 p (P.getD j 0) := fun p j hj ↦
    vOf_spec iota P rfl hPlen hdet' (st.1.getD p []) j hj
  have hwz : ∀ p < k0, ∀ k < iota.length, M.sem ((vOf (st.1.getD p [])).getD k O.zero) = 0 := by
    intro p hp
    refine unique_of_minor iota P hdet' _ (fun _ ↦ 0) fun j hj ↦ ?_
    rw [hw p j hj, hzero p hp]; simp
  have hPj : ∀ j < iota.length, P.getD j 0 < iota.length * E := fun j hj ↦ by
    rw [List.getD_eq_getElem _ _ (by omega)]; exact hPN _ (List.getElem_mem _)
  have hW : ∀ k < iota.length, V k = ∑ p ∈ Finset.range st.1.length,
      c p * M.sem ((vOf (st.1.getD p [])).getD k O.zero) := by
    intro k hk
    refine (unique_of_minor iota P hdet' (fun k ↦ ∑ p ∈ Finset.range st.1.length,
      c p * M.sem ((vOf (st.1.getD p [])).getD k O.zero)) V (fun j hj ↦ ?_) k hk).symm
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    have : ∀ p ∈ Finset.range st.1.length, ∑ k ∈ Finset.range iota.length,
        c p * M.sem ((vOf (st.1.getD p [])).getD k O.zero) * ioS M iota k (P.getD j 0) =
        c p * vs M st.1 p (P.getD j 0) := fun p _ ↦ by
      rw [← hw p j hj, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    rw [Finset.sum_congr rfl this, ← hX _ (hPj j hj)]
  have hsplit : ∀ g : ℕ → K, ∑ p ∈ Finset.range k0, π p * g p +
      ∑ l ∈ Finset.range m, c (k0 + l) * g (k0 + l) =
        ∑ p ∈ Finset.range st.1.length, c p * g p := by
    intro g
    rw [hm, Finset.sum_range_add]
    congr 1
    exact Finset.sum_congr rfl fun p hp ↦ by rw [hc0 p (Finset.mem_range.1 hp)]
  refine ⟨fun l ↦ c (k0 + l), fun l ↦ hcd _, fun k hk ↦ ?_, fun ρ hρ ↦ ?_⟩
  · rw [hres1, hlen1, hW k hk, hm, Finset.sum_range_add]
    have h0 : ∑ p ∈ Finset.range k0, c p * M.sem ((vOf (st.1.getD p [])).getD k O.zero) = 0 :=
      Finset.sum_eq_zero fun p hp ↦ by rw [hwz p (Finset.mem_range.1 hp) k hk, mul_zero]
    rw [h0, zero_add]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    have hl := Finset.mem_range.1 hl
    have hd : (st.1.drop k0).getD l [] = st.1.getD (k0 + l) [] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_drop, ← List.getD_eq_getElem?_getD,
        Nat.add_comm]
    rw [gdMapLt _ _ _ (by simp [hm]; omega) [] [], hd]
  · have hρ2 : ρ ∈ st.2 ++ ((List.range (iota.length * E)).filter (· ∉ P)).map fun a ↦
        st.1.map fun X ↦ O.add (X.getD a O.zero) (O.neg (sumA O (fun i ↦
          O.mul ((vOf X).getD i O.zero) ((iota.getD i []).getD a O.zero)) iota.length)) := hρ
    rw [hres1, hlen1]
    rcases List.mem_append.1 hρ2 with hρ | hρ
    · obtain ⟨hl1, hl2⟩ := hcon ρ hρ
      have := hsplit (fun p ↦ M.sem (ρ.getD p O.zero))
      rw [this]; exact hl2
    · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hρ
      have haN := List.mem_range.1 (List.mem_filter.1 ha).1
      have := hsplit (fun p ↦ M.sem ((st.1.map fun X ↦ O.add (X.getD a O.zero)
        (O.neg (sumA O (fun i ↦ O.mul ((vOf X).getD i O.zero)
          ((iota.getD i []).getD a O.zero)) iota.length))).getD p O.zero))
      rw [this]
      have e : ∀ p ∈ Finset.range st.1.length, c p * M.sem ((st.1.map fun X ↦ O.add
          (X.getD a O.zero) (O.neg (sumA O (fun i ↦ O.mul ((vOf X).getD i O.zero)
            ((iota.getD i []).getD a O.zero)) iota.length))).getD p O.zero) =
          c p * vs M st.1 p a - ∑ i ∈ Finset.range iota.length,
            c p * M.sem ((vOf (st.1.getD p [])).getD i O.zero) * ioS M iota i a := by
        intro p hp
        rw [gdMapLt _ _ _ (Finset.mem_range.1 hp) [] O.zero, M.sem_add, M.sem_neg, sem_sumA]
        simp only [M.sem_mul]
        rw [mul_add, mul_neg, ← sub_eq_add_neg, Finset.mul_sum]
        exact congrArg _ (Finset.sum_congr rfl fun i _ ↦ by rw [ioS]; ring)
      have hS2 : ∑ p ∈ Finset.range st.1.length, ∑ i ∈ Finset.range iota.length,
          c p * M.sem ((vOf (st.1.getD p [])).getD i O.zero) * ioS M iota i a =
          ∑ i ∈ Finset.range iota.length, V i * ioS M iota i a := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [hW i (Finset.mem_range.1 hi), Finset.sum_mul]
      rw [Finset.sum_congr rfl e, Finset.sum_sub_distrib, ← hX a haN, hS2, sub_self]

end VerifiedRisch.R2
