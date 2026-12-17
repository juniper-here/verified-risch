import VerifiedRisch.R2RamLev
import VerifiedRisch.R2InfOracleSpec

/-!
# One level of the ramified oracle (milestone 2, step 7)

`ramStep_inv`: `ramStep` keeps the invariant `FoldInv`: there are constants `c` (equal to `π`
on the first `k0` slots) with `X = Σₚ cₚ Xsₚ` on the levels `< k`, and every condition so far
holds for `c`. A level is solved by `prdeS` (`OSpec`) with `f − k w1E`.
-/

open Differential

namespace VerifiedRisch.R2

open Ech

variable {α K : Type*} [Field K] [Differential K] {O : COps α} (M : CField α K O) (n : ℕ)

/-- Entry `a` of the solution `p` of a list. -/
noncomputable def vs (Xs : List (List α)) (p a : ℕ) : K := M.sem ((Xs.getD p []).getD a O.zero)

/-- The invariant of the fold over the levels `< k`. -/
def FoldInv (E k0 : ℕ) (π X : ℕ → K) (k : ℕ) (st : List (List α) × List (List α)) : Prop :=
  k0 ≤ st.1.length ∧ (∀ p < st.1.length, ∀ a, k ≤ a / n → vs M st.1 p a = 0) ∧
  (∀ p < k0, ∀ a, vs M st.1 p a = 0) ∧
  ∃ c : ℕ → K, (∀ p < k0, c p = π p) ∧ (∀ p, (c p)′ = 0) ∧
    (∀ a < n * E, a / n < k → X a = ∑ p ∈ Finset.range st.1.length, c p * vs M st.1 p a) ∧
    (∀ ρ ∈ st.2, ρ.length ≤ st.1.length ∧
      ∑ p ∈ Finset.range st.1.length, c p * M.sem (ρ.getD p O.zero) = 0)

variable {M n}

lemma sem_ramNew (N k a : ℕ) (b : List α) :
    M.sem (((ramNew O n N k b)).getD a O.zero) =
      if a < N ∧ a / n = k then M.sem (b.getD (a % n) O.zero) else 0 := by
  by_cases ha : a < N
  · rw [ramNew, List.getD_eq_getElem _ _ (by simpa using ha), List.getElem_map,
      List.getElem_range]
    by_cases h : a / n = k
    · simp [ha, h]
    · simp [ha, h, M.sem_zero]
  · rw [ramNew, List.getD_eq_default _ _ (by simpa using ha), M.sem_zero]
    simp [ha]

lemma sem_ramRhs (C : List (List (List α))) (Hs : List (List α)) (k0 E : ℕ)
    (Xs : List (List α)) (k : ℕ) (hk : k ≤ E) (p l : ℕ) (hp : p < Xs.length) (hl : l < n) :
    M.sem (((ramRhs O n C Hs k0 E Xs k).getD p []).getD l O.zero) =
      (if p < k0 then M.sem ((Hs.getD p []).getD (k * n + l) O.zero) else 0) -
        ∑ lv ∈ Finset.range k, ∑ j ∈ Finset.range n,
          vs M Xs p (lv * n + j) * cc M C j l (k - lv) := by
  rw [ramRhs, gdMapRange _ _ p hp, gdMapRange _ _ l hl, M.sem_add, M.sem_neg, sem_sumA,
    sub_eq_add_neg]
  congr 1
  · split_ifs <;> simp [M.sem_zero]
  · congr 1
    have : ∀ lv, M.sem (if lv < k then sumA O (fun j ↦ O.mul ((Xs.getD p []).getD (lv * n + j)
        O.zero) (((C.getD j []).getD l []).getD (k - lv) O.zero)) n else O.zero) =
        if lv < k then ∑ j ∈ Finset.range n, vs M Xs p (lv * n + j) * cc M C j l (k - lv)
          else 0 := by
      intro lv
      split_ifs
      · rw [sem_sumA]; exact Finset.sum_congr rfl fun j _ ↦ M.sem_mul _ _
      · exact M.sem_zero
    simp only [this]
    rw [← Finset.sum_filter]
    congr 1
    ext x; simp only [Finset.mem_filter, Finset.mem_range]; omega

lemma div_idx (lv j : ℕ) (hj : j < n) : (lv * n + j) / n = lv ∧ (lv * n + j) % n = j := by
  have hn : 0 < n := by omega
  constructor
  · rw [Nat.add_comm, Nat.add_mul_div_right _ _ hn, Nat.div_eq_of_lt hj, zero_add]
  · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj]

/-- **The level equation in the form `OSpec` takes it.** -/
lemma ramLevel_eq {C : List (List (List α))} {w1E f : α} {Hs : List (List α)} {k0 E : ℕ}
    {π X : ℕ → K}
    (hlev : ∀ k < E, ∀ l < n, lev M n C (M.sem w1E) X k l + M.sem f * X (k * n + l) =
      ∑ p ∈ Finset.range k0, π p * M.sem ((Hs.getD p []).getD (k * n + l) O.zero))
    (k : ℕ) (hk : k < E) (st : List (List α) × List (List α)) (c : ℕ → K)
    (hk0le : k0 ≤ st.1.length) (hc0 : ∀ p < k0, c p = π p)
    (hX : ∀ a < n * E, a / n < k → X a = ∑ p ∈ Finset.range st.1.length, c p * vs M st.1 p a)
    (l : ℕ) (hl : l < n) :
    (X (k * n + l))′ + ∑ i ∈ Finset.range n, cc M C i l 0 * X (k * n + i) +
      M.sem (O.add f (O.neg (O.mul (O.natCast k) w1E))) * X (k * n + l) =
    ∑ p ∈ Finset.range (ramRhs O n C Hs k0 E st.1 k).length, c p *
      M.sem (((ramRhs O n C Hs k0 E st.1 k).getD p []).getD l O.zero) := by
  have h1 := hlev k hk l hl
  simp only [lev, Finset.sum_range_succ, Nat.sub_self] at h1
  have hrl : (ramRhs O n C Hs k0 E st.1 k).length = st.1.length := by simp [ramRhs]
  rw [hrl]
  have h2 : ∀ p ∈ Finset.range st.1.length,
      c p * M.sem (((ramRhs O n C Hs k0 E st.1 k).getD p []).getD l O.zero) =
        (if p < k0 then π p * M.sem ((Hs.getD p []).getD (k * n + l) O.zero) else 0) -
        ∑ lv ∈ Finset.range k, ∑ j ∈ Finset.range n,
          c p * vs M st.1 p (lv * n + j) * cc M C j l (k - lv) := by
    intro p hp
    rw [sem_ramRhs C Hs k0 E st.1 k (by omega) p l (Finset.mem_range.1 hp) hl, mul_sub,
      Finset.mul_sum]
    congr 1
    · split_ifs with h
      · rw [hc0 p h]
      · simp
    · refine Finset.sum_congr rfl fun lv _ ↦ ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [Finset.sum_congr rfl h2, Finset.sum_sub_distrib]
  have h3 : ∑ p ∈ Finset.range st.1.length,
      (if p < k0 then π p * M.sem ((Hs.getD p []).getD (k * n + l) O.zero) else 0) =
      ∑ p ∈ Finset.range k0, π p * M.sem ((Hs.getD p []).getD (k * n + l) O.zero) := by
    rw [← Finset.sum_filter]
    congr 1
    ext x; simp only [Finset.mem_filter, Finset.mem_range]; omega
  have h4 : ∑ p ∈ Finset.range st.1.length, ∑ lv ∈ Finset.range k, ∑ j ∈ Finset.range n,
      c p * vs M st.1 p (lv * n + j) * cc M C j l (k - lv) =
      ∑ lv ∈ Finset.range k, ∑ j ∈ Finset.range n, X (lv * n + j) * cc M C j l (k - lv) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun lv hlv ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj := Finset.mem_range.1 hj
    have hlv := Finset.mem_range.1 hlv
    rw [hX (lv * n + j) (by nlinarith) (by rw [(div_idx lv j hj).1]; exact hlv), Finset.sum_mul]
  rw [h3, h4, M.sem_add, M.sem_neg, M.sem_mul, M.sem_natCast]
  have h5 : ∑ i ∈ Finset.range n, cc M C i l 0 * X (k * n + i) =
      ∑ j ∈ Finset.range n, X (k * n + j) * cc M C j l 0 :=
    Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  rw [h5]
  linear_combination h1

lemma getD_take_lt (ρ : List α) (m p : ℕ) (d : α) (hp : p < m) :
    (ρ.take m).getD p d = ρ.getD p d := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hp, ← List.getD_eq_getElem?_getD]

/-- **`ramStep` keeps the invariant.** -/
theorem ramStep_inv {prdeS : α → List (List α) → List (List α) × List (List α)}
    {C : List (List (List α))} {w1E f : α} {Hs : List (List α)} {k0 E : ℕ} {π X : ℕ → K}
    (hOS : OSpec M n prdeS (fun j l ↦ cc M C j l 0))
    (hlev : ∀ k < E, ∀ l < n, lev M n C (M.sem w1E) X k l + M.sem f * X (k * n + l) =
      ∑ p ∈ Finset.range k0, π p * M.sem ((Hs.getD p []).getD (k * n + l) O.zero))
    (k : ℕ) (hk : k < E) (st : List (List α) × List (List α))
    (h : FoldInv M n E k0 π X k st) :
    FoldInv M n E k0 π X (k + 1) (ramStep O n prdeS (n * E) w1E C f Hs k0 E st k) := by
  obtain ⟨hk0le, hsupp, hzero, c, hc0, hcd, hX, hcon⟩ := h
  obtain ⟨μ, hμd, hμV, hμc⟩ := hOS _ (ramRhs O n C Hs k0 E st.1 k) c (fun l ↦ X (k * n + l)) hcd
    (fun l hl ↦ ramLevel_eq hlev k hk st c hk0le hc0 hX l hl)
  have hrl : (ramRhs O n C Hs k0 E st.1 k).length = st.1.length := by simp [ramRhs]
  rw [hrl] at hμc
  set r := prdeS (O.add f (O.neg (O.mul (O.natCast k) w1E))) (ramRhs O n C Hs k0 E st.1 k)
    with hr
  set np := st.1.length with hnp
  set L := r.1.length with hL
  have hlen : (st.1 ++ r.1.map (ramNew O n (n * E) k)).length = np + L := by simp [hnp, hL]
  have hvsOld : ∀ p < np, ∀ a, vs M (st.1 ++ r.1.map (ramNew O n (n * E) k)) p a =
      vs M st.1 p a := fun p hp a ↦ by simp only [vs]; rw [getD_append_left' _ _ _ _ hp]
  have hvsNew : ∀ l < L, ∀ a, vs M (st.1 ++ r.1.map (ramNew O n (n * E) k)) (np + l) a =
      if a < n * E ∧ a / n = k then M.sem ((r.1.getD l []).getD (a % n) O.zero) else 0 := by
    intro l hl a
    simp only [vs]
    rw [getD_append_right', gdMapLt r.1 _ l hl [] [], sem_ramNew,
      List.getD_eq_getElem _ _ hl]
  change FoldInv M n E k0 π X (k + 1)
    (st.1 ++ r.1.map (ramNew O n (n * E) k), st.2 ++ r.2.map (·.take (np + L)))
  have hsplit : ∀ g : ℕ → K, ∑ p ∈ Finset.range (np + L), g p =
      ∑ p ∈ Finset.range np, g p + ∑ l ∈ Finset.range L, g (np + l) :=
    fun g ↦ Finset.sum_range_add g np L
  refine ⟨by simp only [hlen]; omega, fun p hp a ha ↦ ?_, fun p hp a ↦ ?_,
    fun p ↦ if p < np then c p else μ (p - np), ?_, ?_, ?_, ?_⟩
  · simp only [hlen] at hp
    by_cases hpn : p < np
    · rw [hvsOld p hpn]; exact hsupp p hpn a (by omega)
    · obtain ⟨l, rfl⟩ : ∃ l, p = np + l := ⟨p - np, by omega⟩
      rw [hvsNew l (by omega)]
      have : ¬ (a < n * E ∧ a / n = k) := fun h ↦ by omega
      simp [this]
  · rw [hvsOld p (by omega)]; exact hzero p hp a
  · intro p hp; simp only [show p < np by omega, ↓reduceIte]; exact hc0 p hp
  · intro p; show (if p < np then c p else μ (p - np))′ = 0
    split_ifs
    · exact hcd p
    · exact hμd _
  · intro a ha hak
    simp only [hlen]
    rw [hsplit]
    have e1 : ∑ p ∈ Finset.range np, (if p < np then c p else μ (p - np)) *
        vs M (st.1 ++ r.1.map (ramNew O n (n * E) k)) p a =
        ∑ p ∈ Finset.range np, c p * vs M st.1 p a :=
      Finset.sum_congr rfl fun p hp ↦ by
        have hp := Finset.mem_range.1 hp
        simp only [hp, ↓reduceIte, hvsOld p hp]
    have e2 : ∀ l ∈ Finset.range L, (if np + l < np then c (np + l) else μ (np + l - np)) *
        vs M (st.1 ++ r.1.map (ramNew O n (n * E) k)) (np + l) a =
        μ l * (if a < n * E ∧ a / n = k then M.sem ((r.1.getD l []).getD (a % n) O.zero)
          else 0) := fun l hl ↦ by
      rw [hvsNew l (Finset.mem_range.1 hl)]
      simp
    rw [e1, Finset.sum_congr rfl e2]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hak with hlt | heq
    · have : ∀ l ∈ Finset.range L, μ l * (if a < n * E ∧ a / n = k then
          M.sem ((r.1.getD l []).getD (a % n) O.zero) else 0) = 0 := fun l _ ↦ by
        have : ¬ (a < n * E ∧ a / n = k) := fun h ↦ by omega
        simp [this]
      rw [Finset.sum_congr rfl this, Finset.sum_const_zero, add_zero]
      exact hX a ha hlt
    · have h0 : ∑ p ∈ Finset.range np, c p * vs M st.1 p a = 0 :=
        Finset.sum_eq_zero fun p hp ↦ by
          rw [hsupp p (Finset.mem_range.1 hp) a (by omega), mul_zero]
      rw [h0, zero_add]
      have hn : 0 < n := by
        rcases Nat.eq_zero_or_pos n with h | h
        · subst h; simp at ha
        · exact h
      have hmod := hμV (a % n) (Nat.mod_lt _ hn)
      have hak' : k * n + a % n = a := by rw [← heq]; rw [mul_comm]; exact Nat.div_add_mod a n
      simp only [hak'] at hμV hmod
      rw [hmod]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      simp [ha, heq]
  · intro ρ hρ
    rcases List.mem_append.1 hρ with hρ | hρ
    · obtain ⟨hl1, hl2⟩ := hcon ρ hρ
      refine ⟨by simp only [hlen]; omega, ?_⟩
      simp only [hlen]
      rw [hsplit]
      have e1 : ∑ p ∈ Finset.range np, (if p < np then c p else μ (p - np)) *
          M.sem (ρ.getD p O.zero) = ∑ p ∈ Finset.range np, c p * M.sem (ρ.getD p O.zero) :=
        Finset.sum_congr rfl fun p hp ↦ by simp [Finset.mem_range.1 hp]
      have e2 : ∀ l ∈ Finset.range L, (if np + l < np then c (np + l) else μ (np + l - np)) *
          M.sem (ρ.getD (np + l) O.zero) = 0 := fun l _ ↦ by
        rw [List.getD_eq_default _ _ (by omega), M.sem_zero, mul_zero]
      rw [e1, Finset.sum_congr rfl e2, hl2]; simp
    · obtain ⟨ρ0, hρ0, rfl⟩ := List.mem_map.1 hρ
      refine ⟨by simp [hlen], ?_⟩
      simp only [hlen]
      rw [hsplit]
      have e1 : ∑ p ∈ Finset.range np, (if p < np then c p else μ (p - np)) *
          M.sem ((ρ0.take (np + L)).getD p O.zero) =
          ∑ p ∈ Finset.range np, c p * M.sem (ρ0.getD p O.zero) :=
        Finset.sum_congr rfl fun p hp ↦ by
          have hp := Finset.mem_range.1 hp
          simp only [hp, ↓reduceIte, getD_take_lt ρ0 _ _ _ (by omega : p < np + L)]
      have e2 : ∑ l ∈ Finset.range L, (if np + l < np then c (np + l) else μ (np + l - np)) *
          M.sem ((ρ0.take (np + L)).getD (np + l) O.zero) =
          ∑ l ∈ Finset.range L, μ l * M.sem (ρ0.getD (np + l) O.zero) :=
        Finset.sum_congr rfl fun l hl ↦ by
          have hl := Finset.mem_range.1 hl
          simp only [show ¬ np + l < np by omega, ↓reduceIte, Nat.add_sub_cancel_left,
            getD_take_lt ρ0 _ _ _ (by omega : np + l < np + L)]
      rw [e1, e2]
      exact hμc ρ0 hρ0

end VerifiedRisch.R2
