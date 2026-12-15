import VerifiedRisch.NormMono
import VerifiedRisch.KtRows
import VerifiedRisch.NormFrac

/-!
# Rational roots and rational null spaces over `K(t)` (DESIGN D7)

A rational number `x` is a root of `Σᵢ pᵢ zⁱ` with `pᵢ ∈ K(t)` exactly when, after clearing
denominators, `Σᵢ Nᵢ(t) xⁱ = 0` in `K[t]`, that is when `x` is a root of each coefficient of `t`.
The same holds for a rational solution of a linear system. So `ktRatRoots` and `ktRatNull` expand
in powers of `t` (`expandRows`) and call `K`'s operations; nothing about the derivation is used.
-/

universe u

open Polynomial Differential

namespace VerifiedRisch

variable {α : Type*}

/-- Row `k` lists the `tᵏ`-coefficients of `N₀, …, N_{N-1}`. -/
def expandRows (O : COps α) (N : ℕ) (Ns : List (GPoly α)) : List (List α) :=
  (List.range ((Ns.map List.length).foldr max 0)).map fun k ↦
    (List.range N).map fun j ↦ (Ns.getD j []).getD k O.zero

/-- The rational roots of a polynomial over `K(t)`. -/
def ktRatRoots (P : RischOps α) (p : List (GFrac α)) : List ℚ :=
  match (expandRows P.O p.length (comDen P.O (p.map (normFrac P.O))).2).filter
      (fun Q ↦ !GPoly.isZero P.O Q) with
  | [] => []
  | Q0 :: rest => (P.ratRoots Q0).filter fun r ↦ rest.all fun Q ↦ decide (r ∈ P.ratRoots Q)

/-- A basis of the rational solutions of a linear system over `K(t)`. -/
def ktRatNull (P : RischOps α) (N : ℕ) (rows : List (List (GFrac α))) : List (List ℚ) :=
  P.ratNull N (rows.flatMap fun ρ ↦ expandRows P.O N (comDen P.O (ρ.map (normFrac P.O))).2)

section Semantics

variable {O : COps α} {K : Type u} [Field K] [Differential K] (M : CField α K O)

local notation "tp" => GPoly.toPoly M
local notation "φ" => algebraMap K[X] (RatFunc K)
local notation "ι" => algebraMap K (RatFunc K)

lemma length_getD_le (Ns : List (GPoly α)) (j : ℕ) :
    (Ns.getD j []).length ≤ (Ns.map List.length).foldr max 0 := by
  by_cases hj : j < Ns.length
  · rw [List.getD_eq_getElem _ _ hj]
    exact le_foldr_max' _ 0 _ (List.mem_map.2 ⟨_, List.getElem_mem hj, rfl⟩)
  · rw [List.getD_eq_default _ _ (not_lt.1 hj)]; simp

lemma getD_range_map' {β : Type*} (N j : ℕ) (f : ℕ → β) (d : β) (hj : j < N) :
    ((List.range N).map f).getD j d = f j := by
  rw [List.getD_eq_getElem _ _ (by simpa using hj)]; simp

lemma coeff_sum_toPoly_C (N : ℕ) (Ns : List (GPoly α)) (c : ℕ → K) (k : ℕ) :
    (∑ j ∈ Finset.range N, tp (Ns.getD j []) * C (c j)).coeff k =
      ∑ j ∈ Finset.range N, M.sem ((Ns.getD j []).getD k O.zero) * c j := by
  rw [finsetSum_coeff]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [coeff_mul_C, coeff_toPoly_sem]

/-- **Expanding in powers of `t`.** -/
lemma expandRows_iff (N : ℕ) (Ns : List (GPoly α)) (c : ℕ → K) :
    (∀ row ∈ expandRows O N Ns, ∑ j ∈ Finset.range N, M.sem (row.getD j O.zero) * c j = 0) ↔
      ∑ j ∈ Finset.range N, tp (Ns.getD j []) * C (c j) = 0 := by
  have hrow : ∀ k, ∑ j ∈ Finset.range N,
      M.sem (((List.range N).map fun j ↦ (Ns.getD j []).getD k O.zero).getD j O.zero) * c j =
      ∑ j ∈ Finset.range N, M.sem ((Ns.getD j []).getD k O.zero) * c j := fun k ↦
    Finset.sum_congr rfl fun j hj ↦ by
      rw [getD_range_map' _ _ _ _ (Finset.mem_range.1 hj)]
  constructor
  · intro h
    ext k
    rw [coeff_sum_toPoly_C, coeff_zero]
    by_cases hk : k < (Ns.map List.length).foldr max 0
    · have := h _ (List.mem_map.2 ⟨k, List.mem_range.2 hk, rfl⟩)
      rwa [hrow] at this
    · refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [List.getD_eq_default _ _ (le_trans (length_getD_le Ns j) (not_lt.1 hk)), M.sem_zero,
        zero_mul]
  · intro h row hr
    obtain ⟨k, -, rfl⟩ := List.mem_map.1 hr
    rw [hrow, ← coeff_sum_toPoly_C, h, coeff_zero]

lemma length_expandRows {N : ℕ} {Ns : List (GPoly α)} {row : List α}
    (h : row ∈ expandRows O N Ns) : row.length = N := by
  obtain ⟨k, -, rfl⟩ := List.mem_map.1 h; simp

/-- Horner evaluation as a finite sum. -/
lemma eval_toPoly_sum (l : GPoly α) (x : K) :
    (tp l).eval x = ∑ j ∈ Finset.range l.length, M.sem (l.getD j O.zero) * x ^ j := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [GPoly.toPoly_cons, eval_add, eval_mul, eval_C, eval_X, ih, List.length_cons,
      Finset.sum_range_succ', Finset.mul_sum]
    simp only [List.getD_cons_succ, List.getD_cons_zero, pow_zero, mul_one, pow_succ]
    rw [add_comm]
    congr 1
    exact Finset.sum_congr rfl fun j _ ↦ by ring

lemma toPoly_eq_zero_of_sem (l : GPoly α) (h : ∀ j, M.sem (l.getD j O.zero) = 0) : tp l = 0 := by
  ext j; rw [coeff_toPoly_sem, h, coeff_zero]

section Frac

variable (w : GPoly α)

/-- Clearing denominators in one row: `Σⱼ ρⱼ cⱼ = 0` over `K(t)` exactly when
`Σⱼ Nⱼ cⱼ = 0` in `K[t]`. -/
lemma row_iff (ρ : List (GFrac α)) (N : ℕ) (c : ℕ → K) :
    ∑ j ∈ Finset.range N, (ρ.map (GFrac.sem M)).getD j 0 * ι (c j) = 0 ↔
      ∑ j ∈ Finset.range N, tp ((comDen O (ρ.map (normFrac O))).2.getD j []) * C (c j) = 0 := by
  have hd : ∀ b ∈ ρ.map (normFrac O), tp b.2 ≠ 0 := fun b hb ↦ by
    obtain ⟨b0, _, rfl⟩ := List.mem_map.1 hb
    exact (normFrac_spec M b0).2.1.ne_zero
  obtain ⟨h0, hl, hm⟩ := comDen_spec M _ hd
  set D := (comDen O (ρ.map (normFrac O))).1
  set Ns := (comDen O (ρ.map (normFrac O))).2
  have hsem : ρ.map (GFrac.sem M) = Ns.map fun G ↦ φ (tp G) / φ (tp D) := by
    rw [← hm, List.map_map]
    exact List.map_congr_left fun b _ ↦ (normFrac_spec M b).1.symm
  have hφD : φ (tp D) ≠ 0 := RatFunc.algebraMap_ne_zero h0
  have hget : ∀ j, (ρ.map (GFrac.sem M)).getD j 0 = φ (tp (Ns.getD j [])) / φ (tp D) := by
    intro j
    rw [hsem]
    by_cases hj : j < Ns.length
    · rw [List.getD_eq_getElem _ _ (by simpa using hj), List.getD_eq_getElem _ _ hj,
        List.getElem_map]
    · rw [List.getD_eq_default _ _ (by simpa using hj), List.getD_eq_default _ _ (not_lt.1 hj)]
      simp
  have key : ∑ j ∈ Finset.range N, (ρ.map (GFrac.sem M)).getD j 0 * ι (c j) =
      φ (∑ j ∈ Finset.range N, tp (Ns.getD j []) * C (c j)) / φ (tp D) := by
    rw [map_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hget, map_mul, φ_C]; ring
  rw [key, div_eq_zero_iff, or_iff_left hφD,
    map_eq_zero_iff _ (IsFractionRing.injective K[X] (RatFunc K))]

end Frac

end Semantics

section Spec

variable {K : Type u} [Field K] [Differential K] [CharZero K] {P : RischOps α} (R : RischField K P)

local notation "tp" => GPoly.toPoly R.M
local notation "ι" => algebraMap K (RatFunc K)

/-- **Rational roots over `K(t)`.** -/
theorem ktRatRoots_spec (w : GPoly α) (p : List (GFrac α)) :
    letI := ratFuncOfDeriv (tp w)
    GPoly.toPoly (CField.nmonomial R.M w) p ≠ 0 →
      ∀ r : ℚ, r ∈ ktRatRoots P p ↔ (GPoly.toPoly (CField.nmonomial R.M w) p).eval (r : RatFunc K) = 0 := by
  let _ := ratFuncOfDeriv (tp w)
  intro hp r
  set M' := CField.nmonomial R.M w
  set Ns := (comDen P.O (p.map (normFrac P.O))).2
  set rows := expandRows P.O p.length Ns
  -- the value at `r`, by rows
  have hev : (GPoly.toPoly M' p).eval (r : RatFunc K) = 0 ↔
      ∀ row ∈ rows, (tp row).eval (r : K) = 0 := by
    rw [eval_toPoly_sum M']
    have e1 : ∀ j, M'.sem (p.getD j (P.O.nmonomial w).zero) = (p.map (GFrac.sem R.M)).getD j 0 :=
      fun j ↦ (getD_map_sem M' p j).symm
    have e2 : ∀ j, ((r : RatFunc K)) ^ j = ι ((r : K) ^ j) := fun j ↦ by simp
    simp only [e1, e2]
    rw [row_iff R.M p p.length (fun j ↦ (r : K) ^ j), ← expandRows_iff R.M]
    refine forall₂_congr fun row hrow ↦ ?_
    rw [eval_toPoly_sum, length_expandRows hrow]
  rw [hev]
  have hnz : ∀ Q ∈ rows.filter (fun Q ↦ !GPoly.isZero P.O Q), tp Q ≠ 0 := fun Q hQ h ↦ by
    have := (List.mem_filter.1 hQ).2
    rw [(GPoly.isZero_iff R.M Q).2 h] at this; simp at this
  have hall : (∀ row ∈ rows, (tp row).eval (r : K) = 0) ↔
      ∀ Q ∈ rows.filter (fun Q ↦ !GPoly.isZero P.O Q), r ∈ P.ratRoots Q := by
    constructor
    · intro h Q hQ
      exact (R.ratRoots_spec Q (hnz Q hQ) r).2 (h Q (List.mem_filter.1 hQ).1)
    · intro h row hrow
      by_cases hz : GPoly.isZero P.O row = true
      · rw [(GPoly.isZero_iff R.M row).1 hz, eval_zero]
      · exact (R.ratRoots_spec row (fun h0 ↦ hz ((GPoly.isZero_iff R.M row).2 h0)) r).1
          (h row (List.mem_filter.2 ⟨hrow, by simpa using hz⟩))
  rw [hall]
  unfold ktRatRoots
  split
  · rename_i hf
    -- every row is zero, so `p = 0`
    exfalso
    apply hp
    have hzero : ∀ row ∈ rows, tp row = 0 := fun row hrow ↦ by
      by_contra h
      have : row ∈ rows.filter (fun Q ↦ !GPoly.isZero P.O Q) :=
        List.mem_filter.2 ⟨hrow, by
          have h2 : GPoly.isZero P.O row ≠ true := fun h1 ↦ h ((GPoly.isZero_iff R.M row).1 h1)
          simpa using h2⟩
      rw [hf] at this; simp at this
    have hNs : ∀ j < p.length, tp (Ns.getD j []) = 0 := fun j hj ↦
      toPoly_eq_zero_of_sem R.M _ fun k ↦ by
        by_cases hk : k < (Ns.map List.length).foldr max 0
        · have hr := hzero _ (List.mem_map.2 ⟨k, List.mem_range.2 hk, rfl⟩)
          have := congrArg (fun q ↦ q.coeff j) hr
          simp only [coeff_toPoly_sem, coeff_zero] at this
          rwa [getD_range_map' _ _ _ _ hj] at this
        · rw [List.getD_eq_default _ _ (le_trans (length_getD_le Ns j) (not_lt.1 hk)),
            R.M.sem_zero]
    refine toPoly_eq_zero_of_sem M' p fun j0 ↦ ?_
    rw [← getD_map_sem M' p j0]
    change (p.map (GFrac.sem R.M)).getD j0 0 = 0
    by_cases hj0 : j0 < p.length
    · have h := (row_iff R.M p p.length fun j ↦ if j = j0 then 1 else 0).2 (by
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        split_ifs with h
        · subst h; rw [hNs j (Finset.mem_range.1 hj), zero_mul]
        · rw [C_0, mul_zero])
      simpa [apply_ite, mul_ite, Finset.sum_ite_eq', hj0] using h
    · rw [List.getD_eq_default _ _ (by simpa using hj0)]
  · rename_i Q0 rest hf
    have hf' : rows.filter (fun Q ↦ !GPoly.isZero P.O Q) = Q0 :: rest := hf
    rw [hf']
    simp only [List.mem_cons, forall_eq_or_imp, List.mem_filter, List.all_eq_true,
      decide_eq_true_eq]

lemma ratApp_row_iff (w : GPoly α) (N : ℕ) (ρ : List (GFrac α)) (x : ℕ → ℚ) :
    letI := ratFuncOfDeriv (tp w)
    ratApp N (ρ.map (CField.nmonomial R.M w).sem) x = 0 ↔
      ∀ row ∈ expandRows P.O N (comDen P.O (ρ.map (normFrac P.O))).2,
        ratApp N (row.map R.M.sem) x = 0 := by
  let _ := ratFuncOfDeriv (tp w)
  have e1 : ratApp N (ρ.map (CField.nmonomial R.M w).sem) x =
      ∑ j ∈ Finset.range N, (ρ.map (GFrac.sem R.M)).getD j 0 * ι (x j : K) :=
    Finset.sum_congr rfl fun j _ ↦ by rw [map_ratCast]; rfl
  rw [e1, row_iff R.M ρ N fun j ↦ (x j : K), ← expandRows_iff R.M]
  refine forall₂_congr fun row _ ↦ ?_
  unfold ratApp
  simp only [getD_map_sem]

/-- **Rational null spaces over `K(t)`.** -/
theorem ktRatNull_spec (w : GPoly α) (N : ℕ) (rows : List (List (GFrac α))) :
    letI := ratFuncOfDeriv (tp w)
    RatNullSpec N (rows.map fun ρ ↦ ρ.map (CField.nmonomial R.M w).sem) (ktRatNull P N rows) := by
  let _ := ratFuncOfDeriv (tp w)
  have hK := R.ratNull_spec N
    (rows.flatMap fun ρ ↦ expandRows P.O N (comDen P.O (ρ.map (normFrac P.O))).2)
  refine ⟨fun v hv ρ' hρ' ↦ ?_, fun x hx ↦ hK.2 x fun row' hrow' ↦ ?_⟩
  · obtain ⟨ρ, hρ, rfl⟩ := List.mem_map.1 hρ'
    exact (ratApp_row_iff R w N ρ _).2 fun row hrow ↦
      hK.1 v hv _ (List.mem_map.2 ⟨row, List.mem_flatMap.2 ⟨ρ, hρ, hrow⟩, rfl⟩)
  · obtain ⟨row, hrow, rfl⟩ := List.mem_map.1 hrow'
    obtain ⟨ρ, hρ, hrow⟩ := List.mem_flatMap.1 hrow
    exact (ratApp_row_iff R w N ρ x).1 (hx _ (List.mem_map.2 ⟨ρ, hρ, rfl⟩)) row hrow

end Spec

end VerifiedRisch
