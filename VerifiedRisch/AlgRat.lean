import VerifiedRisch.AlgLevel

/-!
# Rational procedures over `K[y]/(F)` (step 1.11)

`algRatNull` and `algRatRoots` expand in the basis `1, y, …, yⁿ⁻¹` (after reduction mod `F`) and
call `K`'s procedures, as `ktRatNull` and `ktRatRoots` do with powers of `t`.
-/

open Polynomial Differential

namespace VerifiedRisch

variable {α : Type*}

/-- A basis of the rational solutions of a linear system over `K[y]/(F)`. -/
def algRatNull (P : RischOps α) (Fc : GPoly α) (N : ℕ) (rows : List (List (GPoly α))) :
    List (List ℚ) :=
  P.ratNull N (rows.flatMap fun ρ ↦ expandRows P.O N (ρ.map (GPoly.algRed P.O Fc)))

/-- The rational roots of a polynomial over `K[y]/(F)`. -/
def algRatRoots (P : RischOps α) (Fc : GPoly α) (p : List (GPoly α)) : List ℚ :=
  match (expandRows P.O p.length (p.map (GPoly.algRed P.O Fc))).filter
      (fun Q ↦ !GPoly.isZero P.O Q) with
  | [] => []
  | Q0 :: rest => (P.ratRoots Q0).filter fun r ↦ rest.all fun Q ↦ decide (r ∈ P.ratRoots Q)

variable {K : Type*} [Field K] [Differential K] [CharZero K] {P : RischOps α} (R : RischField K P)
  (Fc : GPoly α) [Fact (Irreducible (GPoly.toPoly R.M Fc))] [Fact (GPoly.toPoly R.M Fc).Monic]

local notation "tp" => GPoly.toPoly R.M

/-- **Rational null spaces over `K[y]/(F)`.** -/
theorem algRatNull_spec (N : ℕ) (rows : List (List (GPoly α))) :
    RatNullSpec N (rows.map fun ρ ↦ ρ.map (algM R.M Fc).sem) (algRatNull P Fc N rows) := by
  have hK := R.ratNull_spec N
    (rows.flatMap fun ρ ↦ expandRows P.O N (ρ.map (GPoly.algRed P.O Fc)))
  refine ⟨fun v hv ρ' hρ' ↦ ?_, fun x hx ↦ hK.2 x fun row' hrow' ↦ ?_⟩
  · obtain ⟨ρ, hρ, rfl⟩ := List.mem_map.1 hρ'
    exact (algRatApp_iff R.M Fc N ρ _).2 fun row hrow ↦
      hK.1 v hv _ (List.mem_map.2 ⟨row, List.mem_flatMap.2 ⟨ρ, hρ, hrow⟩, rfl⟩)
  · obtain ⟨row, hrow, rfl⟩ := List.mem_map.1 hrow'
    obtain ⟨ρ, hρ, hrow⟩ := List.mem_flatMap.1 hrow
    exact (algRatApp_iff R.M Fc N ρ x).1 (hx _ (List.mem_map.2 ⟨ρ, hρ, rfl⟩)) row hrow

/-- **Rational roots over `K[y]/(F)`.** -/
theorem algRatRoots_spec (p : List (GPoly α)) :
    GPoly.toPoly (algM R.M Fc) p ≠ 0 →
      ∀ r : ℚ, r ∈ algRatRoots P Fc p ↔ (GPoly.toPoly (algM R.M Fc) p).eval (r : AL R.M Fc) = 0 := by
  intro hp r
  set M' := algM R.M Fc
  set Ns := p.map (GPoly.algRed P.O Fc)
  set rows := expandRows P.O p.length Ns
  have hev : (GPoly.toPoly M' p).eval (r : AL R.M Fc) = 0 ↔
      ∀ row ∈ rows, (tp row).eval (r : K) = 0 := by
    rw [eval_toPoly_sum M']
    have e2 : ∀ j, M'.sem (p.getD j (P.O.algExt Fc).zero) * (r : AL R.M Fc) ^ j =
        M'.sem (p.getD j []) * algebraMap K (AL R.M Fc) ((r : K) ^ j) := fun j ↦ by
      rw [map_pow, map_ratCast]; rfl
    simp only [e2]
    rw [algRow_iff R.M Fc p p.length (fun j ↦ (r : K) ^ j), ← expandRows_iff R.M]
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
  unfold algRatRoots
  split
  · rename_i hf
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
    by_cases hj0 : j0 < p.length
    · have h := (algRow_iff R.M Fc p p.length fun j ↦ if j = j0 then 1 else 0).2 (by
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        split_ifs with h
        · subst h; rw [hNs j (Finset.mem_range.1 hj), zero_mul]
        · rw [C_0, mul_zero])
      simpa [apply_ite, mul_ite, Finset.sum_ite_eq', hj0] using h
    · rw [List.getD_eq_default _ _ (not_lt.1 hj0)]
      exact M'.sem_zero
  · rename_i Q0 rest hf
    have hf' : rows.filter (fun Q ↦ !GPoly.isZero P.O Q) = Q0 :: rest := hf
    rw [hf']
    simp only [List.mem_cons, forall_eq_or_imp, List.mem_filter, List.all_eq_true,
      decide_eq_true_eq]

end VerifiedRisch
