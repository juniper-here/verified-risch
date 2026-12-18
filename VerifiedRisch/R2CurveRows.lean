import VerifiedRisch.R2CurveSol

/-!
# The rows of `curvePrde` (milestone H6)

`sem_rowLift`: the coordinates of the lifted row `lift (ρ.take k) ++ 0ᵏ ++ lift (ρ.drop k)`;
`rows_sum`: with `π p = μ p` for `p < k`, a row of `curvePrde` evaluates, at `(π, μ)`, to the
image of the row's value at the parameters `μ`.
-/

open Polynomial Differential

set_option linter.unusedSectionVars false

namespace VerifiedRisch.R2

open GPoly Ech

section Rows

variable {β : Type*} {Pi : RischOps β} {O : COps (GFrac β)} {κ : Type*} [Field κ]
  [Differential κ] [CharZero κ] (R : RischField κ Pi) [Differential (RatFunc κ)]
  (M : CField (GFrac β) (RatFunc κ) O)

lemma sem_opt (hsem : ∀ q, M.sem q = GFrac.sem R.M q) (o : Option β) :
    M.sem ((o.map (liftC Pi.O)).getD O.zero) =
      algebraMap κ (RatFunc κ) (R.M.sem (o.getD Pi.O.zero)) := by
  cases o
  · simp [M.sem_zero, R.M.sem_zero]
  · simp [hsem, sem_liftC R.M]

/-- **The coordinates of the lifted row.** -/
lemma sem_rowLift (hsem : ∀ q, M.sem q = GFrac.sem R.M q) (ρ : List β) (k' i : ℕ) :
    M.sem ((List.map (liftC Pi.O) (List.take k' ρ) ++ List.replicate k' O.zero ++
        List.map (liftC Pi.O) (List.drop k' ρ)).getD i O.zero) =
      algebraMap κ (RatFunc κ) (R.M.sem (if i < k' then ρ.getD i Pi.O.zero else
        if i < 2 * k' then Pi.O.zero else ρ.getD (i - k') Pi.O.zero)) := by
  rw [List.getD_eq_getElem?_getD]
  simp only [List.getElem?_append, List.getElem?_map, List.getElem?_take, List.getElem?_drop,
    List.getElem?_replicate, List.length_append, List.length_map, List.length_take,
    List.length_replicate, List.getD_eq_getElem?_getD]
  have z0 : algebraMap κ (RatFunc κ) (R.M.sem Pi.O.zero) = 0 := by simp [R.M.sem_zero]
  by_cases hl : k' ≤ ρ.length
  · rw [min_eq_left hl]
    split_ifs <;> first
      | (rw [sem_opt R M hsem]; done)
      | (exfalso; omega)
      | (simp [M.sem_zero, R.M.sem_zero]; done)
      | (rw [sem_opt R M hsem]; congr 3; omega)
      | (rw [sem_opt R M hsem, show k' + (i - (k' + k')) = i - k' by omega]; done)
  · rw [min_eq_right (by omega)]
    split_ifs <;> first
      | (rw [sem_opt R M hsem]; done)
      | (exfalso; omega)
      | (simp [M.sem_zero, R.M.sem_zero]; done)
      | (rw [sem_opt R M hsem]; congr 3; omega)
      | (simp (disch := omega) only [List.getElem?_eq_none, Option.getD_none, M.sem_zero,
          R.M.sem_zero, map_zero, Option.map_none]; done)
      | (simp only [Option.getD_some, M.sem_zero]
         rw [List.getElem?_eq_none (by omega)]; simp [R.M.sem_zero]; done)

/-- **A row of `curvePrde` at `(π, μ)`.** -/
lemma rows_sum (hsem : ∀ q, M.sem q = GFrac.sem R.M q) (ρ : List β) (k' np : ℕ) (hk : k' ≤ np)
    (hρ : ρ.length ≤ np) (π : ℕ → RatFunc κ) (π' : ℕ → κ)
    (hπ : ∀ q < k', π q = algebraMap κ (RatFunc κ) (π' q)) :
    ∑ p ∈ Finset.range k', π p * M.sem ((List.map (liftC Pi.O) (List.take k' ρ) ++
        List.replicate k' O.zero ++ List.map (liftC Pi.O) (List.drop k' ρ)).getD p O.zero) +
      ∑ x ∈ Finset.range np, algebraMap κ (RatFunc κ) (π' x) * M.sem ((List.map (liftC Pi.O)
        (List.take k' ρ) ++ List.replicate k' O.zero ++ List.map (liftC Pi.O)
        (List.drop k' ρ)).getD (k' + x) O.zero) =
      algebraMap κ (RatFunc κ) (VerifiedRisch.ev R.M ρ π') := by
  rw [VerifiedRisch.ev_eq_sum R.M ρ π' np hρ, map_sum]
  have h1 : ∑ p ∈ Finset.range k', π p * M.sem ((List.map (liftC Pi.O) (List.take k' ρ) ++
        List.replicate k' O.zero ++ List.map (liftC Pi.O) (List.drop k' ρ)).getD p O.zero) =
      ∑ x ∈ Finset.range np, if x < k' then algebraMap κ (RatFunc κ)
        (R.M.sem (ρ.getD x Pi.O.zero) * π' x) else 0 := by
    rw [← Finset.sum_filter]
    have : (Finset.range np).filter (· < k') = Finset.range k' := by
      ext x; simp only [Finset.mem_filter, Finset.mem_range]; omega
    rw [this]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hp' := Finset.mem_range.1 hp
    simp only [sem_rowLift R M hsem, hp', ↓reduceIte, hπ p hp', map_mul]; ring
  rw [h1, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [sem_rowLift R M hsem]
  by_cases hx : x < k'
  · simp only [hx, ↓reduceIte, show ¬ k' + x < k' by omega, show k' + x < 2 * k' by omega]
    simp [R.M.sem_zero]
  · simp only [hx, ↓reduceIte, show ¬ k' + x < k' by omega, show ¬ k' + x < 2 * k' by omega,
      show k' + x - k' = x by omega, map_mul]
    ring

/-- **The rows `π p − μ p`.** -/
lemma units_sum (k' np p : ℕ) (hp : p < k') (hk : k' ≤ np) (π μ : ℕ → RatFunc κ)
    (hπμ : π p = μ p) :
    ∑ q ∈ Finset.range k', π q * M.sem ((fAdd O (fUnit O p)
        (fSmul O (O.neg O.one) (fUnit O (k' + p)))).getD q O.zero) +
      ∑ x ∈ Finset.range np, μ x * M.sem ((fAdd O (fUnit O p)
        (fSmul O (O.neg O.one) (fUnit O (k' + p)))).getD (k' + x) O.zero) = 0 := by
  set ρ := fAdd O (fUnit O p) (fSmul O (O.neg O.one) (fUnit O (k' + p))) with hρ
  have hlen : ρ.length ≤ k' + np := by
    rw [hρ, length_fAdd, length_fSmul, length_fUnit, length_fUnit]; omega
  have h0 : VerifiedRisch.ev M ρ (fun q ↦ if q < k' then π q else μ (q - k')) = 0 := by
    rw [hρ, ev_fAdd, ev_fSmul, ev_fUnit, ev_fUnit, M.sem_neg, M.sem_one]
    simp only [hp, ↓reduceIte, show ¬ k' + p < k' by omega, Nat.add_sub_cancel_left, hπμ]
    ring
  rw [VerifiedRisch.ev_eq_sum M ρ _ (k' + np) hlen, Finset.sum_range_add] at h0
  rw [← h0]
  congr 1
  · exact Finset.sum_congr rfl fun q hq ↦ by
      simp only [Finset.mem_range.1 hq, ↓reduceIte]; ring
  · exact Finset.sum_congr rfl fun x _ ↦ by
      simp only [show ¬ k' + x < k' by omega, ↓reduceIte, Nat.add_sub_cancel_left]; ring

end Rows

/-- **`rdeAuto` reads a zero denominator as the zero fraction.** -/
lemma rdeAuto_zero_den {α : Type*} (n : ℕ) (fs : Row α) (P : RischOps α)
    (prdeR : α → List (List α) → List (List α) × List (List α)) (exp : Bool) (η : α) (o : Ord α)
    (e : List ℤ) (f : GPoly α × GPoly α) (gs : List (El α)) (hz : GPoly.isZero P.O f.2 = true) :
    rdeAuto n fs P prdeR exp η o e f gs = rdeAuto n fs P prdeR exp η o e ([], [P.O.one]) gs := by
  have hfr : fracF P.O exp f = fracF P.O exp ([], [P.O.one]) := by
    simp only [fracF, normFrac, hz, Bool.or_true, ↓reduceIte]
    simp [GPoly.isZero]
  simp only [rdeAuto, rdeBounds, rdeT, hfr]


end VerifiedRisch.R2
