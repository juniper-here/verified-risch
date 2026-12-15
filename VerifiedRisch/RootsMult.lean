import VerifiedRisch.PuiseuxShift
import RischTragerBronstein.Computable.SquarefreePart
import RischTragerBronstein.Algebraic.NFRoots
import VerifiedRisch.RootsFast

/-!
# Roots with multiplicities

`rmOf roots P`: the candidates `roots (sqfreePart P)`, deduplicated, each with its multiplicity in
`P` (`multR`, repeated exact division by `X − r`), accepted when the multiplicities add up to the
degree. `rmOf_spec`: this is sound (`RMSpec`) whatever `roots` returns. `rmNF M`: with the roots
of a number field (`rootsF`: checked guesses, then Trager's norm method for the rest).
-/

open Polynomial

namespace Puis

open CPoly

set_option linter.unusedSectionVars false

variable {F : Type*} [Field F] [DecidableEq F]

/-- The multiplicity of `r` (at most `k`). -/
def multR (r : F) : ℕ → CPoly F → ℕ
  | 0, _ => 0
  | k + 1, P =>
    if isZero (divMod P [-r, 1]).2 && !isZero P then multR r k (divMod P [-r, 1]).1 + 1 else 0

lemma pow_dvd_multR (r : F) : ∀ (k : ℕ) (P : CPoly F),
    (X - Polynomial.C r) ^ multR r k P ∣ toPoly P
  | 0, P => by simp [multR]
  | k + 1, P => by
    unfold multR
    split_ifs with h
    · simp only [Bool.and_eq_true] at h
      have e := divMod_spec P [-r, 1]
      rw [(isZero_iff _).mp h.1, add_zero] at e
      have hl : toPoly ([-r, 1] : CPoly F) = X - Polynomial.C r := by
        simp [toPoly_cons]; ring
      rw [e, hl, pow_succ]
      exact mul_dvd_mul_right (pow_dvd_multR r k _) _
    · simp

/-- Roots with multiplicities from a list of candidate roots. -/
def rmOf (roots : CPoly F → Option (List F)) : RootsM F := fun P ↦
  if isZero P then none else
  match roots (sqfreePart P) with
  | none => none
  | some rs =>
    if ((rs.dedup.map fun r ↦ (r, multR r P.length P)).map Prod.snd).sum = degT P then
      some (rs.dedup.map fun r ↦ (r, multR r P.length P))
    else none

/-- **`rmOf` is sound.** -/
theorem rmOf_spec (roots : CPoly F → Option (List F)) : RMSpec (rmOf roots) := by
  intro P L hL
  unfold rmOf at hL
  split_ifs at hL with hz
  split at hL
  · cases hL
  rename_i rs _
  split_ifs at hL with hsum
  cases hL
  refine ⟨by simpa [List.map_map, Function.comp_def] using List.nodup_dedup rs, ?_⟩
  have hP : toPoly P ≠ 0 := fun h ↦ hz ((isZero_iff _).mpr h)
  set f : F → F[X] := fun r ↦ (X - Polynomial.C r) ^ multR r P.length P
  have hprod : ((rs.dedup.map fun r ↦ (r, multR r P.length P)).map
      fun p ↦ (X - Polynomial.C p.1) ^ p.2).prod = ∏ r ∈ rs.dedup.toFinset, f r := by
    rw [List.map_map, List.prod_toFinset _ (List.nodup_dedup rs)]
    rfl
  have hdvd : (∏ r ∈ rs.dedup.toFinset, f r) ∣ toPoly P :=
    Finset.prod_dvd_of_coprime
      (fun a _ b _ hab ↦ (pairwise_coprime_X_sub_C (s := id) Function.injective_id hab).pow)
      (fun r _ ↦ pow_dvd_multR r _ P)
  obtain ⟨s, hs⟩ := hdvd
  have hdeg : (∏ r ∈ rs.dedup.toFinset, f r).natDegree = (toPoly P).natDegree := by
    rw [natDegree_prod_of_monic _ _ (fun r _ ↦ (monic_X_sub_C r).pow _), ← degT_eq, ← hsum,
      List.map_map]
    simp only [f, (monic_X_sub_C _).natDegree_pow, natDegree_X_sub_C, mul_one]
    rw [List.sum_toFinset _ (List.nodup_dedup rs)]
    rfl
  have hs0 : s ≠ 0 := by rintro rfl; rw [mul_zero] at hs; exact hP hs
  have hprod0 : (∏ r ∈ rs.dedup.toFinset, f r) ≠ 0 := by rintro h; rw [h, zero_mul] at hs; exact hP hs
  have hsd : s.natDegree = 0 := by
    have := congrArg natDegree hs
    rw [natDegree_mul hprod0 hs0, hdeg] at this
    omega
  refine ⟨s.coeff 0, ?_⟩
  rw [hprod, hs, eq_C_of_natDegree_eq_zero hsd, mul_comm, coeff_C_zero]

/-- Roots with multiplicities in a number field. -/
def rmNF (M : CPoly ℚ) [Fact (Irreducible (toPoly M))] : RootsM (NFC.NF M) :=
  rmOf (rootsF M)

theorem rmNF_spec (M : CPoly ℚ) [Fact (Irreducible (toPoly M))] : RMSpec (rmNF M) :=
  rmOf_spec _

end Puis
