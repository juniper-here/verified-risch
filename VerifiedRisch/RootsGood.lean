import VerifiedRisch.RootsMult
import VerifiedRisch.NfRootsCode
import RischTragerBronstein.Curves.CoverComplete

/-!
# Roots with multiplicities: exact multiplicities and completeness

* `multR_eq`: `multR r k P` is the multiplicity of `r` (capped at `k`).
* `RMGood`: a polynomial with reported roots is non-zero and every reported multiplicity is
  positive; `rmOf_good` for candidate lists made of roots.
* `rmOf_some`: with a complete candidate list, `rmOf` reports the roots of every polynomial that
  splits; `rmNF_some` in a number field.
-/

open Polynomial

namespace Puis

open CPoly Sup

set_option linter.unusedSectionVars false

variable {F : Type*} [Field F] [DecidableEq F]

lemma toPoly_lin (r : F) : toPoly ([-r, 1] : CPoly F) = X - Polynomial.C r := by
  simp [toPoly_cons]; ring

/-- **`multR` is the multiplicity.** -/
lemma multR_eq (r : F) : ∀ (k : ℕ) (P : CPoly F), toPoly P ≠ 0 →
    multR r k P = min k ((toPoly P).rootMultiplicity r)
  | 0, P, _ => by simp [multR]
  | k + 1, P, hP => by
    have hz : isZero P = false := by
      rcases h : isZero P
      · rfl
      · exact absurd ((isZero_iff _).mp h) hP
    have e := divMod_spec P [-r, 1]
    rw [toPoly_lin] at e
    unfold multR
    rw [hz]
    by_cases hr : isZero (divMod P [-r, 1]).2 = true
    · simp only [hr, Bool.not_false, Bool.and_true, ↓reduceIte]
      rw [(isZero_iff _).mp hr, add_zero] at e
      have hq : toPoly (divMod P [-r, 1]).1 ≠ 0 := by
        intro h0; rw [h0, zero_mul] at e; exact hP e
      rw [multR_eq r k _ hq, e, rootMultiplicity_mul (by rw [← e]; exact hP),
        rootMultiplicity_X_sub_C_self]
      omega
    · simp only [Bool.not_false, Bool.and_true, hr, Bool.false_eq_true, ↓reduceIte]
      have hroot : ¬ (toPoly P).IsRoot r := by
        intro h
        apply hr
        rw [isZero_iff]
        apply divMod_exact
        · rw [toPoly_lin]; exact X_sub_C_ne_zero r
        · rw [toPoly_lin]; exact dvd_iff_isRoot.mpr h
      rw [rootMultiplicity_eq_zero hroot]
      simp

/-- Reported roots come from a non-zero polynomial, with positive multiplicities. -/
def RMGood (rm : RootsM F) : Prop :=
  ∀ P L, rm P = some L → toPoly P ≠ 0 ∧ ∀ p ∈ L, 0 < p.2

lemma toPoly_ne_zero_of_not_isZero {P : CPoly F} (h : ¬ isZero P = true) : toPoly P ≠ 0 :=
  fun h0 ↦ h ((isZero_iff _).mpr h0)

lemma sqfree_root [CharZero F] {P : CPoly F} (hP : toPoly P ≠ 0) {r : F}
    (h : (toPoly (sqfreePart P)).eval r = 0) : (toPoly P).IsRoot r := by
  rw [IsRoot, sqfreePart_mul P hP, eval_mul, h, zero_mul]

/-- `rmOf` is good when the candidates are roots of the squarefree part. -/
theorem rmOf_good [CharZero F] (roots : CPoly F → Option (List F))
    (hs : ∀ Q rs, roots Q = some rs → ∀ r ∈ rs, (toPoly Q).eval r = 0) : RMGood (rmOf roots) := by
  intro P L hL
  unfold rmOf at hL
  split_ifs at hL with hz
  have hP := toPoly_ne_zero_of_not_isZero hz
  split at hL
  · cases hL
  rename_i rs hrs
  split_ifs at hL with hsum
  cases hL
  refine ⟨hP, fun p hp ↦ ?_⟩
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hp
  rw [multR_eq r _ P hP]
  have hroot := sqfree_root hP (hs _ _ hrs r (List.mem_dedup.mp hr))
  have h1 := (rootMultiplicity_pos hP).mpr hroot
  have h2 : 0 < P.length := by
    rcases P with _ | ⟨c, P⟩
    · exact absurd (by simp [toPoly]) hP
    · simp
  exact lt_min h2 h1

/-- **`rmOf` is complete**: a split polynomial gets its roots when the candidates are all there. -/
theorem rmOf_some [CharZero F] (roots : CPoly F → Option (List F)) (P : CPoly F)
    (hP : toPoly P ≠ 0) (hsplit : (toPoly P).roots.card = (toPoly P).natDegree) {rs : List F}
    (hrs : roots (sqfreePart P) = some rs)
    (hsound : ∀ r ∈ rs, (toPoly (sqfreePart P)).eval r = 0)
    (hcomp : ∀ r, (toPoly (sqfreePart P)).eval r = 0 → r ∈ rs) :
    (rmOf roots P).isSome := by
  have hz : ¬ isZero P = true := fun h ↦ hP ((isZero_iff _).mp h)
  -- the multiplicities add up to the degree
  have hroots : ∀ r, r ∈ rs.dedup ↔ r ∈ (toPoly P).roots := by
    intro r
    rw [List.mem_dedup, mem_roots hP]
    exact ⟨fun h ↦ sqfree_root hP (hsound r h),
      fun h ↦ hcomp r (VerifiedRisch.Nf.eval_sqfreePart_eq_zero P hP h)⟩
  have hlen : ∀ r, (toPoly P).rootMultiplicity r ≤ P.length := by
    intro r
    rw [← count_roots]
    refine (Multiset.count_le_card _ _).trans ((card_roots' _).trans ?_)
    exact (Curves.natDegree_toPoly_lt_length P hP).le
  have hsum : ((rs.dedup.map fun r ↦ (r, multR r P.length P)).map Prod.snd).sum = degT P := by
    rw [List.map_map]
    have e : (rs.dedup.map (Prod.snd ∘ fun r ↦ (r, multR r P.length P))) =
        rs.dedup.map fun r ↦ (toPoly P).roots.count r := by
      refine List.map_congr_left fun r _ ↦ ?_
      simp only [Function.comp_apply, multR_eq r _ P hP, count_roots]
      exact min_eq_right (hlen r)
    rw [e, degT_eq, ← hsplit, ← Multiset.toFinset_sum_count_eq,
      ← List.sum_toFinset _ (List.nodup_dedup rs)]
    congr 1
    ext r
    simp only [List.mem_toFinset, Multiset.mem_toFinset]
    exact hroots r
  unfold rmOf
  rw [List.map_map] at hsum
  simp [hz, hrs, hsum]

/-- Roots in a number field: good, and complete for split polynomials. -/
theorem rmNF_good (M : CPoly ℚ) [Fact (Irreducible (toPoly M))] : RMGood (rmNF M) :=
  rmOf_good _ fun Q _ h ↦ NFC.rootsIn_sound M Q h

theorem rmNF_some (M : CPoly ℚ) [Fact (Irreducible (toPoly M))] (P : CPoly (NFC.NF M))
    (hP : toPoly P ≠ 0) (hsplit : (toPoly P).roots.card = (toPoly P).natDegree) : (rmNF M P).isSome := by
  obtain ⟨rs, hrs, hc⟩ := NFC.rootsIn_complete M (sqfreePart P) (squarefree_sqfreePart P hP)
  exact rmOf_some _ P hP hsplit hrs (NFC.rootsIn_sound M _ hrs) hc

end Puis
