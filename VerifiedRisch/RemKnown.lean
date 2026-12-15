import VerifiedRisch.RootsGood
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.Minpoly.Field

/-!
# The part of a polynomial with no roots in the field

`remK roots g`: the squarefree part of `g` divided by `∏ (X − r)` over the roots `r` that
`roots` finds. With a sound root finder that is complete on squarefree polynomials:

* `remK_dvd`: it divides the squarefree part of `g` (so its roots, anywhere, are roots of `g`);
* `remK_squarefree`, `remK_no_root`: it is squarefree and has no root in the field;
* `remK_pos`: it has positive degree when `g` does not split (`card_roots_of_sqfree`: `g` splits
  when its squarefree part does).
-/

open Polynomial

namespace Puis

open CPoly Sup

set_option linter.unusedSectionVars false

variable {F : Type*} [Field F] [DecidableEq F]

/-- `∏ (X − r)`. -/
def prodLin : List F → CPoly F
  | [] => [1]
  | r :: rs => mul [-r, 1] (prodLin rs)

lemma toPoly_prodLin : ∀ rs : List F, toPoly (prodLin rs) = (rs.map fun r ↦ X - Polynomial.C r).prod
  | [] => by simp [prodLin, toPoly_cons]
  | r :: rs => by rw [prodLin, toPoly_mul, toPoly_lin, toPoly_prodLin rs]; simp

/-- The squarefree part of `g` without its roots in `F`. -/
def remK (roots : CPoly F → Option (List F)) (g : CPoly F) : CPoly F :=
  match roots (sqfreePart g) with
  | none => sqfreePart g
  | some rs => div (sqfreePart g) (prodLin rs.dedup)

section Spec

variable [CharZero F] (roots : CPoly F → Option (List F))
  (hs : ∀ Q rs, roots Q = some rs → ∀ r ∈ rs, (toPoly Q).eval r = 0)
  (hc : ∀ Q, Squarefree (toPoly Q) → ∃ rs, roots Q = some rs ∧ ∀ r, (toPoly Q).eval r = 0 → r ∈ rs)
include hs hc

omit hs hc in
lemma prodLin_dvd {Q : F[X]} (rs : List F) (hrs : ∀ r ∈ rs, Q.eval r = 0) :
    (rs.dedup.map fun r ↦ X - Polynomial.C r).prod ∣ Q := by
  rw [← List.prod_toFinset _ (List.nodup_dedup rs)]
  exact Finset.prod_dvd_of_coprime
    (fun a _ b _ hab ↦ pairwise_coprime_X_sub_C (s := id) Function.injective_id hab)
    (fun r hr ↦ dvd_iff_isRoot.mpr (hrs r (List.mem_dedup.mp (List.mem_toFinset.mp hr))))

/-- `sqfreePart g = ∏ (X − r) · remK g`, the product over the roots of `sqfreePart g` in `F`. -/
lemma remK_mul (g : CPoly F) (hg : toPoly g ≠ 0) :
    ∃ rs : List F, (∀ r, (toPoly (sqfreePart g)).eval r = 0 ↔ r ∈ rs) ∧
      toPoly (sqfreePart g) =
        (rs.dedup.map fun r ↦ X - Polynomial.C r).prod * toPoly (remK roots g) := by
  obtain ⟨rs, hrs, hcomp⟩ := hc _ (squarefree_sqfreePart g hg)
  refine ⟨rs, fun r ↦ ⟨hcomp r, hs _ _ hrs r⟩, ?_⟩
  have hp : toPoly (prodLin rs.dedup) ≠ 0 := by
    rw [toPoly_prodLin]
    exact List.prod_ne_zero (by simp [X_sub_C_ne_zero])
  have hd : toPoly (prodLin rs.dedup) ∣ toPoly (sqfreePart g) := by
    rw [toPoly_prodLin]; exact prodLin_dvd rs (hs _ _ hrs)
  unfold remK
  rw [hrs]
  conv_lhs => rw [div_mul_of_dvd _ _ hp hd]
  rw [toPoly_prodLin, mul_comm]

lemma remK_dvd (g : CPoly F) (hg : toPoly g ≠ 0) : toPoly (remK roots g) ∣ toPoly g := by
  obtain ⟨rs, -, e⟩ := remK_mul roots hs hc g hg
  exact (Dvd.intro_left _ e.symm).trans ⟨_, sqfreePart_mul g hg⟩

lemma remK_squarefree (g : CPoly F) (hg : toPoly g ≠ 0) : Squarefree (toPoly (remK roots g)) := by
  obtain ⟨rs, -, e⟩ := remK_mul roots hs hc g hg
  have := squarefree_sqfreePart g hg
  rw [e] at this
  exact this.of_mul_right

lemma remK_no_root (g : CPoly F) (hg : toPoly g ≠ 0) (r : F) :
    (toPoly (remK roots g)).eval r ≠ 0 := by
  intro h0
  obtain ⟨rs, hiff, e⟩ := remK_mul roots hs hc g hg
  have hsq := squarefree_sqfreePart g hg
  have hr : r ∈ rs := (hiff r).mp (by rw [e, eval_mul, h0, mul_zero])
  have h1 : X - Polynomial.C r ∣ (rs.dedup.map fun r ↦ X - Polynomial.C r).prod :=
    List.dvd_prod (List.mem_map.mpr ⟨r, List.mem_dedup.mpr hr, rfl⟩)
  have h2 : X - Polynomial.C r ∣ toPoly (remK roots g) := dvd_iff_isRoot.mpr h0
  have := hsq (X - Polynomial.C r) (by rw [e]; exact mul_dvd_mul h1 h2)
  exact not_isUnit_X_sub_C r this

omit hs hc in
/-- `g` splits when its squarefree part does. -/
lemma card_roots_of_sqfree (g : CPoly F) (hg : toPoly g ≠ 0)
    (h : (toPoly (sqfreePart g)).roots.card = (toPoly (sqfreePart g)).natDegree) :
    (toPoly g).roots.card = (toPoly g).natDegree := by
  classical
  set K := AlgebraicClosure F
  set ψ : F →+* K := algebraMap F K
  set D := toPoly g with hD
  set Q := toPoly (sqfreePart g) with hQ
  have hsplit : Q.Splits := splits_iff_card_roots.mpr h
  have hgcd : toPoly (gcd g (deriv g)) ∣ derivative D := by
    rw [toPoly_gcd, ← toPoly_deriv]; exact (egcd_dvd g (deriv g)).2
  -- every root of `D` in `K` comes from a root of `Q` in `F`
  have hz : ∀ z : K, (D.map ψ).eval z = 0 → ∃ r ∈ Q.roots, z = ψ r := by
    intro z hz
    have hint : IsIntegral F z := Algebra.IsIntegral.isIntegral z
    have h1 : minpoly F z ∣ D :=
      minpoly.dvd F z (by rw [aeval_def, eval₂_eq_eval_map]; exact hz)
    have h2 : minpoly F z ∣ Q := Differential.irreducible_dvd_sqfreePart hg
      (by rw [hD, sqfreePart_mul g hg, mul_comm]) hgcd (minpoly.irreducible hint) h1
    have hQz : (Q.map ψ).eval z = 0 := by
      obtain ⟨q, hq⟩ := h2
      rw [hq, Polynomial.map_mul, eval_mul, ← eval₂_eq_eval_map, ← aeval_def, minpoly.aeval,
        zero_mul]
    rw [hsplit.eq_prod_roots, Polynomial.map_mul, Polynomial.map_multiset_prod, eval_mul,
      eval_multiset_prod, Multiset.map_map, Multiset.map_map] at hQz
    have hlc : ψ Q.leadingCoeff ≠ 0 := by
      rw [_root_.map_ne_zero, leadingCoeff_ne_zero]; exact (squarefree_sqfreePart g hg).ne_zero
    rcases mul_eq_zero.mp hQz with h3 | h3
    · simp at h3; exact absurd h3 (by simpa using hlc)
    · obtain ⟨w, hw, h4⟩ := Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp h3)
      refine ⟨w, hw, ?_⟩
      simp at h4
      exact sub_eq_zero.mp h4
  have hinj : Function.Injective ψ := ψ.injective
  have hroots : (D.map ψ).roots = D.roots.map ψ := by
    ext z
    by_cases hzr : ∃ r, z = ψ r
    · obtain ⟨r, rfl⟩ := hzr
      rw [Multiset.count_map_eq_count' _ _ hinj, count_roots, count_roots,
        ← eq_rootMultiplicity_map hinj]
    · have h0 : (D.map ψ).roots.count z = 0 := by
        rw [Multiset.count_eq_zero, mem_roots (Polynomial.map_ne_zero hg)]
        intro hz'
        obtain ⟨r, -, hr⟩ := hz z hz'
        exact hzr ⟨r, hr⟩
      rw [h0, eq_comm, Multiset.count_eq_zero]
      intro hm
      obtain ⟨r, -, hr⟩ := Multiset.mem_map.mp hm
      exact hzr ⟨r, hr.symm⟩
  have := IsAlgClosed.card_roots_map_eq_natDegree_of_injective D hinj
  rw [hroots, Multiset.card_map] at this
  exact this

/-- **`remK` has positive degree** when `g` does not split. -/
lemma remK_pos (g : CPoly F) (hg : toPoly g ≠ 0)
    (hns : (toPoly g).roots.card ≠ (toPoly g).natDegree) :
    0 < (toPoly (remK roots g)).natDegree := by
  by_contra h0
  push Not at h0
  have h0' : (toPoly (remK roots g)).natDegree = 0 := by omega
  obtain ⟨rs, -, e⟩ := remK_mul roots hs hc g hg
  apply hns
  apply card_roots_of_sqfree g hg
  have hc0 : toPoly (remK roots g) = Polynomial.C ((toPoly (remK roots g)).coeff 0) :=
    eq_C_of_natDegree_eq_zero h0'
  have hne : (toPoly (remK roots g)).coeff 0 ≠ 0 := by
    intro h; have := (remK_squarefree roots hs hc g hg).ne_zero; rw [hc0, h, map_zero] at this
    exact this rfl
  rw [e, hc0]
  have hm : (rs.dedup.map fun r ↦ X - Polynomial.C r).prod =
      ((rs.dedup : Multiset F).map fun r ↦ X - Polynomial.C r).prod := by
    rw [Multiset.map_coe, Multiset.prod_coe]
  rw [hm, mul_comm, roots_C_mul _ hne, roots_multiset_prod_X_sub_C, natDegree_C_mul hne,
    natDegree_multiset_prod_X_sub_C_eq_card]

end Spec

end Puis
