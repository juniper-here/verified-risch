import VerifiedRisch.Spec
import RischTragerBronstein.Computable.GEuclidDegree

/-!
# A bound on the natural-number roots of a polynomial over `K`

The denominator and degree bounds of the parametric Risch equation over `K(t)` need an upper
bound on the natural numbers `e` with `P(e) = 0`, for `P ∈ K[z]` whose coefficients need not be
constants. The interface only finds integer roots of polynomials with **constant** coefficients
(`intRoots`), so `constPart` first reduces `P` to such a polynomial with the same constant roots:

* make `P` monic; if its coefficients are all constants, stop;
* otherwise replace it by its coefficient-wise derivative `P^∂`, which vanishes at every constant
  root of `P` (`(P(c))′ = P^∂(c)` for `c′ = 0`) and has smaller degree (the leading
  coefficient `1` has derivative `0`).

`constPart_spec`: the result is nonzero, has constant coefficients, and vanishes at every constant
root of `P`. `natRootBound_spec`: every natural root of `P ≠ 0` is at most `natRootBound P p`.
No fuel runs out: the degree drops at each step, and the fuel is the length of `p`.
-/

open Polynomial Differential

namespace VerifiedRisch

variable {α : Type*} (O : COps α)

/-- Reduce to a nonzero polynomial with constant coefficients and the same constant roots (at
least). -/
def constPart : ℕ → GPoly α → GPoly α
  | 0, p => p
  | n + 1, p =>
    let m := GPoly.smul O (O.inv (GPoly.lead O (GPoly.trim O p))) p
    let d := GPoly.trim O (GPoly.mapD O m)
    if d.isEmpty then m else constPart n d

/-- An upper bound on the natural-number roots of `p` (as a polynomial over `K`). -/
def natRootBound (P : RischOps α) (p : GPoly α) : ℕ :=
  ((P.intRoots (constPart P.O p.length p)).map Int.toNat).foldr max 0

section Semantics

variable {O} {K : Type*} [Field K] [Differential K] (M : CField α K O)

/-- The properties `constPart` guarantees. -/
def ConstPartSpec (P R : K[X]) : Prop :=
  R ≠ 0 ∧ (∀ i, (R.coeff i)′ = 0) ∧ ∀ c : K, c′ = 0 → P.eval c = 0 → R.eval c = 0

lemma eval_mapCoeffs_of_const (Q : K[X]) (c : K) (hc : c′ = 0) :
    (Q.eval c)′ = (mapCoeffs Q).eval c := by
  have h := deriv_aeval_eq (A := K) (R := K) c Q
  simp only [hc, mul_zero, add_zero, coe_aeval_eq_eval] at h
  exact h

/-- The coefficient-wise derivative of a monic polynomial has smaller degree. -/
lemma natDegree_mapCoeffs_lt {Q : K[X]} (hQ : Q.Monic) (h0 : mapCoeffs Q ≠ 0) :
    (mapCoeffs Q).natDegree < Q.natDegree := by
  rcases Nat.eq_zero_or_pos Q.natDegree with hd | hd
  · exfalso
    apply h0
    rw [Polynomial.eq_C_of_natDegree_eq_zero hd, mapCoeffs_C,
      show Q.coeff 0 = 1 by rw [← hd]; exact hQ]
    simp
  · refine lt_of_le_of_ne (natDegree_le_iff_coeff_eq_zero.mpr fun i hi ↦ ?_) fun he ↦ ?_
    · rw [coeff_mapCoeffs, coeff_eq_zero_of_natDegree_lt (by exact_mod_cast hi), map_zero]
    · have := leadingCoeff_ne_zero.mpr h0
      rw [leadingCoeff, he, coeff_mapCoeffs, show Q.coeff Q.natDegree = 1 from hQ,
        Derivation.map_one_eq_zero] at this
      exact this rfl

theorem constPart_spec (n : ℕ) (p : GPoly α) (hp : GPoly.toPoly M p ≠ 0)
    (hn : (GPoly.toPoly M p).natDegree < n) :
    ConstPartSpec (GPoly.toPoly M p) (GPoly.toPoly M (constPart O n p)) := by
  induction n generalizing p with
  | zero => omega
  | succ n ih =>
    set Q := GPoly.toPoly M p
    have hlc := GPoly.leadingCoeff_toPoly M hp
    have hlc0 : Q.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hp
    set m := GPoly.smul O (O.inv (GPoly.lead O (GPoly.trim O p))) p with hm
    have hQm : GPoly.toPoly M m = C Q.leadingCoeff⁻¹ * Q := by
      rw [hm, GPoly.toPoly_smul, M.sem_inv, ← hlc]
    have hmon : (GPoly.toPoly M m).Monic := by
      rw [hQm]; exact monic_C_mul_of_mul_leadingCoeff_eq_one (inv_mul_cancel₀ hlc0)
    have hroot : ∀ c : K, c′ = 0 → Q.eval c = 0 → (GPoly.toPoly M m).eval c = 0 := by
      intro c _ h; rw [hQm, eval_mul, h, mul_zero]
    have hdm : GPoly.toPoly M (GPoly.trim O (GPoly.mapD O m)) = mapCoeffs (GPoly.toPoly M m) := by
      rw [GPoly.toPoly_trim, GPoly.toPoly_mapD]
    simp only [constPart]
    split_ifs with hd
    · refine ⟨hmon.ne_zero, fun i ↦ ?_, hroot⟩
      have h0 : GPoly.toPoly M (GPoly.trim O (GPoly.mapD O m)) = 0 := by
        rw [List.isEmpty_iff.mp hd]; rfl
      rw [hdm] at h0
      rw [← coeff_mapCoeffs, h0, coeff_zero]
    · have hd0 : mapCoeffs (GPoly.toPoly M m) ≠ 0 := by
        rw [← hdm]
        intro h0
        rw [GPoly.toPoly_trim] at h0
        exact hd (List.isEmpty_iff.mpr ((GPoly.trim_eq_nil_iff M _).mpr h0))
      have hdeg : (GPoly.toPoly M m).natDegree = Q.natDegree := by
        rw [hQm, natDegree_C_mul (inv_ne_zero hlc0)]
      have hlt := natDegree_mapCoeffs_lt hmon hd0
      obtain ⟨h1, h2, h3⟩ := ih _ (by rwa [hdm]) (by rw [hdm]; omega)
      refine ⟨h1, h2, fun c hc hQc ↦ h3 c hc ?_⟩
      rw [hdm, ← eval_mapCoeffs_of_const _ c hc, hroot c hc hQc, map_zero]

lemma le_foldr_max (l : List ℕ) : ∀ a ∈ l, a ≤ l.foldr max 0 := by
  induction l with
  | nil => simp
  | cons b l ih =>
    intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · exact le_max_left _ _
    · exact (ih a ha).trans (le_max_right _ _)

/-- **Every natural root is bounded.** -/
theorem natRootBound_spec {P : RischOps α} [CharZero K] (R : RischField K P) (p : GPoly α)
    (hp : GPoly.toPoly R.M p ≠ 0) (e : ℕ) (he : (GPoly.toPoly R.M p).eval (e : K) = 0) :
    e ≤ natRootBound P p := by
  have hdeg : (GPoly.toPoly R.M p).natDegree < p.length := by
    have := GPoly.degree_toPoly_lt R.M p
    exact (natDegree_lt_iff_degree_lt hp).mpr this
  obtain ⟨h1, h2, h3⟩ := constPart_spec R.M p.length p hp hdeg
  set r := constPart P.O p.length p
  have hc : ∀ a ∈ r, (R.M.sem a)′ = 0 := by
    intro a ha
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
    have := h2 i
    rwa [GPoly.coeff_toPoly, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_getElem hi, Option.map_some, Option.getD_some] at this
  have hr := h3 (e : K) (by simp) he
  have hmem := (R.intRoots_spec r hc h1 (e : ℤ)).mpr (by exact_mod_cast hr)
  refine le_foldr_max _ _ (List.mem_map.mpr ⟨e, hmem, by simp⟩)

end Semantics

end VerifiedRisch
