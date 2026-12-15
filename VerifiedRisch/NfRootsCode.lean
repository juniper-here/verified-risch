import VerifiedRisch.NfGcd
import RischTragerBronstein.Computable.SquarefreePart
import RischTragerBronstein.Computable.KronComplete

/-!
# Roots in a number field: the code (Trager's squarefree norm, roots only)

`nfRoots f P` lists the roots in `NF f = ℚ[y]/(f)` of a polynomial `P` over `NF f`:

1. `Q`, the squarefree part of `P` (same roots);
2. the first shift `s ≤ (d n)²` whose norm `N = Norm(Q(z − s θ))` passes the squarefree test;
3. the irreducible factors `g` of `N` over `ℚ` (RTB's Kronecker factorisation `factorQ`);
4. for each `g`, `gcd(Q(z − s θ), g)` over `NF f`; when it is linear, its root minus `s θ`;
5. the candidates that are roots of `P`.

Also the facts about the pieces that the proof uses: the squarefree test is exact
(`squarefreeCheck_iff`), the squarefree part keeps the roots (`eval_sqfreePart_eq_zero`).
-/

open Polynomial CPoly

namespace VerifiedRisch.Nf

variable (f : CPoly ℚ) [hf : Fact (Irreducible (toPoly f))]

/-- The first good shift. -/
def goodShift (Q : CPoly (NFK.NF f)) : ℕ :=
  ((List.range ((degT f * degT Q) ^ 2 + 1)).find? fun s ↦
    squarefreeCheck (normPoly f (qShift f Q s))).getD 0

/-- The root read off a linear gcd, or none. -/
def linRoot (Ps : CPoly (NFK.NF f)) (g : CPoly ℚ) : Option (NFK.NF f) :=
  let h := trim (egcd Ps (g.map fun q : ℚ ↦ (q : NFK.NF f))).1
  if h.length = 2 then some (-(h.getD 0 0 / h.getD 1 1)) else none

/-- The candidate roots. -/
def candidates (P : CPoly (NFK.NF f)) : List (NFK.NF f) :=
  let Q := sqfreePart P
  let s := goodShift f Q
  let Ps := qShift f Q s
  let N := normPoly f Ps
  (Kron.factorQ (degT N) N).filterMap fun g ↦
    (linRoot f Ps g).map (· - (s : NFK.NF f) * theta f)

/-- **The roots in `NF f` of `P`.** -/
def nfRoots (P : CPoly (NFK.NF f)) : List (NFK.NF f) :=
  (candidates f P).filter fun c ↦ Kron.evalC P c = 0

/-! ### Facts about the pieces -/

section Pieces

variable {K : Type*} [Field K] [DecidableEq K]

omit hf in
/-- The squarefree test is exact. -/
lemma squarefreeCheck_iff (p : CPoly K) :
    squarefreeCheck p = true ↔ IsCoprime (toPoly p) (derivative (toPoly p)) := by
  obtain ⟨h1, h2⟩ := egcd_dvd p (deriv p)
  rw [toPoly_deriv] at h2
  have hb := egcd_spec p (deriv p)
  rw [toPoly_deriv] at hb
  constructor
  · intro h
    rw [squarefreeCheck, beq_iff_eq] at h
    have hne : trim (egcd p (deriv p)).1 ≠ [] := fun h0 ↦ by rw [h0] at h; simp at h
    rw [length_trim hne] at h
    have hg0 : toPoly (egcd p (deriv p)).1 ≠ 0 := fun h0 ↦ hne ((trim_eq_nil_iff _).2 h0)
    obtain ⟨c, hc⟩ := natDegree_eq_zero.1 (by omega : (toPoly (egcd p (deriv p)).1).natDegree = 0)
    have hc0 : c ≠ 0 := fun h0 ↦ hg0 (by rw [← hc, h0, C_0])
    refine ⟨C c⁻¹ * toPoly (egcd p (deriv p)).2.1, C c⁻¹ * toPoly (egcd p (deriv p)).2.2, ?_⟩
    rw [mul_assoc, mul_assoc, ← mul_add, hb, ← hc, ← C_mul, inv_mul_cancel₀ hc0, C_1]
  · rintro ⟨a, b, hab⟩
    have hG1 : toPoly (egcd p (deriv p)).1 ∣ 1 :=
      hab ▸ dvd_add (dvd_mul_of_dvd_right h1 a) (dvd_mul_of_dvd_right h2 b)
    have hG0 : toPoly (egcd p (deriv p)).1 ≠ 0 := fun h0 ↦ by
      rw [h0, zero_dvd_iff] at hG1; exact one_ne_zero hG1
    have hne : trim (egcd p (deriv p)).1 ≠ [] := fun h ↦ hG0 ((trim_eq_nil_iff _).mp h)
    rw [squarefreeCheck, beq_iff_eq, length_trim hne,
      natDegree_eq_zero_of_isUnit (isUnit_of_dvd_one hG1)]

omit hf in
/-- The squarefree part keeps the roots. -/
lemma eval_sqfreePart_eq_zero [CharZero K] (P : CPoly K) (hP : toPoly P ≠ 0) {c : K}
    (hc : (toPoly P).eval c = 0) : (toPoly (sqfreePart P)).eval c = 0 := by
  by_contra hQ
  have hmul := sqfreePart_mul P hP
  set m := (toPoly P).rootMultiplicity c with hm
  have hm1 : 1 ≤ m := (rootMultiplicity_pos hP).2 hc
  have hPm : (X - C c) ^ m ∣ toPoly P := pow_rootMultiplicity_dvd _ _
  have hcop : IsCoprime ((X - C c) ^ m) (toPoly (sqfreePart P)) :=
    ((irreducible_X_sub_C c).coprime_iff_not_dvd.2 (by rwa [dvd_iff_isRoot])).pow_left
  have hG : (X - C c) ^ m ∣ toPoly (gcd P (deriv P)) :=
    hcop.dvd_of_dvd_mul_left (hmul ▸ hPm)
  have hd : (X - C c) ^ m ∣ derivative (toPoly P) := by
    rw [← toPoly_deriv]; exact hG.trans (by rw [toPoly_gcd]; exact (egcd_dvd _ _).2)
  have hd0 : derivative (toPoly P) ≠ 0 := by
    intro h0
    obtain ⟨a, ha⟩ := natDegree_eq_zero.1 (derivative_eq_zero.1 h0)
    rw [← ha, eval_C] at hc
    rw [← ha, hc, C_0] at hP
    exact hP rfl
  have := (le_rootMultiplicity_iff hd0).2 hd
  rw [derivative_rootMultiplicity_of_root hc] at this
  omega

omit hf [DecidableEq K] in
lemma toPoly_map_ratCast [CharZero K] (g : CPoly ℚ) :
    toPoly (g.map fun q : ℚ ↦ (q : K)) = (toPoly g).map (algebraMap ℚ K) := by
  induction g with
  | nil => simp
  | cons a g ih => simp [ih, eq_ratCast]

omit hf in
/-- A trimmed list of length two is a linear polynomial; its root. -/
lemma root_of_length_two (h : CPoly K) (hh : (trim h).length = 2) {x : K}
    (hx : (toPoly h).eval x = 0) : x = -((trim h).getD 0 0 / (trim h).getD 1 1) := by
  have h1 : (trim h).getD 1 1 = (toPoly h).coeff 1 := by
    rw [← toPoly_trim h, coeff_toPoly, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by omega)]; rfl
  have h0 : (trim h).getD 0 0 = (toPoly h).coeff 0 := by rw [← toPoly_trim h, coeff_toPoly]
  have hne : trim h ≠ [] := fun h0 ↦ by rw [h0] at hh; simp at hh
  have hdeg : (toPoly h).natDegree = 1 := by rw [length_trim hne] at hh; omega
  have hc1 : (toPoly h).coeff 1 ≠ 0 := by
    rw [← hdeg]; exact leadingCoeff_ne_zero.2 (fun h0 ↦ by rw [h0] at hdeg; simp at hdeg)
  rw [eq_X_add_C_of_natDegree_le_one hdeg.le] at hx
  simp only [eval_add, eval_mul, eval_C, eval_X] at hx
  rw [h1, h0]
  field_simp
  linear_combination hx

end Pieces

end VerifiedRisch.Nf
