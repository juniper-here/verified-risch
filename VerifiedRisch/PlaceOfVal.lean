import VerifiedRisch.PlaceSolve
import VerifiedRisch.SeidPlace
import Mathlib.FieldTheory.Differential.Basic

/-!
# A place from a valuation whose ring is closed under the derivation

Let `ν` be a discrete valuation of `L`, trivial on `K`, with `ν(x′) ≤ ν(x)` for all `x`, and `r` the residue map of its ring onto a finite
extension `k` of `K`. Then `r` commutes with the derivations (`residue_deriv`), and a uniformizer `π` gives a `DPlace`: `x` has order
`≥ i` when `ν(x) ≤ e⁻ⁱ`, and then its leading coefficient is `r(x π⁻ⁱ)` (`ValPlace.toPlace`).
-/

open Differential WithZero

namespace VerifiedRisch

variable {K L k : Type*} [Field K] [Differential K] [CharZero K] [Field L] [Differential L] [Algebra K L] [DifferentialAlgebra K L]
  [Field k] [Differential k] [Algebra K k] [DifferentialAlgebra K k]

/-- The data of a place. `r` is the residue map; its values outside the valuation ring do not matter. -/
structure ValPlace (K L k : Type*) [Field K] [Field L] [Differential L] [Algebra K L] [Field k] [Algebra K k] where
  ν : Valuation L ℤᵐ⁰
  r : L → k
  π : L
  const : ∀ c : K, ν (algebraMap K L c) ≤ 1
  deriv_le : ∀ x, ν x′ ≤ ν x
  r_add : ∀ x y, ν x ≤ 1 → ν y ≤ 1 → r (x + y) = r x + r y
  r_mul : ∀ x y, ν x ≤ 1 → ν y ≤ 1 → r (x * y) = r x * r y
  r_const : ∀ c : K, r (algebraMap K L c) = algebraMap K k c
  r_eq_zero : ∀ x, ν x ≤ 1 → (r x = 0 ↔ ν x < 1)
  r_surj : ∀ z : k, ∃ x, ν x ≤ 1 ∧ r x = z
  uni : ν π = exp (-1)

namespace ValPlace

open Polynomial

section Residue

omit [Differential K] [CharZero K] [DifferentialAlgebra K L] [Differential k] [DifferentialAlgebra K k]

variable (P : ValPlace K L k)

lemma r_zero : P.r 0 = 0 := by simpa using P.r_const 0

lemma π_ne_zero : P.π ≠ 0 := by
  intro h; have := P.uni; rw [h, map_zero] at this; exact exp_ne_zero this.symm

lemma val_zpow (i : ℤ) : P.ν (P.π ^ i) = exp (-i) := by
  rw [map_zpow₀, P.uni, ← exp_zsmul]; congr 1; simp

lemma mul_le {x y : L} (hx : P.ν x ≤ 1) (hy : P.ν y ≤ 1) : P.ν (x * y) ≤ 1 := by
  rw [Valuation.map_mul]; exact mul_le_one' hx hy

/-- The residue map on polynomials in an element of the valuation ring. -/
lemma r_aeval (x : L) (hx : P.ν x ≤ 1) (p : K[X]) : P.ν (aeval x p) ≤ 1 ∧ P.r (aeval x p) = aeval (P.r x) p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add (aeval x), map_add (aeval (P.r x))]
    exact ⟨(Valuation.map_add _ _ _).trans (max_le hp.1 hq.1), by rw [P.r_add _ _ hp.1 hq.1, hp.2, hq.2]⟩
  | monomial n c =>
    have hpow : P.ν (x ^ n) ≤ 1 ∧ P.r (x ^ n) = P.r x ^ n := by
      induction n with
      | zero => simpa using P.r_const 1
      | succ n ih => rw [pow_succ, pow_succ]; exact ⟨P.mul_le ih.1 hx, by rw [P.r_mul _ _ ih.1 hx, ih.2]⟩
    rw [aeval_monomial, aeval_monomial]
    exact ⟨P.mul_le (P.const c) hpow.1, by rw [P.r_mul _ _ (P.const c) hpow.1, P.r_const, hpow.2]⟩

/-- The elements of order `≥ i`. -/
def fil (i : ℤ) : Submodule K L where
  carrier := {x | P.ν x ≤ exp (-i)}
  zero_mem' := by simp
  add_mem' {x y} hx hy := (Valuation.map_add P.ν x y).trans (max_le hx hy)
  smul_mem' c x hx := by
    change P.ν (c • x) ≤ _
    rw [Algebra.smul_def, Valuation.map_mul]
    exact (mul_le_of_le_one_left' (P.const c)).trans hx

lemma mem_fil {i : ℤ} {x : L} : x ∈ P.fil i ↔ P.ν x ≤ exp (-i) := Iff.rfl

lemma mem_fil_add {i j : ℤ} {x : L} : x ∈ P.fil (i + j) ↔ P.ν (x * P.π ^ (-i)) ≤ exp (-j) := by
  have h : P.ν x = P.ν (x * P.π ^ (-i)) * exp (-i) := by
    rw [Valuation.map_mul, P.val_zpow, neg_neg, mul_assoc, ← exp_add, add_neg_cancel, exp_zero, mul_one]
  rw [mem_fil, h, neg_add, add_comm (-i), exp_add]
  exact mul_le_mul_iff_left₀ (by simp [zero_lt_iff, exp_ne_zero])

lemma mem_fil_iff {i : ℤ} {x : L} : x ∈ P.fil i ↔ P.ν (x * P.π ^ (-i)) ≤ 1 := by
  simpa using P.mem_fil_add (i := i) (j := 0) (x := x)

lemma logDeriv_π : P.ν (P.π′ / P.π) ≤ 1 := by
  rw [map_div₀]
  exact (div_le_one₀ (zero_lt_iff.2 (by rw [P.uni]; exact exp_ne_zero))).2 (P.deriv_le _)

lemma deriv_shift (i : ℤ) (x : L) : x′ * P.π ^ (-i) = (x * P.π ^ (-i))′ + i * (P.π′ / P.π) * (x * P.π ^ (-i)) := by
  have hπ := P.π_ne_zero
  rw [Derivation.leibniz, Derivation.leibniz_zpow]
  simp only [smul_eq_mul, zsmul_eq_mul, zpow_sub_one₀ hπ]
  push_cast
  field_simp
  ring

end Residue

variable (P : ValPlace K L k)

/-- **The residue map commutes with the derivations.** -/
theorem residue_deriv [Algebra.IsAlgebraic K k] (x : L) (hx : P.ν x ≤ 1) : P.r x′ = (P.r x)′ := by
  have hint : IsIntegral K (P.r x) := Algebra.IsIntegral.isIntegral _
  have hsep : (minpoly K (P.r x)).Separable := (minpoly.irreducible hint).separable
  set p := minpoly K (P.r x)
  have hx' : P.ν x′ ≤ 1 := (P.deriv_le x).trans hx
  have h0 : P.ν (aeval x p)′ < 1 := (P.deriv_le _).trans_lt
    ((P.r_eq_zero _ (P.r_aeval x hx p).1).1 (by rw [(P.r_aeval x hx p).2]; exact minpoly.aeval K _))
  have h1 := (P.r_eq_zero _ h0.le).2 h0
  obtain ⟨ha, ha'⟩ := P.r_aeval x hx (mapCoeffs p)
  obtain ⟨hb, hb'⟩ := P.r_aeval x hx (derivative p)
  rw [deriv_aeval_eq, P.r_add _ _ ha (P.mul_le hb hx'), P.r_mul _ _ hb hx', ha', hb'] at h1
  have h2 := deriv_aeval_eq (P.r x) p
  rw [show aeval (P.r x) p = 0 from minpoly.aeval K _, map_zero] at h2
  exact mul_left_cancel₀ (hsep.aeval_derivative_ne_zero (minpoly.aeval K _)) (add_left_cancel (h1.trans h2))

/-- **The place.** -/
noncomputable def toPlace [Algebra.IsAlgebraic K k] : DPlace K L k where
  fil := P.fil
  lc i x := P.r (x * P.π ^ (-i))
  ω := P.r (P.π′ / P.π)
  anti i x hx := by
    rw [mem_fil] at hx ⊢
    exact hx.trans (exp_le_exp.2 (by omega))
  map i := by
    refine ⟨fun x hx y hy ↦ ?_, fun c x hx ↦ ?_, fun x hx ↦ ?_⟩
    · rw [add_mul, P.r_add _ _ (P.mem_fil_iff.1 hx) (P.mem_fil_iff.1 hy)]
    · rw [smul_mul_assoc, Algebra.smul_def, P.r_mul _ _ (P.const c) (P.mem_fil_iff.1 hx), P.r_const, Algebra.smul_def]
    · rw [P.r_eq_zero _ (P.mem_fil_iff.1 hx), mem_fil_add]
      exact ⟨Seid.le_exp_neg_one, fun h ↦ h.trans_lt (by rw [← exp_zero, exp_lt_exp]; omega)⟩
  deriv i x hx := by
    have h1 := P.mem_fil_iff.1 hx
    have hi : P.ν (i : L) ≤ 1 := by simpa using P.const (i : K)
    have h2 : P.ν (i * (P.π′ / P.π)) ≤ 1 := P.mul_le hi P.logDeriv_π
    have h3 : P.ν (x * P.π ^ (-i))′ ≤ 1 := (P.deriv_le _).trans h1
    refine ⟨P.mem_fil_iff.2 ?_, ?_⟩
    · rw [P.deriv_shift]
      exact (Valuation.map_add _ _ _).trans (max_le h3 (P.mul_le h2 h1))
    · rw [P.deriv_shift, P.r_add _ _ h3 (P.mul_le h2 h1), P.r_mul _ _ h2 h1, P.r_mul _ _ hi P.logDeriv_π, P.residue_deriv _ h1,
        show P.r (i : L) = i by simpa using P.r_const (i : K)]
  mul i j x hx y hy := by
    have h1 := P.mem_fil_iff.1 hx
    have h2 := P.mem_fil_iff.1 hy
    have h : x * y * P.π ^ (-(i + j)) = x * P.π ^ (-i) * (y * P.π ^ (-j)) := by
      rw [neg_add, zpow_add₀ P.π_ne_zero]; ring
    exact ⟨P.mem_fil_iff.2 (by rw [h]; exact P.mul_le h1 h2), by rw [h, P.r_mul _ _ h1 h2]⟩

end ValPlace

end VerifiedRisch
