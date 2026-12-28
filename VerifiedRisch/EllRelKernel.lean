import VerifiedRisch.GramKernel
import RischTragerBronstein.Mixed.ExHFinal
import RischTragerBronstein.Mixed.KXConj

/-!
# Relations among points of an elliptic curve over `K(X)` from the Néron–Tate Gram matrix

On `y² = x³ + A x + B` over `K(X)` (`K` any field of characteristic `0`), RTB proves that the
Néron–Tate height `canonH` vanishes only on torsion when the curve is not constant up to scaling
(`ExH.hint_htor`), and builds the exact, symmetric, `ℤ`-bilinear Néron–Tate pairing
(`FFHeight.ntPairing`). With `GramKernel.self_eq_zero_iff_gram_mulVec` this gives:

* **`torsion_comb_iff_gram`**: for points `P₀, …, P_{n-1}` and `m ∈ ℤⁿ`, the combination `∑ mᵢ • Pᵢ` is
  torsion iff `m` lies in the kernel of the Gram matrix `(⟨Pᵢ, Pⱼ⟩)`.

So the `ℚ`-relation space of the points modulo torsion is the kernel of one real symmetric matrix.
Its entries lie in `(1/2k)ℤ` for the `k` of `hint_htor`, which makes them exactly computable; that
computation is a separate file. The one-point case `n = 1` is the torsion test.
-/

open WeierstrassCurve WeierstrassCurve.Affine
open scoped Classical

namespace VerifiedRisch.EllRelKernel

open FFHeight GramKernel

variable {K : Type*} [Field K] [CharZero K]

lemma canonH_nonneg (A B : Polynomial K) (hΔ : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0)
    (hcs : ¬FFHeight.ConstScale A B) (P : (shortW A B).toAffine.Point) : 0 ≤ canonH A B P := by
  obtain ⟨k, hk, hint, -⟩ := ExH.hint_htor hΔ hcs
  obtain ⟨z, hz⟩ := hint P
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have h1 : (0 : ℝ) ≤ k * canonH A B P := by rw [hz]; positivity
  exact nonneg_of_mul_nonneg_right h1 hk'

lemma canonH_eq_zero_iff (A B : Polynomial K) (hΔ : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0)
    (hcs : ¬FFHeight.ConstScale A B) (P : (shortW A B).toAffine.Point) :
    canonH A B P = 0 ↔ ∃ m : ℕ, 0 < m ∧ m • P = 0 := by
  constructor
  · exact (ExH.hint_htor hΔ hcs).choose_spec.2.2 P
  · rintro ⟨m, hm, h0⟩
    have e := canonH_zsmul A B hΔ P (m : ℤ)
    rw [natCast_zsmul, h0] at e
    have h00 : canonH A B 0 = 0 := by
      have := canonH_zsmul A B hΔ (0 : (shortW A B).toAffine.Point) 0
      simpa using this
    rw [h00] at e
    have hm' : ((m : ℤ) : ℝ) ^ 2 ≠ 0 := by positivity
    exact (mul_eq_zero.mp e.symm).resolve_left hm'

/-- **Torsion relations are the integer kernel of the Néron–Tate Gram matrix.** -/
theorem torsion_comb_iff_gram (A B : Polynomial K) (hΔ : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0)
    (hcs : ¬FFHeight.ConstScale A B) {n : ℕ} (P : Fin n → (shortW A B).toAffine.Point)
    (m : Fin n → ℤ) :
    (∃ k : ℕ, 0 < k ∧ k • comb P m = 0) ↔
      (gram (ntPairing A B hΔ) P).mulVec (fun j ↦ (m j : ℝ)) = 0 := by
  rw [← canonH_eq_zero_iff A B hΔ hcs, ← ntPairing_self A B hΔ]
  refine self_eq_zero_iff_gram_mulVec _ (fun x y ↦ ?_) (fun x ↦ ?_) P m
  · simp only [ntPairing, MWPair.pairing_apply]; exact MWPair.polar_comm _ x y
  · rw [ntPairing_self]; exact canonH_nonneg A B hΔ hcs x

/-- The torsion test as the case of one point. -/
theorem torsion_iff_self_pairing (A B : Polynomial K) (hΔ : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0)
    (hcs : ¬FFHeight.ConstScale A B) (P : (shortW A B).toAffine.Point) :
    (∃ k : ℕ, 0 < k ∧ k • P = 0) ↔ ntPairing A B hΔ P P = 0 := by
  rw [ntPairing_self]; exact (canonH_eq_zero_iff A B hΔ hcs P).symm

/-- **The canonical height read off one multiple.** If `m • P` has non-singular reduction at every
place and is not `2`-power torsion, then `ĥ(P) = sP(m • P) / m²`, where `sP` is RTB's weighted
(natural-number) height. Points of everywhere non-singular reduction form a subgroup of finite
index (`ExH.exists_exponent`), and membership is a condition at the finitely many bad places, so the
least such `m` is found by trying `m = 1, 2, …`. -/
theorem canonH_eq_sP_div (A B : Polynomial K) (hΔ : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0)
    (P : (shortW A B).toAffine.Point) (m : ℕ) (hm : 0 < m) (hE : m • P ∈ ExH.E0g A B)
    (hnt : ∀ j, MWPair.dbl^[j] (m • P) ≠ 0) :
    canonH A B P = (ExH.sP A B (ExH.nInf A B) (m • P) : ℝ) / (m : ℝ) ^ 2 := by
  have e := canonH_zsmul A B hΔ P (m : ℤ)
  rw [natCast_zsmul, ExH.canonH_eq_sP hΔ hE hnt] at e
  have hm' : (m : ℝ) ^ 2 ≠ 0 := by positivity
  rw [e]; push_cast; field_simp

end VerifiedRisch.EllRelKernel
