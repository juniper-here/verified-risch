import RischTragerBronstein.Mixed.MWPair
import Mathlib.Data.Matrix.Mul
import Mathlib.Algebra.BigOperators.Fin

/-!
# Relations among points from the kernel of a Gram matrix

The logarithmic part of an integrand on a curve needs the `ℚ`-linear relations among finitely many
divisor classes, modulo a subgroup that does not matter for the question at hand (torsion, or
torsion together with the classes defined over the constants). On an elliptic curve over a function
field these relations are read off an exact height.

Let `B : G →+ G →+ ℝ` be a symmetric `ℤ`-bilinear pairing with `B x x ≥ 0` for every `x`. For points
`P₀, …, P_{n-1}` and `m : Fin n → ℤ`,

  `B (∑ mᵢ • Pᵢ) (∑ mᵢ • Pᵢ) = 0  ↔  ∀ i, ∑ⱼ B Pᵢ Pⱼ · mⱼ = 0`

(`self_eq_zero_iff_gram_mulVec`). So the integer relations "modulo the null set of `B`" are exactly
the integer vectors in the kernel of the Gram matrix `(B Pᵢ Pⱼ)`. No finiteness of `G`, no positive
definiteness and no search are needed: when the Gram matrix has rational entries, its kernel is a
computation in linear algebra over `ℚ`.

The proof needs only integer vectors: if `mᵀ M m = 0` and `M` is non-negative on integer vectors,
then `(k m + w)ᵀ M (k m + w) = 2 k (wᵀ M m) + wᵀ M w ≥ 0` for every integer `k`, so `wᵀ M m = 0`.

`gramPairing_*` specialise this to a height `f` with the exact parallelogram law (RTB's
`MWPair.pairing`), for which `B x x = f x`.
-/

open Finset

namespace VerifiedRisch.GramKernel

variable {G : Type*} [AddCommGroup G]

/-- The Gram matrix of `P` for the pairing `B`. -/
def gram (B : G →+ G →+ ℝ) {n : ℕ} (P : Fin n → G) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j ↦ B (P i) (P j)

/-- The integer combination `∑ mᵢ • Pᵢ`. -/
def comb {n : ℕ} (P : Fin n → G) (m : Fin n → ℤ) : G := ∑ i, m i • P i

lemma pair_comb_comb (B : G →+ G →+ ℝ) {n : ℕ} (P : Fin n → G) (m w : Fin n → ℤ) :
    B (comb P w) (comb P m) = ∑ i, (w i : ℝ) * ∑ j, B (P i) (P j) * m j := by
  have hin : ∀ i, B (P i) (comb P m) = ∑ j, B (P i) (P j) * m j := by
    intro i
    simp only [comb, map_sum, map_zsmul, zsmul_eq_mul]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hout : B (comb P w) = ∑ i, w i • B (P i) := by
    simp only [comb, map_sum, map_zsmul]
  rw [hout, AddMonoidHom.finsetSum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [AddMonoidHom.zsmul_apply, zsmul_eq_mul, hin i]

lemma gram_mulVec_apply (B : G →+ G →+ ℝ) {n : ℕ} (P : Fin n → G) (m : Fin n → ℤ) (i : Fin n) :
    (gram B P).mulVec (fun j ↦ (m j : ℝ)) i = ∑ j, B (P i) (P j) * m j := by
  simp [Matrix.mulVec, dotProduct, gram]

lemma comb_add_smul {n : ℕ} (P : Fin n → G) (m w : Fin n → ℤ) (k : ℤ) :
    comb P (fun i ↦ k * m i + w i) = k • comb P m + comb P w := by
  simp only [comb, add_smul, mul_smul, Finset.sum_add_distrib, Finset.smul_sum]

/-- **Integer relations modulo the null set are the integer kernel of the Gram matrix.** -/
theorem self_eq_zero_iff_gram_mulVec (B : G →+ G →+ ℝ) (hsym : ∀ x y, B x y = B y x)
    (hnn : ∀ x, 0 ≤ B x x) {n : ℕ} (P : Fin n → G) (m : Fin n → ℤ) :
    B (comb P m) (comb P m) = 0 ↔ (gram B P).mulVec (fun j ↦ (m j : ℝ)) = 0 := by
  constructor
  · intro h0
    -- `B w x = 0` for every integer combination `w`, with `x = comb P m`.
    have hw : ∀ w : Fin n → ℤ, B (comb P w) (comb P m) = 0 := by
      intro w
      set x := comb P m
      set y := comb P w
      set a := B y x
      have hk : ∀ k : ℤ, 0 ≤ 2 * (k : ℝ) * a + B y y := by
        intro k
        have := hnn (k • x + y)
        have e : B (k • x + y) (k • x + y) =
            (k : ℝ) ^ 2 * B x x + 2 * k * a + B y y := by
          simp only [map_add, map_zsmul, AddMonoidHom.add_apply, AddMonoidHom.zsmul_apply,
            zsmul_eq_mul]
          rw [hsym x y]; ring
        rw [e, h0] at this; linarith
      by_contra ha
      rcases lt_or_gt_of_ne ha with hlt | hgt
      · obtain ⟨k, hk'⟩ := exists_int_gt (B y y / (-2 * a))
        have hneg : 0 < -2 * a := by linarith
        have := hk k
        have h2 : B y y < k * (-2 * a) := (div_lt_iff₀ hneg).mp hk'
        linarith
      · obtain ⟨k, hk'⟩ := exists_int_gt (B y y / (2 * a))
        have hpos : 0 < 2 * a := by linarith
        have := hk (-k)
        have h2 : B y y < k * (2 * a) := (div_lt_iff₀ hpos).mp hk'
        push_cast at this
        linarith
    funext i
    rw [gram_mulVec_apply]
    have := hw (Pi.single i 1)
    rw [pair_comb_comb] at this
    simpa [Pi.single_apply] using this
  · intro hM
    rw [pair_comb_comb]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have := congrFun hM i
    rw [gram_mulVec_apply, Pi.zero_apply] at this
    rw [this, mul_zero]

section Height

variable (f : G → ℝ) (par : ∀ P Q, f (P + Q) + f (P - Q) = 2 * f P + 2 * f Q)

/-- **For a non-negative height with the exact parallelogram law**: `f (∑ mᵢ • Pᵢ) = 0` iff
`m` lies in the kernel of the Gram matrix of RTB's polarization `MWPair.pairing f par`. -/
theorem height_comb_eq_zero_iff (hnn : ∀ x, 0 ≤ f x) {n : ℕ} (P : Fin n → G) (m : Fin n → ℤ) :
    f (comb P m) = 0 ↔ (gram (MWPair.pairing f par) P).mulVec (fun j ↦ (m j : ℝ)) = 0 := by
  rw [← MWPair.pairing_self f par]
  refine self_eq_zero_iff_gram_mulVec _ (fun x y ↦ ?_) (fun x ↦ ?_) P m
  · rw [MWPair.pairing_apply, MWPair.pairing_apply]; exact MWPair.polar_comm f x y
  · rw [MWPair.pairing_self f par]; exact hnn x

/-- The same with a subgroup: if `f` vanishes exactly on `H`, the integer relations modulo `H` are
the integer kernel of the Gram matrix. -/
theorem comb_mem_iff (hnn : ∀ x, 0 ≤ f x) (H : AddSubgroup G) (hH : ∀ x, f x = 0 ↔ x ∈ H)
    {n : ℕ} (P : Fin n → G) (m : Fin n → ℤ) :
    comb P m ∈ H ↔ (gram (MWPair.pairing f par) P).mulVec (fun j ↦ (m j : ℝ)) = 0 := by
  rw [← hH]; exact height_comb_eq_zero_iff f par hnn P m

end Height

/-- Torsion relations are unchanged along an injective hom. -/
theorem torsion_comb_map {G H : Type*} [AddCommGroup G] [AddCommGroup H] (φ : G →+ H)
    (hφ : Function.Injective φ) {r : ℕ} (P' : Fin r → G) (P : Fin r → H) (h : ∀ i, φ (P' i) = P i)
    (m : Fin r → ℤ) :
    (∃ k : ℕ, 0 < k ∧ k • comb P m = 0) ↔
      (∃ k : ℕ, 0 < k ∧ k • comb P' m = 0) := by
  have hc : comb P m = φ (comb P' m) := by
    simp only [comb, map_sum, map_zsmul, h]
  rw [hc]
  refine exists_congr fun k ↦ and_congr_right fun _ ↦ ?_
  rw [← map_nsmul]
  exact ⟨fun h ↦ hφ (by rw [h, map_zero]), fun h ↦ by rw [h, map_zero]⟩

end VerifiedRisch.GramKernel
