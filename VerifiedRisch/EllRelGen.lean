import VerifiedRisch.EllMinModel

/-!
# Relations among points on any model over `K(X)`

For `y² = x³ + A x + B` over `K(X)` with `Δ ≠ 0`, not constant up to scaling, and executable points
`o₁, …, oᵣ`: compute the minimal model `(A′, B′, w)` (`EllMinModel.minC`), move the points to it by
`(x, y) ↦ (x / w², y / w³)` (`scalePtC`), and take the exact rational Gram matrix there
(`EllHeightC.gramC`).

**`torsion_comb_iff_gramC_gen`**: `∑ mᵢ Pᵢ` is torsion iff `m` is in the kernel of that matrix.
`gramC_gen_hyps` supplies the termination facts the matrix needs.
-/

open Polynomial WeierstrassCurve WeierstrassCurve.Affine

namespace VerifiedRisch.EllRelGen

set_option linter.unusedSectionVars false

open FFHeight ExH EllGoodRed EllHeightC EllMinModel

open scoped Classical

variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

local notation "ι" => algebraMap K[X] (RatFunc K)
local notation "κ" => algebraMap K (RatFunc K)

/-- Move an executable point along `(x, y) ↦ (x / w², y / w³)`. -/
def scalePtC (wc : CPoly K) : PtC K → PtC K
  | none => none
  | some (fx, fy) =>
    some (Fr.mul fx ([1], CPoly.mul wc wc), Fr.mul fy ([1], CPoly.mul wc (CPoly.mul wc wc)))

lemma toPoly_one' : CPoly.toPoly ([1] : CPoly K) = 1 := by simp [CPoly.toPoly]

lemma ha_of {A A' w : K[X]} (hw : w ≠ 0) (hA : A = w ^ 4 * A') : ι A' = (ι w)⁻¹ ^ 4 * ι A := by
  have := Fr.ι_ne hw
  rw [hA, map_mul, map_pow]; field_simp

lemma hb_of {B B' w : K[X]} (hw : w ≠ 0) (hB : B = w ^ 6 * B') : ι B' = (ι w)⁻¹ ^ 6 * ι B := by
  have := Fr.ι_ne hw
  rw [hB, map_mul, map_pow]; field_simp

/-- **`scalePtC` follows the change of model.** -/
theorem scalePtC_spec {A B A' B' w : K[X]} (wc : CPoly K) (hwc : CPoly.toPoly wc = w) (hw : w ≠ 0)
    (hA : A = w ^ 4 * A') (hB : B = w ^ 6 * B') (o : PtC K) (P : (shortW A B).toAffine.Point)
    (hR : FFHeight.Rel A B o P) :
    FFHeight.Rel A' B' (scalePtC wc o)
      (scaleHomEq (ι A) (ι B) (ι A') (ι B') (ι w)⁻¹ (inv_ne_zero (Fr.ι_ne hw)) (ha_of hw hA)
        (hb_of hw hB) P) := by
  rcases o with _ | ⟨fx, fy⟩ <;> rcases P with _ | ⟨x, y, h⟩ <;> simp only [FFHeight.Rel] at hR
  · have H : ∀ Q : (shortW A' B').toAffine.Point, Q = 0 → FFHeight.Rel A' B' none Q := by
      rintro Q rfl; exact trivial
    exact H _ (map_zero _)
  obtain ⟨ox, oy, vx, vy⟩ := hR
  obtain ⟨h', e⟩ := scaleHomEq_some (ι A) (ι B) (ι A') (ι B') (ι w)⁻¹ (inv_ne_zero (Fr.ι_ne hw))
    (ha_of hw hA) (hb_of hw hB) h
  suffices H : ∀ Q : (shortW A' B').toAffine.Point, Q = Point.some _ _ h' →
      FFHeight.Rel A' B' (scalePtC wc (some (fx, fy))) Q from H _ e
  rintro Q rfl
  have o2 : Fr.ok (([1], CPoly.mul wc wc) : Fr K) := by
    show CPoly.toPoly (CPoly.mul wc wc) ≠ 0
    rw [CPoly.toPoly_mul, hwc]; exact mul_ne_zero hw hw
  have o3 : Fr.ok (([1], CPoly.mul wc (CPoly.mul wc wc)) : Fr K) := by
    show CPoly.toPoly (CPoly.mul wc (CPoly.mul wc wc)) ≠ 0
    rw [CPoly.toPoly_mul, CPoly.toPoly_mul, hwc]; exact mul_ne_zero hw (mul_ne_zero hw hw)
  have v2 : Fr.val (([1], CPoly.mul wc wc) : Fr K) = (ι w)⁻¹ ^ 2 := by
    simp only [Fr.val, CPoly.toPoly_mul, toPoly_one', hwc, map_one, map_mul]
    rw [inv_pow, sq, one_div]
  have v3 : Fr.val (([1], CPoly.mul wc (CPoly.mul wc wc)) : Fr K) = (ι w)⁻¹ ^ 3 := by
    simp only [Fr.val, CPoly.toPoly_mul, toPoly_one', hwc, map_one, map_mul]
    rw [inv_pow, pow_three, one_div]
  refine ⟨Fr.ok_mul ox o2, Fr.ok_mul oy o3, ?_, ?_⟩
  · rw [Fr.val_mul ox o2, vx, v2, mul_comm]
  · rw [Fr.val_mul oy o3, vy, v3, mul_comm]

/-- Not constant up to scaling passes to the minimal model. -/
lemma not_constScale_of {A B A' B' w : K[X]} (hw : w ≠ 0) (hA : A = w ^ 4 * A')
    (hB : B = w ^ 6 * B') (hcs : ¬ConstScale A B) : ¬ConstScale A' B' := by
  rintro ⟨u, a, b, hu, ha, hb⟩
  apply hcs
  refine ⟨ι w * u, a, b, mul_ne_zero (Fr.ι_ne hw) hu, ?_, ?_⟩
  · rw [hA, map_mul, map_pow, ha]; ring
  · rw [hB, map_mul, map_pow, hb]; ring

/-- **Relations on any model**, by the exact Gram matrix on the computed minimal model. -/
theorem torsion_comb_iff_gramC_gen (A B : K[X]) (hΔ : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0)
    (hcs : ¬ConstScale A B) (Ac Bc : CPoly K) (hA : CPoly.toPoly Ac = A)
    (hB : CPoly.toPoly Bc = B) (f : ℕ) (hf : A.natDegree + B.natDegree < f) {r : ℕ}
    (o : Fin r → PtC K) (P : Fin r → (shortW A B).toAffine.Point)
    (hR : ∀ i, FFHeight.Rel A B (o i) (P i))
    (h1 : ∀ i, ∃ m, goodC (minC f Ac Bc).1 (minC f Ac Bc).2.1
      (nInf (CPoly.toPoly (minC f Ac Bc).1) (CPoly.toPoly (minC f Ac Bc).2.1))
      (nsmulC (minC f Ac Bc).1 (m + 1) (scalePtC (minC f Ac Bc).2.2 (o i))) = true)
    (h2 : ∀ i j, ∃ m, goodC (minC f Ac Bc).1 (minC f Ac Bc).2.1
      (nInf (CPoly.toPoly (minC f Ac Bc).1) (CPoly.toPoly (minC f Ac Bc).2.1))
      (nsmulC (minC f Ac Bc).1 (m + 1) (addC (minC f Ac Bc).1
        (scalePtC (minC f Ac Bc).2.2 (o i)) (scalePtC (minC f Ac Bc).2.2 (o j)))) = true)
    (m : Fin r → ℤ) :
    (∃ k : ℕ, 0 < k ∧ k • GramKernel.comb P m = 0) ↔
      (gramC (minC f Ac Bc).1 (minC f Ac Bc).2.1
        (nInf (CPoly.toPoly (minC f Ac Bc).1) (CPoly.toPoly (minC f Ac Bc).2.1))
        (fun i ↦ scalePtC (minC f Ac Bc).2.2 (o i)) h1 h2).mulVec (fun j ↦ (m j : ℚ)) = 0 := by
  have hnz : CPoly.toPoly Ac ≠ 0 ∨ CPoly.toPoly Bc ≠ 0 := by
    by_contra h
    push Not at h
    apply hΔ; rw [← hA, ← hB, h.1, h.2]; ring
  obtain ⟨eA, eB, hw, -⟩ := minC_spec f Ac Bc (by rw [hA, hB]; exact hf) hnz
  rw [hA] at eA
  rw [hB] at eB
  generalize minC f Ac Bc = res at h1 h2 eA eB hw ⊢
  generalize hA' : CPoly.toPoly res.1 = A' at h1 h2 eA eB hw ⊢
  generalize hB' : CPoly.toPoly res.2.1 = B' at h1 h2 eA eB hw ⊢
  generalize hw' : CPoly.toPoly res.2.2 = w at h1 h2 eA eB hw ⊢
  have hΔ' : 4 * A' ^ 3 + 27 * B' ^ 2 ≠ 0 := by
    intro h0; apply hΔ; rw [disc_scale A B A' B' w eA eB, h0, mul_zero]
  have hcs' := not_constScale_of hw eA eB hcs
  obtain ⟨φ, hφ⟩ : ∃ φ : (shortW A B).toAffine.Point →+ (shortW A' B').toAffine.Point,
      φ = scaleHomEq (ι A) (ι B) (ι A') (ι B') (ι w)⁻¹ (inv_ne_zero (Fr.ι_ne hw)) (ha_of hw eA)
    (hb_of hw eB) := ⟨_, rfl⟩
  have hR' : ∀ i, FFHeight.Rel A' B' (scalePtC res.2.2 (o i)) (φ (P i)) := by
    intro i; rw [hφ]; exact scalePtC_spec _ hw' hw eA eB _ _ (hR i)
  rw [← torsion_comb_iff_gramC A' B' hΔ' hcs' _ _ hA' hB' _ (fun i ↦ φ (P i)) hR' h1 h2 m]
  have hc : GramKernel.comb (fun i ↦ φ (P i)) m = φ (GramKernel.comb P m) := by
    simp only [GramKernel.comb, map_sum, map_zsmul]
  have hinj : Function.Injective φ := by
    rw [hφ]; exact scaleHomEq_injective (ι A) (ι B) (ι A') (ι B') (ι w)⁻¹ (inv_ne_zero (Fr.ι_ne hw))
      (ha_of hw eA) (hb_of hw eB)
  rw [hc]
  refine exists_congr fun k ↦ and_congr_right fun _ ↦ ?_
  rw [← map_nsmul]
  exact ⟨fun h ↦ by rw [h, map_zero], fun h ↦ hinj (by rw [h, map_zero])⟩

/-- The termination facts for `torsion_comb_iff_gramC_gen`. -/
theorem gramC_gen_hyps (A B : K[X]) (hΔ : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0) (Ac Bc : CPoly K)
    (hA : CPoly.toPoly Ac = A) (hB : CPoly.toPoly Bc = B) (f : ℕ)
    (hf : A.natDegree + B.natDegree < f) {r : ℕ} (o : Fin r → PtC K)
    (P : Fin r → (shortW A B).toAffine.Point) (hR : ∀ i, FFHeight.Rel A B (o i) (P i)) :
    (∀ i, ∃ m, goodC (minC f Ac Bc).1 (minC f Ac Bc).2.1
      (nInf (CPoly.toPoly (minC f Ac Bc).1) (CPoly.toPoly (minC f Ac Bc).2.1))
      (nsmulC (minC f Ac Bc).1 (m + 1) (scalePtC (minC f Ac Bc).2.2 (o i))) = true) ∧
    (∀ i j, ∃ m, goodC (minC f Ac Bc).1 (minC f Ac Bc).2.1
      (nInf (CPoly.toPoly (minC f Ac Bc).1) (CPoly.toPoly (minC f Ac Bc).2.1))
      (nsmulC (minC f Ac Bc).1 (m + 1) (addC (minC f Ac Bc).1
        (scalePtC (minC f Ac Bc).2.2 (o i)) (scalePtC (minC f Ac Bc).2.2 (o j)))) = true) := by
  have hnz : CPoly.toPoly Ac ≠ 0 ∨ CPoly.toPoly Bc ≠ 0 := by
    by_contra h
    push Not at h
    apply hΔ; rw [← hA, ← hB, h.1, h.2]; ring
  obtain ⟨eA, eB, hw, hmin⟩ := minC_spec f Ac Bc (by rw [hA, hB]; exact hf) hnz
  rw [hA] at eA
  rw [hB] at eB
  generalize minC f Ac Bc = res at eA eB hw hmin ⊢
  have hΔ' : 4 * (CPoly.toPoly res.1) ^ 3 + 27 * (CPoly.toPoly res.2.1) ^ 2 ≠ 0 := by
    intro h0; apply hΔ; rw [disc_scale A B _ _ _ eA eB, h0, mul_zero]
  exact gramC_hyps _ _ hΔ' hmin _ _ rfl rfl _ _
    (fun i ↦ scalePtC_spec _ rfl hw eA eB _ _ (hR i))

end VerifiedRisch.EllRelGen
