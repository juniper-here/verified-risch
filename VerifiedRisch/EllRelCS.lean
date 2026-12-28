import VerifiedRisch.EllRelGen
import RischTragerBronstein.Mixed.IndepDesc

/-!
# Relations among points on curves constant up to scaling

When `A = a v⁴`, `B = b v⁶` (`a, b ∈ K`; RTB's `csData` finds `v, a, b` exactly when the curve is
constant up to scaling), every point of `y² = x³ + A x + B` over `K(X)` comes from `E_{a,b}(K)` by
RTB's injective hom `ΦCS`, and `descPt` reads the constant point off a point code.

* **`torsion_comb_iff_desc`**: `∑ mᵢ Pᵢ` is torsion iff `∑ mᵢ P′ᵢ` is, where `P′ᵢ ∈ E_{a,b}(K)` are the
  descended points. So relations over `K(X)` are relations over the constants `K`: the recursion down
  a tower goes on there (or stops, at the constants of the tower).
* `csData_isSome_iff`: `csData` decides whether the curve is constant up to scaling.
-/

open Polynomial WeierstrassCurve WeierstrassCurve.Affine

namespace VerifiedRisch.EllRelCS

set_option linter.unusedSectionVars false

open FFHeight

open scoped Classical

variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

local notation "ι" => algebraMap K[X] (RatFunc K)
local notation "κ" => algebraMap K (RatFunc K)

lemma relC_unique {a b : K} {p : Option (K × K)} {P Q : (shortF a b).toAffine.Point}
    (hP : RelC a b p P) (hQ : RelC a b p Q) : P = Q := by
  rcases p with _ | ⟨x, y⟩ <;> rcases P with _ | ⟨x1, y1, h1⟩ <;> rcases Q with _ | ⟨x2, y2, h2⟩ <;>
    simp only [RelC] at hP hQ
  · rfl
  · obtain ⟨rfl, rfl⟩ := hP; obtain ⟨rfl, rfl⟩ := hQ; rfl

/-- Torsion relations are unchanged along an injective hom. -/
theorem torsion_comb_map {G H : Type*} [AddCommGroup G] [AddCommGroup H] (φ : G →+ H)
    (hφ : Function.Injective φ) {r : ℕ} (P' : Fin r → G) (P : Fin r → H) (h : ∀ i, φ (P' i) = P i)
    (m : Fin r → ℤ) :
    (∃ k : ℕ, 0 < k ∧ k • GramKernel.comb P m = 0) ↔
      (∃ k : ℕ, 0 < k ∧ k • GramKernel.comb P' m = 0) := by
  have hc : GramKernel.comb P m = φ (GramKernel.comb P' m) := by
    simp only [GramKernel.comb, map_sum, map_zsmul, h]
  rw [hc]
  refine exists_congr fun k ↦ and_congr_right fun _ ↦ ?_
  rw [← map_nsmul]
  exact ⟨fun h ↦ hφ (by rw [h, map_zero]), fun h ↦ by rw [h, map_zero]⟩

/-- The scaling data from `csData`, in the form `ΦCS` takes. -/
lemma cs_eqs {Ac Bc v : CPoly K} {a b : K} (h : csData Ac Bc = some (v, a, b)) :
    CPoly.toPoly v ≠ 0 ∧ ι (CPoly.toPoly Ac) = ι (CPoly.toPoly v) ^ 4 * κ a ∧
      ι (CPoly.toPoly Bc) = ι (CPoly.toPoly v) ^ 6 * κ b := by
  obtain ⟨hv, hA, hB⟩ := csData_sound h
  refine ⟨hv, ?_, ?_⟩
  · rw [hA, map_mul, map_pow, ιC, mul_comm]
  · rw [hB, map_mul, map_pow, ιC, mul_comm]

lemma disc_cs {Ac Bc v : CPoly K} {a b : K} (h : csData Ac Bc = some (v, a, b))
    (hΔ : 4 * CPoly.toPoly Ac ^ 3 + 27 * CPoly.toPoly Bc ^ 2 ≠ 0) : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0 := by
  obtain ⟨-, hA, hB⟩ := csData_sound h
  intro h0
  apply hΔ
  rw [hA, hB]
  have : C (4 * a ^ 3 + 27 * b ^ 2) = 0 := by rw [h0, C_0]
  calc 4 * (C a * CPoly.toPoly v ^ 4) ^ 3 + 27 * (C b * CPoly.toPoly v ^ 6) ^ 2
      = C (4 * a ^ 3 + 27 * b ^ 2) * CPoly.toPoly v ^ 12 := by
        simp only [map_add, map_mul, map_pow, map_ofNat]; ring
    _ = 0 := by rw [this, zero_mul]

/-- **`csData` decides "constant up to scaling".** -/
theorem csData_isSome_iff (Ac Bc : CPoly K)
    (hΔ : 4 * CPoly.toPoly Ac ^ 3 + 27 * CPoly.toPoly Bc ^ 2 ≠ 0) :
    (csData Ac Bc).isSome ↔ ConstScale (CPoly.toPoly Ac) (CPoly.toPoly Bc) := by
  refine ⟨fun h ↦ ?_, csData_complete hΔ⟩
  obtain ⟨⟨v, a, b⟩, hd⟩ := Option.isSome_iff_exists.mp h
  obtain ⟨hv, hA, hB⟩ := cs_eqs hd
  exact ⟨ι (CPoly.toPoly v), a, b, Fr.ι_ne hv, hA, hB⟩

/-- **Relations descend to the constants.** -/
theorem torsion_comb_iff_desc (Ac Bc : CPoly K) {v : CPoly K} {a b : K}
    (hcs : csData Ac Bc = some (v, a, b))
    (hΔ : 4 * CPoly.toPoly Ac ^ 3 + 27 * CPoly.toPoly Bc ^ 2 ≠ 0) {r : ℕ} (o : Fin r → PtC K)
    (P : Fin r → (shortW (CPoly.toPoly Ac) (CPoly.toPoly Bc)).toAffine.Point)
    (hR : ∀ i, FFHeight.Rel _ _ (o i) (P i)) (p : Fin r → Option (K × K))
    (hp : ∀ i, descPt v (o i) = some (p i)) (P' : Fin r → (shortF a b).toAffine.Point)
    (hP' : ∀ i, RelC a b (p i) (P' i)) (m : Fin r → ℤ) :
    (∃ k : ℕ, 0 < k ∧ k • GramKernel.comb P m = 0) ↔
      (∃ k : ℕ, 0 < k ∧ k • GramKernel.comb P' m = 0) := by
  -- RTB's `ΦCS` uses the classical decidable equality on `K`.
  obtain rfl : ‹DecidableEq K› = fun a b ↦ Classical.propDecidable (a = b) := Subsingleton.elim _ _
  obtain ⟨hv, hA, hB⟩ := cs_eqs hcs
  have hΔ' := disc_cs hcs hΔ
  have hu : ι (CPoly.toPoly v) ≠ 0 := Fr.ι_ne hv
  have hφ : ∀ i, ΦCS hu hA hB (P' i) = P i := by
    intro i
    obtain ⟨Q, hQ, hQe⟩ := descPt_sound v hv hA hB hΔ' hu (o i) (p i) (hp i) (P i) (hR i)
    rw [relC_unique (hP' i) hQ]; exact hQe
  obtain ⟨φ, hφd⟩ : ∃ φ : (shortF a b).toAffine.Point →+
      (shortW (CPoly.toPoly Ac) (CPoly.toPoly Bc)).toAffine.Point, φ = ΦCS hu hA hB := ⟨_, rfl⟩
  have hφ' : ∀ i, φ (P' i) = P i := by intro i; rw [hφd]; exact hφ i
  have hinj : Function.Injective φ := by rw [hφd]; exact ΦCS_injective hu hA hB
  exact torsion_comb_map φ hinj P' P hφ' m

end VerifiedRisch.EllRelCS
