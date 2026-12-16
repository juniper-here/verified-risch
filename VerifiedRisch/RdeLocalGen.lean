import RischTragerBronstein.Mixed.RdeBounds

/-!
# The local pole bound for `Z′ + A Z = G`, any `A`

In `K⸨T⸩`, if `Z′ + A Z = G`, `G` has no coefficient below `Tᵇ`, and (when `A` has at most a
simple pole) the residue of `A` is not a natural number above `m`, then `Z` has no coefficient below `T^{min(0, b+1, −m)}`. If `Z` started
at `T^o` lower than that: when `A` has at most a simple pole, the coefficient of `T^{o−1}` gives
`(o + res A) z_o = 0`, so `res A = −o > m`; otherwise `A Z` dominates at `T^{ord A + o}`.
-/

open HahnSeries Curves LaurentSeries

namespace VerifiedRisch

variable {K : Type*} [Field K]

theorem rde_local_gen (Z A G : LaurentSeries K)
    (hE : LaurentSeries.derivation Z + A * Z = G) (b : ℤ) (hG : LowerBd G b) (m : ℕ)
    (hres : LowerBd A (-1) → ∀ k : ℕ, A.coeff (-1) = k → k ≤ m) :
    LowerBd Z (min (min 0 (b + 1)) (-m)) := by
  by_contra hZ
  have hex : ∃ k, k < min (min 0 (b + 1)) (-m) ∧ Z.coeff k ≠ 0 := by
    unfold LowerBd at hZ; push Not at hZ; exact hZ
  have hZ0 : Z ≠ 0 := by rintro rfl; obtain ⟨k, -, hk⟩ := hex; exact hk (by simp)
  set o := Z.order with ho
  have hoZ : Z.coeff o ≠ 0 := HahnSeries.coeff_order_eq_zero.not.mpr hZ0
  have hZo : LowerBd Z o := fun k hk ↦ HahnSeries.coeff_eq_zero_of_lt_order hk
  have hlt : o < min (min 0 (b + 1)) (-m) := by
    obtain ⟨k, hk, hk0⟩ := hex
    exact lt_of_le_of_lt (HahnSeries.order_le_of_coeff_ne_zero hk0) hk
  have h1 := min_le_left (min 0 (b + 1)) (-(m : ℤ))
  have h2 := min_le_right (min 0 (b + 1)) (-(m : ℤ))
  have h3 := min_le_left (0 : ℤ) (b + 1)
  have h4 := min_le_right (0 : ℤ) (b + 1)
  have hZd : LowerBd (LaurentSeries.derivation Z) (o - 1) := fun k hk ↦ by
    rw [coeff_derivation, hZo (k + 1) (by omega), mul_zero]
  by_cases hA : LowerBd A (-1)
  · -- at most a simple pole: the residue would be `−o`
    have hG1 := hG (o - 1) (by omega)
    rw [← hE, HahnSeries.coeff_add, coeff_derivation, sub_add_cancel,
      show o - 1 = -1 + o by ring, coeff_mul_lowerBd hA hZo] at hG1
    have hsum : ((o : K) + A.coeff (-1)) * Z.coeff o = 0 := by linear_combination hG1
    have hA1 : A.coeff (-1) = ((-o).toNat : ℕ) := by
      have := (mul_eq_zero.mp hsum).resolve_right hoZ
      have hnn : (((-o).toNat : ℕ) : ℤ) = -o := Int.toNat_of_nonneg (by omega)
      rw [← Int.cast_natCast, hnn]
      push_cast
      linear_combination this
    have := hres hA _ hA1
    omega
  · -- a pole of order at least two: `A Z` dominates
    have hA0 : A ≠ 0 := by rintro rfl; exact hA (fun k _ ↦ by simp)
    set q := A.order with hq
    have hqA : A.coeff q ≠ 0 := HahnSeries.coeff_order_eq_zero.not.mpr hA0
    have hAq : LowerBd A q := fun k hk ↦ HahnSeries.coeff_eq_zero_of_lt_order hk
    have hq1 : q < -1 := by
      by_contra h; push Not at h; exact hA (hAq.mono h)
    have hG1 := hG (q + o) (by omega)
    rw [← hE, HahnSeries.coeff_add, hZd (q + o) (by omega), zero_add,
      coeff_mul_lowerBd hAq hZo] at hG1
    exact (mul_ne_zero hqA hoZ) hG1

end VerifiedRisch

namespace VerifiedRisch

open Polynomial IntermediateField Differential
variable {K : Type*} [Field K] [CharZero K]
variable {C L : Type*} [Field C] [CharZero C] [Field L] [CharZero L] [Algebra C L]
variable [Differential C] [Differential L] [DifferentialAlgebra C L] [Algebra C K]

/-- **The Risch equation `z′ + a z = w` along a branch**, any `a`: the bound of `rde_local_gen`
for `A = φ(a) dX̂/dT`, `G = φ(w) dX̂/dT`. -/
lemma rde_branch_gen (S : CurveData C L) (hC : ∀ c : C, c′ = 0) (hx : S.x′ = 1)
    (Xh : LaurentSeries K) (hX : LaurentSeries.derivation Xh ≠ 0)
    (g : C[X] →+* LaurentSeries K) (hg : Function.Injective g) (hgX : ∀ P, g P = substHom Xh P)
    (Y : LaurentSeries K) (hY : (S.F.map g).eval Y = 0) (z a w : C⟮S.x⟯⟮S.y⟯)
    (hE : (z : L)′ + (a : L) * z = w) (b : ℤ)
    (hw : LowerBd (S.embG g hg Y hY w * LaurentSeries.derivation Xh) b) (m : ℕ)
    (hres : LowerBd (S.embG g hg Y hY a * LaurentSeries.derivation Xh) (-1) →
      ∀ k : ℕ, (S.embG g hg Y hY a * LaurentSeries.derivation Xh).coeff (-1) = k → k ≤ m) :
    LowerBd (S.embG g hg Y hY z) (min (min 0 (b + 1)) (-m)) := by
  set φ := S.embG g hg Y hY
  have hz := S.embG_derivG Xh hX g hg hgX hC hx Y hY z z.2
  have hE' : (⟨(z : L)′, S.derivClosedXY hC hx _ z.2⟩ : C⟮S.x⟯⟮S.y⟯) + a * z = w :=
    Subtype.ext hE
  have h1 := congrArg φ hE'
  rw [map_add, map_mul, hz, SuperData.deltaX_apply] at h1
  refine rde_local_gen (φ z) (φ a * LaurentSeries.derivation Xh) _ ?_ b hw m hres
  rw [← h1]
  simp only [Subtype.coe_eta]
  field_simp
  ring

end VerifiedRisch
