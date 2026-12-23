import RischTragerBronstein.Torsion.PlaceRes1
import RischTragerBronstein.Curves.Integral
import RischTragerBronstein.Algebraic.SuperDerivG
import VerifiedRisch.R2Places

/-!
# The residue of `(G/D) dx` at a simple pole (N7b, part 2a)

Along a branch `x = a + Tᴺ`, a function `g` without pole there and a polynomial `D` with a simple
root at `a`: the residue of `(g / D(x)) dx` is `N · g(β) / D′(a)`, where `g(β)` is the constant
term of `g`'s expansion (`res_div_simple`). At a point where `D` does not vanish the residue is
`0` (`res_div_regular`). For a curve this is `resAlong` (`CurveData.resAlong_div_simple`), the
residue RTB's place certificates compute (`Fits.resFin_eq`); so the residue divisor of a place
certificate is read off the values of `G / D′` at the branches, which is what the residue ideals
`J_r` see (`ordIs_resIdeal`: `G − r D′` vanishes there).
-/

open Polynomial HahnSeries Differential IntermediateField

namespace Curves

set_option linter.unusedSectionVars false

section Laurent

variable {C K : Type*} [Field C] [Field K] [Algebra C K] [CharZero K]

/-- `d(a + Tᴺ) = N Tᴺ⁻¹ dT`. -/
lemma derivation_branchX (N : ℕ) (a : K) :
    LaurentSeries.derivation (HahnSeries.C a + single (N : ℤ) (1 : K)) =
      single ((N : ℤ) - 1) (N : K) := by
  have hC : LaurentSeries.derivation (HahnSeries.C a : LaurentSeries K) = 0 := by
    ext m
    rw [LaurentSeries.derivation_apply, LaurentSeries.derivative_coeff, HahnSeries.C_apply,
      coeff_single, HahnSeries.coeff_zero]
    split_ifs with h
    · rw [h]; simp
    · rw [mul_zero]
  rw [map_add, hC, zero_add, derivation_single]
  simp

/-- `D(a + Tᴺ) = Tᴺ E(a + Tᴺ)` with `E(a) = D′(a)`, for a root `a` of `D`. -/
lemma branchSub_root (N : ℕ) (hN : 0 < N) (a : K) (D : C[X]) (hDa : (D.map (algebraMap C K)).eval a = 0) :
    ∃ e : PowerSeries K, PowerSeries.constantCoeff e =
        ((derivative D).map (algebraMap C K)).eval a ∧
      branchSub N a D = single (N : ℤ) (1 : K) * ofPowerSeries ℤ K e := by
  set Dk := D.map (algebraMap C K)
  set E := Dk /ₘ (X - Polynomial.C a)
  have hfac : (X - Polynomial.C a) * E = Dk := mul_divByMonic_eq_iff_isRoot.2 hDa
  refine ⟨((E.comp (Polynomial.C a + X ^ N) : K[X]) : PowerSeries K), ?_, ?_⟩
  · rw [Polynomial.constantCoeff_coe, coeff_zero_eq_eval_zero, eval_comp]
    simp only [eval_add, eval_C, eval_pow, eval_X]
    rw [zero_pow hN.ne', add_zero]
    have hd : derivative Dk = E + (X - Polynomial.C a) * derivative E := by
      rw [← hfac, derivative_mul]; simp
    rw [← derivative_map, hd]
    simp
  · rw [branchSub_apply]
    change ofPowerSeries ℤ K ((Dk.comp (Polynomial.C a + X ^ N) : K[X]) : PowerSeries K) = _
    rw [← hfac, mul_comp, sub_comp, X_comp, C_comp, add_sub_cancel_left,
      Polynomial.coe_mul, map_mul, Polynomial.coe_pow, Polynomial.coe_X,
      ofPowerSeries_X_pow]

/-- **The residue at a simple pole.** If `D` has a simple root at `a` and `g` has no pole, the
residue of `g / D(a + Tᴺ) · d(a + Tᴺ)` is `N g(0) / D′(a)`. -/
theorem res_div_simple (N : ℕ) (hN : 0 < N) (a : K) (D : C[X])
    (hDa : (D.map (algebraMap C K)).eval a = 0)
    (hD' : ((derivative D).map (algebraMap C K)).eval a ≠ 0) (g : LaurentSeries K)
    (hg : 0 ≤ g.order) :
    LaurentSeries.res (g * (branchSub N a D)⁻¹ *
      LaurentSeries.derivation (HahnSeries.C a + single (N : ℤ) (1 : K))) =
      N * g.coeff 0 / ((derivative D).map (algebraMap C K)).eval a := by
  obtain ⟨e, he0, hD⟩ := branchSub_root N hN a D hDa
  obtain ⟨gp, rfl⟩ := exists_ofPS_of_order_nonneg g hg
  set c := ((derivative D).map (algebraMap C K)).eval a with hc
  have he : PowerSeries.constantCoeff e ≠ 0 := by rw [he0]; exact hD'
  have hinv : (single (N : ℤ) (1 : K) * ofPowerSeries ℤ K e)⁻¹ =
      single (-(N : ℤ)) (1 : K) * ofPowerSeries ℤ K e⁻¹ := by
    apply inv_eq_of_mul_eq_one_right
    calc single (N : ℤ) (1 : K) * ofPowerSeries ℤ K e * (single (-(N : ℤ)) 1 * ofPowerSeries ℤ K e⁻¹)
        = (single (N : ℤ) (1 : K) * single (-(N : ℤ)) 1) *
          ofPowerSeries ℤ K (e * e⁻¹) := by rw [map_mul]; ring
      _ = 1 := by
        rw [single_mul_single, PowerSeries.mul_inv_cancel e he, map_one, add_neg_cancel, mul_one,
          mul_one]
        rfl
  have hprod : ofPowerSeries ℤ K gp * (single (-(N : ℤ)) (1 : K) * ofPowerSeries ℤ K e⁻¹) *
      single ((N : ℤ) - 1) (N : K) = single (-1 : ℤ) (N : K) * ofPowerSeries ℤ K (gp * e⁻¹) := by
    calc _ = (single (-(N : ℤ)) (1 : K) * single ((N : ℤ) - 1) (N : K)) *
          ofPowerSeries ℤ K (gp * e⁻¹) := by rw [map_mul]; ring
      _ = _ := by rw [single_mul_single, one_mul]; congr 2; ring_nf
  rw [hD, hinv, derivation_branchX, hprod]
  unfold LaurentSeries.res
  have h1 := coeff_single_mul_add (r := (N : K)) (x := ofPowerSeries ℤ K (gp * e⁻¹)) (a := 0)
    (b := -1)
  rw [zero_add] at h1
  rw [h1]
  have h2 : ∀ p : PowerSeries K, (ofPowerSeries ℤ K p).coeff 0 = PowerSeries.constantCoeff p :=
    fun p ↦ by
      have := ofPowerSeries_apply_coeff (Γ := ℤ) p 0
      simpa using this
  rw [h2, h2, map_mul, PowerSeries.constantCoeff_inv, ← he0, div_eq_mul_inv, mul_assoc]

/-- **No residue where `D` does not vanish** (and `g` has no pole). -/
theorem res_div_regular (N : ℕ) (hN : 0 < N) (a : K) (D : C[X])
    (hDa : (D.map (algebraMap C K)).eval a ≠ 0) (g : LaurentSeries K) (hg : 0 ≤ g.order) :
    LaurentSeries.res (g * (branchSub N a D)⁻¹ *
      LaurentSeries.derivation (HahnSeries.C a + single (N : ℤ) (1 : K))) = 0 := by
  obtain ⟨gp, rfl⟩ := exists_ofPS_of_order_nonneg g hg
  set e : PowerSeries K := (((D.map (algebraMap C K)).comp (Polynomial.C a + X ^ N) : K[X]) :
    PowerSeries K) with hedef
  have hbs : branchSub N a D = ofPowerSeries ℤ K e := branchSub_apply N a D
  have he : PowerSeries.constantCoeff e ≠ 0 := by
    rw [hedef, Polynomial.constantCoeff_coe, coeff_zero_eq_eval_zero, eval_comp]
    simpa [zero_pow hN.ne'] using hDa
  have hinv : (ofPowerSeries ℤ K e)⁻¹ = ofPowerSeries ℤ K e⁻¹ := by
    apply inv_eq_of_mul_eq_one_right
    rw [← map_mul, PowerSeries.mul_inv_cancel e he, map_one]
  rw [hbs, hinv, derivation_branchX]
  have : single ((N : ℤ) - 1) (N : K) = ofPowerSeries ℤ K (PowerSeries.C (N : K) *
      PowerSeries.X ^ (N - 1)) := by
    rw [map_mul, ofPowerSeries_X_pow, ofPowerSeries_C, C_apply, single_mul_single, zero_add,
      mul_one, Nat.cast_sub hN, Nat.cast_one]
  rw [this, ← map_mul, ← map_mul]
  unfold LaurentSeries.res
  exact coeff_eq_zero_of_lt_order (lt_of_lt_of_le (by norm_num) (order_ofPS_nonneg _))

end Laurent

section Curve

variable {C L : Type*} [Field C] [CharZero C] [Field L] [CharZero L] [Algebra C L]

namespace CurveData

variable (S : CurveData C L)

/-- **`resAlong` at a simple pole**: the residue of `(G / D(x)) dx` along a root above a simple
root `a` of `D`, `G` without pole there, is `N G(β) / D′(a)`. -/
theorem resAlong_div_simple (N : ℕ) (hN : 0 < N) (a : C) (Y : PowerSeries C)
    (hY : (S.F.map (branchSub (C := C) (K := C) N a)).eval (ofPowerSeries ℤ C Y) = 0)
    (G : C⟮S.x⟯⟮S.y⟯) (hG : 0 ≤ (S.embG (branchSub N a) (branchSub_injective N hN a)
      (ofPowerSeries ℤ C Y) hY G).order)
    (D : C[X]) (hDa : D.eval a = 0) (hD' : (derivative D).eval a ≠ 0) :
    S.resAlong N hN a Y hY (G * (⟨aeval S.x D, S.aeval_mem D⟩ : C⟮S.x⟯⟮S.y⟯)⁻¹) =
      N * (S.embG (branchSub N a) (branchSub_injective N hN a) (ofPowerSeries ℤ C Y) hY G).coeff 0 /
        (derivative D).eval a := by
  unfold resAlong
  rw [map_mul, map_inv₀, S.embG_polyX]
  have := res_div_simple (C := C) (K := C) N hN a D (by simpa using hDa) (by simpa using hD') _ hG
  simpa using this

/-- **`resAlong` where `D` does not vanish**: `0`. -/
theorem resAlong_div_regular (N : ℕ) (hN : 0 < N) (a : C) (Y : PowerSeries C)
    (hY : (S.F.map (branchSub (C := C) (K := C) N a)).eval (ofPowerSeries ℤ C Y) = 0)
    (G : C⟮S.x⟯⟮S.y⟯) (hG : 0 ≤ (S.embG (branchSub N a) (branchSub_injective N hN a)
      (ofPowerSeries ℤ C Y) hY G).order)
    (D : C[X]) (hDa : D.eval a ≠ 0) :
    S.resAlong N hN a Y hY (G * (⟨aeval S.x D, S.aeval_mem D⟩ : C⟮S.x⟯⟮S.y⟯)⁻¹) = 0 := by
  unfold resAlong
  rw [map_mul, map_inv₀, S.embG_polyX]
  exact res_div_regular (C := C) (K := C) N hN a D (by simpa using hDa) _ hG

end CurveData

end Curve

section Order

variable {C L K' : Type*} [Field C] [CharZero C] [Field L] [Algebra C L] [Field K'] [Algebra C K']
variable {S : CurveData C L}

/-- For an expansion without pole: zero or positive order iff the constant term vanishes. -/
lemma zero_or_pos_iff_coeff_zero {z : LaurentSeries K'} (hz : 0 ≤ z.order) :
    (z = 0 ∨ 0 < z.order) ↔ z.coeff 0 = 0 := by
  constructor
  · rintro (rfl | h)
    · rfl
    · exact coeff_eq_zero_of_lt_order h
  · intro h
    by_cases h0 : z = 0
    · exact Or.inl h0
    · right
      refine lt_of_le_of_ne hz fun he ↦ ?_
      exact h0 (coeff_order_eq_zero.1 (he ▸ h))

/-- `x ↦ p(x)` as an element of the function field. -/
noncomputable abbrev polyF (S : CurveData C L) (p : C[X]) : C⟮S.x⟯⟮S.y⟯ :=
  ⟨aeval S.x p, S.aeval_mem p⟩

/-- **The order of a residue ideal's generators at a branch, by the residue value.** Above a
simple root `a` of `D`, for `G` without pole there: the order `ordIs_resIdeal` gives to `J_r` (the
order of `D` if `G − r D′` vanishes at the branch, else `0`) is `N` if `G(β) = r D′(a)` and `0`
otherwise; `N G(β) / D′(a)` is the residue of `(G/D) dx` there (`resAlong_div_simple`). -/
theorem ord_resIdeal_val (β : Br S K') (G : C⟮S.x⟯⟮S.y⟯) (hG : 0 ≤ β.ord G) (D : C[X])
    (hDa : (D.map (algebraMap C K')).eval β.a = 0)
    (hD' : ((derivative D).map (algebraMap C K')).eval β.a ≠ 0) (r : C) :
    (open Classical in
      if G - polyF S (Polynomial.C r * derivative D) = 0 ∨
        0 < β.ord (G - polyF S (Polynomial.C r * derivative D))
      then β.ord (polyF S D) else 0) =
    (open Classical in
      if (β.emb G).coeff 0 = algebraMap C K' r * ((derivative D).map (algebraMap C K')).eval β.a
      then (β.N : ℤ) else 0) := by
  classical
  have hN := Nat.pos_of_ne_zero β.hN
  have hD0 : D ≠ 0 := by rintro rfl; simp at hD'
  -- the order of `D` is `N`
  have hmult : (D.map (algebraMap C K')).rootMultiplicity β.a = 1 := by
    have hpos : 0 < (D.map (algebraMap C K')).rootMultiplicity β.a :=
      (rootMultiplicity_pos ((Polynomial.map_ne_zero_iff (algebraMap C K').injective).2 hD0)).2 hDa
    have hle : ¬ 1 < (D.map (algebraMap C K')).rootMultiplicity β.a := by
      rw [one_lt_rootMultiplicity_iff_isRoot
        ((Polynomial.map_ne_zero_iff (algebraMap C K').injective).2 hD0)]
      rintro ⟨-, h⟩
      rw [IsRoot, derivative_map] at h
      exact hD' h
    omega
  have hordD : β.ord (polyF S D) = β.N := by
    rw [Br.ord, Br.emb, S.embG_polyX, order_branchSub _ hN _ _ hD0, hmult, mul_one]
  -- the expansion of `G − r D′`
  set g := G - polyF S (Polynomial.C r * derivative D)
  have hemb : β.emb g = β.emb G - branchSub β.N β.a (Polynomial.C r * derivative D) := by
    rw [map_sub]; simp only [Br.emb]; rw [S.embG_polyX]
  have hcoeff : (branchSub (C := C) β.N β.a (Polynomial.C r * derivative D)).coeff 0 =
      algebraMap C K' r * ((derivative D).map (algebraMap C K')).eval β.a := by
    rw [branchSub_apply]
    have h0 := ofPowerSeries_apply_coeff (Γ := ℤ)
      ((((Polynomial.C r * derivative D).map (algebraMap C K')).comp
        (Polynomial.C β.a + X ^ β.N) : K'[X]) : PowerSeries K') 0
    simp only [Nat.cast_zero] at h0
    rw [h0, Polynomial.coeff_coe, coeff_zero_eq_eval_zero, eval_comp]
    simp [zero_pow hN.ne']
  have hnn : 0 ≤ (β.emb g).order := by
    obtain ⟨gp, hgp⟩ := exists_ofPS_of_order_nonneg (β.emb G) hG
    rw [hemb, hgp, branchSub_apply, ← map_sub]
    exact order_ofPS_nonneg _
  have key : (g = 0 ∨ 0 < β.ord g) ↔
      (β.emb G).coeff 0 = algebraMap C K' r * ((derivative D).map (algebraMap C K')).eval β.a := by
    have hc : (β.emb g).coeff 0 = (β.emb G).coeff 0 -
        algebraMap C K' r * ((derivative D).map (algebraMap C K')).eval β.a := by
      rw [hemb, HahnSeries.coeff_sub, hcoeff]
    have h1 : (g = 0 ∨ 0 < β.ord g) ↔ (β.emb g).coeff 0 = 0 := by
      rw [← zero_or_pos_iff_coeff_zero hnn]
      constructor
      · rintro (h | h)
        · left; rw [h, map_zero]
        · right; exact h
      · rintro (h | h)
        · left; exact (map_eq_zero_iff _ (RingHom.injective _)).1 h
        · right; exact h
    rw [h1, hc, sub_eq_zero]
  by_cases h : (β.emb G).coeff 0 =
      algebraMap C K' r * ((derivative D).map (algebraMap C K')).eval β.a
  · rw [if_pos (key.2 h), if_pos h, hordD]
  · rw [if_neg (fun h' ↦ h (key.1 h')), if_neg h]

end Order

end Curves
