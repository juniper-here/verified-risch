import VerifiedRisch.T3PlOK

/-!
# T3b (6): the precision margin, a priori

The margin `N (2 D + 3 + tx) ≤ prec` of `Fits.locOf_OK` needs a bound on `D = dmax`, the largest
order of `∂_Y G(a + Tᴺ, ·)` along the roots, before the branch certificate is computed. A Bézout
identity `R = A G + B ∂_Y G` with `R ∈ F[x]` nonzero gives `R(a + Tᴺ) = B(yₖ) ∂_Y G(yₖ)` along
every root, so **`Fits.dmax_le_muD`**: `D ≤ muD R a N`, the order of `R(a + Tᴺ)`, computable from
`R` alone. A certificate computed with `pmin N = N (2 muD R a N + 3 + tx)` has the margin
(`Fits.margin`).
-/

open Polynomial

namespace Curves

open CPoly Sup

variable {F : Type*} [Field F] [DecidableEq F]

lemma foldr_max_le {b : ℕ} : ∀ (L : List ℕ), (∀ x ∈ L, x ≤ b) → L.foldr max 0 ≤ b
  | [], _ => Nat.zero_le _
  | y :: L, h => by
    rw [List.foldr_cons]
    exact max_le (h y (by simp)) (foldr_max_le L fun x hx ↦ h x (by simp [hx]))

lemma le_ordC_of {P : CPoly F} {d : ℕ} (h0 : ∀ i < d, P.getD i 0 = 0) (hP : toPoly P ≠ 0) :
    d ≤ ordC P := by
  by_contra hlt
  push Not at hlt
  by_cases hl : ordC P < P.length
  · exact getD_ordC P hl (h0 _ hlt)
  · apply hP
    ext i
    rw [coeff_toPoly, coeff_zero]
    by_cases hi : i < P.length
    · exact getD_lt_ordC P i (by omega)
    · exact List.getD_eq_default _ _ (by omega)

lemma toPoly_compC_shiftC_ne_zero {Rc : CPoly F} (hR : toPoly Rc ≠ 0) (a : F) {N : ℕ}
    (hN : 0 < N) : toPoly (compC Rc (shiftC a N)) ≠ 0 := by
  rw [toPoly_compC, toPoly_shiftC]
  intro h
  rcases Polynomial.comp_eq_zero_iff.mp h with h | ⟨-, h⟩
  · exact hR h
  · have := congrArg natDegree h
    rw [natDegree_C, natDegree_C_add, natDegree_X_pow] at this
    omega

lemma coeff_psSubR (Rc : CPoly F) (a : F) (N i : ℕ) :
    PowerSeries.coeff i (psSubR N a (toPoly Rc)) = (compC Rc (shiftC a N)).getD i 0 := by
  rw [psSubR, RingHom.comp_apply, Polynomial.coeToPowerSeries.ringHom_apply,
    Polynomial.coeff_coe, coe_compRingHom_apply, ← toPoly_shiftC, ← toPoly_compC, coeff_toPoly]

namespace SplitFibre

variable {Fc : BPoly F} {n : ℕ} {Φ : SplitFibre (C := F) (K := F) (Gid Fc) n}

lemma repEq_eval_y (k : Fin n) : (repEq (RingHom.id F) Fc Φ.a Φ.N).eval (Φ.y k) = 0 := by
  apply HahnSeries.ofPowerSeries_injective (Γ := ℤ)
  rw [ofPS_eval, repEq_map_ofPS, map_zero, RingHom.id_apply, Φ.split, eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp)

/-- `R(a + Tᴺ)` is a multiple of `∂_Y G(yₖ)`. -/
lemma psSubR_eq_mul {Rc : CPoly F} {A B : F[X][X]}
    (hAB : Polynomial.C (toPoly Rc) = A * toB Fc + B * derivative (toB Fc)) (k : Fin n) :
    ∃ Q : PowerSeries F, psSubR Φ.N Φ.a (toPoly Rc) = Q * Φ.dser k := by
  set φ : F[X][X] →+* (PowerSeries F)[X] :=
    Polynomial.mapRingHom ((psSubR Φ.N Φ.a).comp (mapRingHom (RingHom.id F)))
  have hG : φ (toB Fc) = repEq (RingHom.id F) Fc Φ.a Φ.N := by
    simp [φ, repEq]
  have hD : φ (derivative (toB Fc)) = derivative (repEq (RingHom.id F) Fc Φ.a Φ.N) := by
    rw [← hG]; simp only [φ, Polynomial.coe_mapRingHom, Polynomial.derivative_map]
  have e : (φ (Polynomial.C (toPoly Rc))).eval (Φ.y k) =
      (φ (A * toB Fc + B * derivative (toB Fc))).eval (Φ.y k) := by rw [hAB]
  rw [map_add, map_mul, map_mul, eval_add, eval_mul, eval_mul, hG, repEq_eval_y, mul_zero,
    zero_add, hD] at e
  refine ⟨(φ B).eval (Φ.y k), ?_⟩
  rw [dser, ← e]
  simp [φ]

variable {c : BranchCert F} (hF : Φ.Fits c)
include hF

/-- **The orders along the roots are bounded by the order of `R(a + Tᴺ)`.** -/
theorem Fits.dmax_le_muD {Rc : CPoly F} (hR : toPoly Rc ≠ 0) {A B : F[X][X]}
    (hAB : Polynomial.C (toPoly Rc) = A * toB Fc + B * derivative (toB Fc)) :
    PlComp.dmax Fc n Φ.a c ≤ muD Rc Φ.a c.N := by
  refine foldr_max_le _ fun x hx ↦ ?_
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hx
  have hk' := List.mem_range.mp hk
  have h0 := (dser_coeff (hF.dvd ⟨k, hk'⟩) (hF.rc ⟨k, hk'⟩)).1
  rw [← hF.N]
  refine le_ordC_of (fun i hi ↦ ?_) (toPoly_compC_shiftC_ne_zero hR _ Φ.hN)
  obtain ⟨Q, hQ⟩ := psSubR_eq_mul (Φ := Φ) hAB ⟨k, hk'⟩
  rw [← coeff_psSubR, hQ]
  have hX : (PowerSeries.X : PowerSeries F) ^ dAt Fc Φ.a Φ.N c.prec (c.ys.getD k []) ∣
      Φ.dser ⟨k, hk'⟩ := PowerSeries.X_pow_dvd_iff.mpr h0
  exact PowerSeries.X_pow_dvd_iff.mp (dvd_mul_of_dvd_right hX _) i hi

/-- **The margin** holds for a certificate computed with `pmin N = N (2 muD R a N + 3 + tx)`. -/
theorem Fits.margin {Rc : CPoly F} (hR : toPoly Rc ≠ 0) {A B : F[X][X]}
    (hAB : Polynomial.C (toPoly Rc) = A * toB Fc + B * derivative (toB Fc)) (tx : ℕ)
    (hp : c.N * (2 * muD Rc Φ.a c.N + 3 + tx) < c.prec) :
    c.N * (2 * PlComp.dmax Fc n Φ.a c + 3 + tx) ≤ c.prec := by
  have := hF.dmax_le_muD hR hAB
  have : c.N * (2 * PlComp.dmax Fc n Φ.a c + 3 + tx) ≤ c.N * (2 * muD Rc Φ.a c.N + 3 + tx) :=
    Nat.mul_le_mul_left _ (by omega)
  omega

end SplitFibre

end Curves
