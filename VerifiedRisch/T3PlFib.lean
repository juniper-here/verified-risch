import RischTragerBronstein.Torsion.PlaceAssemble
import RischTragerBronstein.Torsion.PlaceLocal3
import RischTragerBronstein.Torsion.RootCheckComplete

/-!
# T3b (1): the split fibre of a branch certificate

A branch certificate `c` at `a` passing `certCheck` gives a split fibre `Φ` over the base field
itself (`exists_fibre_of_cert`): the roots `yₖ ∈ F⟦T⟧` of `G(a + Tᴺ, Y)`, congruent to the
approximations modulo `T^prec`. Along each root, `∂_Y G` has the order `dAt` computed from the
approximation (`dser_coeff`), and:

* `sep_le_dAt`: two roots differ at a coefficient of index at most that order (`yₖ − yₗ` divides
  `∂_Y G(yₖ)`);
* `rootCheck_place`: a truncation of a place series, with the precision chosen from a bound `D` on
  the orders, passes the root check of the place.
-/

open Polynomial HahnSeries

namespace Curves

open CPoly Sup LaurentSeries Differential

variable {F : Type*} [Field F] [DecidableEq F]

/-- The order of `∂_Y G(a + Tᴺ, Y)` along an approximate root (computed modulo `T^prec`). -/
def dAt (Fc : BPoly F) (a : F) (N prec : ℕ) (y : CPoly F) : ℕ :=
  ordC (bivEvalT (derivYB Fc) (shiftC a N) y prec)

lemma dAt_eq {Fc : BPoly F} {a : F} {N prec : ℕ} {y : CPoly F}
    (h : rootCheck Fc a N prec y = true) :
    dAt Fc a N prec y = ordC (bivEval (derivYB Fc) (shiftC a N) y) := by
  obtain ⟨h1, h2, -⟩ := rootCheck_facts h
  set D := bivEval (derivYB Fc) (shiftC a N) y
  have hag : ∀ i < prec, D.getD i 0 = (bivEvalT (derivYB Fc) (shiftC a N) y prec).getD i 0 :=
    getD_eq_of_X_pow_dvd (bivEvalT_dvd _ _ _ _)
  refine ordC_eq_of (fun i hi ↦ ?_) ?_
  · rw [← hag i (by omega)]; exact getD_lt_ordC D i hi
  · rw [← hag _ h1]; exact getD_ordC D h2

lemma dAt_lt {Fc : BPoly F} {a : F} {N prec : ℕ} {y : CPoly F}
    (h : rootCheck Fc a N prec y = true) : dAt Fc a N prec y < prec := by
  rw [dAt_eq h]; exact (rootCheck_facts h).1

/-- The curve over `F` as a curve over `F` through the identity. -/
noncomputable abbrev Gid (Fc : BPoly F) : F[X][X] := (toB Fc).map (mapRingHom (RingHom.id F))

lemma coeff_eq_of_dvd {A : PowerSeries F} {y : CPoly F} {p : ℕ}
    (h : (PowerSeries.X : PowerSeries F) ^ p ∣ A - thetaT (RingHom.id F) (toPoly y)) {i : ℕ}
    (hi : i < p) : PowerSeries.coeff i A = y.getD i 0 := by
  obtain ⟨r, hr⟩ := h
  have := congrArg (PowerSeries.coeff i) hr
  rw [map_sub, PowerSeries.coeff_X_pow_mul', ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)),
    coeff_thetaT, sub_eq_zero] at this
  exact this

/-- **The split fibre of a certificate**, over the base field. -/
theorem exists_fibre_of_cert {Fc : BPoly F} {n : ℕ} (hmon : (toB Fc).Monic)
    (hn : (toB Fc).natDegree = n) (a : F) (c : BranchCert F) (h : certCheck Fc n a c = true) :
    ∃ Φ : SplitFibre (C := F) (K := F) (Gid Fc) n, Φ.a = a ∧ Φ.N = c.N ∧
      ∀ k : Fin n, (PowerSeries.X : PowerSeries F) ^ c.prec ∣
        Φ.y k - thetaT (RingHom.id F) (toPoly (c.ys.getD k [])) := by
  obtain ⟨y, hy, hinj, hs⟩ :=
    certCheck_spec (C := F) (K := F) Fc n hmon hn a c h (RingHom.id F)
  have hN : 0 < c.N := by
    simp only [certCheck, Bool.and_eq_true, decide_eq_true_eq] at h; exact h.1.1.1
  refine ⟨⟨a, c.N, hN, y, hinj, ?_⟩, rfl, rfl, ?_⟩
  · simpa [Gid] using hs
  · simpa using hy

namespace SplitFibre

variable {Fc : BPoly F} {n : ℕ} (Φ : SplitFibre (C := F) (K := F) (Gid Fc) n)

/-- `∂_Y G(a + Tᴺ, Y)` along the root `k`. -/
noncomputable def dser (k : Fin n) : PowerSeries F :=
  (derivative (repEq (RingHom.id F) Fc Φ.a Φ.N)).eval (Φ.y k)

omit [DecidableEq F] in
lemma ofPS_eval (Q : (PowerSeries F)[X]) (ρ : PowerSeries F) :
    ofPowerSeries ℤ F (Q.eval ρ) = (Q.map (ofPowerSeries ℤ F)).eval (ofPowerSeries ℤ F ρ) := by
  rw [eval_map, eval₂_at_apply]

lemma ofPS_dser (k : Fin n) : ofPowerSeries ℤ F (Φ.dser k) =
    (derivative ((Gid Fc).map (branchSub Φ.N Φ.a))).eval
      (ofPowerSeries ℤ F (Φ.y k)) := by
  rw [dser, ofPS_eval, ← Polynomial.derivative_map, repEq_map_ofPS]
  rfl

/-- `∂_Y G(yₖ) = ∏_{l ≠ k} (yₖ − yₗ)`. -/
lemma dser_eq_prod (k : Fin n) :
    Φ.dser k = ∏ l ∈ Finset.univ.erase k, (Φ.y k - Φ.y l) := by
  classical
  apply HahnSeries.ofPowerSeries_injective (Γ := ℤ)
  rw [ofPS_dser, Φ.split, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
  simp only [Polynomial.derivative_mul, derivative_X, derivative_C, sub_zero,
    one_mul, eval_add, eval_mul, eval_sub, eval_X, eval_C, sub_self, zero_mul, add_zero, eval_prod,
    map_prod, map_sub]

lemma sub_dvd_dser {k l : Fin n} (hkl : k ≠ l) : Φ.y k - Φ.y l ∣ Φ.dser k := by
  rw [dser_eq_prod]
  exact Finset.dvd_prod_of_mem _ (Finset.mem_erase.mpr ⟨hkl.symm, Finset.mem_univ l⟩)

variable {Φ}

/-- **The order of `∂_Y G` along a root** is the computed one. -/
lemma dser_coeff {k : Fin n} {prec : ℕ} {y : CPoly F}
    (hy : (PowerSeries.X : PowerSeries F) ^ prec ∣ Φ.y k - thetaT (RingHom.id F) (toPoly y))
    (hc : rootCheck Fc Φ.a Φ.N prec y = true) :
    (∀ i < dAt Fc Φ.a Φ.N prec y, PowerSeries.coeff i (Φ.dser k) = 0) ∧
      PowerSeries.coeff (dAt Fc Φ.a Φ.N prec y) (Φ.dser k) ≠ 0 := by
  rw [dAt_eq hc]
  obtain ⟨h1, h2, -⟩ := rootCheck_facts hc
  set D := bivEval (derivYB Fc) (shiftC Φ.a Φ.N) y
  have hdv : (PowerSeries.X : PowerSeries F) ^ prec ∣
      Φ.dser k - thetaT (RingHom.id F) (toPoly D) := by
    rw [← repEq_deriv]
    exact hy.trans (sub_dvd_eval_sub _ _ _)
  refine ⟨fun i hi ↦ ?_, ?_⟩
  · rw [coeff_eq_of_dvd hdv (by omega)]; exact getD_lt_ordC D i hi
  · rw [coeff_eq_of_dvd hdv h1]; exact getD_ordC D h2

/-- **Two roots differ below the order of `∂_Y G`.** -/
lemma sep_le_dAt {k l : Fin n} (hkl : k ≠ l) {prec : ℕ} {y : CPoly F}
    (hy : (PowerSeries.X : PowerSeries F) ^ prec ∣ Φ.y k - thetaT (RingHom.id F) (toPoly y))
    (hc : rootCheck Fc Φ.a Φ.N prec y = true) :
    ∃ i ≤ dAt Fc Φ.a Φ.N prec y, PowerSeries.coeff i (Φ.y k) ≠ PowerSeries.coeff i (Φ.y l) := by
  by_contra hne
  push Not at hne
  have hX : (PowerSeries.X : PowerSeries F) ^ (dAt Fc Φ.a Φ.N prec y + 1) ∣ Φ.dser k := by
    refine dvd_trans (PowerSeries.X_pow_dvd_iff.mpr fun i hi ↦ ?_) (Φ.sub_dvd_dser hkl)
    rw [map_sub, hne i (by omega), sub_self]
  exact (dser_coeff hy hc).2 (PowerSeries.X_pow_dvd_iff.mp hX _ (by omega))

variable (Φ) {ζ : F} (hζ : IsPrimitiveRoot ζ Φ.N)
include hζ

/-- `∂_Y G(a + Tᵉ, Y)` along the place series of `k` (`e` its period). -/
noncomputable def dplace (k : Fin n) : PowerSeries F :=
  (derivative (repEq (RingHom.id F) Fc Φ.a (Φ.period hζ k))).eval (Φ.placeSer hζ k)

lemma dser_eq_conjPS (k : Fin n) : Φ.dser k = conjPS 1 (Φ.sIdx hζ k) (Φ.dplace hζ k) := by
  have hs := Φ.sIdx_pos hζ k
  apply HahnSeries.ofPowerSeries_injective (Γ := ℤ)
  rw [ofPS_dser, ofPS_conjPS 1 one_ne_zero _ hs, rot_one, dplace, ofPS_eval,
    ← Polynomial.derivative_map, repEq_map_ofPS, ← eval₂_at_apply, ← eval_map,
    ← Polynomial.derivative_map]
  conv_rhs => rw [Polynomial.map_map, lsub_comp_branchSub]
  rw [← Φ.ofPS_y_eq_lsub hζ k, mul_comm, Φ.sIdx_mul hζ k]
  rfl

lemma placeSer_repEq (k : Fin n) :
    (repEq (RingHom.id F) Fc Φ.a (Φ.period hζ k)).eval (Φ.placeSer hζ k) = 0 := by
  apply HahnSeries.ofPowerSeries_injective (Γ := ℤ)
  rw [ofPS_eval, repEq_map_ofPS, map_zero]
  exact Φ.placeSer_root hζ k

variable {Φ hζ}

/-- The order of `∂_Y G` along a place series is the order along the root, divided by `N/e`. -/
lemma dplace_coeff {k : Fin n} {d : ℕ} (h0 : ∀ i < d, PowerSeries.coeff i (Φ.dser k) = 0)
    (h1 : PowerSeries.coeff d (Φ.dser k) ≠ 0) :
    (∀ i < d / Φ.sIdx hζ k, PowerSeries.coeff i (Φ.dplace hζ k) = 0) ∧
      PowerSeries.coeff (d / Φ.sIdx hζ k) (Φ.dplace hζ k) ≠ 0 := by
  have hs := Φ.sIdx_pos hζ k
  simp only [Φ.dser_eq_conjPS hζ, coeff_conjPS] at h0 h1
  split_ifs at h1 with hd
  · refine ⟨fun i hi ↦ ?_, by simpa using h1⟩
    have := h0 (Φ.sIdx hζ k * i) (by
      obtain ⟨q, rfl⟩ := hd; rw [Nat.mul_div_cancel_left _ hs] at hi; nlinarith)
    simpa only [dvd_mul_right, ↓reduceIte, Nat.mul_div_cancel_left _ hs, one_pow,
      one_mul] using this
  · exact absurd rfl h1

/-- **The root check of a place**: a truncation `yF` of the place series of `k` to length `m`,
checked at precision `pp`, passes when the order `d` of `∂_Y G` along the root is at most `D`,
`D < pp` and `D + pp ≤ m`. -/
theorem rootCheck_place {k : Fin n} {d : ℕ} (h0 : ∀ i < d, PowerSeries.coeff i (Φ.dser k) = 0)
    (h1 : PowerSeries.coeff d (Φ.dser k) ≠ 0) {D pp m : ℕ} (hdD : d ≤ D) (hDpp : D < pp)
    (hpm : D + pp ≤ m) {yF : CPoly F}
    (hy : (PowerSeries.X : PowerSeries F) ^ m ∣
      Φ.placeSer hζ k - thetaT (RingHom.id F) (toPoly yF)) :
    rootCheck Fc Φ.a (Φ.period hζ k) pp yF = true := by
  obtain ⟨h0', h1'⟩ := dplace_coeff h0 h1
  have hle : d / Φ.sIdx hζ k ≤ D := (Nat.div_le_self _ _).trans hdD
  exact rootCheck_of_root (RingHom.id F) (Φ.placeSer hζ k) (Φ.placeSer_repEq hζ k) _ h0' h1'
    (by omega) (dvd_trans (pow_dvd_pow _ (by omega)) hy)

end SplitFibre

end Curves
