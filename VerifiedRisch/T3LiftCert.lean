import VerifiedRisch.T3LiftStep
import VerifiedRisch.T3PlComp
import VerifiedRisch.PuiseuxAt

/-!
# T3c (3): a branch certificate lifted to any precision

`liftCert Fc n a c L`: the certificate `c` above `a` with each approximate root `y` lifted by
`liftD` (at the order `d = dAt` of `∂_Y G` along `y`) to length `d + L`, at precision `L`.

* **`Fits.lifted`**: a split fibre that fits `c` fits `liftCert Fc n a c L` for `L ≥ c.prec`;
* `Fits.liftCert_getD`: the lifted roots extend the old approximations below `c.prec`;
* `Fits.dAt_lifted`: the orders of `∂_Y G` along the roots are unchanged.
-/

open Polynomial HahnSeries

namespace Curves

open CPoly Sup Puis Differential

variable {F : Type*} [Field F] [DecidableEq F]

/-- **The lifted branch certificate.** -/
def liftCert (Fc : BPoly F) (n : ℕ) (a : F) (c : BranchCert F) (L : ℕ) : BranchCert F :=
  ⟨c.N, (List.range n).map fun k ↦
    liftD (atPt Fc a c.N) (dAt Fc a c.N c.prec (c.ys.getD k []))
      (dAt Fc a c.N c.prec (c.ys.getD k []) + L) (c.ys.getD k []), L⟩

lemma valT_eq_thetaT (y : CPoly F) : valT y = thetaT (RingHom.id F) (toPoly y) := by
  rw [thetaT_apply, Polynomial.map_id]; rfl

lemma HS_atPt (Fc : BPoly F) (a : F) (N : ℕ) :
    HS (atPt Fc a N) = repEq (RingHom.id F) Fc a N := by
  rw [HS, ← map_atPt]
  congr 1
  exact RingHom.ext fun p ↦ by rw [thetaT_apply, Polynomial.map_id]; rfl

lemma liftCert_getD (Fc : BPoly F) (n : ℕ) (a : F) (c : BranchCert F) (L : ℕ) {k : ℕ}
    (hk : k < n) : (liftCert Fc n a c L).ys.getD k [] =
      liftD (atPt Fc a c.N) (dAt Fc a c.N c.prec (c.ys.getD k []))
        (dAt Fc a c.N c.prec (c.ys.getD k []) + L) (c.ys.getD k []) := by
  rw [liftCert, List.getD_eq_getElem _ _ (by simpa using hk), List.getElem_map,
    List.getElem_range]

namespace SplitFibre

variable {Fc : BPoly F} {n : ℕ} {Φ : SplitFibre (C := F) (K := F) (Gid Fc) n} {c : BranchCert F}

lemma y_root (Φ : SplitFibre (C := F) (K := F) (Gid Fc) n) (k : Fin n) :
    (repEq (RingHom.id F) Fc Φ.a Φ.N).eval (Φ.y k) = 0 := by
  apply HahnSeries.ofPowerSeries_injective (Γ := ℤ)
  rw [ofPS_eval, repEq_map_ofPS, map_zero]
  change (((Gid Fc).map (branchSub Φ.N Φ.a))).eval _ = 0
  rw [Φ.split, eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp)

variable (hF : Φ.Fits c)
include hF

/-- The lifted root agrees with the root below `d + L`. -/
lemma Fits.lift_dvd (k : Fin n) {L : ℕ} (hL : c.prec ≤ L) :
    (PowerSeries.X : PowerSeries F) ^ (dAt Fc Φ.a c.N c.prec (c.ys.getD k []) + L) ∣
      valT ((Curves.liftCert Fc n Φ.a c L).ys.getD k []) - Φ.y k := by
  obtain ⟨hd0, hd1⟩ := dser_coeff (hF.dvd k) (hF.rc k)
  have hlt := dAt_lt (hF.rc k)
  rw [liftCert_getD _ _ _ _ _ k.2, ← hF.N]
  refine liftD_spec _ (by omega) ?_ (fun i hi ↦ ?_) ?_ ?_
  · rw [HS_atPt]; exact Φ.y_root k
  · rw [HS_atPt]; exact hd0 i hi
  · rw [HS_atPt]; exact hd1
  · rw [valT_eq_thetaT, ← neg_sub, dvd_neg]
    exact (pow_dvd_pow _ (by omega)).trans (hF.dvd k)

/-- **A fitting fibre fits the lifted certificate.** -/
theorem Fits.lifted {L : ℕ} (hL : c.prec ≤ L) : Φ.Fits (Curves.liftCert Fc n Φ.a c L) := by
  refine ⟨hF.N, fun k ↦ ?_, fun k ↦ ?_⟩
  · have h := hF.lift_dvd k hL
    rw [valT_eq_thetaT, ← neg_sub, dvd_neg] at h
    exact (pow_dvd_pow _ (Nat.le_add_left _ _)).trans h
  · obtain ⟨hd0, hd1⟩ := dser_coeff (hF.dvd k) (hF.rc k)
    have hlt := dAt_lt (hF.rc k)
    have h := hF.lift_dvd k hL
    rw [valT_eq_thetaT, ← neg_sub, dvd_neg, ← hF.N] at h
    exact rootCheck_of_root (RingHom.id F) (Φ.y k) (Φ.y_root k) _ hd0 hd1 (show _ < L by omega) h

/-- The lifted roots extend the old approximations. -/
lemma Fits.liftCert_coeff {L : ℕ} (hL : c.prec ≤ L) (k : Fin n) {i : ℕ} (hi : i < c.prec) :
    ((Curves.liftCert Fc n Φ.a c L).ys.getD k []).getD i 0 = (c.ys.getD k []).getD i 0 := by
  rw [← coeff_eq_of_dvd (hF.dvd k) hi, ← coeff_eq_of_dvd ((hF.lifted hL).dvd k)
    (by show i < L; omega)]

/-- The order of `∂_Y G` along a root does not depend on the approximation. -/
lemma Fits.dAt_lifted {L : ℕ} (hL : c.prec ≤ L) (k : Fin n) :
    dAt Fc Φ.a Φ.N L ((Curves.liftCert Fc n Φ.a c L).ys.getD k []) =
      dAt Fc Φ.a Φ.N c.prec (c.ys.getD k []) := by
  obtain ⟨a0, a1⟩ := dser_coeff (hF.dvd k) (hF.rc k)
  obtain ⟨b0, b1⟩ := dser_coeff ((hF.lifted hL).dvd k) ((hF.lifted hL).rc k)
  refine le_antisymm (not_lt.mp fun h ↦ a1 (b0 _ h)) (not_lt.mp fun h ↦ b1 (a0 _ h))

end SplitFibre

end Curves
