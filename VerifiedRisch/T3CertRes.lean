import RischTragerBronstein.Torsion.RamRes
import VerifiedRisch.R2ResAlong

/-!
# Residues along the certified roots of a place certificate (N7b, step 4)

For a curve problem `P` over `F`, read in a curve `S` over `C` by `ψ : F →+* C`, and a place
certificate `Pc` (with RTB's `Facts`):

* **`res_rCC`**: the residue of `f dx` along the certified root `rCC ψ T.Fc Pc j k` (parameter
  `x = α_j + T^{N_j}`) is the residue `resFin` that RTB's computation finds along the certificate's
  approximation `apx j k` (the first half of RTB's `lam_res_ΓP`, without the coordinate);
* **`coeff_rCC`**: when `f = G / D(x)` with `D` simple at `α_j` and `G` without pole there, the value
  of `G` along that root is `ψ(resFin) / N · D′(α_j)` (`res_div_simple`).

So the residue values of `G / D′` along the certified branches are read off computed elements of
`F`; this is how `logPart`'s residue ideals meet the certificate's divisor.
-/

open Polynomial HahnSeries IntermediateField

namespace Curves

open CPoly Sup Differential LaurentSeries

set_option linter.unusedSectionVars false

variable {F : Type*} [Field F] [DecidableEq F] [CharZero F]
variable {C L K : Type*} [Field C] [CharZero C] [Field L] [CharZero L] [Algebra C L] [Field K]
  [CharZero K] [Algebra C K]

namespace CurveData

variable (S : CurveData C L) (P : CurveProb F) (ψ : F →+* C)
  (hSF : S.F = (toB P.Fc).map (mapRingHom ψ)) (hV : P.ValidFacts)

include hSF hV in
/-- **The residue along a certified root is the computed residue.** -/
theorem res_rCC {T : GlobalCert F} (hTn : T.n = P.n) {Pc : PlaceCert F}
    (hPc : Pc.Facts T.Fc T.n) (j : ℕ) (hj : j < Pc.fib.length) (k : Fin S.F.natDegree)
    (hμf : P.mufFin (Pc.fα j) (Pc.fN j) < Pc.tp.getD j 0 + Pc.fN j)
    (hQfl : P.mufFin (Pc.fα j) (Pc.fN j) < (P.QfFin (Pc.fα j) (Pc.fN j)).length)
    (r : LaurentSeries K) (hr : r = lmap (algebraMap C K) (rCC ψ T.Fc Pc j k))
    (hY : (S.F.map (branchSub (Pc.fN j) (algebraMap C K (ψ (Pc.fα j))))).eval r = 0)
    (hN : 0 < Pc.fN j) :
    LaurentSeries.res (S.embG (branchSub (Pc.fN j) (algebraMap C K (ψ (Pc.fα j))))
      (branchSub_injective _ hN _) r hY (S.fE P ψ) *
        LaurentSeries.derivation (HahnSeries.C (algebraMap C K (ψ (Pc.fα j))) +
          single ((Pc.fN j : ℕ) : ℤ) (1 : K))) =
      algebraMap C K (ψ (P.resFin (Pc.fα j) (Pc.fc j) (Pc.apx j k))) := by
  classical
  have hf := S.fE_spec P ψ hV
  have hnS : S.F.natDegree = T.n := by rw [S.natDegree_F_eq P ψ hSF hV, hTn]
  set g : F →+* K := (algebraMap C K).comp ψ with hg
  obtain ⟨-, hrt⟩ := hPc.rt j hj
  obtain ⟨hπ, -, hs, -, -, htp⟩ := hrt k (by rw [← hnS]; exact k.2)
  set Y : PowerSeries K := PowerSeries.map g
    (conjPS (Pc.rζ j k) (Pc.rs j k) (repK T.Fc Pc (Pc.rπ j k))) with hYdef
  have e : r = ofPowerSeries ℤ K Y := by
    rw [hr, rCC, rCK, lmap_ofPS, lmap_ofPS, hYdef, hg, PowerSeries.map_comp]
    rfl
  subst e
  have hy : (PowerSeries.X : PowerSeries K) ^ (Pc.fc j).prec ∣
      Y - thetaT ((algebraMap C K).comp ψ) (toPoly (Pc.apx j k)) := by
    obtain ⟨-, hd⟩ := repK_spec T.Fc Pc (Pc.rπ j k) (hPc.pl _ hπ).2.2
    have hd' := map_dvd (PowerSeries.map g) hd
    rw [map_pow, PowerSeries.map_X, map_sub, thetaT_apply, map_coe_poly, Polynomial.map_map,
      RingHom.comp_id, ← thetaT_apply] at hd'
    rw [hYdef, map_conjPS]
    exact conj_approx g (Pc.rζ j k) hs _ _ hd' htp
  have hres := S.resFin_sem P ψ hSF (Pc.fα j) (Pc.fc j) hN Y hY (Pc.apx j k) hy hμf hQfl _ hf
  exact hres

include hSF hV in
/-- **The value of `G` along a certified root**, when `f = G / D(x)` with `D` simple at `α_j`:
`G(β) = ψ(resFin) / N · D′(α_j)`. -/
theorem coeff_rCC {T : GlobalCert F} (hTn : T.n = P.n) {Pc : PlaceCert F}
    (hPc : Pc.Facts T.Fc T.n) (j : ℕ) (hj : j < Pc.fib.length) (k : Fin S.F.natDegree)
    (hμf : P.mufFin (Pc.fα j) (Pc.fN j) < Pc.tp.getD j 0 + Pc.fN j)
    (hQfl : P.mufFin (Pc.fα j) (Pc.fN j) < (P.QfFin (Pc.fα j) (Pc.fN j)).length)
    (r : LaurentSeries K) (hr : r = lmap (algebraMap C K) (rCC ψ T.Fc Pc j k))
    (hY : (S.F.map (branchSub (Pc.fN j) (algebraMap C K (ψ (Pc.fα j))))).eval r = 0)
    (hN : 0 < Pc.fN j) (G : C⟮S.x⟯⟮S.y⟯) (D : C[X])
    (hfE : S.fE P ψ = G * (⟨aeval S.x D, S.aeval_mem D⟩ : C⟮S.x⟯⟮S.y⟯)⁻¹)
    (hG : 0 ≤ (S.embG (branchSub (Pc.fN j) (algebraMap C K (ψ (Pc.fα j))))
      (branchSub_injective _ hN _) r hY G).order)
    (hDa : (D.map (algebraMap C K)).eval (algebraMap C K (ψ (Pc.fα j))) = 0)
    (hD' : ((derivative D).map (algebraMap C K)).eval (algebraMap C K (ψ (Pc.fα j))) ≠ 0) :
    (S.embG (branchSub (Pc.fN j) (algebraMap C K (ψ (Pc.fα j))))
      (branchSub_injective _ hN _) r hY G).coeff 0 =
      algebraMap C K (ψ (P.resFin (Pc.fα j) (Pc.fc j) (Pc.apx j k))) / (Pc.fN j : K) *
        ((derivative D).map (algebraMap C K)).eval (algebraMap C K (ψ (Pc.fα j))) := by
  have h1 := S.res_rCC P ψ hSF hV hTn hPc j hj k hμf hQfl r hr hY hN
  rw [hfE, map_mul, map_inv₀, S.embG_polyX] at h1
  rw [res_div_simple (C := C) (K := K) (Pc.fN j) hN _ D hDa hD' _ hG] at h1
  have hN' : (Pc.fN j : K) ≠ 0 := by exact_mod_cast hN.ne'
  rw [← h1]
  field_simp

include hSF hV in
/-- **No computed residue where `D` does not vanish**, when `f = G / D(x)`. -/
theorem resFin_eq_zero {T : GlobalCert F} (hTn : T.n = P.n) {Pc : PlaceCert F}
    (hPc : Pc.Facts T.Fc T.n) (j : ℕ) (hj : j < Pc.fib.length) (k : Fin S.F.natDegree)
    (hμf : P.mufFin (Pc.fα j) (Pc.fN j) < Pc.tp.getD j 0 + Pc.fN j)
    (hQfl : P.mufFin (Pc.fα j) (Pc.fN j) < (P.QfFin (Pc.fα j) (Pc.fN j)).length)
    (r : LaurentSeries K) (hr : r = lmap (algebraMap C K) (rCC ψ T.Fc Pc j k))
    (hY : (S.F.map (branchSub (Pc.fN j) (algebraMap C K (ψ (Pc.fα j))))).eval r = 0)
    (hN : 0 < Pc.fN j) (G : C⟮S.x⟯⟮S.y⟯) (D : C[X])
    (hfE : S.fE P ψ = G * (⟨aeval S.x D, S.aeval_mem D⟩ : C⟮S.x⟯⟮S.y⟯)⁻¹)
    (hG : 0 ≤ (S.embG (branchSub (Pc.fN j) (algebraMap C K (ψ (Pc.fα j))))
      (branchSub_injective _ hN _) r hY G).order)
    (hDa : (D.map (algebraMap C K)).eval (algebraMap C K (ψ (Pc.fα j))) ≠ 0) :
    P.resFin (Pc.fα j) (Pc.fc j) (Pc.apx j k) = 0 := by
  have h1 := S.res_rCC P ψ hSF hV hTn hPc j hj k hμf hQfl r hr hY hN
  rw [hfE, map_mul, map_inv₀, S.embG_polyX] at h1
  rw [res_div_regular (C := C) (K := K) (Pc.fN j) hN _ D hDa _ hG] at h1
  have h2 : algebraMap C K (ψ (P.resFin (Pc.fα j) (Pc.fc j) (Pc.apx j k))) = algebraMap C K (ψ 0) := by
    rw [← h1, map_zero, map_zero]
  exact ψ.injective ((algebraMap C K).injective h2)

end CurveData

section Gam

variable {C L K : Type*} [Field C] [Field L] [Algebra C L] [Field K] [Algebra C K]

/-- **The certificate's multiplicities as a function of the root**: `s_{jk} Γ_{π_{jk}}` at the
certified root `k` above `α_j` (read in `K`), `0` elsewhere. -/
noncomputable def certΓ (S : CurveData C L) (ψ : F →+* C) (Fc : BPoly F) (Pc : PlaceCert F)
    (j : ℕ) (r : LaurentSeries K) : ℕ :=
  open Classical in
  if h : ∃ k : Fin S.F.natDegree, r = lmap (algebraMap C K) (rCC ψ Fc Pc j k) then
    Pc.rs j h.choose * Pc.Γp.getD (Pc.rπ j h.choose) 0 else 0

lemma certΓ_rCC (S : CurveData C L) (ψ : F →+* C) (Fc : BPoly F) (Pc : PlaceCert F) (j : ℕ)
    (hinj : Function.Injective fun k : Fin S.F.natDegree ↦ rCC ψ Fc Pc j k)
    (k : Fin S.F.natDegree) :
    certΓ (K := K) S ψ Fc Pc j (lmap (algebraMap C K) (rCC ψ Fc Pc j k)) =
      Pc.rs j k * Pc.Γp.getD (Pc.rπ j k) 0 := by
  classical
  have h : ∃ k' : Fin S.F.natDegree, lmap (algebraMap C K) (rCC ψ Fc Pc j k) =
      lmap (algebraMap C K) (rCC ψ Fc Pc j k') := ⟨k, rfl⟩
  rw [certΓ, dite_eq_left_of_eq_true (eq_true h)]
  have hk : h.choose = k := hinj (lmap_injective _ h.choose_spec.symm)
  rw [hk]

end Gam

end Curves
