import VerifiedRisch.T3PlBound
import RischTragerBronstein.Torsion.PlaceRes1
import RischTragerBronstein.Torsion.UnramPrime
import RischTragerBronstein.Torsion.RamStep
import RischTragerBronstein.Torsion.PrincTest

/-!
# T3b (7): residues along the computed roots

For a fibre `Φ` that fits the branch certificate `c` (over `F`, `ψ = id`), mapped into the
constants `C` of a curve `S` by `ψ₀ : F →+* C`:

* `Fits.approx_dvd`: the approximations of `locOf tx Γf` agree with the roots up to the test
  precision `D + 1 + tx`;
* `split_map`: the mapped roots split `S.F` above `x = ψ₀ a`;
* **`Fits.resFin_eq`**: RTB's computed residue `resFin` along the approximation of a root is the
  residue of `f dx` along the mapped root (`resFin_sem`), given the precision side conditions;
* **`Fits.resFin_rep`**: it only depends on the place of the root.
-/

open Polynomial HahnSeries

namespace Curves

open CPoly Sup LaurentSeries Differential

namespace SplitFibre

variable {F : Type*} [Field F] [DecidableEq F] {Fc : BPoly F} {n : ℕ}
variable {Φ : SplitFibre (C := F) (K := F) (Gid Fc) n} {c : BranchCert F} (hF : Φ.Fits c)
  {ζ : F} (hζ : IsPrimitiveRoot ζ Φ.N) (tx : ℕ) (Γf : ℕ → ℕ)

local notation "L" => PlComp.locOf Fc n Φ.a c ζ tx Γf
local notation "D" => PlComp.dmax Fc n Φ.a c

include hF hζ in
/-- The approximations agree with the roots, mapped by any `ψ₀`, up to the test precision. -/
lemma Fits.approx_dvd {K : Type*} [Field K] (ψ₀ : F →+* K)
    (hM : c.N * (2 * D + 3 + tx) ≤ c.prec) (k : Fin n) :
    (PowerSeries.X : PowerSeries K) ^ (L).tp ∣ PowerSeries.map ψ₀ (Φ.y k) -
      thetaT ψ₀ (toPoly (conjC ((L).ζ k) ((L).s k) ((L).y ((L).idx k)))) := by
  refine PowerSeries.X_pow_dvd_iff.mpr fun i hi ↦ ?_
  have hi' : i ≤ D + tx := by change i < D + 1 + tx at hi; omega
  rw [map_sub, coeff_thetaT, PowerSeries.coeff_map, hF.approx_getD hζ tx Γf hM k k.2 hi',
    sub_self]

omit [DecidableEq F] in
/-- The mapped roots split the curve above `x = ψ₀ a`. -/
lemma split_map {C : Type*} [Field C] (ψ₀ : F →+* C) :
    ((toB Fc).map (mapRingHom ψ₀)).map (branchSub (C := C) (K := C) Φ.N (ψ₀ Φ.a)) =
      ∏ k, (X - Polynomial.C (ofPowerSeries ℤ C (PowerSeries.map ψ₀ (Φ.y k)))) := by
  have h := congrArg (Polynomial.map (lmap ψ₀)) Φ.split
  rw [Polynomial.map_map, Polynomial.map_prod] at h
  simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, lmap_ofPS] at h
  rw [← h]
  change _ = ((toB Fc).map (mapRingHom (RingHom.id F))).map _
  rw [Polynomial.mapRingHom_id, Polynomial.map_id, Polynomial.map_map]
  congr 1
  refine RingHom.ext fun P ↦ ?_
  simp only [RingHom.comp_apply, Polynomial.coe_mapRingHom]
  exact (lmap_branchSub' ψ₀ Φ.N Φ.a P).symm

omit [DecidableEq F] in
lemma root_map {C : Type*} [Field C] (ψ₀ : F →+* C) (k : Fin n) :
    (((toB Fc).map (mapRingHom ψ₀)).map (branchSub (C := C) (K := C) Φ.N (ψ₀ Φ.a))).eval
      (ofPowerSeries ℤ C (PowerSeries.map ψ₀ (Φ.y k))) = 0 := by
  rw [split_map, eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp)

section Res

variable [CharZero F] {C E : Type*} [Field C] [CharZero C] [Field E] [CharZero E] [Algebra C E]
  (S : CurveData C E) (P : CurveProb F) {ψ₀ : F →+* C}
  (hSF : S.F = (toB P.Fc).map (mapRingHom ψ₀)) (hFc : Fc = P.Fc)

omit [CharZero F] [CharZero C] [CharZero E] in
include hF hSF hFc in
/-- The mapped roots are roots of the curve above `x = ψ₀ a`, at level `c.N`. -/
lemma Fits.root_S (k : Fin n) :
    (S.F.map (branchSub (C := C) (K := C) c.N (ψ₀ Φ.a))).eval
      (ofPowerSeries ℤ C (PowerSeries.map ψ₀ (Φ.y k))) = 0 := by
  rw [hSF, ← hFc, ← hF.N]; exact root_map ψ₀ k

include hF hζ hSF hFc in
/-- **The computed residue along a root is the residue along the mapped root.** -/
theorem Fits.resFin_eq (hV : P.ValidFacts) (hM : c.N * (2 * D + 3 + tx) ≤ c.prec)
    (hμ : P.mufFin Φ.a c.N < (L).tp + c.N) (hQ : P.mufFin Φ.a c.N < (P.QfFin Φ.a c.N).length)
    (hN : 0 < c.N) (k : Fin n) :
    ψ₀ (P.resFin Φ.a ⟨c.N, [], (L).tp⟩ (conjC ((L).ζ k) ((L).s k) ((L).y ((L).idx k)))) =
      S.resAlong c.N hN (ψ₀ Φ.a) (PowerSeries.map ψ₀ (Φ.y k)) (hF.root_S S P hSF hFc k)
        (S.fE P ψ₀) := by
  have hY : (S.F.map (branchSub (C := C) (K := C) c.N (algebraMap C C (ψ₀ Φ.a)))).eval
      (ofPowerSeries ℤ C (PowerSeries.map ψ₀ (Φ.y k))) = 0 := by
    rw [Algebra.algebraMap_self, RingHom.id_apply]; exact hF.root_S S P hSF hFc k
  have h := S.resFin_sem (K := C) P ψ₀ hSF Φ.a ⟨c.N, [], (L).tp⟩ hN _ hY _
    (by rw [Algebra.algebraMap_self, RingHom.id_comp]; exact hF.approx_dvd hζ tx Γf ψ₀ hM k)
    hμ hQ (S.fE P ψ₀) (S.fE_spec P ψ₀ hV)
  rw [S.resAlong_a c.N hN (ψ₀ Φ.a) (algebraMap C C (ψ₀ Φ.a)) (by simp) _ _ hY, CurveData.resAlong,
    h]
  rfl

include hF hζ hSF hFc in
/-- **The computed residue only depends on the place of the root.** -/
theorem Fits.resFin_rep (hV : P.ValidFacts) (hM : c.N * (2 * D + 3 + tx) ≤ c.prec)
    (hμ : P.mufFin Φ.a c.N < (L).tp + c.N) (hQ : P.mufFin Φ.a c.N < (P.QfFin Φ.a c.N).length)
    (k : Fin n) :
    P.resFin Φ.a ⟨c.N, [], (L).tp⟩ (conjC ((L).ζ k) ((L).s k) ((L).y ((L).idx k))) =
      P.resFin Φ.a ⟨c.N, [], (L).tp⟩ (conjC ((L).ζ (Φ.rep hζ k)) ((L).s (Φ.rep hζ k))
        ((L).y ((L).idx (Φ.rep hζ k)))) := by
  have hN : 0 < c.N := hF.N ▸ Φ.hN
  apply ψ₀.injective
  rw [hF.resFin_eq hζ tx Γf S P hSF hFc hV hM hμ hQ hN k,
    hF.resFin_eq hζ tx Γf S P hSF hFc hV hM hμ hQ hN (Φ.rep hζ k)]
  obtain ⟨i, hi⟩ := Φ.rep_mem hζ k
  have h := Φ.conjPerm_iterate hζ i (Φ.rep hζ k)
  rw [hi] at h
  have h' := congrArg (lmap ψ₀) h
  rw [lmap_rot, lmap_ofPS, lmap_ofPS] at h'
  refine S.resAlong_rot c.N hN (ψ₀ Φ.a) _ _ ?_ _ _ h' _ _ _
  rw [← map_pow, ← pow_mul, mul_comm, pow_mul, ← hF.N, hζ.pow_eq_one, one_pow, map_one]

end Res

end SplitFibre

end Curves
