import VerifiedRisch.R2CoverEnum
import VerifiedRisch.R2CoverInfLat
import VerifiedRisch.R2InfCoord
import VerifiedRisch.SeidFin

/-!
# Lattice codes at infinity from ideal codes over `K[1/t]`

The places at infinity are the primes over `z = 1/t` of the integral closure `B∞` of `K[z]` in
`L` (`AtInf L`), so ideal codes over the basis of `B∞` (`intBasisT` of the curve at infinity) code
divisors at infinity, as `DivCode` does at the finite places.

* **`infBound_coord_iff`**: if the basis of `oJ` is free and spans `jInf r`, then `Σ cⱼ vInf oJ j`
  has order `≥ r` at the places over infinity exactly when every `cⱼ` has no pole at infinity:
  `oJ` is a lattice code of `r` at infinity (`relFun_spec`'s `hJv`);
* **`jInf_of_divCode`**: an ideal code `J` over `B∞` of the divisor `rInf r` gives such an `oJ`,
  `idLat oB J`.
-/

open Polynomial Differential IsDedekindDomain WithZero

set_option linter.unusedSectionVars false

namespace VerifiedRisch.R2

open GPoly Ech Round2

variable {α K : Type*} [Field K] [CharZero K] [Differential K] {O : COps α} {M : CField α K O}
variable {L : Type*} [Field L] [CharZero L] [Differential L] [Algebra K[X] L] [FaithfulSMul K[X] L]
  [NoZeroSMulDivisors K[X] L] [Algebra K L] [IsScalarTower K K[X] L] [DifferentialAlgebra K L]
  [IsDedekindDomain (integralClosure K[X] L)] [IsFractionRing (integralClosure K[X] L) L]
  [IsDedekindDomain (integralClosure K[X] (AtInf L))]
  [IsFractionRing (integralClosure K[X] (AtInf L)) (AtInf L)]
  [Module.Finite K[X] (integralClosure K[X] (AtInf L))] {θ : L} {k : ℕ} {fs : Row α}

local notation "BI" => integralClosure K[X] (AtInf L)

/-! ### Places over `z = 0` -/

/-- `AtZ v` is `X ∈ v`. -/
lemma atZ_iff (v : HeightOneSpectrum BI) : AtZ v ↔ algebraMap K[X] BI X ∈ v.asIdeal := by
  refine ⟨fun h ↦ (h X).2 dvd_rfl, fun h q ↦ ⟨fun hq ↦ ?_, ?_⟩⟩
  · by_contra hXq
    obtain ⟨a, b, hab⟩ := (irreducible_X.coprime_iff_not_dvd).2 hXq
    have : algebraMap K[X] BI 1 ∈ v.asIdeal := by
      rw [← hab, map_add, map_mul, map_mul]
      exact v.asIdeal.add_mem (v.asIdeal.mul_mem_left _ h) (v.asIdeal.mul_mem_left _ hq)
    exact v.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 (by simpa using this))
  · rintro ⟨q', rfl⟩
    rw [map_mul]; exact v.asIdeal.mul_mem_right _ h

/-! ### Lattice codes at infinity -/

variable (F : Type*) [Field F] [Algebra K[X] F] [IsFractionRing K[X] F] [Algebra F L]
  [IsScalarTower K[X] F L]

/-- **A free basis of `jInf r` is a lattice code of `r` at infinity.** -/
theorem infBound_coord_iff {e : K[X]} (r : Plc K L e → ℤ) (oJ : Ord α)
    (hli : LinearIndependent K[X] fun i : Fin (k + 1) ↦ wv M (etaInf K θ (mC (k + 1) fs)) k oJ i)
    (hspan : ∀ y, y ∈ jInf r ↔ y ∈ ordOf M (etaInf K θ (mC (k + 1) fs)) k oJ) (c : Fin (k + 1) → F) :
    InfBound r (∑ j, algebraMap F L (c j) * vInf (M := M) (θ := θ) (k := k) (fs := fs) oJ j) ↔
      ∀ j, c j ∈ infRing K F := by
  have : NzUnit K L := nzUnit_field
  set w : Fin (k + 1) → AtInf L := fun i ↦ wv M (etaInf K θ (mC (k + 1) fs)) k oJ i with hw
  have hvw : ∀ j : Fin (k + 1), vInf (M := M) (θ := θ) (k := k) (fs := fs) oJ j = ofInf (w j) := fun j ↦ rfl
  have hliF := (LinearIndependent.iff_fractionRing K[X] (AtInf F)).1 hli
  constructor
  · intro h
    obtain ⟨s, hs, hmem⟩ := (infBound_iff_jInf r _).1 h
    rw [hspan, ordOf, Submodule.mem_span_range_iff_exists_fun] at hmem
    obtain ⟨a, ha⟩ := hmem
    have hL : ∑ j, toInf (zMap K F s * c j - zMap K F (a j)) • w j = 0 := by
      have h1 : ∀ j, toInf (zMap K F s * c j - zMap K F (a j)) • w j =
          toInf (zMap K L s * (algebraMap F L (c j) * ofInf (w j))) - a j • w j := fun j ↦ by
        rw [smul_atInf, Algebra.smul_def, algebraMap_atInf_tower, ofInf_toInf, map_sub, map_mul,
          zMap_tower, zMap_tower]
        change (zMap K L s * algebraMap F L (c j) - zMap K L (a j)) * ofInf (w j) =
          zMap K L s * (algebraMap F L (c j) * ofInf (w j)) - zMap K L (a j) * ofInf (w j)
        ring
      rw [Finset.sum_congr rfl fun j _ ↦ h1 j, Finset.sum_sub_distrib, ha, sub_eq_zero]
      change ∑ j, zMap K L s * (algebraMap F L (c j) * ofInf (w j)) =
        zMap K L s * ∑ j, algebraMap F L (c j) * ofInf (w j)
      rw [Finset.mul_sum]
    intro j
    have h0 := Fintype.linearIndependent_iff.1 hliF _ hL j
    refine ⟨a j, s, hs, ?_⟩
    have h0' : zMap K F s * c j - zMap K F (a j) = 0 := h0
    rw [mul_comm]; exact sub_eq_zero.1 h0'
  · intro h
    choose a b hb hab using h
    set s : K[X] := ∏ j, b j with hs
    have hs0 : s.coeff 0 ≠ 0 := by
      rw [hs, coeff_zero_prod]; exact Finset.prod_ne_zero_iff.2 fun j _ ↦ hb j
    refine (infBound_iff_jInf r _).2 ⟨s, hs0, (hspan _).2 ?_⟩
    have key : ∀ j, zMap K F s * c j = zMap K F (a j * ∏ l ∈ Finset.univ.erase j, b l) := fun j ↦ by
      rw [hs, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j), map_mul, map_mul, ← hab j]
      ring
    have heq : toInf (zMap K L s * ∑ j, algebraMap F L (c j) *
        vInf (M := M) (θ := θ) (k := k) (fs := fs) oJ j) =
        ∑ j, (a j * ∏ l ∈ Finset.univ.erase j, b l) • w j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [smul_atInf]
      change zMap K L s * (algebraMap F L (c j) * ofInf (w j)) =
        zMap K L (a j * ∏ l ∈ Finset.univ.erase j, b l) * ofInf (w j)
      rw [← zMap_tower (F := F) s, ← zMap_tower (F := F) (a j * _), ← key j, map_mul]
      ring
    rw [heq, ordOf]
    exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

end VerifiedRisch.R2
