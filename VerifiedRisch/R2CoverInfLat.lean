import VerifiedRisch.R2CoverRiemann

/-!
# Pole bounds at infinity as membership in a lattice over `K[1/t]`

For a vector `r` on the places over `e` and infinity, `jInf r` is the fractional ideal of the
integral closure of `K[z]` (`z = 1/t`) in `L` of the divisor `r` at the places over infinity: the
`y` with `w(y) ≤ exp (−r_w)` at the places `w` over `z` and `w(y) ≤ 1` at the others.

**`infBound_iff_jInf`**: `x` has order `≥ r_P` at every place `P` over infinity exactly when some
`s(z)` with `s(0) ≠ 0` puts it into `jInf r`. This is the form in which a lattice code at infinity
(`InfBound`, `relFun_spec`'s `hJv`) is checked against a basis of `jInf r`: the `s(z)` clears the
poles at the finite places of `K[z]` other than `z = 0`, which do not matter at infinity.
-/

open Polynomial Differential IsDedekindDomain WithZero

set_option linter.unusedSectionVars false

namespace VerifiedRisch.R2

variable {α K : Type*} [Field K] [CharZero K] [Differential K]
variable {L : Type*} [Field L] [CharZero L] [Differential L] [Algebra K[X] L] [FaithfulSMul K[X] L]
  [NoZeroSMulDivisors K[X] L] [Algebra K L] [IsScalarTower K K[X] L] [DifferentialAlgebra K L]
  [IsDedekindDomain (integralClosure K[X] L)] [IsFractionRing (integralClosure K[X] L) L]
  [IsDedekindDomain (integralClosure K[X] (AtInf L))]
  [IsFractionRing (integralClosure K[X] (AtInf L)) (AtInf L)]
  [Module.Finite K[X] (integralClosure K[X] (AtInf L))]

local notation "BI" => integralClosure K[X] (AtInf L)

open scoped Classical in
/-- The exponent of the divisor `r` at a prime `w` of the integral closure of `K[z]`: `r_w` at a
place over `z`, else `0`. -/
noncomputable def rInf {e : K[X]} (r : Plc K L e → ℤ) (w : HeightOneSpectrum BI) : ℤ :=
  if h : AtZ w then r (.inr ⟨w, h⟩) else 0

/-- **The lattice at infinity of `r`**: the `y` with `w(y) ≤ exp (−r_w)` at the places over `z`
and no pole at the other primes of the integral closure of `K[z]`. -/
def jInf {e : K[X]} (r : Plc K L e → ℤ) : Submodule K[X] (AtInf L) where
  carrier := {y | ∀ w : HeightOneSpectrum BI, w.valuation (AtInf L) y ≤ exp (-rInf r w)}
  add_mem' hx hy w := (Valuation.map_add _ _ _).trans (max_le (hx w) (hy w))
  zero_mem' w := by simp
  smul_mem' c y hy w := by
    rw [Algebra.smul_def, Valuation.map_mul,
      IsScalarTower.algebraMap_apply K[X] BI (AtInf L)]
    exact (mul_le_of_le_one_left' (w.valuation_le_one (K := AtInf L) _)).trans (hy w)

lemma one_le_plcN_inr {e : K[X]} (v : PlcI K L) : 1 ≤ plcN K L e (.inr v) := by
  have hX : algebraMap K[X] BI X ∈ v.1.asIdeal := (v.2 X).2 dvd_rfl
  have h1 : v.1.valuation (AtInf L) (algebraMap K[X] (AtInf L) X) < 1 := by
    rw [IsScalarTower.algebraMap_apply K[X] BI (AtInf L)]
    exact (v.1.valuation_lt_one_iff_mem (K := AtInf L) _).2 hX
  have h2 := Seid.le_exp_neg_one h1
  rw [val_inr_z (e := e)] at h2
  rw [exp_le_exp] at h2
  omega

/-- **Pole bounds at infinity are membership in `jInf r` up to a unit `s(z)` at infinity.** -/
theorem infBound_iff_jInf {e : K[X]} (r : Plc K L e → ℤ) (x : L) :
    InfBound r x ↔ ∃ s : K[X], s.coeff 0 ≠ 0 ∧ toInf (zMap K L s * x) ∈ jInf r := by
  have : NzUnit K L := nzUnit_field
  -- `s(z)` is a unit at every place over `z`
  have hs1 : ∀ (s : K[X]), s.coeff 0 ≠ 0 → ∀ w : HeightOneSpectrum BI, AtZ w →
      w.valuation (AtInf L) (toInf (zMap K L s)) = 1 := fun s hs w hw ↦ by
    rw [show toInf (zMap K L s) = algebraMap K[X] (AtInf L) s from rfl,
      IsScalarTower.algebraMap_apply K[X] BI (AtInf L)]
    exact (w.valuation_eq_one_iff_notMem (K := AtInf L)).2 fun h ↦ hs (X_dvd_iff.1 ((hw s).1 h))
  constructor
  · intro h
    classical
    have : Finite (Plc K L 1) := finite_plc one_ne_zero
    have : Fintype (PlcI K L) :=
      @Fintype.ofFinite _ (Finite.of_injective (β := Plc K L 1) _ Sum.inr_injective)
    set N : ℕ := ∑ v : PlcI K L, (r (.inr v)).natAbs with hN
    have hNv : ∀ v : PlcI K L, (r (.inr v)).natAbs ≤ N := fun v ↦
      Finset.single_le_sum (f := fun v : PlcI K L ↦ (r (.inr v)).natAbs) (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_univ v)
    set tX := zMap K L X with htX
    -- `x zᴺ` has no pole at infinity
    have hint : IntInf K L (x * tX ^ N) := intInf_of_val fun w hw ↦ by
      have h1 := h w hw
      change w.valuation (AtInf L) (toInf x * algebraMap K[X] (AtInf L) X ^ N) ≤ 1
      rw [Valuation.map_mul, map_pow, val_inr_z (e := e) ⟨w, hw⟩]
      change _ ≤ exp (-r (.inr ⟨w, hw⟩)) at h1
      have h2 := one_le_plcN_inr (e := e) ⟨w, hw⟩
      have h3 := hNv ⟨w, hw⟩
      calc w.valuation (AtInf L) (toInf x) * exp (-(plcN K L e (.inr ⟨w, hw⟩) : ℤ)) ^ N ≤
            exp (-r (.inr ⟨w, hw⟩)) * exp (-(plcN K L e (.inr ⟨w, hw⟩) : ℤ)) ^ N :=
            mul_le_mul' h1 le_rfl
        _ ≤ 1 := by
          rw [← exp_nsmul, ← exp_add, ← exp_zero, exp_le_exp]
          have : (N : ℤ) ≤ N * plcN K L e (.inr ⟨w, hw⟩) := by
            have : (1 : ℤ) ≤ plcN K L e (.inr ⟨w, hw⟩) := by exact_mod_cast h2
            nlinarith
          have : -r (.inr ⟨w, hw⟩) ≤ (r (.inr ⟨w, hw⟩)).natAbs := by omega
          have h3' : ((r (.inr ⟨w, hw⟩)).natAbs : ℤ) ≤ N := by exact_mod_cast h3
          rw [nsmul_eq_mul]; push_cast; linarith
    obtain ⟨s, hs, hsx⟩ := hint
    refine ⟨s, hs, fun w ↦ ?_⟩
    have hb : w.valuation (AtInf L) (toInf (zMap K L s * (x * tX ^ N))) ≤ 1 :=
      w.valuation_le_one (K := AtInf L) (⟨_, hsx⟩ : BI)
    by_cases hw : AtZ w
    · simp only [rInf, dif_pos hw]
      change w.valuation (AtInf L) (toInf (zMap K L s) * toInf x) ≤ _
      rw [Valuation.map_mul, hs1 s hs w hw, one_mul]
      exact h w hw
    · simp only [rInf, dif_neg hw, neg_zero, exp_zero]
      -- `z` is a unit at `w`
      have htw : w.valuation (AtInf L) (toInf tX) = 1 := by
        rw [htX, show toInf (zMap K L X) = algebraMap K[X] (AtInf L) X from rfl,
          IsScalarTower.algebraMap_apply K[X] BI (AtInf L),
          (w.valuation_eq_one_iff_notMem (K := AtInf L)).2 fun h ↦ hw fun q ↦ ?_]
        constructor
        · intro hq
          by_contra hXq
          have hcop : IsCoprime X q := (irreducible_X.coprime_iff_not_dvd).2 hXq
          obtain ⟨a, b, hab⟩ := hcop
          have : algebraMap K[X] BI 1 ∈ w.asIdeal := by
            rw [← hab, map_add, map_mul, map_mul]
            exact w.asIdeal.add_mem (w.asIdeal.mul_mem_left _ h) (w.asIdeal.mul_mem_left _ hq)
          exact w.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 (by simpa using this))
        · rintro ⟨q', rfl⟩
          rw [map_mul]; exact w.asIdeal.mul_mem_right _ h
      change w.valuation (AtInf L) (toInf (zMap K L s) * (toInf x * toInf tX ^ N)) ≤ 1 at hb
      change w.valuation (AtInf L) (toInf (zMap K L s) * toInf x) ≤ 1
      rwa [Valuation.map_mul, Valuation.map_mul, map_pow, htw, one_pow, mul_one,
        ← Valuation.map_mul] at hb
  · rintro ⟨s, hs, hsx⟩ w hw
    have h1 := hsx w
    simp only [rInf, dif_pos hw] at h1
    change w.valuation (AtInf L) (toInf (zMap K L s) * toInf x) ≤ _ at h1
    rw [Valuation.map_mul, hs1 s hs w hw, one_mul] at h1
    exact h1

end VerifiedRisch.R2
