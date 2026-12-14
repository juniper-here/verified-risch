import RischTragerBronstein.Computable.SysDenG
import RischTragerBronstein.Differential.Monomial

/-!
# The denominator bound for `y′ + (A₀ / Q) y = G₀ / H` over `K(t)`

`K(t)` with `t′ = w₀ + b t`. RTB's generic `sys_den_bound` (for systems; here one equation)
bounds the denominator of any solution `y = Z / d` by `H Q^B S`, given

* a bound `B` on the indicial roots: natural `e` with an irreducible `p ∣ Q`, `p ∣ A₀ − e Q′`
  (`IndNorm` computes one);
* a polynomial `S` that covers the special part of `d` (`p ∣ p′`): `1` at a primitive level,
  `tᴺ` at an exponential one (`ExpSpecial`).

`den_bound`: every solution in `K(t)` is `W / (H Q^B S)` with `W ∈ K[t]`.
-/

open Polynomial Differential

namespace VerifiedRisch

open Tower.Sys

variable {K : Type*} [Field K] [Differential K] [CharZero K] (w0 b : K)

local notation "φ" => algebraMap K[X] (RatFunc K)

omit [CharZero K] in
/-- The equation in `K(t)` gives the cleared system for `y = Z / d`. -/
lemma sysSol_of_eq (A0 Q G0 H Z d : K[X]) (hQ : Q ≠ 0) (hH : H ≠ 0) (hd : d ≠ 0) :
    letI := ratFuncOfDeriv (C w0 + C b * X)
    (φ Z / φ d)′ + φ A0 / φ Q * (φ Z / φ d) = φ G0 / φ H →
    SysSol (n := 1) w0 b Q H (fun _ _ ↦ A0) (fun _ ↦ G0) (fun _ ↦ Z) d := by
  let _ := ratFuncOfDeriv (C w0 + C b * X)
  intro h i
  have inj : Function.Injective (algebraMap K[X] (RatFunc K)) :=
    IsFractionRing.injective K[X] (RatFunc K)
  have hQ0 : φ Q ≠ 0 := (map_ne_zero_iff _ inj).mpr hQ
  have hH0 : φ H ≠ 0 := (map_ne_zero_iff _ inj).mpr hH
  have hd0 : φ d ≠ 0 := (map_ne_zero_iff _ inj).mpr hd
  set y := φ Z / φ d with hy
  have hZ : φ Z = y * φ d := by rw [hy]; field_simp
  have hZ' := congrArg (fun u : RatFunc K ↦ u′) hZ
  simp only [Derivation.leibniz, smul_eq_mul, ratFuncOfDeriv_algebraMap] at hZ'
  apply inj
  simp only [Fin.sum_univ_one, map_add, map_mul, map_sub, map_pow]
  have hy' : y′ = (φ (implicitDeriv (C w0 + C b * X) Z) - y * φ (implicitDeriv (C w0 + C b * X) d))
      / φ d := by
    rw [hZ']; field_simp; ring
  rw [hy'] at h
  rw [hy] at h
  field_simp at h
  linear_combination h

/-- **The denominator bound.** -/
theorem den_bound (A0 Q G0 H : K[X]) (hQ : Q ≠ 0) (hH : H ≠ 0) (B : ℕ)
    (hind : ∀ (p : K[X]) (e : ℕ), Irreducible p → p ∣ Q → p ∣ A0 - C (e : K) * DzL w0 b Q → e ≤ B)
    (S : K[X]) (hS0 : S ≠ 0) (y : RatFunc K)
    (hS : ∀ (p : K[X]) (e : ℕ), Irreducible p → p ∣ DzL w0 b p → p ^ e ∣ y.denom → p ^ e ∣ S) :
    letI := ratFuncOfDeriv (C w0 + C b * X)
    y′ + φ A0 / φ Q * y = φ G0 / φ H → ∃ W : K[X], y = φ W / φ (H * Q ^ B * S) := by
  let _ := ratFuncOfDeriv (C w0 + C b * X)
  intro h
  have inj : Function.Injective (algebraMap K[X] (RatFunc K)) :=
    IsFractionRing.injective K[X] (RatFunc K)
  have hd : y.denom ≠ 0 := y.denom_ne_zero
  have hy : y = φ y.num / φ y.denom := (RatFunc.num_div_denom y).symm
  rw [hy] at h
  have hs := sysSol_of_eq w0 b A0 Q G0 H y.num y.denom hQ hH hd h
  have hind' : ∀ (p : K[X]) (e : ℕ), Irreducible p → p ∣ Q →
      p ∣ (Matrix.of fun i j : Fin 1 ↦ (fun _ _ ↦ A0) i j -
        if i = j then C (e : K) * DzL w0 b Q else 0).det → e ≤ B := by
    intro p e hp hpQ hdet
    rw [Matrix.det_unique] at hdet
    simp only [Matrix.of_apply, Fin.default_eq_zero, ite_true] at hdet
    exact hind p e hp hpQ hdet
  obtain ⟨W, hW⟩ := sys_den_bound w0 b Q H hH (fun _ _ ↦ A0) (fun _ ↦ G0) B hind'
    (fun _ ↦ y.num) y.denom hd hs S hS 0
  refine ⟨W, ?_⟩
  have hE : φ (H * Q ^ B * S) ≠ 0 :=
    (map_ne_zero_iff _ inj).mpr (mul_ne_zero (mul_ne_zero hH (pow_ne_zero _ hQ)) hS0)
  have hd0 : φ y.denom ≠ 0 := (map_ne_zero_iff _ inj).mpr hd
  rw [hy, div_eq_div_iff hd0 hE, ← map_mul, ← map_mul]
  congr 1
  linear_combination hW

end VerifiedRisch
