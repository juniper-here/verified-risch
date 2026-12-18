import VerifiedRisch.R2SDerivData
import VerifiedRisch.R2SCmp

/-!
# `DerivData` for the two cases of `D₀` (milestone S5)

`exp`: `s′ = c s`; `prim`: `s′ = c s^(1−E)` (`c = η/E`).
-/

open Polynomial Differential

set_option linter.unusedSectionVars false

namespace VerifiedRisch.R2

variable {K : Type*} [Field K] [CharZero K] [Differential K] {k E : ℕ} {P : ℕ → K[X]}

local notation "𝔹" => SB K k E P

lemma eps_mul_tE : zMap K 𝔹 X * tE K 𝔹 = 1 := by
  rw [zMap, coe_eval₂RingHom, eval₂_X]; exact Ring.inverse_mul_cancel _ tE_isUnit

/-- `exp`: `g = c s`. -/
theorem derivData_exp (hsep : (sPoly K k E P).Separable) (c : K) :
    letI := SB.diff (algebraMap K[X] (RatFunc K) (C c * X)) hsep
    DerivData (K := K) (B := SB K k E P) E c := by
  let _ := SB.diff (0 : RatFunc K) hsep
  have h0 : (0 : 𝔹) ∈ oInf K 𝔹 := zero_mem _
  refine derivData_of _ hsep c h0 ?_ (fun x hx ↦ ?_)
  · have h1 := eps_mul_tE (K := K) (k := k) (E := E) (P := P)
    rw [← IsScalarTower.algebraMap_apply K[X] (RatFunc K) 𝔹] at *
    have : algebraMap K[X] 𝔹 (C c * X) = algebraMap K[X] 𝔹 (C c) * tE K 𝔹 := by
      rw [map_mul]; rfl
    rw [this, mul_zero, sub_zero]
    linear_combination (algebraMap K[X] 𝔹 (C c) * zMap K 𝔹 X) * h1
  · exact SB.diff_intInf (C c * X) (by
      refine (natDegree_mul_le).trans ?_; simp) hsep hx

lemma alg_g0 (c : K) :
    algebraMap (RatFunc K) 𝔹 (algebraMap K[X] (RatFunc K) (C c) /
      algebraMap K[X] (RatFunc K) (X ^ (E - 1))) =
      algebraMap K[X] 𝔹 (C c) * zMap K 𝔹 X ^ (E - 1) := by
  have hX : algebraMap K[X] (RatFunc K) (X ^ (E - 1)) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective K[X] (RatFunc K))).2 (pow_ne_zero _ X_ne_zero)
  have e1 : algebraMap (RatFunc K) 𝔹 (algebraMap K[X] (RatFunc K) (C c) /
      algebraMap K[X] (RatFunc K) (X ^ (E - 1))) * tE K 𝔹 ^ (E - 1) =
        algebraMap K[X] 𝔹 (C c) := by
    have : tE K 𝔹 ^ (E - 1) =
        algebraMap (RatFunc K) 𝔹 (algebraMap K[X] (RatFunc K) (X ^ (E - 1))) := by
      rw [← IsScalarTower.algebraMap_apply K[X] (RatFunc K) 𝔹, map_pow]; rfl
    rw [this, ← map_mul, div_mul_cancel₀ _ hX, ← IsScalarTower.algebraMap_apply]
  have h1 := eps_mul_tE (K := K) (k := k) (E := E) (P := P)
  generalize algebraMap (RatFunc K) 𝔹 (algebraMap K[X] (RatFunc K) (C c) /
      algebraMap K[X] (RatFunc K) (X ^ (E - 1))) = G at *
  have h2 : (zMap K 𝔹 X * tE K 𝔹) ^ (E - 1) = 1 := by rw [h1, one_pow]
  linear_combination (-G) * h2 + zMap K 𝔹 X ^ (E - 1) * e1

lemma prim_cmp (hsep : (sPoly K k E P).Separable) (c : K) :
    IntInf K 𝔹 (algebraMap (RatFunc K) 𝔹 (algebraMap K[X] (RatFunc K) (C c) /
      algebraMap K[X] (RatFunc K) (X ^ (E - 1)) - algebraMap K[X] (RatFunc K) (C c))) := by
  let _ := SB.diff (0 : RatFunc K) hsep
  rw [map_sub, alg_g0, ← IsScalarTower.algebraMap_apply]
  exact sub_mem (mul_mem (const_mem c) (pow_mem eps_mem _)) (const_mem c)

/-- `prim`: `g = c / s^(E−1)`. -/
theorem derivData_prim (hE : 0 < E) (hsep : (sPoly K k E P).Separable) (c : K) :
    letI := SB.diff (algebraMap K[X] (RatFunc K) (C c) /
      algebraMap K[X] (RatFunc K) (X ^ (E - 1))) hsep
    DerivData (K := K) (B := SB K k E P) E 0 := by
  let _ := SB.diff (0 : RatFunc K) hsep
  have ha : -algebraMap K[X] 𝔹 (C c) ∈ oInf K 𝔹 := neg_mem (const_mem c)
  refine derivData_of _ hsep 0 ha ?_ (fun x hx ↦ ?_)
  · rw [alg_g0]
    simp only [map_zero, zero_mul, zero_sub, zMap_pow_B]
    obtain ⟨j, rfl⟩ : ∃ j, E = j + 1 := ⟨E - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    ring
  · let _ := SB.diff (0 : RatFunc K) hsep
    have hg : IntInf K 𝔹 (algebraMap (RatFunc K) 𝔹 (algebraMap K[X] (RatFunc K) (C c) /
        algebraMap K[X] (RatFunc K) (X ^ (E - 1)) - algebraMap K[X] (RatFunc K) (C c))) := by
      rw [map_sub, alg_g0, ← IsScalarTower.algebraMap_apply]
      exact sub_mem (mul_mem (const_mem c) (pow_mem eps_mem _)) (const_mem c)
    obtain ⟨z, hz, hxz⟩ := SB.diff_cmp _ (algebraMap K[X] (RatFunc K) (C c)) hsep hg hx
    have h1 := SB.diff_intInf (C c) (by simp) hsep hx
    have : (SB.diff (algebraMap K[X] (RatFunc K) (C c) /
        algebraMap K[X] (RatFunc K) (X ^ (E - 1))) hsep).deriv x =
        (SB.diff (algebraMap K[X] (RatFunc K) (C c)) hsep).deriv x + zMap K 𝔹 X * z := by
      rw [← hxz]; ring
    rw [this]
    exact add_mem h1 (mul_mem eps_mem hz)

end VerifiedRisch.R2
