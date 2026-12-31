import VerifiedRisch.R2CoverDiv
import VerifiedRisch.R2CoverCount

/-!
# The pieces of Riemann's inequality at the places over `e` and infinity

What the genus-`0` count of `R2CoverG0D` (`exists_ge_of_g0_d`) uses:

* the orders of `e` at the places over `e`, and of `z = 1/t`, `t` and `e` at the places over
  infinity (`plcVal_inl_e`, `val_inr_z`, `val_inr_t`, `val_inr_e`, `plcN_pos`);
* **the combinations `Σ pᵢ wᵢ` with `deg pᵢ < rᵢ`** (`polyComb`): for `w` independent over `K[t]`
  they form a `K`-space of dimension `Σ rᵢ` (`finrank_polyComb`);
* **no product formula** (`isRel_of_ge_pair`): with `x` of orders `≥ D` and `x'` of orders `≥ −D`
  at every place over `e` and infinity and no pole elsewhere, `x x'` has no pole anywhere, so it is
  a nonzero constant; hence `x` is a unit away from `e` with orders exactly `D`.
-/

open Polynomial Differential IsDedekindDomain WithZero Module

set_option linter.unusedSectionVars false

namespace VerifiedRisch.R2

open GPoly Ech

variable {α K : Type*} [Field K] [CharZero K] [Differential K] {O : COps α} {M : CField α K O}
variable {L : Type*} [Field L] [CharZero L] [Differential L] [Algebra K[X] L] [FaithfulSMul K[X] L]
  [NoZeroSMulDivisors K[X] L] [Algebra K L] [IsScalarTower K K[X] L] [DifferentialAlgebra K L]
  {θ : L} {k : ℕ} {fs : Row α}
  [IsDedekindDomain (integralClosure K[X] L)] [IsFractionRing (integralClosure K[X] L) L]
  [IsDedekindDomain (integralClosure K[X] (AtInf L))]
  [IsFractionRing (integralClosure K[X] (AtInf L)) (AtInf L)]
  [Module.Finite K[X] (integralClosure K[X] (AtInf L))]

local notation "BI" => integralClosure K[X] (AtInf L)

/-! ### The orders of `e` and of `z` -/

variable (K L) in
/-- **The order of `e` at a place over `e`, and of `z = 1/t` at a place over infinity.** -/
noncomputable def plcN (e : K[X]) : Plc K L e → ℕ
  | .inl v => (-log (v.1.valuation L (algebraMap K[X] L e))).toNat
  | .inr v => (-log (v.1.valuation (AtInf L) (algebraMap K[X] (AtInf L) X))).toNat

lemma algebraMap_intClosure_ne_zero {B E : Type*} [CommRing B] [Field E] [Algebra B E]
    [Algebra K[X] B] [Algebra K[X] E] [IsScalarTower K[X] B E] [FaithfulSMul K[X] E] {p : K[X]}
    (hp : p ≠ 0) : algebraMap K[X] B p ≠ 0 := fun h ↦ hp (FaithfulSMul.algebraMap_injective K[X] E
  (by rw [IsScalarTower.algebraMap_apply K[X] B E, h, map_zero, map_zero]))

/-- `e` has valuation `exp (−plcN)` at a place over `e`. -/
lemma plcVal_inl_e {e : K[X]} (he : e ≠ 0) (v : {v : HeightOneSpectrum (integralClosure K[X] L) //
    algebraMap K[X] (integralClosure K[X] L) e ∈ v.asIdeal}) :
    plcVal K L e (.inl v) (algebraMap K[X] L e) = exp (-(plcN K L e (.inl v) : ℤ)) := by
  show v.1.valuation L _ = _
  have h := val_eq_exp_nat (L := L) v.1 (algebraMap_intClosure_ne_zero (E := L) he)
  rwa [← IsScalarTower.algebraMap_apply] at h

/-- `z` has valuation `exp (−plcN)` at a place over infinity. -/
lemma val_inr_z {e : K[X]} (v : {v : HeightOneSpectrum BI // AtZ v}) :
    v.1.valuation (AtInf L) (algebraMap K[X] (AtInf L) X) =
      exp (-(plcN K L e (.inr v) : ℤ)) := by
  have h := val_eq_exp_nat (L := AtInf L) v.1
    (algebraMap_intClosure_ne_zero (B := BI) (E := AtInf L) (X_ne_zero (R := K)))
  rwa [← IsScalarTower.algebraMap_apply] at h

lemma plcN_pos {e : K[X]} (he : e ≠ 0) (s : Plc K L e) : 1 ≤ plcN K L e s := by
  rcases s with v | v
  · have h1 : v.1.valuation L (algebraMap K[X] L e) < 1 := by
      rw [IsScalarTower.algebraMap_apply K[X] (integralClosure K[X] L) L]
      exact (v.1.valuation_lt_one_iff_mem (K := L) _).2 v.2
    have h2 := Seid.le_exp_neg_one h1
    simp only [plcN]
    have h0 : v.1.valuation L (algebraMap K[X] L e) ≠ 0 := (Valuation.ne_zero_iff _).2
      ((map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective K[X] L)).2 he)
    rw [← exp_log h0, exp_le_exp] at h2
    omega
  · have hX : algebraMap K[X] BI X ∈ v.1.asIdeal := (v.2 X).2 dvd_rfl
    have h1 : v.1.valuation (AtInf L) (algebraMap K[X] (AtInf L) X) < 1 := by
      rw [IsScalarTower.algebraMap_apply K[X] BI (AtInf L)]
      exact (v.1.valuation_lt_one_iff_mem (K := AtInf L) _).2 hX
    have h2 := Seid.le_exp_neg_one h1
    simp only [plcN]
    have h0 : v.1.valuation (AtInf L) (algebraMap K[X] (AtInf L) X) ≠ 0 :=
      (Valuation.ne_zero_iff _).2
        ((map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective K[X] (AtInf L))).2 X_ne_zero)
    rw [← exp_log h0, exp_le_exp] at h2
    omega

/-- `t`, seen at infinity, is `1/z`. -/
lemma toInf_t : toInf (algebraMap K[X] L X) = (algebraMap K[X] (AtInf L) X)⁻¹ := by
  rw [algebraMap_atInf, zMap_X, Ring.inverse_eq_inv']
  exact (inv_inv _).symm

/-- `t` has valuation `exp (plcN)` at a place over infinity. -/
lemma val_inr_t {e : K[X]} (v : {v : HeightOneSpectrum BI // AtZ v}) :
    v.1.valuation (AtInf L) (toInf (algebraMap K[X] L X)) = exp (plcN K L e (.inr v) : ℤ) := by
  rw [toInf_t, map_inv₀, val_inr_z (e := e), ← exp_neg, neg_neg]

/-- `e` has valuation `exp (deg e · plcN)` at a place over infinity. -/
lemma val_inr_e {e : K[X]} (he : e ≠ 0) (v : {v : HeightOneSpectrum BI // AtZ v}) :
    v.1.valuation (AtInf L) (toInf (algebraMap K[X] L e)) =
      exp ((e.natDegree * plcN K L e (.inr v) : ℕ) : ℤ) := by
  have : NzUnit K L := nzUnit_field
  rw [← zMap_reflect (E := L) e.natDegree e le_rfl]
  change v.1.valuation (AtInf L) (algebraMap K[X] (AtInf L) (reflect e.natDegree e) *
    toInf (algebraMap K[X] L X) ^ e.natDegree) = _
  have h1 : v.1.valuation (AtInf L) (algebraMap K[X] (AtInf L) (reflect e.natDegree e)) = 1 := by
    rw [IsScalarTower.algebraMap_apply K[X] BI (AtInf L)]
    refine (v.1.valuation_eq_one_iff_notMem (K := AtInf L)).2 fun h ↦ ?_
    have h2 := X_dvd_iff.1 ((v.2 _).1 h)
    rw [coeff_reflect, revAt_le (Nat.zero_le _), Nat.sub_zero] at h2
    exact (leadingCoeff_ne_zero.2 he) h2
  rw [Valuation.map_mul, h1, one_mul, map_pow, val_inr_t, ← exp_nsmul]
  push_cast; ring_nf

/-! ### Riemann's inequality, by counting -/

section Count

variable {n : ℕ} (w : Fin n → L)

/-- **The combinations `Σ pᵢ wᵢ` with `deg pᵢ < rᵢ`**, as a `K`-linear map. -/
noncomputable def polyComb (r : Fin n → ℕ) : ((i : Fin n) → degreeLT K (r i)) →ₗ[K] L :=
  ∑ i, LinearMap.mulRight K (w i) ∘ₗ (IsScalarTower.toAlgHom K K[X] L).toLinearMap ∘ₗ
    (degreeLT K (r i)).subtype ∘ₗ LinearMap.proj i

variable (K) in
lemma polyComb_apply (r : Fin n → ℕ) (c : (i : Fin n) → degreeLT K (r i)) :
    polyComb (K := K) w r c = ∑ i, algebraMap K[X] L (c i) * w i := by
  simp [polyComb, LinearMap.sum_apply]

variable (K) in
lemma polyComb_injective (hli : LinearIndependent K[X] w) (r : Fin n → ℕ) :
    Function.Injective (polyComb (K := K) w r) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro c hc
  rw [polyComb_apply K] at hc
  funext i
  exact Subtype.ext (Fintype.linearIndependent_iff.1 hli (fun i ↦ (c i : K[X]))
    (by simpa [Algebra.smul_def] using hc) i)

variable (K) in
lemma finrank_polyComb (hli : LinearIndependent K[X] w) (r : Fin n → ℕ) :
    finrank K (LinearMap.range (polyComb (K := K) w r)) = ∑ i, r i := by
  rw [LinearMap.finrank_range_of_inj (polyComb_injective K w hli r), Module.finrank_pi_fintype]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [(degreeLTEquiv K (r i)).finrank_eq, Module.finrank_fin_fun]

end Count

section Exists

variable {e : K[X]}

variable (K L e) in
/-- The places over `e`. -/
abbrev PlcF := {v : HeightOneSpectrum (integralClosure K[X] L) //
    algebraMap K[X] (integralClosure K[X] L) e ∈ v.asIdeal}

variable (K L) in
/-- The places over infinity. -/
abbrev PlcI := {v : HeightOneSpectrum BI // AtZ v}

/-- An element integral over `K[t]` has valuation `≤ 1` at the finite places. -/
lemma val_le_one_of_isIntegral {x : L} (hx : IsIntegral K[X] x)
    (v : HeightOneSpectrum (integralClosure K[X] L)) : v.valuation L x ≤ 1 :=
  v.valuation_le_one (K := L) (⟨x, hx⟩ : integralClosure K[X] L)

/-- **Orders `≥ D` and `≥ −D` give a relation.** With `x` of orders `≥ D` and `x'` of orders
`≥ −D`, `x x'` has no pole anywhere, so it is a nonzero constant: `x` is a unit away from `e` with
orders exactly `D`. -/
theorem isRel_of_ge_pair (S : Setup M θ k fs) (F : Type*) [Field F] [Algebra K[X] F]
    [IsFractionRing K[X] F] [Algebra F L] [IsScalarTower K[X] F L]
    (hsp : ⊤ ≤ Submodule.span F (Set.range fun i : Fin (k + 1) ↦ θ ^ (i : ℕ)))
    (hcl : ∀ x : L, IsIntegral K x → ∃ c : K, x = algebraMap K[X] L (C c))
    (D : Plc K L e → ℤ) {x x' : L} (hx0 : x ≠ 0) (hxa : AwayInt (algebraMap K[X] L) e x)
    (hxv : ∀ s, plcVal K L e s x ≤ exp (-D s)) (hx'0 : x' ≠ 0)
    (hx'a : AwayInt (algebraMap K[X] L) e x') (hx'v : ∀ s, plcVal K L e s x' ≤ exp (-(-D s))) :
    IsRel (algebraMap K[X] L) e (plcOrd K L e) D := by
  have hprod : ∀ s, plcVal K L e s (x * x') ≤ 1 := fun s ↦ by
    rw [map_mul]
    calc plcVal K L e s x * plcVal K L e s x' ≤ exp (-D s) * exp (-(-D s)) :=
          mul_le_mul' (hxv s) (hx'v s)
      _ = 1 := by rw [← exp_add]; simp
  have hI := isIntegral_of_plcVal S F hsp e (x * x') (awayInt_mul _ e hxa hx'a) hprod
  obtain ⟨c, hc⟩ := hcl _ hI
  have hc0 : c ≠ 0 := fun h0 ↦ mul_ne_zero hx0 hx'0 (by rw [hc, h0, C_0, map_zero])
  have hinv : x⁻¹ = x' * algebraMap K[X] L (C c⁻¹) := by
    refine inv_eq_of_mul_eq_one_right ?_
    rw [← mul_assoc, hc, ← map_mul, ← C_mul, mul_inv_cancel₀ hc0, C_1, map_one]
  refine ⟨x, ⟨hx0, hxa, ?_⟩, fun s ↦ ?_⟩
  · rw [hinv]; exact awayInt_mul _ e hx'a (awayInt_base _ e _)
  have h1 : plcVal K L e s x * plcVal K L e s x' = 1 := by
    rw [← map_mul, hc, plcVal_const e s hc0]
  have hpos : ∀ y : L, y ≠ 0 → 0 < plcVal K L e s y := fun y hy ↦
    zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hy)
  have h2 : plcVal K L e s x = (plcVal K L e s x')⁻¹ := eq_inv_of_mul_eq_one_left h1
  have h3 : exp (-D s) ≤ plcVal K L e s x := by
    rw [h2, show exp (-D s) = (exp (-(-D s)))⁻¹ by rw [← exp_neg, neg_neg]]
    exact (inv_le_inv₀ (zero_lt_iff.2 exp_ne_zero) (hpos x' hx'0)).2 (hx'v s)
  have h4 : plcVal K L e s x = exp (-D s) := le_antisymm (hxv s) h3
  rw [plcOrd_eq, h4, log_exp, neg_neg]

end Exists

end VerifiedRisch.R2
