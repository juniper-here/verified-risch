import VerifiedRisch.R2CoverDegD
import VerifiedRisch.R2CoverG0

/-!
# Genus `0` at places of any degree: every vector of weighted degree `0` is a relation

`R2CoverRiemann` and `R2CoverG0` with residue fields of finite degree (`PlcResD`): a vector `D` on
the places over `e` and infinity with `Σ_s deg(s) D_s = 0` is the order vector of a unit away from
`e` (`isRel_of_g0_d`, `isRel_of_rrLat_d`). Riemann's inequality is counted with the degrees as
weights (`exists_val_le_d`, `exists_ge_of_g0_d`, with `sum_plcN_fin_le_d`, `sum_plcN_inf_le_d`); the
step from orders `≥ D` and `≥ −D` to a relation is `isRel_of_ge_pair`.
-/

open Polynomial Differential IsDedekindDomain WithZero Module

set_option linter.unusedSectionVars false

namespace VerifiedRisch.R2

open GPoly Ech Round2

variable {α K : Type*} [Field K] [CharZero K] [Differential K] {O : COps α} {M : CField α K O}
variable {L : Type*} [Field L] [CharZero L] [Differential L] [Algebra K[X] L] [FaithfulSMul K[X] L]
  [NoZeroSMulDivisors K[X] L] [Algebra K L] [IsScalarTower K K[X] L] [DifferentialAlgebra K L]
  {θ : L} {k : ℕ} {fs : Row α}
  [IsDedekindDomain (integralClosure K[X] L)] [IsFractionRing (integralClosure K[X] L) L]
  [IsDedekindDomain (integralClosure K[X] (AtInf L))]
  [IsFractionRing (integralClosure K[X] (AtInf L)) (AtInf L)]
  [Module.Finite K[X] (integralClosure K[X] (AtInf L))]

section Exists

variable {e : K[X]}

/-- **Riemann's inequality in genus `0`, at places of any degree.** For every vector `D` of
weighted degree `0` there is `x ≠ 0`, integral away from `e`, with order `≥ D` at every place over
`e` and infinity. -/
theorem exists_ge_of_g0_d [Fintype (PlcF K L e)] [Fintype (PlcI K L)] (he : e ≠ 0)
    {dg : Plc K L e → ℕ} {r : (s : Plc K L e) → Fin (dg s) → L} (hR : PlcResD K L e dg r)
    {n : ℕ} (w : Fin n → L) (es : Fin n → ℤ) (hw : ∀ i, IsIntegral K[X] (w i))
    (hli : LinearIndependent K[X] w)
    (hpole : ∀ (m : ℕ) (p : Fin n → K[X]), (∀ i, p i = 0 ∨ ((p i).natDegree : ℤ) ≤ m + es i) →
      IntInf K L ((algebraMap K[X] L X ^ m)⁻¹ * ∑ i, algebraMap K[X] L (p i) * w i))
    (hg : 1 ≤ ∑ i, (es i + 1))
    (hC1 : ∑ a : PlcF K L e, (plcN K L e (.inl a) * dg (.inl a) : ℤ) ≤ n * e.natDegree)
    (hC2 : ∑ b : PlcI K L, (plcN K L e (.inr b) * dg (.inr b) : ℤ) ≤ n)
    (D : Plc K L e → ℤ) (hD : ∑ s, (dg s : ℤ) * D s = 0) :
    ∃ x : L, x ≠ 0 ∧ AwayInt (algebraMap K[X] L) e x ∧ ∀ s, plcVal K L e s x ≤ exp (-D s) := by
  classical
  set d := e.natDegree with hd
  set Bd : ℕ := ∑ s, (D s).natAbs with hBddef
  have hBd : ∀ s, (D s).natAbs ≤ Bd := fun s ↦
    Finset.single_le_sum (f := fun s ↦ (D s).natAbs) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ s)
  set M' : ℕ := Bd + Bd * d with hM'
  set r : Fin n → ℕ := fun i ↦ (M' + es i + 1).toNat with hr
  set A := LinearMap.range (polyComb (K := K) w r) with hA
  have ht0 : algebraMap K[X] L X ≠ 0 :=
    (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective K[X] L)).2 X_ne_zero
  -- the elements of `A`
  have hmemA : ∀ x ∈ A, ∃ p : Fin n → K[X],
      (∀ i, p i = 0 ∨ ((p i).natDegree : ℤ) ≤ M' + es i) ∧
        x = ∑ i, algebraMap K[X] L (p i) * w i := by
    rintro x ⟨c, rfl⟩
    refine ⟨fun i ↦ c i, fun i ↦ ?_, polyComb_apply K w r c⟩
    rcases eq_or_ne (c i : K[X]) 0 with h | h
    · exact .inl h
    right
    have h1 := (c i).2
    rw [mem_degreeLT, degree_eq_natDegree h, Nat.cast_lt] at h1
    have h2 : ((c i : K[X]).natDegree : ℤ) < M' + es i + 1 := Int.lt_toNat.1 h1
    dsimp only
    omega
  have hint : ∀ x ∈ A, IsIntegral K[X] x := fun x hx ↦ by
    obtain ⟨p, -, rfl⟩ := hmemA x hx
    exact (integralClosure K[X] L).sum_mem fun i _ ↦
      (integralClosure K[X] L).mul_mem (Subalgebra.algebraMap_mem _ _) (hw i)
  -- the bounds on `A`
  set b : Plc K L e → ℤ := Sum.elim (fun _ ↦ 0) (fun v ↦ -((M' * plcN K L e (.inr v) : ℕ) : ℤ))
    with hbdef
  have hb : ∀ x ∈ A, ∀ s, plcVal K L e s x ≤ exp (-b s) := by
    intro x hx s
    rcases s with v | v
    · show v.1.valuation L x ≤ exp (-b (.inl v))
      simpa [hbdef] using val_le_one_of_isIntegral (hint x hx) v.1
    · obtain ⟨p, hp, rfl⟩ := hmemA x hx
      have h1 := val_le_one_of_intInf (hpole M' p hp) v.1 v.2
      set y := ∑ i, algebraMap K[X] L (p i) * w i
      have hy : y = algebraMap K[X] L X ^ M' * ((algebraMap K[X] L X ^ M')⁻¹ * y) := by
        rw [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ ht0), one_mul]
      show v.1.valuation (AtInf L) (toInf y) ≤ _
      rw [hy]
      change v.1.valuation (AtInf L) (toInf (algebraMap K[X] L X) ^ M' *
        toInf ((algebraMap K[X] L X ^ M')⁻¹ * y)) ≤ _
      rw [Valuation.map_mul, map_pow, val_inr_t]
      calc exp (plcN K L e (.inr v) : ℤ) ^ M' * _ ≤ exp (plcN K L e (.inr v) : ℤ) ^ M' * 1 :=
            mul_le_mul' le_rfl h1
        _ = exp (-b (.inr v)) := by
          rw [mul_one, ← exp_nsmul]; simp [hbdef]
  -- the targets
  set mm : Plc K L e → ℤ := Sum.elim (fun v ↦ D (.inl v) + Bd * plcN K L e (.inl v))
    (fun v ↦ D (.inr v) - Bd * d * plcN K L e (.inr v)) with hmmdef
  have hdiff : ∀ s, mm s - b s = D s + Bd * plcN K L e s := by
    rintro (v | v)
    · simp [hmmdef, hbdef]
    · simp [hmmdef, hbdef, hM']; ring
  have hnn : ∀ s, 0 ≤ D s + Bd * plcN K L e s := fun s ↦ by
    have h1 := hBd s
    have h2 := plcN_pos he s
    have h3 : (Bd : ℤ) ≤ Bd * plcN K L e s := by
      have : (1 : ℤ) ≤ plcN K L e s := by exact_mod_cast h2
      nlinarith
    have h4 : -(D s) ≤ (D s).natAbs := by
      have := Int.natAbs_abs (D s); rw [Int.abs_eq_natAbs] at *; omega
    have : ((D s).natAbs : ℤ) ≤ Bd := by exact_mod_cast h1
    linarith
  set N0 := ∑ s, dg s * (mm s - b s).toNat with hN0
  have hN0z : (N0 : ℤ) = ∑ s, (dg s : ℤ) * D s + Bd * ((∑ a : PlcF K L e,
      (plcN K L e (.inl a) * dg (.inl a) : ℤ)) + ∑ b : PlcI K L, (plcN K L e (.inr b) * dg (.inr b) : ℤ)) := by
    rw [hN0, Nat.cast_sum]
    simp_rw [Nat.cast_mul, hdiff, Int.toNat_of_nonneg (hnn _)]
    rw [← Fintype.sum_sum_type (fun s ↦ (plcN K L e s * dg s : ℤ)), Finset.mul_sum,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun s _ ↦ by ring
  have hfr : finrank K A = ∑ i, r i := finrank_polyComb K w hli r
  have hfrz : ((n * M' : ℕ) : ℤ) + 1 ≤ finrank K A := by
    rw [hfr, Nat.cast_sum]
    calc ((n * M' : ℕ) : ℤ) + 1 ≤ ∑ i : Fin n, ((M' : ℤ) + es i + 1) := by
          have hs : ∑ i : Fin n, ((M' : ℤ) + es i + 1) = ∑ _i : Fin n, (M' : ℤ) +
              ∑ i, (es i + 1) := by
            rw [← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun i _ ↦ by ring
          rw [hs]
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          push_cast; linarith
      _ ≤ _ := Finset.sum_le_sum fun i _ ↦ Int.self_le_toNat _
  have hlt : N0 < finrank K A := by
    have h1 : (Bd : ℤ) * ∑ a : PlcF K L e, (plcN K L e (.inl a) * dg (.inl a) : ℤ) ≤ Bd * (n * d) :=
      mul_le_mul_of_nonneg_left hC1 (by positivity)
    have h2 : (Bd : ℤ) * ∑ b : PlcI K L, (plcN K L e (.inr b) * dg (.inr b) : ℤ) ≤ Bd * n :=
      mul_le_mul_of_nonneg_left hC2 (by positivity)
    have h3 : (N0 : ℤ) < finrank K A := by
      rw [hN0z, hD, mul_add]
      have : ((n * M' : ℕ) : ℤ) = n * Bd + n * (Bd * d) := by rw [hM']; push_cast; ring
      linarith
    exact_mod_cast h3
  obtain ⟨y, hyA, hy0, hym⟩ := exists_val_le_d hR.res mm N0 A b hb rfl hlt
  -- divide by `eᴺ`
  set ε := algebraMap K[X] L e with hε
  have hε0 : ε ≠ 0 := (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective K[X] L)).2 he
  refine ⟨y * (ε ^ Bd)⁻¹, mul_ne_zero hy0 (inv_ne_zero (pow_ne_zero _ hε0)), ⟨Bd, ?_⟩,
    fun s ↦ ?_⟩
  · rw [mul_comm, mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hε0), mul_one]
    exact hint y hyA
  rw [map_mul, map_inv₀, map_pow]
  rcases s with v | v
  · rw [plcVal_inl_e he]
    calc plcVal K L e (.inl v) y * (exp (-(plcN K L e (.inl v) : ℤ)) ^ Bd)⁻¹ ≤
          exp (-mm (.inl v)) * (exp (-(plcN K L e (.inl v) : ℤ)) ^ Bd)⁻¹ :=
          mul_le_mul' (hym _) le_rfl
      _ = exp (-D (.inl v)) := by
          rw [← exp_nsmul, ← exp_neg, ← exp_add]; congr 1; simp [hmmdef]; try ring
  · change plcVal K L e (.inr v) y * (v.1.valuation (AtInf L) (toInf ε) ^ Bd)⁻¹ ≤ _
    rw [hε, val_inr_e he]
    calc plcVal K L e (.inr v) y * (exp ((d * plcN K L e (.inr v) : ℕ) : ℤ) ^ Bd)⁻¹ ≤
          exp (-mm (.inr v)) * (exp ((d * plcN K L e (.inr v) : ℕ) : ℤ) ^ Bd)⁻¹ :=
          mul_le_mul' (hym _) le_rfl
      _ = exp (-D (.inr v)) := by
          rw [← exp_nsmul, ← exp_neg, ← exp_add]; congr 1; simp [hmmdef]; try ring

/-- **Genus `0`, at places of any degree: every vector of weighted degree `0` is a relation.** -/
theorem isRel_of_g0_d (S : Setup M θ k fs) (F : Type*) [Field F] [Algebra K[X] F]
    [IsFractionRing K[X] F] [Algebra F L] [IsScalarTower K[X] F L]
    (hsp : ⊤ ≤ Submodule.span F (Set.range fun i : Fin (k + 1) ↦ θ ^ (i : ℕ)))
    (hcl : ∀ x : L, IsIntegral K x → ∃ c : K, x = algebraMap K[X] L (C c))
    [Fintype (PlcF K L e)] [Fintype (PlcI K L)] (he : e ≠ 0)
    {dg : Plc K L e → ℕ} {r : (s : Plc K L e) → Fin (dg s) → L} (hR : PlcResD K L e dg r)
    {n : ℕ} (w : Fin n → L) (es : Fin n → ℤ) (hw : ∀ i, IsIntegral K[X] (w i))
    (hli : LinearIndependent K[X] w)
    (hpole : ∀ (m : ℕ) (p : Fin n → K[X]), (∀ i, p i = 0 ∨ ((p i).natDegree : ℤ) ≤ m + es i) →
      IntInf K L ((algebraMap K[X] L X ^ m)⁻¹ * ∑ i, algebraMap K[X] L (p i) * w i))
    (hg : 1 ≤ ∑ i, (es i + 1))
    (hC1 : ∑ a : PlcF K L e, (plcN K L e (.inl a) * dg (.inl a) : ℤ) ≤ n * e.natDegree)
    (hC2 : ∑ b : PlcI K L, (plcN K L e (.inr b) * dg (.inr b) : ℤ) ≤ n)
    (D : Plc K L e → ℤ) (hD : ∑ s, (dg s : ℤ) * D s = 0) :
    IsRel (algebraMap K[X] L) e (plcOrd K L e) D := by
  obtain ⟨x, hx0, hxa, hxv⟩ := exists_ge_of_g0_d he hR w es hw hli hpole hg hC1 hC2 D hD
  obtain ⟨x', hx'0, hx'a, hx'v⟩ := exists_ge_of_g0_d he hR w es hw hli hpole hg hC1 hC2
    (fun s ↦ -D s) (by simp only [mul_neg, Finset.sum_neg_distrib, hD, neg_zero])
  exact isRel_of_ge_pair S F hsp hcl D hx0 hxa hxv hx'0 hx'a hx'v

end Exists

section Bridge

variable (F : Type*) [Field F] [Algebra K[X] F] [IsFractionRing K[X] F] [Algebra F L]
  [IsScalarTower K[X] F L] [Algebra.IsSeparable F L]
variable (S : Setup M θ k fs)
  (hsp : ⊤ ≤ Submodule.span F (Set.range fun i : Fin (k + 1) ↦ θ ^ (i : ℕ)))
  {oW : Ord α} (G : Good M k oW) (Ob : Subalgebra K[X] L) (hO : ∀ x, x ∈ Ob ↔ x ∈ ordOf M θ k oW)

include S G hsp hO in
/-- **Genus `0` from the Riemann–Roch lattice of `Ō`, at places of any degree: every vector of
weighted degree `0` on the places over `e` and infinity is a relation.** `hgen`: the exponents
`eᵢ` of `rrLat` on the unit ideal have `Σ (eᵢ + 1) ≥ 1`. -/
theorem isRel_of_rrLat_d (hOb : ∀ x, x ∈ Ob ↔ IsIntegral K[X] x)
    (hcl : ∀ x : L, IsIntegral K x → ∃ c : K, x = algebraMap K[X] L (C c))
    {e : K[X]} (he : e ≠ 0) {dg : Plc K L e → ℕ} {r : (s : Plc K L e) → Fin (dg s) → L}
    (hR : PlcResD K L e dg r) {oI : Ord α}
    (hI : infBasis O (k + 1) fs = some oI) {o : Ord α} {es : List ℤ}
    (hr : rrLat O (k + 1) fs oW oI (idOne O (k + 1)) = some (o, es))
    (hgen : 1 ≤ ∑ i : Fin (k + 1), (es.getD i 0 + 1))
    {p : ℕ} (pl : Fin p ≃ Plc K L e) (D : Plc K L e → ℤ) (hD : ∑ i, (dg (pl i) : ℤ) * D (pl i) = 0) :
    IsRel (algebraMap K[X] L) e (plcOrd K L e) D := by
  classical
  have : NzUnit K L := nzUnit_field
  have : Finite (Plc K L e) := finite_plc he
  have : Fintype (PlcF K L e) :=
    @Fintype.ofFinite _ (Finite.of_injective (β := Plc K L e) _ Sum.inl_injective)
  have : Fintype (PlcI K L) :=
    @Fintype.ofFinite _ (Finite.of_injective (β := Plc K L e) _ Sum.inr_injective)
  have hD' : ∑ s, (dg s : ℤ) * D s = 0 := by
    rw [← Equiv.sum_comp pl (fun s ↦ (dg s : ℤ) * D s)]; exact hD
  obtain ⟨w, hw, hli, hspan, hpole⟩ := rrLat_basis F S hsp G Ob hO hOb hI hr
  obtain ⟨oI', -, ObI, II, hPI⟩ := infBasis_spec M F S hsp
  exact isRel_of_g0_d S F hsp hcl he hR w (fun i ↦ es.getD i 0) hw hli hpole hgen
    (sum_plcN_fin_le_d he hR w hw hspan) (sum_plcN_inf_le_d F S hsp e hR II hPI) D hD'

end Bridge

end VerifiedRisch.R2
