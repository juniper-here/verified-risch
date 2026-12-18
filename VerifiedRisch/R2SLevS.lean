import VerifiedRisch.R2SLev0
import VerifiedRisch.R2SLevK

/-!
# Level `k` of `levels` (milestone S5)

`levelsK_spec`: for `k < E` the entry `(k, l)` of `levels … a` is the coefficient of `Tᵏ` in the
expansion at infinity of the `l`-th coordinate of `esem a` on the basis `w̃`.
-/

open Polynomial

set_option linter.unusedSectionVars false

namespace VerifiedRisch.R2

open GPoly Ech

lemma single_zpow {K : Type*} [Field K] (z : ℤ) :
    (HahnSeries.single (-1 : ℤ) (1 : K)) ^ z = HahnSeries.single (-z) (1 : K) := by
  have hpow : ∀ n : ℕ, (HahnSeries.single (-1 : ℤ) (1 : K)) ^ n =
      HahnSeries.single (-(n : ℤ)) (1 : K) := fun n ↦ by
    simp [HahnSeries.single_pow]
  rcases Int.eq_nat_or_neg z with ⟨n, rfl | rfl⟩
  · rw [zpow_natCast, hpow]
  · rw [zpow_neg, zpow_natCast, hpow, neg_neg]
    refine inv_eq_of_mul_eq_one_right ?_
    rw [HahnSeries.single_mul_single]; simp

namespace ND

variable {K : Type*} [Field K] {F : Type*} [Field F] [Algebra K[X] F] [FaithfulSMul K[X] F]
  {L : Type*} [CommRing L] [Algebra K[X] L] [FaithfulSMul K[X] L] [NzUnit K L]
  [Algebra F L] [IsScalarTower K[X] F L] [Algebra K L] [IsScalarTower K K[X] L] {n : ℕ}
  (N : ND K F L n)

/-- The coordinate of `x` on `w̃ᵢ`. -/
noncomputable def crd (x : L) (i : Fin n) : F := N.b.repr x i * tE K F ^ (-N.e i)

lemma crd_eq {x : L} {c : Fin n → F} (h : x = ∑ i, algebraMap F L (c i) * N.wt i) (l : Fin n) :
    N.crd x l = c l := by
  rw [crd, h, sum_wt]
  have : ∑ i, algebraMap F L (c i * tE K F ^ N.e i) * N.b i =
      ∑ i, (c i * tE K F ^ N.e i) • N.b i := by simp only [Algebra.smul_def]
  rw [this, N.b.repr_sum_self, mul_assoc, ← zpow_add₀ tE_ne_zero, add_neg_cancel, zpow_zero,
    mul_one]

end ND

variable {α K : Type*} [Field K] [Differential K] {O : COps α} {M : CField α K O}
variable {F : Type*} [Field F] [Algebra K[X] F] [FaithfulSMul K[X] F]
  {L : Type*} [CommRing L] [Algebra K[X] L] [FaithfulSMul K[X] L] [NzUnit K L]
  [Algebra F L] [IsScalarTower K[X] F L] [Algebra K L] [IsScalarTower K K[X] L]
  {θ : L} {k : ℕ}

local notation "tp" => GPoly.toPoly M

/-- **Level `k₀` of `levels`**: the coefficient of `T^k₀` of the expansion of the coordinate. -/
theorem levelsK_spec {o : Ord α} (es : List ℤ) (E : ℕ)
    (hl : o.2.length = k + 1) (hs : ∀ r ∈ o.2, rsem M r ∈ supp (k + 1)) (hd : tp o.1 ≠ 0)
    (hdet : (matOf M (k + 1) o.2).det ≠ 0)
    (N : ND K F L (k + 1)) (hb : ∀ i : Fin (k + 1), N.b i = wv M θ k o i)
    (he : ∀ i : Fin (k + 1), N.e i = es.getD i 0)
    (expF' : F →+* LaurentSeries K) (hexp : ∀ p : K[X], expF' (algebraMap K[X] F p) = polyInf p)
    (a : El α) (ha : ElOk M k a) (l : Fin (k + 1)) (k₀ : ℕ)
    (hk : k₀ < E) :
    M.sem ((levels O (k + 1) o es E a).getD (k₀ * (k + 1) + l) O.zero) =
      (expF' (N.crd (esem M θ k a) l)).coeff (k₀ : ℤ) := by
  have hwt : ∀ m : Fin (k + 1),
      N.wt m = algebraMap F L (tE K F ^ es.getD m 0) * wv M θ k o m := fun m ↦ by
    rw [ND.wt, hb, he]
  obtain ⟨hh, hq⟩ := toW_spec' M (θ := θ) hl hs hd hdet a ha
  set q := toW O (k + 1) o a with hqdef
  rw [Finset.sum_range] at hq
  have hmap : ∀ p, algebraMap F L (algebraMap K[X] F p) = algebraMap K[X] L p := fun p ↦
    (IsScalarTower.algebraMap_apply K[X] F L p).symm
  set aF := algebraMap K[X] F with haF
  set cT : Fin (k + 1) → F := fun m ↦
    aF (rsem M q.2 m) * tE K F ^ (-es.getD m 0) / aF (tp q.1) with hcT
  have haF0 : aF (tp q.1) ≠ 0 :=
    (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective _ _)).2 hh
  have hu : algebraMap F L (aF (tp q.1))⁻¹ * algebraMap K[X] L (tp q.1) = 1 := by
    rw [← hmap, ← map_mul, inv_mul_cancel₀ haF0, map_one]
  have hsum : esem M θ k a = ∑ m, algebraMap F L (cT m) * N.wt m := by
    have hT : ∀ m : Fin (k + 1), algebraMap F L (tE K F ^ (-es.getD m 0)) *
        algebraMap F L (tE K F ^ es.getD m 0) = 1 := fun m ↦ by
      rw [← map_mul, ← zpow_add₀ tE_ne_zero]; simp
    calc esem M θ k a = algebraMap F L (aF (tp q.1))⁻¹ *
          (esem M θ k a * algebraMap K[X] L (tp q.1)) := by
          linear_combination (-(esem M θ k a)) * hu
      _ = algebraMap F L (aF (tp q.1))⁻¹ *
          ∑ m : Fin (k + 1), algebraMap K[X] L (rsem M q.2 m) * wv M θ k o m := by
        rw [hq]
      _ = _ := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        simp only [hcT, hwt, div_eq_mul_inv, map_mul, hmap]
        linear_combination (algebraMap F L (aF (tp q.1))⁻¹ * algebraMap K[X] L (rsem M q.2 m) *
          wv M θ k o m) * (-(hT m))
  rw [N.crd_eq hsum l]
  have hl' : (levels O (k + 1) o es E a).getD (k₀ * (k + 1) + l) O.zero =
      (expandInf O q.1 (ent l q.2) (-es.getD l 0) E).getD k₀ O.zero := by
    simp only [levels]
    rw [getD_map_range _ _ _ (by nlinarith [l.2]), Nat.mul_comm, Nat.mul_add_mod,
      Nat.mod_eq_of_lt l.2, Nat.mul_add_div (Nat.succ_pos k), Nat.div_eq_of_lt l.2, add_zero,
      getD_map_range _ _ _ l.2]
  rw [hl', sem_expandInf M q.1 (ent l q.2) _ E k₀ hk hh]
  simp only [hcT, rsem, map_div₀, map_mul, hexp, map_zpow₀, tE]
  have hX : expF' (algebraMap K[X] F X) = HahnSeries.single (-1 : ℤ) (1 : K) := by
    rw [hexp, polyInf, coe_eval₂RingHom, eval₂_X]
  rw [hX, single_zpow, neg_neg, div_eq_mul_inv]

end VerifiedRisch.R2
