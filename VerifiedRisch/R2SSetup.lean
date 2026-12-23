import VerifiedRisch.R2InfRam
import VerifiedRisch.R2InvOk
import VerifiedRisch.R2SDeriv
import VerifiedRisch.ExpIntegrate
import VerifiedRisch.R2RamLev
import VerifiedRisch.R2CheckSpec

/-!
# The `Setup` of the `s`-curve (milestone S2)

`spread` is `p ↦ p(Xᴱ)` (`toPoly_spread`), so `rsem` of the `s`-curve's row `fs.map (spread O E)`
is `expand E (rsem fs)`, the coefficients of `SB`'s equation (`rsem_spread_row`). Then `SB` is a
`Setup` for `fsS` with `θ = Y` (`sSetup`), `sPoly` is separable when `L / F` is
(`sPoly_separable`: it is `minpoly θ`, mapped along `X ↦ Xᴱ`), and `invOk` holds for `F_Y`
(`sInvOk`, from `invOk_of_isUnit`). `ramData_some`: what `ramData` returns.
-/

open Polynomial Differential

set_option linter.unusedSectionVars false

namespace VerifiedRisch.R2

open GPoly Ech

variable {α K : Type*} [Field K] [Differential K] {O : COps α} (M : CField α K O)

/-- `spread` is `p ↦ p(Xᴱ)`. -/
lemma toPoly_spread {E : ℕ} (hE : 0 < E) (p : GPoly α) :
    toPoly M (spread O E p) = expand K E (toPoly M p) := by
  ext i
  rw [coeff_toPoly_sem, coeff_expand hE, coeff_toPoly_sem]
  unfold spread
  by_cases hp : p.isEmpty
  · have : p = [] := List.isEmpty_iff.1 hp
    subst this
    simp [M.sem_zero]
  · have hlen : 0 < p.length := List.length_pos_iff.2 (fun h ↦ hp (by simp [h]))
    simp only [hp, Bool.false_eq_true, ↓reduceIte]
    by_cases hi : i < (p.length - 1) * E + 1
    · rw [gdMapRange _ _ _ hi]
      by_cases hd : E ∣ i
      · simp [hd, Nat.mod_eq_zero_of_dvd hd]
      · simp [hd, M.sem_zero, show i % E ≠ 0 from fun h ↦ hd (Nat.dvd_of_mod_eq_zero h)]
    · rw [List.getD_eq_default _ _ (by simpa using by omega)]
      by_cases hd : E ∣ i
      · simp only [hd, ↓reduceIte]
        rw [List.getD_eq_default _ _ ?_]
        obtain ⟨c, rfl⟩ := hd
        rw [Nat.mul_div_cancel_left _ hE]
        by_contra hc
        have : c ≤ p.length - 1 := by omega
        have h1 := Nat.mul_le_mul_left E this
        rw [mul_comm E (p.length - 1)] at h1
        omega
      · simp [hd, M.sem_zero]

variable {E : ℕ} (hE : 0 < E) {k : ℕ} (fs : Row α)

include hE in
lemma rsem_spread_row (j : ℕ) :
    rsem M (fs.map (spread O E)) j = expand K E (rsem M fs j) := by
  have h0 : spread O E ([] : GPoly α) = [] := by simp [spread]
  simp only [rsem, ent]
  rw [← h0, List.getD_map, h0, toPoly_spread M hE]

include hE in
theorem sSetup (hfs : rsem M fs ∈ supp (k + 1)) :
    Setup M (SB.Y : SB K k E (rsem M fs)) k (fs.map (spread O E)) where
  hfs j hj := by rw [rsem_spread_row M hE, hfs j hj, map_zero]
  hθ := by
    simp only [rsem_spread_row M hE]
    exact SB.Y_pow
  hli := SB.powBasis_li

section Sep

variable (F : Type*) [Field F] [Algebra K[X] F] [IsFractionRing K[X] F]
  {L : Type*} [CommRing L] [IsReduced L] [IsArtinianRing L] [Algebra K[X] L] [FaithfulSMul K[X] L] [Algebra F L]
  [IsScalarTower K[X] F L] [Algebra.IsSeparable F L] [FiniteDimensional F L]
  {θ : L} {fs : Row α}

include hE F in
/-- **The equation of the `s`-curve is separable.** -/
theorem sPoly_separable (S : Setup M θ k fs) :
    (sPoly K k E (rsem M fs)).Separable := by
  set Pf : F[X] := X ^ (k + 1) + ∑ j ∈ Finset.range (k + 1),
    C (algebraMap K[X] F (rsem M fs j)) * X ^ j with hPf
  have hli := S.hli.localization F (nonZeroDivisors K[X])
  have hmon : Pf.Monic := by
    refine Polynomial.monic_X_pow_add ?_
    refine lt_of_le_of_lt (Polynomial.degree_sum_le _ _) ?_
    rw [Finset.sup_lt_iff (WithBot.bot_lt_coe _)]
    intro j hj
    refine lt_of_le_of_lt (Polynomial.degree_C_mul_X_pow_le _ _) ?_
    exact_mod_cast Finset.mem_range.1 hj
  have hdeg : Pf.natDegree = k + 1 := by
    rw [hPf, Polynomial.natDegree_add_eq_left_of_degree_lt, Polynomial.natDegree_X_pow]
    rw [Polynomial.degree_X_pow]
    refine lt_of_le_of_lt (Polynomial.degree_sum_le _ _) ?_
    rw [Finset.sup_lt_iff (WithBot.bot_lt_coe _)]
    intro j hj
    refine lt_of_le_of_lt (Polynomial.degree_C_mul_X_pow_le _ _) ?_
    exact_mod_cast Finset.mem_range.1 hj
  have hroot : aeval θ Pf = 0 := by
    have := S.hθ
    simp only [hPf, map_add, map_pow, aeval_X, map_sum, map_mul, aeval_C]
    simp only [← IsScalarTower.algebraMap_apply K[X] F L]
    rw [this, neg_add_cancel]
  have hint : IsIntegral F θ := Algebra.IsIntegral.isIntegral θ
  have hmin : minpoly F θ = Pf := by
    symm
    refine Polynomial.eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hint) hmon
      (minpoly.dvd F θ hroot) ?_
    rw [hdeg]
    by_contra hlt
    push Not at hlt
    have hm := minpoly.aeval F θ
    have hsum : aeval θ (minpoly F θ) = ∑ i : Fin (k + 1),
        (minpoly F θ).coeff i • θ ^ (i : ℕ) := by
      rw [aeval_eq_sum_range' (by omega : (minpoly F θ).natDegree < k + 1),
        Fin.sum_univ_eq_sum_range (fun i ↦ (minpoly F θ).coeff i • θ ^ i)]
    rw [hsum] at hm
    have h0 := Fintype.linearIndependent_iff.1 hli _ hm
    have : minpoly F θ = 0 := by
      ext i
      by_cases hi : i < k + 1
      · simpa using h0 ⟨i, hi⟩
      · rw [coeff_eq_zero_of_natDegree_lt (by omega)]; rfl
    exact (minpoly.ne_zero hint) this
  have hsepθ : (minpoly F θ).Separable := Algebra.IsSeparable.isSeparable F θ
  rw [hmin] at hsepθ
  have hinj : Function.Injective ((algebraMap K[X] (RatFunc K)).comp (expand K E).toRingHom) :=
    (IsFractionRing.injective K[X] (RatFunc K)).comp (expand_injective hE)
  have := Polynomial.Separable.map (S := RatFunc K) hsepθ (f := IsFractionRing.lift hinj)
  convert this using 1
  rw [hPf, sPoly]
  simp only [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_sum,
    Polynomial.map_mul, Polynomial.map_C]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [IsFractionRing.lift_algebraMap]
  rfl

end Sep

section FY

variable {L : Type*} [CommRing L] [Algebra K[X] L] (θ : L) (fs : Row α)

/-- `F_Y(θ)` as a sum. -/
lemma sEv_fYRow (hfs : rsem M fs ∈ supp (k + 1)) :
    ev M θ (k + 1) (fYRow O (k + 1) fs) = ∑ j ∈ Finset.range (k + 1),
      algebraMap K[X] L (rsem M fs j) * ((j : L) * θ ^ (j - 1)) + ((k + 1 : ℕ) : L) * θ ^ k := by
  have hA : ∑ j ∈ Finset.range (k + 1), algebraMap K[X] L (rsem M fs j) * ((j : L) * θ ^ (j - 1)) =
      ∑ j ∈ Finset.range (k + 1), algebraMap K[X] L (rsem M (rowY O k fs) j) * θ ^ j := by
    rw [Finset.sum_range_succ', Finset.sum_range_succ, rsem_rowY]
    simp only [show k < k + 1 by omega, ↓reduceIte]
    rw [hfs (k + 1) le_rfl]
    simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero, map_zero, zero_mul]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [rsem_rowY]
    simp only [show j < k + 1 by simp at hj; omega, ↓reduceIte]
    simp only [map_mul, map_natCast, Nat.add_sub_cancel]
    push_cast; ring
  rw [hA]
  simp only [ev]
  rw [Finset.sum_congr rfl fun j hj ↦ by rw [rsem_fYRow M k (O := O) fs hfs j
    (Finset.mem_range.mp hj)]]
  simp only [map_add, add_mul, Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_eq_single k (fun j _ hj ↦ by simp [hj]) (by simp)]
  simp

end FY

lemma SB.aeval_derivative_sPoly {p : ℕ → K[X]} :
    aeval (SB.Y : SB K k E p) (derivative (sPoly K k E p)) =
    ∑ j ∈ Finset.range (k + 1), algebraMap K[X] (SB K k E p) (expand K E (p j)) *
      ((j : SB K k E p) * SB.Y ^ (j - 1)) + ((k + 1 : ℕ) : SB K k E p) * SB.Y ^ k := by
  have hd : derivative (sPoly K k E p) = C ((k + 1 : ℕ) : RatFunc K) * X ^ k +
      ∑ j ∈ Finset.range (k + 1), C (algebraMap K[X] (RatFunc K) (expand K E (p j)) * j) *
        X ^ (j - 1) := by
    unfold sPoly
    rw [derivative_add, derivative_X_pow, derivative_sum]
    simp only [derivative_C_mul_X_pow, Nat.add_sub_cancel]
  rw [hd]
  simp only [map_add, map_sum, map_mul, aeval_C, map_pow, aeval_X, map_natCast]
  rw [add_comm]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [IsScalarTower.algebraMap_apply K[X] (RatFunc K) (SB K k E p)]
  simp [mul_assoc]

include hE in
theorem sInvOk (hfs : rsem M fs ∈ supp (k + 1)) (hsep : (sPoly K k E (rsem M fs)).Separable) :
    invOk O (k + 1) (fs.map (spread O E))
      ([O.one], fYRow O (k + 1) (fs.map (spread O E))) = true := by
  have S := sSetup M hE fs hfs
  have hsupp : rsem M (fs.map (spread O E)) ∈ supp (k + 1) := S.hfs
  have h1 : ElOk M k (([O.one], fYRow O (k + 1) (fs.map (spread O E))) : El α) :=
    ⟨by simp [M.sem_one], mkRow_supp M k _⟩
  refine invOk_of_isUnit M S _ h1 ?_
  show IsUnit (ev M _ (k + 1) (fYRow O (k + 1) (fs.map (spread O E))))
  rw [sEv_fYRow M _ _ hsupp]
  simp only [rsem_spread_row M hE]
  rw [← SB.aeval_derivative_sPoly]
  exact isUnit_iff_exists_inv.2 ⟨_, by
    rw [mul_comm]
    exact derivInv_mul (sPoly K k E (rsem M fs)) hsep⟩

section RD

variable (n : ℕ) (fs : Row α) (exp : Bool) (η : α) (o : Ord α) (e : List ℤ) (E : ℕ)

/-- What `ramData` returns: the `s`-curve's equation and a normal basis of it. -/
lemma ramData_some {r : RamData α} (h : ramData O n fs exp η o e E = some r) :
    r.fsS = fs.map (spread O E) ∧ normBasis O n r.fsS = some (r.oS, r.eS) ∧
      r.w1E = (if exp then O.mul η (O.inv (O.natCast E)) else O.zero) := by
  unfold ramData at h
  simp only [Option.pure_def, Option.bind_eq_bind] at h
  rcases hb : normBasis O n (fs.map (spread O E)) with _ | ⟨oS, eS⟩
  · simp [hb] at h
  · simp only [hb, Option.bind_some, Option.some.injEq] at h
    subst h
    exact ⟨rfl, hb, rfl⟩

/-- `s′/s` data: `m` with `D s = w / m` (`m = 1` for `t′ = η t`, `s^(E−1)` for `t′ = η`). -/
def ramM (O : COps α) (exp : Bool) (E : ℕ) : GPoly α :=
  if exp then [O.one] else GPoly.monomial O (E - 1) O.one

/-- `w` with `D s = w / m`. -/
def ramW (O : COps α) (exp : Bool) (η : α) (E : ℕ) : GPoly α :=
  if exp then [O.zero, O.mul η (O.inv (O.natCast E))] else [O.mul η (O.inv (O.natCast E))]

/-- `m θ′` on the `s`-curve, from the spread of `θ′` of the original curve. -/
def ramThp (O : COps α) (exp : Bool) (η : α) (E n : ℕ) (fs : Row α) : El α :=
  ((spreadEl O E (thetaD O n fs (ktW O exp η))).1,
    rSmul O (ramM O exp E) (spreadEl O E (thetaD O n fs (ktW O exp η))).2)

/-- The embedding and the derivation levels `ramData` returns. -/
lemma ramData_iota_C {r : RamData α} (h : ramData O n fs exp η o e E = some r) :
    r.iota = iotaM O n o e r.oS r.eS E ∧
      r.C = derivLevels O n r.fsS r.oS r.eS E (ramM O exp E) (dPs O (ramM O exp E)
        (ramW O exp η E)) (ramThp O exp η E n fs) := by
  unfold ramData at h
  simp only [Option.pure_def, Option.bind_eq_bind] at h
  rcases hb : normBasis O n (fs.map (spread O E)) with _ | ⟨oS, eS⟩
  · simp [hb] at h
  · simp only [hb, Option.bind_some, Option.some.injEq] at h
    subst h
    exact ⟨rfl, rfl⟩

end RD

end VerifiedRisch.R2
