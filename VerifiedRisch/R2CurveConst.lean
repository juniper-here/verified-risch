import VerifiedRisch.R2CurveSpec
import VerifiedRisch.R2InfOracleSpec
import VerifiedRisch.R2BoundDen
import VerifiedRisch.R2AnsCode
import VerifiedRisch.R2InfTop
import VerifiedRisch.NewConst

/-!
# The oracle over the constants meets the spec on the inner curve (milestone H6)

`sem_valInf_cz`: for `deg p ≤ deg q − a`, `valInf p q a` is the coefficient of `p` at `deg q − a`
over the leading coefficient of `q`; `resDeriv_sem_dTop`: the entries of `resDeriv` are `dTop`;
`curveSpec_const`: `curvePrde` with `constR` meets `OSpec` when `κ`'s derivation is zero.
-/

open Polynomial Differential

set_option linter.unusedSectionVars false

namespace VerifiedRisch.R2

open GPoly Ech

section Const

variable {α K : Type*} [Field K] [Differential K] {O : COps α} (M : CField α K O)

local notation "tp" => GPoly.toPoly M

/-- **`valInf` is a top coefficient** when the degree bound holds. -/
lemma sem_valInf_cz (p q : GPoly α) (a : ℤ)
    (hp : DegLe (tp p) ((tp q).natDegree - a)) :
    M.sem (valInf O p q a) = cz (tp p) ((tp q).natDegree - a) * (tp q).leadingCoeff⁻¹ := by
  by_cases hq : tp q = 0
  · simp only [valInf]
    split_ifs <;> simp [M.sem_zero, M.sem_mul, M.sem_inv, sem_lcP M q, hq]
  by_cases hp0 : tp p = 0
  · have : degZ O p < 0 := by rw [degZ_of_eq M p hp0]; omega
    simp only [valInf, this, ↓reduceIte, hp0, M.sem_zero]
    simp [cz]
  · have hd : degZ O p = (tp p).natDegree := degZ_of_ne M p hp0
    have hdq : degZ O q = (tp q).natDegree := degZ_of_ne M q hq
    have hd0 : ¬ degZ O p < 0 := by rw [hd]; omega
    simp only [valInf, hd0, ↓reduceIte]
    rw [hd, hdq]
    by_cases hE : ((tp p).natDegree : ℤ) + a = (tp q).natDegree
    · simp only [hE, ↓reduceIte]
      rw [M.sem_mul, M.sem_inv, sem_lcP M p, sem_lcP M q, show (tp q).natDegree - a =
        ((tp p).natDegree : ℤ) by omega]
      simp [cz, coeff_natDegree]
    · simp only [hE, ↓reduceIte, M.sem_zero]
      have hlt : (tp p).natDegree < ((tp q).natDegree - a).toNat := by
        by_contra hcon
        have := hp ((tp p).natDegree) (by omega)
        exact hp0 (leadingCoeff_eq_zero.1 this)
      unfold cz
      split_ifs with h0
      · rw [coeff_eq_zero_of_natDegree_lt hlt, zero_mul]
      · simp

lemma sem_wOverT (exp : Bool) (η : α) :
    M.sem (wOverT O (ktW O exp η)) = M.sem (ktW1 O exp η) := by
  have hq : tp ([O.zero, O.one] : GPoly α) = X := by
    simp [GPoly.toPoly_cons, GPoly.toPoly_nil, M.sem_zero, M.sem_one]
  have hb : DegLe (tp (ktW O exp η)) (((tp ([O.zero, O.one] : GPoly α)).natDegree : ℤ) - 0) := by
    rw [hq, tp_ktW M]
    intro l hl
    cases exp
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [coeff_C]
      simp only [show l ≠ 0 by simp at hl ⊢; omega, ↓reduceIte]
    · simp only [↓reduceIte]
      rw [coeff_C_mul, coeff_X]
      simp only [show 1 ≠ l by simp at hl ⊢; omega, ↓reduceIte, mul_zero]
  rw [wOverT, sem_valInf_cz M _ _ _ hb, hq, tp_ktW M]
  cases exp
  · simp [ktW1, cz, M.sem_zero]
  · simp [ktW1, cz]

/-- **The entries of `resDeriv` are those of `dTop`.** -/
lemma resDeriv_sem_dTop (n : ℕ) (fs : Row α) (exp : Bool) (η : α) (o : Ord α) (e : List ℤ)
    (i j : ℕ) (hi : i < n) (hj : j < n)
    (hM : DegLe (tp (mat (derivMat O n fs (ktW O exp η) o).2 i j))
      ((tp (derivMat O n fs (ktW O exp η) o).1).natDegree + e.getD j 0 - e.getD i 0)) :
    M.sem (((resDeriv O n fs (ktW O exp η) o e).getD i []).getD j O.zero) =
      dTop (M.sem (ktW1 O exp η)) (tp (derivMat O n fs (ktW O exp η) o).1)
        (fun i j ↦ tp (mat (derivMat O n fs (ktW O exp η) o).2 i j)) e i j := by
  rw [resDeriv, getD_map_range _ _ _ hi, getD_map_range _ _ _ hj]
  have h1 := sem_valInf_cz M (mat (derivMat O n fs (ktW O exp η) o).2 i j)
    (derivMat O n fs (ktW O exp η) o).1 (e.getD i 0 - e.getD j 0) (by
      rw [show ((tp (derivMat O n fs (ktW O exp η) o).1).natDegree : ℤ) -
        (e.getD i 0 - e.getD j 0) = (tp (derivMat O n fs (ktW O exp η) o).1).natDegree +
        e.getD j 0 - e.getD i 0 by ring]
      exact hM)
  unfold dTop
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte]
    rw [M.sem_add, h1, M.sem_mul, sem_intC M, sem_wOverT M]
    congr 2; ring_nf
  · simp only [hij, ↓reduceIte, add_zero]
    rw [h1]
    congr 2; ring_nf

end Const

section Thm

variable {β : Type*} {Pi : RischOps β} {O : COps (GFrac β)} {κ : Type*} [Field κ]
  [Differential κ] [CharZero κ] (R : RischField κ Pi) [Differential (RatFunc κ)]
  (M : CField (GFrac β) (RatFunc κ) O)

local notation "tp" => GPoly.toPoly R.M

/-- **No new constants** for `x′ = η` or `η x` over constants, `η ≠ 0`. -/
lemma noNewConst_ktW (hk : ∀ x : κ, x′ = 0) (expx : Bool) (ηx : β) (hη : R.M.sem ηx ≠ 0) :
    NoNewConst (tp (ktW Pi.O expx ηx)) := by
  rw [tp_ktW R.M]
  cases expx
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact (noNewConst_prim_iff _).2 fun y hy ↦ hη (by rw [← hy, hk])
  · simp only [↓reduceIte]
    refine (noNewConst_exp_iff _).2 fun m y hm hy hl ↦ ?_
    rw [Differential.logDeriv, hk, zero_div] at hl
    exact mul_ne_zero (Int.cast_ne_zero.2 hm) hη hl.symm

/-- **`curvePrde` with the oracle over the constants meets the spec** (`hcurve` for
`xOracle_spec`), for `κ` with the zero derivation, `x′ = η` or `η x`, `η ≠ 0`. -/
theorem curveSpec_const (k : ℕ) (expx : Bool) (ηx : β)
    (hinst : ‹Differential (RatFunc κ)› = ratFuncOfDeriv (tp (ktW Pi.O expx ηx)))
    (hsem : ∀ q, M.sem q = GFrac.sem R.M q) (hk : ∀ x : κ, x′ = 0) (hη : R.M.sem ηx ≠ 0)
    (hok : expx = true → R.ldrOk (R.M.sem ηx)) :
    CurveSpec (K := RatFunc κ) Pi M (k + 1) expx ηx
      (fun n fs o e ↦ constR Pi.O n expx ηx fs o e) := by
  have hW := noNewConst_ktW R hk expx ηx hη
  subst hinst
  let _ : Differential (RatFunc κ) := ratFuncOfDeriv (tp (ktW Pi.O expx ηx))
  refine curvePrde_spec R M k expx ηx _ hsem hW (fun p ↦ ?_) hW hok fun fs o e _ hM ↦ ?_
  · rw [ratFuncOfDeriv_algebraMap]
  · exact constPrde_spec R.M (k + 1) hk _ _ fun i hi j hj ↦
      (resDeriv_sem_dTop R.M (k + 1) fs expx ηx o e i j hi hj (hM i hi j hj)).symm

end Thm

end VerifiedRisch.R2
