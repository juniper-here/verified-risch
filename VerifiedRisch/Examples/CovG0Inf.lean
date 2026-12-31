import VerifiedRisch.R2CoverG0Step
import VerifiedRisch.Examples.CovG0

/-!
# Covering logarithms computed by `covG0`: a place at infinity of degree `2`

As in `Examples.CovG0`, over `ℚ(x)`: `CovAt` for the computed logarithms (`covAt_c`), and `ConstCovers` with every
premise of `CovAt` proved (`cov_c`).

**`y² = 2x² + 1`, `e = x`.** Over `x = 0`, `y = ±1`: two places with residue field `ℚ`. At infinity, `(y/x)² = 2`:
one place of degree `2`, residue field `ℚ(√2)`, with the constant `1 + √2`. The residue constants are
`z − 1` and `z² − 2z − 1`; the search adjoins a root of `z² − 2z − 1` in its first round, after which they split:
`H = γ² − 2γ − 1` (`γ = 1 ± √2`). The logarithms are those of `x(γ − 1) − y − 1`, `−x(γ − 1) + y − 1`,
`1` and `x − y(γ − 1)/2`, linear in `1, x, y` over `ℚ(√2)`.
-/

open Polynomial Differential

namespace VerifiedRisch.Examples.CovG0Inf

open R2 Ech

/-! ### Irreducible polynomials are not a constant times a square -/

lemma not_const_mul_sq_irr {K : Type*} [Field K] {A : K[X]} (hA : Irreducible A) (c : K) (b : RatFunc K) :
    algebraMap K (RatFunc K) c * b ^ 2 ≠ algebraMap K[X] (RatFunc K) A := by
  intro h
  have hp := hA.prime
  have hb := RatFunc.num_div_denom b
  have hq : b.denom ≠ 0 := b.denom_ne_zero
  have hq' : algebraMap K[X] (RatFunc K) b.denom ≠ 0 := RatFunc.algebraMap_ne_zero hq
  have key : C c * b.num ^ 2 = A * b.denom ^ 2 := by
    apply RatFunc.algebraMap_injective K
    rw [← hb, div_pow, mul_div_assoc', div_eq_iff (pow_ne_zero 2 hq')] at h
    simpa [RatFunc.algebraMap_C, map_mul, map_pow] using h
  have hdc : ¬ A ∣ C c := fun hd ↦ by
    by_cases hc : c = 0
    · rw [hc, C_0, zero_mul] at key
      exact hq (pow_eq_zero_iff two_ne_zero |>.1 ((mul_eq_zero.1 key.symm).resolve_left hA.ne_zero))
    · exact hA.not_isUnit (isUnit_of_dvd_unit hd (isUnit_C.2 (Ne.isUnit hc)))
  have h1 : A ∣ b.num := hp.dvd_of_dvd_pow ((hp.dvd_or_dvd ⟨_, key⟩).resolve_left hdc)
  obtain ⟨r, hr⟩ := h1
  have h2 : b.denom ^ 2 = A * (C c * r ^ 2) := by
    apply mul_left_cancel₀ hA.ne_zero
    rw [← key, hr]; ring
  have h3 : A ∣ b.denom := hp.dvd_of_dvd_pow ⟨_, h2⟩
  exact hA.not_isUnit ((RatFunc.isCoprime_num_denom b).isUnit_of_dvd' ⟨r, hr⟩ h3)

/-- With no new constants, an irreducible polynomial of `K[t]` is not a constant times a square in `K(t)`. -/
lemma not_const_mul_sq_irr' {K : Type*} [Field K] [Differential K] {W : K[X]} (hW : NoNewConst W) {A : K[X]}
    (hA : Irreducible A) : letI := ratFuncOfDeriv W
    ∀ c b : RatFunc K, c′ = 0 → c * b ^ 2 ≠ algebraMap K[X] (RatFunc K) A := by
  intro c b hc
  obtain ⟨c, rfl⟩ := hW c hc
  exact not_const_mul_sq_irr hA c b

/-- `x` and `1/x` are not squares in `ℚ(x)`. -/
lemma not_sq_X {K : Type*} [Field K] (s : RatFunc K) : s ^ 2 ≠ RatFunc.X := by
  have h := not_const_mul_sq (K := K) (x := RatFunc.X) (by rw [RatFunc.intDegree_X]; exact odd_one) 1 s
  rwa [map_one, one_mul] at h

lemma not_sq_X_inv {K : Type*} [Field K] (s : RatFunc K) : s ^ 2 ≠ RatFunc.X⁻¹ := by
  have h := not_const_mul_sq (K := K) (x := RatFunc.X⁻¹) (by
    rw [RatFunc.intDegree_inv, RatFunc.intDegree_X]; exact ⟨-1, by norm_num⟩) 1 s
  rwa [map_one, one_mul] at h

lemma irreducible_X_sq_sub_C {K : Type*} [Field K] {d : K} (hd : ∀ s : K, s ^ 2 ≠ d) : Irreducible (X ^ 2 - C d) :=
  X_pow_sub_C_irreducible_of_prime Nat.prime_two hd

lemma irreducible_C_mul_X_sq_sub_one {K : Type*} [Field K] {d : K} (hd0 : d ≠ 0) (hd : ∀ s : K, s ^ 2 ≠ d⁻¹) :
    Irreducible (C d * X ^ 2 - 1) := by
  have h : C d * X ^ 2 - 1 = C d * (X ^ 2 - C d⁻¹) := by
    rw [mul_sub, ← C_mul, mul_inv_cancel₀ hd0, C_1]
  rw [h]
  exact (irreducible_isUnit_mul (isUnit_C.2 (Ne.isUnit hd0))).2 (irreducible_X_sq_sub_C hd)

/-- `2x² + 1` is irreducible over `ℚ`: it has no rational root. -/
lemma irreducible_2X2_add_1 : Irreducible (C (2 : ℚ) * X ^ 2 + 1) := by
  have hd : (C (2 : ℚ) * X ^ 2 + 1).natDegree = 2 := by
    rw [natDegree_add_eq_left_of_natDegree_lt] <;> simp
  refine Polynomial.irreducible_of_degree_le_three_of_not_isRoot (by rw [hd]; decide) fun r hr ↦ ?_
  simp only [IsRoot, eval_add, eval_mul, eval_C, eval_pow, eval_X, eval_one] at hr
  nlinarith [sq_nonneg r]

/-! ### `ℚ → ℚ(x)`, the curve `y² = 2x² + 1` -/

/-- `2x² + 1`. -/
def ac : GFrac ℚ := ([1, 0, 2], [1])

/-- `y² − (2x² + 1)`. -/
abbrev Fc : GPoly (GFrac ℚ) := sqrtC (ratOps.O.nmonomial (ktW ratOps.O false ratOps.O.one)) ac

/-- `K₂ = ℚ`. -/
abbrev Gc : GPoly ℚ := (closExt ratOps false ratOps.O.one Fc).1

/-- The curve over `K₂(x)`. -/
def Fc2 : GPoly (GFrac (GPoly ℚ)) := stepPoly ratOps CovG0.X0 false ratOps.O.one CovG0.Dx Fc

/-- `K₂(x)`. -/
def Oc2 : COps (GFrac (GPoly ℚ)) := (ratOps.O.algExt Gc).nmonomial (ktW (ratOps.O.algExt Gc) false (CovG0.Dx.eta Gc))

/-- The row of the curve. -/
def fsc : Row (GPoly ℚ) := scaleRow 2 (algOps ratOps CovG0.X0 Gc) Oc2 (scaleDen 2 (algOps ratOps CovG0.X0 Gc) Oc2 Fc2) Fc2

/-- `e = x`. -/
def ec : GPoly (GPoly ℚ) := [[], [1]]

abbrev OC : COps (GPoly ℚ) := ratOps.O.algExt Gc
abbrev XC : ExtOps (GPoly ℚ) := CovG0.X0.alg ratOps.O Gc

/-- `H = γ² − 2γ − 1`. -/
def Hc : GPoly (GPoly ℚ) := [[-1], [-2], [1]]

lemma fsc_eq : fsc = [[[-1], [], [-2]], []] := by decide +kernel

/-! The search for `H`. -/

/-- The residue constants: `z − 1` at the places of degree `1`, `z² − 2z − 1` (of `1 + √2`) at infinity. -/
def Pc : List (GPoly (GPoly ℚ)) := [[[-1], [1]], [[-1], [1]], [[-1], [1]], [[-1], [-2], [1]]]

lemma cst_c : cstPolys OC XC 2 fsc ec = Pc := by decide +kernel

lemma big0_c : bigFac OC XC [OC.zero, OC.one] Pc = some [[[-1]], [[-2]], [[1]]] := by decide +kernel

lemma tp0_c : towerPrim OC [OC.zero, OC.one] [[[-1]], [[-2]], [[1]]] = some ([[], [1]], Hc) := by decide +kernel

lemma big1_c : bigFac OC XC Hc Pc = none := by decide +kernel

lemma covH_c : covH OC XC 2 fsc ec = Hc := by
  rw [covH, cst_c, show (Pc.map fun q ↦ (GPoly.trim OC q).length).sum + 1 = 9 + 1 by decide +kernel, splitH, big0_c]
  simp only [tp0_c]
  rw [show (9 : ℕ) = 8 + 1 from rfl, splitH, big1_c]

/-- The order over `K' = ℚ(γ)`. -/
def Wc : R2.Ord (GPoly (GPoly ℚ)) := ([[[1]]], [[[[[1]]], []], [[], [[[1]]]]])

lemma oW_c : oWH OC 2 fsc Hc = Wc := by decide +kernel

lemma fac_c : ResF.dedupP (OC.algExt Hc) ((XC.alg OC Hc).fac (liftK ec)) = [[[], [[1]]]] := by decide +kernel

/-- The row and the order at infinity. -/
def IFc : Row (GPoly (GPoly ℚ)) := [[[[-2]], [[]], [[-1]]], [[], []]]

def OIc : R2.Ord (GPoly (GPoly ℚ)) := ([[[1]]], [[[[[1]]], []], [[], [[[1]]]]])

/-- The multiplication tables, finite and at infinity. -/
def Tc : List (List (Row (GPoly (GPoly ℚ)))) := [[[[[[1]]], []], [[], [[[1]]]]], [[[], [[[1]]]], [[[[1]], [], [[2]]], []]]]
def TIc : List (List (Row (GPoly (GPoly ℚ)))) := [[[[[[1]]], []], [[], [[[1]]]]], [[[], [[[1]]]], [[[[2]], [], [[1]]], []]]]

lemma infFs_c : infFs (OC.algExt Hc) 2 (fsc.map liftK) = IFc := by decide +kernel

lemma oBInf_c : oBInf (OC.algExt Hc) 2 (fsc.map liftK) = OIc := by decide +kernel

lemma TI_c : table (OC.algExt Hc) 2 IFc OIc = TIc := by
  decide +kernel

/-! The genus-`0` check over `K₂ = ℚ`. -/

lemma g0Chk_c : g0Chk 2 OC fsc ((intBasisT OC 2 fsc).getD ([], [])) = true := by
  rw [fsc_eq]
  decide +kernel

/-! The logarithms. -/

/-- `x(γ − 1) − y − 1`, `−x(γ − 1) + y − 1`, `1`, `x − y(γ − 1)/2`. -/
def usc : List (List (El (GPoly ℚ))) :=
  [[([[1]], [[[-1], [-1]], [[-1]]]), ([[1]], [[[], [1]], []])], [([[1]], [[[-1], [1]], [[1]]]), ([[1]], [[[], [-1]], []])], [([[1]], [[[1]], []]), ([[1]], [[], []])], [([[1]], [[[], [1]], [[1 / 2]]]), ([[1]], [[], [[-1 / 2]]])]]

/-- The places: two over `x = 0`, two at infinity over `ℚ(γ)`. -/
def Ic1 : Idl (GPoly (GPoly ℚ)) := ([[[1]]], [[[[[1]]], [[[1]]]], [[], [[], [[-1]]]]])
def Ic2 : Idl (GPoly (GPoly ℚ)) := ([[[1]]], [[[[[-1]]], [[[1]]]], [[], [[], [[1]]]]])
def Ic3 : Idl (GPoly (GPoly ℚ)) := ([[[1]]], [[[[[-1], [1]]], [[[1]]]], [[], [[], [[1 / 2], [-1 / 2]]]]])
def Ic4 : Idl (GPoly (GPoly ℚ)) := ([[[1]]], [[[[[1], [-1]]], [[[1]]]], [[], [[], [[-1 / 2], [1 / 2]]]]])

lemma pc_c : placeCodesP (OC.algExt Hc) 2 (XC.alg OC Hc).fac (fsc.map liftK) Wc [[], [[1]]] = [(Ic1, 1), (Ic2, 1)] := by
  decide +kernel

lemma finW_c : finW (OC.algExt Hc) 2 (XC.alg OC Hc).fac (fsc.map liftK) Wc (liftK ec) = [(Ic1, 1), (Ic2, 1)] := by
  rw [finW, fac_c, codesOverP, List.flatMap_cons, List.flatMap_nil, pc_c]
  rfl

lemma infW_c : infW (OC.algExt Hc) 2 (XC.alg OC Hc).fac (fsc.map liftK) = [(Ic3, 1), (Ic4, 1)] := by
  rw [infW, infFs_c, oBInf_c]
  decide +kernel

/-! The weighted divisors, as codes, entry by entry. -/

def Jc0 : Idl (GPoly (GPoly ℚ)) × R2.Ord (GPoly (GPoly ℚ)) :=
  (([[], [[-1]]], [[[[], [[1]]], [[], [[1]]]], [[], [[], [], [[1]]]]]), [[], [[-1]]], [[[[[-1], [1]]], [[[-1]]]], [[[], []], [[], [[-1]]]]])

def Jc1 : Idl (GPoly (GPoly ℚ)) × R2.Ord (GPoly (GPoly ℚ)) :=
  (([[], [[1]]], [[[[], [[-1]]], [[], [[1]]]], [[], [[], [], [[-1]]]]]), [[], [[-1]]], [[[[[-1], [1]]], [[[-1]]]], [[[], []], [[], [[-1]]]]])

def Jc2 : Idl (GPoly (GPoly ℚ)) × R2.Ord (GPoly (GPoly ℚ)) :=
  (([[[1]]], [[[[[1]]], []], [[], [[[1]]]]]), [[], [], [], [], [], [], [[-4], [4]]], [[[[], [], [], [], [], [], [[8]]], [[], [], [], [], [], [], []]], [[[], [], [], [], [], [], []], [[], [], [], [], [], [], [[8]]]]])

def Jc3 : Idl (GPoly (GPoly ℚ)) × R2.Ord (GPoly (GPoly ℚ)) :=
  (([[[1]]], [[[[[1]]], []], [[], [[[1]]]]]), [[], [], [], [], [], [], [[-4], [4]]], [[[[], [], [], [], [], [[-4], [4]]], [[], [], [], [], [], [[-4]]]], [[[], [], [], [], [], [], [], []], [[], [], [], [], [], [], [], [[-2], [2]]]]])

/-- The weighted divisors. -/
def Jsc : List (Idl (GPoly (GPoly ℚ)) × R2.Ord (GPoly (GPoly ℚ))) := [Jc0, Jc1, Jc2, Jc3]

/-- The unit ideal. -/
def Id2 : Idl (GPoly (GPoly ℚ)) := ([[[1]]], [[[[[1]]], []], [[], [[[1]]]]])

lemma idOne_c : idOne (OC.algExt Hc) 2 = Id2 := by decide +kernel
lemma T_c : table (OC.algExt Hc) 2 (fsc.map liftK) Wc = Tc := by decide +kernel
lemma add_c1 : addCode (OC.algExt Hc) 2 Tc Ic1 Id2 = Jc0.1 := by decide +kernel
lemma add_c2 : addCode (OC.algExt Hc) 2 Tc Ic2 Id2 = Jc1.1 := by decide +kernel
lemma lat_c0 : idLat (OC.algExt Hc) 2 OIc (subCode (OC.algExt Hc) 2 TIc Ic3 Id2) = Jc0.2 := by decide +kernel
lemma lat_c2 : idLat (OC.algExt Hc) 2 OIc (subCode (OC.algExt Hc) 2 TIc Ic3 (addCode (OC.algExt Hc) 2 TIc Ic3 Id2)) = Jc2.2 := by
  decide +kernel
lemma lat_c3 : idLat (OC.algExt Hc) 2 OIc (subCode (OC.algExt Hc) 2 TIc Ic3 (addCode (OC.algExt Hc) 2 TIc Ic4 Id2)) = Jc3.2 := by
  decide +kernel

lemma wJs_c : wJs (OC.algExt Hc) 2 (XC.alg OC Hc).fac (fsc.map liftK) Wc (liftK ec) = Jsc := by
  rw [wJs, finW_c, infW_c, infFs_c, oBInf_c, TI_c, T_c, idOne_c]
  simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.getD_cons_zero, Function.iterate_one]
  rw [add_c1, add_c2, lat_c0, lat_c2, lat_c3]
  rfl

lemma us_c : (wUs (OC.algExt Hc) 2 (XC.alg OC Hc).fac (fsc.map liftK) (oWH OC 2 fsc Hc) (liftK ec)).map (splitEl OC 2 Hc) =
    usc := by
  rw [wUs, oW_c, wJs_c]
  decide +kernel

/-- **What `covG0` computes.** -/
theorem val_c : covFunG0 ratOps CovG0.X0 Gc 2 fsc ec [] = (Hc, usc) := by
  simp only [covFunG0, covG0, covH_c]
  rw [us_c]

/-! ### `ConstCovers`, every hypothesis proved -/

lemma sem_ac : GFrac.sem ratRischField.M ac = algebraMap ℚ[X] (RatFunc ℚ) (C 2 * X ^ 2 + 1) := by
  have h1 : GPoly.toPoly ratRischField.M ([1, 0, 2] : GPoly ℚ) = C 2 * X ^ 2 + 1 := by
    change C (1 : ℚ) + X * (C 0 + X * (C 2 + X * 0)) = _
    simp only [map_one, map_zero, zero_add, mul_zero, add_zero]
    ring
  have h2 : GPoly.toPoly ratRischField.M ([1] : GPoly ℚ) = 1 := by
    change C (1 : ℚ) + X * 0 = _
    simp
  simp only [GFrac.sem, ac, h1, h2, map_one, div_one]

lemma deg_c : degOf Oc2 Fc2 = 1 + 1 := by decide +kernel

lemma ec_ne [Fact (Irreducible (GPoly.toPoly ratRischField.M Gc))] [Fact (GPoly.toPoly ratRischField.M Gc).Monic] :
    GPoly.toPoly (algM ratRischField.M Gc) ec ≠ 0 := by
  intro h
  have h2 := Polynomial.ext_iff.1 h 1
  rw [coeff_toPoly_sem, coeff_zero] at h2
  have h1 : ec.getD 1 (ratOps.O.algExt Gc).zero = (ratOps.O.algExt Gc).one := by decide +kernel
  rw [h1, (algM ratRischField.M Gc).sem_one] at h2
  exact one_ne_zero h2

/-- **`CovAt` for `y² = 2x² + 1` and `e = x`**, for the computed logarithms, from the genus-`0` check. -/
theorem covAt_c [Fact (Irreducible (GPoly.toPoly ratRischField.M Gc))] [Fact (GPoly.toPoly ratRischField.M Gc).Monic] :
    CovAt ratRischField CovG0.X0 false CovG0.Dg Gc Fc2 ec := by
  refine covAt_covG0 ratRischField CovG0.spec_X0 false CovG0.Dg Gc trivial rfl Fc2 ?_ ec
  have hd : degOf ((ratOps.O.algExt Gc).nmonomial (ktW (ratOps.O.algExt Gc) false (CovG0.Dg.eta Gc))) Fc2 = 1 + 1 := deg_c
  rw [hd]
  exact g0Chk_spec g0Chk_c

/-- **`ConstCovers` for `y² = 2x² + 1` and `e = x`**, with `H = γ² − 2γ − 1` and the logarithms `usc`: every premise
of `CovAt` proved, the computation checked by the kernel. -/
theorem cov_c :
    ∃ (_ : Fact (Irreducible (GPoly.toPoly ratRischField.M Gc))) (_ : Fact (GPoly.toPoly ratRischField.M Gc).Monic)
      (_ : NoNewAlg ratRischField.M Gc)
      (_ : NoNewConst (GPoly.toPoly (algM ratRischField.M Gc) (ktW (ratOps.O.algExt Gc) false (CovG0.Dx.eta Gc)))),
      letI := ratFuncOfDeriv (GPoly.toPoly (algM ratRischField.M Gc) (ktW (ratOps.O.algExt Gc) false (CovG0.Dx.eta Gc)))
      ∃ (_ : Fact (Irreducible (GPoly.toPoly (CField.nmonomial (algM ratRischField.M Gc)
          (ktW (ratOps.O.algExt Gc) false (CovG0.Dx.eta Gc))) Fc2)))
        (_ : Fact (GPoly.toPoly (CField.nmonomial (algM ratRischField.M Gc)
          (ktW (ratOps.O.algExt Gc) false (CovG0.Dx.eta Gc))) Fc2).Monic),
        ConstCovers (algM ratRischField.M Gc)
          (algTheta (algOps ratOps CovG0.X0 Gc)
            (CField.nmonomial (algM ratRischField.M Gc) (ktW (ratOps.O.algExt Gc) false (CovG0.Dx.eta Gc))) Fc2 1
            (algM ratRischField.M Gc)) 1 ec Hc usc := by
  let _ := ratFuncOfDeriv (GPoly.toPoly ratRischField.M (ktW ratOps.O false ratOps.O.one))
  have hxc : ∀ c b : RatFunc ℚ, c′ = 0 → c * b ^ 2 ≠ (CField.nmonomial ratRischField.M (ktW ratOps.O false ratOps.O.one)).sem ac := by
    intro c b hc
    rw [show (CField.nmonomial ratRischField.M (ktW ratOps.O false ratOps.O.one)).sem ac = _ from sem_ac]
    exact not_const_mul_sq_irr' (xConst ratRischField.M rat_deriv) irreducible_2X2_add_1 c b hc
  have i1 : Fact (Irreducible (GPoly.toPoly (CField.nmonomial ratRischField.M (ktW ratOps.O false ratOps.O.one)) Fc)) :=
    ⟨irreducible_sqrt hxc⟩
  have i2 : Fact (GPoly.toPoly (CField.nmonomial ratRischField.M (ktW ratOps.O false ratOps.O.one)) Fc).Monic :=
    ⟨monic_sqrt _ _⟩
  have hF : NoNewAlg (CField.nmonomial ratRischField.M (ktW ratOps.O false ratOps.O.one)) Fc := noNewAlg_sqrt hxc
  have hD : ∀ (G : GPoly ℚ) [Fact (Irreducible (GPoly.toPoly ratRischField.M G))] [Fact (GPoly.toPoly ratRischField.M G).Monic]
      (_ : True) (_ : NoNewAlg ratRischField.M G), StepOk ratRischField false ratOps.O.one CovG0.Dx G :=
    fun G _ _ hA hG ↦ xStep_ok ratRischField CovG0.spec_X0 _ rat_deriv G hA hG
  have hW : NoNewConst (GPoly.toPoly ratRischField.M (ktW ratOps.O false ratOps.O.one)) := xConst ratRischField.M rat_deriv
  obtain ⟨j1, j2, hG, hW₂, j3, j4, -, -, -, -, hcl⟩ := step_base ratRischField CovG0.spec_X0 hW hD Fc trivial hF
  have hW₃ : NoNewConst (GPoly.toPoly (algM ratRischField.M Gc) (ktW (ratOps.O.algExt Gc) false (CovG0.Dx.eta Gc))) := hW₂
  let _ := ratFuncOfDeriv (GPoly.toPoly (algM ratRischField.M Gc) (ktW (ratOps.O.algExt Gc) false (CovG0.Dx.eta Gc)))
  have j5 : Fact (Irreducible (GPoly.toPoly (CField.nmonomial (algM ratRischField.M Gc)
      (ktW (ratOps.O.algExt Gc) false (CovG0.Dx.eta Gc))) Fc2)) := j3
  have j6 : Fact (GPoly.toPoly (CField.nmonomial (algM ratRischField.M Gc)
      (ktW (ratOps.O.algExt Gc) false (CovG0.Dx.eta Gc))) Fc2).Monic := j4
  refine ⟨j1, j2, hG, hW₃, j5, j6, ?_⟩
  have hk := (natDegree_eq_degOf _ Fc2 j6.out.ne_zero).trans deg_c
  have h : ConstCovers (algM ratRischField.M Gc)
      (algTheta (algOps ratOps CovG0.X0 Gc)
        (CField.nmonomial (algM ratRischField.M Gc) (ktW (ratOps.O.algExt Gc) false (CovG0.Dx.eta Gc))) Fc2 1
        (algM ratRischField.M Gc)) 1 ec (CovG0.Dg.cov Gc 2 fsc ec []).1 (CovG0.Dg.cov Gc 2 fsc ec []).2 :=
    @covAt_c j1 j2 hG hW₃ j5 j6 1 hk hcl ec_ne []
  rw [show CovG0.Dg.cov Gc 2 fsc ec [] = (Hc, usc) from val_c] at h
  exact h

end VerifiedRisch.Examples.CovG0Inf
