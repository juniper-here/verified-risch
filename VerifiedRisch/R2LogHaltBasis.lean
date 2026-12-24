import VerifiedRisch.R2LogHaltRows
import VerifiedRisch.R2LogHaltCover

/-!
# The reduced basis on the curve (N7b, step 5)

For the setting of `logPartT_spec` (a Round 2 setup `S` over algebraically closed constants `K`,
the codes read in a number field `F'` by `emb` with `ψ ∘ emb = M.sem`), the code-side reduced
data `(redD, redBs)` of `globalOfR2` read through `ψ` is a representation `(Dk, Bk)` of Round 2's
basis (`fnWQ` equal on the non-constant rows) with no common root of `Dk` and the non-constant
rows (`hcop`).
-/

open Polynomial Curves Differential IntermediateField

namespace VerifiedRisch.R2

set_option linter.unusedSectionVars false

open GPoly Ech CPoly Sup

section Cross

variable {C L : Type*} [Field C] [Field L] [Algebra C L] (S : CurveData C L)

lemma fnWQ_eq_of_cross {B1 B2 : C[X][X]} {D1 D2 : C[X]} (h1 : D1 ≠ 0) (h2 : D2 ≠ 0)
    (h : S.evXY B1 * aeval S.x D2 = S.evXY B2 * aeval S.x D1) : S.fnWQ B1 D1 = S.fnWQ B2 D2 := by
  apply Subtype.ext
  rw [CurveData.coe_fnWQ, CurveData.coe_fnWQ]
  have a1 := CurveData.aeval_x_ne_zero₀ (S := S) h1
  have a2 := CurveData.aeval_x_ne_zero₀ (S := S) h2
  field_simp
  rw [h]; ring

end Cross

section Red

variable {α : Type*} {K : Type*} [Field K] [Differential K] {O : COps α} {M : CField α K O}
variable {F' : Type*} [Field F'] [DecidableEq F'] (ψ : F' →+* K) (emb : α → F')
  (o : Ord α) (es : List ℤ) (n : ℕ)

/-- The reduction gcd read in `K`. -/
noncomputable def gK : K[X] := (toPoly (redG emb o es n)).map ψ

/-- The reduced denominator read in `K`. -/
noncomputable def Dk : K[X] := (toPoly (redD emb o es n)).map ψ

/-- The reduced numerators read in `K`; the constant row `i₀` is replaced by the constant `a`
(over `Dk`). -/
noncomputable def Bk (a : K) (i₀ j : ℕ) : K[X][X] :=
  if j = i₀ then Polynomial.C (Polynomial.C a * Dk ψ emb o es n)
  else (toB ((redBs emb o es n).getD j [])).map (mapRingHom ψ)

variable {ψ emb o es n}

lemma toPoly_getD_quoC {g : CPoly F'} (hg : toPoly g ≠ 0) (L : List (CPoly F')) (i : ℕ)
    (h : ∀ e ∈ L, toPoly g ∣ toPoly e) :
    toPoly ((L.map (quoC g)).getD i []) * toPoly g = toPoly (L.getD i []) := by
  by_cases hi : i < L.length
  · rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getD_eq_getElem _ _ hi,
      List.getElem_map]
    exact toPoly_quoC hg (h _ (List.getElem_mem hi))
  · rw [List.getD_eq_default _ _ (by simpa using hi), List.getD_eq_default _ _ (by omega)]
    simp

include emb in
lemma map_toPoly_ne {p : CPoly F'} (h : (toPoly p).map ψ ≠ 0) : toPoly p ≠ 0 :=
  fun h0 ↦ h (by rw [h0, Polynomial.map_zero])

variable (hemb : ∀ a, ψ (emb a) = M.sem a) (hD0 : GPoly.toPoly M o.1 ≠ 0)

include hemb hD0 in
lemma toPoly_D0_ne : toPoly (cvP emb o.1) ≠ 0 := fun h ↦ hD0 (by
  rw [← toPoly_cvP_psi ψ emb hemb, h, Polynomial.map_zero])

include hemb hD0 in
lemma toPoly_redG_ne : toPoly (redG emb o es n) ≠ 0 := fun h ↦
  toPoly_D0_ne hemb hD0 (by
    obtain ⟨c, hc⟩ := redG_dvd_D emb o es n
    rw [hc, h, zero_mul])

include hemb hD0 in
lemma gK_ne : gK ψ emb o es n ≠ 0 := fun h ↦
  toPoly_redG_ne hemb hD0 (Polynomial.map_injective _ ψ.injective (by rw [← gK, h, Polynomial.map_zero]))

include hemb hD0 in
lemma Dk_mul_gK : Dk ψ emb o es n * gK ψ emb o es n = GPoly.toPoly M o.1 := by
  rw [Dk, gK, ← Polynomial.map_mul, redD, toPoly_quoC (toPoly_redG_ne hemb hD0)
    (redG_dvd_D emb o es n), toPoly_cvP_psi ψ emb hemb]

include hemb hD0 in
lemma Dk_ne : Dk ψ emb o es n ≠ 0 := fun h ↦ hD0 (by
  rw [← Dk_mul_gK hemb hD0, h, zero_mul])

end Red

section SetupPart

variable {α : Type*} {K : Type*} [Field K] [CharZero K] [DecidableEq K] [Differential K]
  {O : COps α} {M : CField α K O}
variable {L : Type*} [Field L] [CharZero L] [Algebra K[X] L] [FaithfulSMul K[X] L]
  [NoZeroSMulDivisors K[X] L] [Algebra K L] [IsScalarTower K K[X] L] {θ : L} {k : ℕ}
  (fs : Row α) (S : Setup M θ k fs)
variable {F' : Type*} [Field F'] [DecidableEq F'] {ψ : F' →+* K} {emb : α → F'}
  {o : Ord α} {es : List ℤ} {n : ℕ}
  (hemb : ∀ a, ψ (emb a) = M.sem a) (hD0 : GPoly.toPoly M o.1 ≠ 0)
  (hrow : ∀ j, rsem M (o.2.getD j []) ∈ supp (k + 1))

include hemb hD0 hrow in
/-- On a non-constant row, the reduced numerator times `g` is Round 2's numerator. -/
lemma Bk_mul_gK (a : K) {i₀ j : ℕ} (hj : j < n) (hj0 : j ≠ i₀) (hi₀ : i₀ = idx0Of es) :
    Bk ψ emb o es n a i₀ j * Polynomial.C (gK ψ emb o es n) = rowB M k (o.2.getD j []) := by
  rw [← toB_cvB_psi ψ emb hemb k (hrow j)]
  ext i : 1
  have hg := toPoly_redG_ne hemb hD0 (es := es) (n := n)
  have hrows : (redBs emb o es n).getD j [] = (cvB emb (o.2.getD j [])).map (quoC (redG emb o es n)) := by
    rw [redBs, getD_map_nil_hl rfl, getD_rowsC]
  simp only [Bk, hj0, ite_false, coeff_mul_C, Polynomial.coeff_map, coeff_toB, coe_mapRingHom, gK,
    hrows, ← Polynomial.map_mul]
  congr 1
  exact toPoly_getD_quoC hg _ i fun e he ↦ by
    obtain ⟨i', hi', rfl⟩ := List.getElem_of_mem he
    rw [← List.getD_eq_getElem _ [] hi']
    exact redG_dvd_row emb o es n hj (hi₀ ▸ hj0) i'

include hemb hD0 hrow in
/-- **The reduced fractions are Round 2's functions** (on the non-constant rows; the constant
row is replaced by the constant). -/
theorem Setup.fnWQ_Bk (a : K) (i₀ j : Fin (S.curve fs).F.natDegree)
    (hi₀ : (i₀ : ℕ) = idx0Of es) (hn : n = k + 1)
    (hai : (S.curve fs).fnWQ (S.rB fs o i₀) (GPoly.toPoly M o.1) =
      (S.curve fs).polyF (Polynomial.C a)) :
    (S.curve fs).fnWQ (Bk ψ emb o es n a i₀ j) (Dk ψ emb o es n) =
      (S.curve fs).fnWQ (S.rB fs o j) (GPoly.toPoly M o.1) := by
  have hF : (S.curve fs).F.natDegree = k + 1 := curveF_natDegree fs
  have hDk := Dk_ne hemb hD0 (es := es) (n := n)
  have hxD : aeval (S.curve fs).x (Dk ψ emb o es n) ≠ 0 :=
    CurveData.aeval_x_ne_zero₀ (S := S.curve fs) hDk
  by_cases hj : (j : ℕ) = i₀
  · obtain rfl : j = i₀ := Fin.ext hj
    rw [hai]
    apply Subtype.ext
    rw [CurveData.coe_fnWQ, CurveData.coe_polyF]
    simp only [Bk, ite_true]
    rw [CurveData.evXY_CC', map_mul, mul_assoc, mul_inv_cancel₀ hxD, mul_one]
  · have hjn : (j : ℕ) < n := by have := j.2; omega
    have hB := Bk_mul_gK hemb hD0 hrow a hjn hj hi₀
    have hD := Dk_mul_gK hemb hD0 (ψ := ψ) (emb := emb) (es := es) (n := n)
    refine fnWQ_eq_of_cross (S.curve fs) hDk hD0 ?_
    rw [← hD, map_mul]
    have := congrArg (S.curve fs).evXY hB
    rw [CurveData.evXY_mul, CurveData.evXY_CC'] at this
    have e : S.rB fs o j = rowB M k (o.2.getD j []) := rfl
    rw [e, ← this]
    ring

include hemb hD0 hrow in
lemma natDegree_Bk (a : K) (i₀ j : Fin (S.curve fs).F.natDegree) (hi₀ : (i₀ : ℕ) = idx0Of es)
    (hn : n = k + 1) :
    (Bk ψ emb o es n a i₀ j).natDegree < (S.curve fs).F.natDegree := by
  have hF : (S.curve fs).F.natDegree = k + 1 := curveF_natDegree fs
  by_cases hj : (j : ℕ) = i₀
  · simp only [Bk, hj, ite_true, natDegree_C]; omega
  · have hjn : (j : ℕ) < n := by have := j.2; omega
    have hB := Bk_mul_gK hemb hD0 hrow a hjn hj hi₀
    have hg := gK_ne hemb hD0 (ψ := ψ) (emb := emb) (es := es) (n := n)
    have := natDegree_rowB (M := M) (k := k) (o.2.getD j [])
    rw [← hB, natDegree_mul_C hg] at this
    omega

end SetupPart

section Cop

variable {α : Type*} {K : Type*} [Field K] [Differential K] {O : COps α} {M : CField α K O}
variable {F' : Type*} [Field F'] [DecidableEq F'] {ψ : F' →+* K} {emb : α → F'}
  {o : Ord α} {es : List ℤ} {n : ℕ}
  (hemb : ∀ a, ψ (emb a) = M.sem a) (hD0 : GPoly.toPoly M o.1 ≠ 0)

include hemb hD0 in
/-- **No common root** of the reduced denominator and the reduced non-constant rows: a common
root `z` would give (its minimal polynomial over `F'`) a common non-unit divisor in `F'[X]`,
contradicting `coprime_red`. -/
lemma exists_row_ne {z : K} (hz : (Dk ψ emb o es n).IsRoot z) :
    ∃ l, l < n ∧ l ≠ idx0Of es ∧ ∃ i,
      (((toB ((redBs emb o es n).getD l [])).map (mapRingHom ψ)).coeff i).eval z ≠ 0 := by
  by_contra hall
  push Not at hall
  let _ := ψ.toAlgebra
  have hev : ∀ p : CPoly F', aeval z (toPoly p) = ((toPoly p).map ψ).eval z := fun p ↦ by
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
    rfl
  have hDne := toPoly_D0_ne hemb hD0
  have hint : IsIntegral F' z := by
    refine IsAlgebraic.isIntegral ⟨toPoly (redD emb o es n), fun h0 ↦ ?_, ?_⟩
    · exact Dk_ne hemb hD0 (es := es) (n := n) (by rw [Dk, h0, Polynomial.map_zero])
    · rw [hev]; exact hz
  have hmin := minpoly.irreducible hint
  refine hmin.not_isUnit (coprime_red (D := cvP emb o.1) (es := ((List.range n).filter
      fun l ↦ l ≠ idx0Of es).flatMap fun l ↦ (o.2.map (cvB emb)).getD l [])
      hDne (minpoly.dvd F' z (by rw [hev]; exact hz)) fun e he ↦ ?_)
  simp only [List.mem_flatMap, List.mem_filter, List.mem_range, decide_eq_true_eq] at he
  obtain ⟨l, ⟨hl, hl0⟩, he⟩ := he
  rw [getD_rowsC] at he
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
  refine minpoly.dvd F' z ?_
  rw [hev]
  have hrows : (redBs emb o es n).getD l [] =
      (cvB emb (o.2.getD l [])).map (quoC (redG emb o es n)) := by
    rw [redBs, getD_map_nil_hl rfl, getD_rowsC]
  have := hall l hl hl0 i
  rw [hrows, Polynomial.coeff_map, coeff_toB, coe_mapRingHom] at this
  rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map] at this
  exact this

end Cop

end VerifiedRisch.R2
