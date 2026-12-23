import VerifiedRisch.R2MapSem
import VerifiedRisch.R2ElSpec
import VerifiedRisch.R2Bridge
import RischTragerBronstein.Torsion.ValidBase

/-!
# R2's curve data as an RTB curve problem (N7b part 3, step 1)

The place certificates (`PlCert.cert`) and the field loop (`extLoopN`) take a `CurveProb` over the
certificate field `F`; R2 works with codes `α` read in `K` by `M.sem`. For a map `cv : α → F` (in the
number-field case `nfkToNfc`) and field homomorphisms `ψ : F → K'`, `ι : K → K'` with
`ψ ∘ cv = ι ∘ M.sem`:

* `cvP`, `cvB`: code polynomials and rows as `CPoly F`, `BPoly F`;
* `fcOf n fs`: the curve `Yⁿ + Σ_{j<n} f_j Yʲ` of a row `fs`;
* `probR2 n kd fs e`: the problem with the curve of `fs` and the integrand `e = (h, c)`, that is
  `(Σ cᵢ Yⁱ) / h` (no branch data yet: the field loop adds it);
* **`toB_fcOf_map`**: the curve read through `ψ` is R2's `curveF` over `K'`, with the same codes
  (`CField.mapEmb`);
* **`evXY_cvB`**, **`fE_probR2`**: on any curve with `x = t` and `y = θ`, the integrand read through
  `ψ` is the value of `e`.
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false

namespace VerifiedRisch.R2

open GPoly Ech Curves CPoly Sup

variable {α K : Type*} [Field K] [Differential K] {O : COps α} (M : CField α K O)
variable {F : Type*} [Field F] [DecidableEq F] (cv : α → F)

/-- A code polynomial over `F`. -/
def cvP (p : GPoly α) : CPoly F := p.map cv

/-- A row of code polynomials as a bivariate polynomial over `F`. -/
def cvB (r : Row α) : BPoly F := r.map (cvP cv)

/-- **The curve** `Yⁿ + Σ_{j<n} f_j Yʲ` over `F`. -/
def fcOf (n : ℕ) (fs : Row α) : BPoly F :=
  (List.range n).map (fun j ↦ cvP cv (ent j fs)) ++ [[1]]

/-- **The problem**: the curve of `fs`, weight `kd`, integrand `(Σ cᵢ Yⁱ) / h`, no branch data.
The integrand's coefficients are trimmed (RTB's shape check compares their lengths with degrees). -/
def probR2 (n kd : ℕ) (fs : Row α) (e : El α) : CurveProb F :=
  ⟨fcOf cv n fs, n, kd, (cvB cv e.2).map trim, cvP cv e.1, [], dcert F⟩

omit [DecidableEq F] in
lemma toB_map_trim [DecidableEq F] (W : BPoly F) : toB (W.map trim) = toB W := by
  induction W with
  | nil => rfl
  | cons a W ih => rw [List.map_cons, toB_cons, toB_cons, ih, CPoly.toPoly_trim]

lemma length_fcOf (n : ℕ) (fs : Row α) : (fcOf cv n fs).length = n + 1 := by
  simp [fcOf]

lemma getD_fcOf (n : ℕ) (fs : Row α) (l : ℕ) :
    (fcOf cv n fs).getD l [] =
      if l < n then cvP cv (ent l fs) else if l = n then [1] else [] := by
  unfold fcOf
  split_ifs with h1 h2
  · rw [List.getD_append _ _ _ _ (by simpa using h1), List.getD_eq_getElem _ _ (by simpa using h1),
      List.getElem_map, List.getElem_range]
  · subst h2
    rw [List.getD_append_right _ _ _ _ (by simp)]
    simp
  · rw [List.getD_eq_default _ _ (by simp; omega)]

variable {K' : Type*} [Field K'] (ψ : F →+* K') (ι : K →+* K')
  (hcv : ∀ a, ψ (cv a) = ι (M.sem a))
include hcv

/-- A code polynomial over `F`, read in `K'`, is the code polynomial read in `K` and mapped. -/
lemma toPoly_cvP_map (p : GPoly α) :
    (CPoly.toPoly (cvP cv p)).map ψ = (GPoly.toPoly M p).map ι := by
  induction p with
  | nil => simp [cvP]
  | cons a p ih =>
    simp only [cvP, List.map_cons, CPoly.toPoly_cons, GPoly.toPoly_cons, Polynomial.map_add,
      Polynomial.map_mul, map_C, map_X, hcv] at ih ⊢
    rw [ih]

/-- **The curve read in `K'`**: `Yⁿ + Σ_{j<n} ι(f_j) Yʲ`. -/
theorem toB_fcOf_map (n : ℕ) (fs : Row α) :
    (toB (fcOf cv n fs)).map (mapRingHom ψ) =
      X ^ n + ∑ j ∈ Finset.range n, Polynomial.C ((rsem M fs j).map ι) * X ^ j := by
  ext l : 1
  rw [Polynomial.coeff_map, coeff_toB, getD_fcOf, Polynomial.coeff_add, coeff_X_pow,
    Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  rcases lt_trichotomy l n with h | rfl | h
  · rw [Finset.sum_eq_single l (fun j _ hj ↦ by rw [if_neg (Ne.symm hj)]) (fun h' ↦ absurd
      (Finset.mem_range.mpr h) h'), if_pos h, if_pos rfl, if_neg h.ne, zero_add, coe_mapRingHom,
      toPoly_cvP_map M cv ψ ι hcv]
    rfl
  · rw [Finset.sum_eq_zero fun j hj ↦ by rw [if_neg (by simp at hj; omega)], add_zero,
      if_neg (lt_irrefl _), if_pos rfl, if_pos rfl]
    simp
  · rw [Finset.sum_eq_zero fun j hj ↦ by rw [if_neg (by simp at hj; omega)], add_zero,
      if_neg (by omega), if_neg h.ne', if_neg h.ne']
    simp

/-- **The same, as R2's curve over `K'`** (`CField.mapEmb`). -/
theorem toB_fcOf_map_curveF [Differential K'] (hι : ∀ x, ι x′ = (ι x)′) (k : ℕ) (fs : Row α) :
    (toB (fcOf cv (k + 1) fs)).map (mapRingHom ψ) = curveF (M.mapEmb ι hι) k fs := by
  rw [toB_fcOf_map M cv ψ ι hcv, curveF]
  simp only [rsem_mapEmb]

variable {C L : Type*} [Field C] [Field L] [Algebra C L] (S : CurveData C L) (ιC : K' →+* C)

/-- The value of `cvB c` on a curve: `Σ cᵢ(x) yⁱ`. -/
lemma evXY_cvB (r : Row α) :
    S.evXY ((toB (cvB cv r)).map (mapRingHom (ιC.comp ψ))) =
      ∑ i ∈ Finset.range r.length,
        aeval S.x ((GPoly.toPoly M (ent i r)).map (ιC.comp ι)) * S.y ^ i := by
  rcases Nat.eq_zero_or_pos r.length with h0 | h0
  · rw [List.length_eq_zero_iff.mp h0]
    simp [cvB, CurveData.evXY]
  rw [CurveData.evXY, eval_eq_sum_range' (n := r.length)]
  · refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Polynomial.coeff_map, Polynomial.coeff_map, coeff_toB]
    have hi' : i < (cvB cv r).length := by simpa [cvB] using hi
    rw [List.getD_eq_getElem _ _ hi']
    simp only [cvB, List.getElem_map]
    rw [ent, List.getD_eq_getElem _ _ (by simpa using hi)]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, coe_mapRingHom]
    rw [← Polynomial.map_map, toPoly_cvP_map M cv ψ ι hcv, Polynomial.map_map]
  · refine (natDegree_map_le).trans_lt (Nat.lt_of_le_pred h0 ?_)
    refine natDegree_le_iff_coeff_eq_zero.mpr fun N hN ↦ ?_
    rw [Nat.pred_eq_sub_one] at hN
    rw [Polynomial.coeff_map, coeff_toB, List.getD_eq_default _ _ (by simp [cvB]; omega)]
    simp

omit [Field C] [Field L] [Algebra C L] in
/-- **The integrand on R2's curve**: on a curve over `K'` with `x = t` and `y = θ'`, the problem's
integrand read through `ψ` is the value `esem` of `e` over `K'` (same codes, `CField.mapEmb`). -/
theorem fE_probR2 [Differential K'] (hι : ∀ x, ι x′ = (ι x)′) {L' : Type*} [Field L']
    [Algebra K'[X] L'] [FaithfulSMul K'[X] L'] [Algebra K' L'] [IsScalarTower K' K'[X] L']
    (S' : CurveData K' L')
    {θ' : L'} (hx : S'.x = algebraMap K'[X] L' X) (hy : S'.y = θ') (n kd k : ℕ) (fs : Row α)
    (e : El α) (hlen : e.2.length ≤ k + 1) :
    (S'.fE (probR2 cv n kd fs e) ψ : L') = esem (M.mapEmb ι hι) θ' k e := by
  rw [esem_eq_div]
  simp only [CurveData.fE, probR2]
  rw [toB_map_trim]
  congr 1
  · have h := evXY_cvB M cv ψ ι hcv S' (RingHom.id K') e.2
    simp only [RingHom.id_comp] at h
    rw [h, R2.ev, ← Finset.sum_range_add_sum_Ico _ hlen]
    rw [Finset.sum_eq_zero (s := Finset.Ico _ _) fun j hj ↦ by
      rw [rsem, ent, List.getD_eq_default _ _ (by simp at hj; omega)]
      simp, add_zero]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hx, hy, aeval_t, rsem_mapEmb]
    rfl
  · rw [hx, aeval_t, toPoly_cvP_map M cv ψ ι hcv, toPoly_mapEmb]

section Setup

variable [Differential K'] (hι : ∀ x, ι x′ = (ι x)′) {L' : Type*} [Field L'] [Algebra K'[X] L']
  [FaithfulSMul K'[X] L'] [Algebra K' L'] [IsScalarTower K' K'[X] L'] {θ' : L'} {k : ℕ}
  {fs : Row α} (S : Setup (M.mapEmb ι hι) θ' k fs)

/-- **R2's curve over `K'` is the problem's curve read through `ψ`.** -/
theorem Setup.curve_F_probR2 (kd : ℕ) (e : El α) :
    (S.curve fs).F = (toB (probR2 cv (k + 1) kd fs e).Fc).map (mapRingHom ψ) := by
  rw [Setup.curve_F]
  exact (toB_fcOf_map_curveF M cv ψ ι hcv hι k fs).symm

/-- **The problem's integrand on R2's curve over `K'`** is the value of `e`. -/
theorem Setup.fE_probR2 (kd : ℕ) (e : El α) (hlen : e.2.length ≤ k + 1) :
    ((S.curve fs).fE (probR2 cv (k + 1) kd fs e) ψ : L') = esem (M.mapEmb ι hι) θ' k e :=
  VerifiedRisch.R2.fE_probR2 M cv ψ ι hcv hι (S.curve fs) (Setup.curve_x fs S) (Setup.curve_y fs S) (k + 1) kd k
    fs e hlen

end Setup

end VerifiedRisch.R2
