import VerifiedRisch.R2CoverWSpec
import VerifiedRisch.R2CoverResSplit

/-!
# The covering logarithms of a genus-`0` curve, computed

`covG0` computes, for a curve over `K(t)` (the row `fs`, degree `n`) and a polynomial `e`, a polynomial `H` over `K`
and the logarithms `S(γ)`, `γ` a root of `H`, that cover the units away from `e` (`ConstCovers`).

**The constants `γ`** (`covH`): a splitting field over `K` of `cstPoly`, the product of the minimal polynomials of the
constants of the residue fields of the places of `L` over `e` and infinity (`splitH`, `R2CoverSplit`).
**The check** `covChk`, which the theorem uses: `H` is irreducible with constant coefficients (`hChk`), `cstPoly` splits
over `K' = K[y]/(H)` (`splitChk`, so the residue fields of `L(γ)` add no constants, `plcResCl_lg`), and the genus-`0`
test on the exponents of `rrLat` over `K` (`g0Chk`; it carries over to `K'`, `isRel_lg`). **`covChk_complete`**: on a
curve of genus `0` the check passes for every `e ≠ 0`.

**`constCovers_covG0`**: under the standing hypotheses of `decideL_spec` (`hconstL`, `hcl`, `S`, `hsp`), the procedures
`X.fac`, `X.sol` of the level (`FacCl`, `PrdeCl`), and `covChk = true`, the output of `covG0` satisfies `ConstCovers`.
-/

open Polynomial Differential

set_option linter.unusedSectionVars false

namespace VerifiedRisch.R2

open GPoly Ech

section Code

variable {α : Type} (O : COps α) (X : ExtOps α) (n : ℕ) (fs : Row α) (e : GPoly α)

/-- The integral basis over `K' = K[y]/(H)`. -/
def oWH (H : GPoly α) : Ord (GPoly α) := (intBasisT (O.algExt H) n (fs.map liftK)).getD ([], [])

/-- **`H`**: the constants `γ`, a splitting field over `K` of the residue constants `cstPolys`; the rounds are bounded by
their total degree. -/
def covH : GPoly α :=
  splitH O X (cstPolys O X n fs e) (((cstPolys O X n fs e).map fun q ↦ (GPoly.trim O q).length).sum + 1) [O.zero, O.one]

/-- **The covering logarithms of a genus-`0` curve**: `H` and the `S` of `S(γ)`. -/
def covG0 : GPoly α × List (List (El α)) :=
  let H := covH O X n fs e
  (H, (wUs (O.algExt H) n (X.alg O H).fac (fs.map liftK) (oWH O n fs H) (liftK e)).map (splitEl O n H))

/-- `H` is irreducible (one of its factors is itself) with constant coefficients. -/
def hChk (H : GPoly α) : Bool :=
  (X.fac H).any (fun q ↦ ResF.eqP O q H) && H.all fun a ↦ O.isZero (O.deriv a)

/-- The genus-`0` test on the exponents of `rrLat`. -/
def g0Chk {β : Type*} (Q : COps β) (fs : Row β) (oW : Ord β) : Bool :=
  match infBasis Q n fs with
  | none => false
  | some oI => match rrLat Q n fs oW oI (idOne Q n) with
    | none => false
    | some (_, es) => decide (1 ≤ ∑ i : Fin n, (es.getD i 0 + 1))

/-- **The check** that `constCovers_covG0` asks for. -/
def covChk : Bool :=
  let H := covH O X n fs e
  hChk O X H && splitChk O X H (cstPolys O X n fs e) && g0Chk n O fs (oW0 O n fs)

end Code

section Spec

variable {α K : Type} [Field K] [Differential K] [CharZero K] {O : COps α} (M : CField α K O)

local notation "tp" => GPoly.toPoly M

/-- An element coded by a polynomial of degree `0` lies in the base. -/
lemma sem_mem_range {Fc : GPoly α} [Fact (Irreducible (tp Fc))] [Fact (tp Fc).Monic] {u : GPoly α}
    (hu : (GPoly.trim O u).length ≤ 1) : (algM M Fc).sem u ∈ Set.range (algebraMap K (AL M Fc)) := by
  have h := natDegree_toPoly_le M (GPoly.trim O u)
  rw [GPoly.toPoly_trim] at h
  rw [algM_sem, eq_C_of_natDegree_le_zero (by omega : (tp u).natDegree ≤ 0), AdjoinRoot.mk_C]
  exact ⟨_, rfl⟩

/-- **`hChk` gives `H` monic, irreducible, with constant coefficients.** -/
lemma hChk_spec {X : ExtOps α} (hfac : FacCl M X.fac) {H : GPoly α} (h : hChk O X H = true) :
    (tp H).Monic ∧ Irreducible (tp H) ∧ ∀ n, ((tp H).coeff n)′ = 0 := by
  simp only [hChk, Bool.and_eq_true, List.any_eq_true, List.all_eq_true] at h
  obtain ⟨⟨q, hq, hqH⟩, hc⟩ := h
  have he : tp q = tp H := (ResF.eqP_iff M q H).1 hqH
  refine ⟨he ▸ hfac.monic H q hq, he ▸ hfac.irr H q hq, fun n ↦ ?_⟩
  rw [GPoly.coeff_toPoly, getD_map_sem]
  rcases lt_or_ge n H.length with hn | hn
  · rw [List.getD_eq_getElem _ _ hn, ← M.sem_deriv]
    exact (M.isZero_iff _).1 (hc _ (List.getElem_mem hn))
  · rw [List.getD_eq_default _ _ hn, M.sem_zero]; exact Derivation.map_zero _

/-- **`hChk` passes on a monic irreducible `H` with constant coefficients.** -/
lemma hChk_complete {X : ExtOps α} (hfac : FacCl M X.fac) {H : GPoly α} (hi : Irreducible (tp H)) (hm : (tp H).Monic)
    (hc : ∀ n, ((tp H).coeff n)′ = 0) : hChk O X H = true := by
  simp only [hChk, Bool.and_eq_true, List.any_eq_true, List.all_eq_true]
  obtain ⟨q, hq, hqH⟩ := hfac.complete H hm.ne_zero (tp H) hm hi dvd_rfl
  refine ⟨⟨q, hq, (ResF.eqP_iff M q H).2 hqH⟩, fun a ha ↦ ?_⟩
  rw [M.isZero_iff, M.sem_deriv]
  obtain ⟨i, hi', rfl⟩ := List.getElem_of_mem ha
  have := hc i
  rwa [GPoly.coeff_toPoly, getD_map_sem, List.getD_eq_getElem _ _ hi'] at this

/-- **`g0Chk` gives the genus-`0` hypotheses.** -/
lemma g0Chk_spec {β : Type*} {Q : COps β} {n : ℕ} {fs : Row β} {oW : Ord β} (h : g0Chk n Q fs oW = true) :
    ∃ oI o es, infBasis Q n fs = some oI ∧ rrLat Q n fs oW oI (idOne Q n) = some (o, es) ∧
      1 ≤ ∑ i : Fin n, (es.getD i 0 + 1) := by
  unfold g0Chk at h
  split at h
  · exact absurd h Bool.false_ne_true
  · rename_i oI hI
    split at h
    · exact absurd h Bool.false_ne_true
    · rename_i o es hr
      exact ⟨oI, o, es, hI, hr, of_decide_eq_true h⟩

variable {L : Type} [Field L] [Differential L] [CharZero L] [Algebra K L] [DifferentialAlgebra K L]
  [Algebra K[X] L] [IsScalarTower K K[X] L] [FaithfulSMul K[X] L] [Algebra (RatFunc K) L]
  [IsScalarTower K[X] (RatFunc K) L] [FiniteDimensional (RatFunc K) L]

/-- **The covering logarithms of a genus-`0` curve, computed.** Under the hypotheses of `decideL_spec` on `L`
(`hconstL`: the constants of `L` lie in `K`; `hcl`: `K` is algebraically closed in `L`; the curve `S`, `hsp`),
with the factorization and the solver of the level (`hfac`, `hsol`), if the computed check passes, the
computed `H` and logarithms meet `ConstCovers`. -/
theorem constCovers_covG0 {X : ExtOps α} (hfac : FacCl M X.fac) (hsol : PrdeCl M X.sol) (θ : L) (k : ℕ)
    (hconstL : ∀ x : L, x′ = 0 → x ∈ Set.range (algebraMap K L))
    (hcl : ∀ x : L, IsIntegral K x → ∃ c : K, x = algebraMap K[X] L (C c))
    {fs : Row α} (S : Setup M θ k fs)
    (hsp : ⊤ ≤ Submodule.span (RatFunc K) (Set.range fun i : Fin (k + 1) ↦ θ ^ (i : ℕ)))
    (e : GPoly α) (he : tp e ≠ 0) (hchk : covChk O X (k + 1) fs e = true) :
    ConstCovers M θ k e (covG0 O X (k + 1) fs e).1 (covG0 O X (k + 1) fs e).2 := by
  simp only [covChk, Bool.and_eq_true] at hchk
  obtain ⟨⟨hH, hsplit⟩, hg⟩ := hchk
  set H := covH O X (k + 1) fs e with hHd
  obtain ⟨hm, hi, hHc⟩ := hChk_spec M hfac hH
  have : Fact (Irreducible (tp H)) := ⟨hi⟩
  have : Fact (tp H).Monic := ⟨hm⟩
  have hcl' : ∀ x : L, IsIntegral K x → x ∈ Set.range (algebraMap K L) := fun x hx ↦ by
    obtain ⟨c, hc⟩ := hcl x hx
    exact ⟨c, by rw [hc, IsScalarTower.algebraMap_apply K K[X] L]; rfl⟩
  have : Fact (Irreducible ((tp H).map (algebraMap K L))) := ⟨irreducible_map_of_intClosed hcl' _ hm hi⟩
  have : DifferentialAlgebra (AL M H) (LG M H L) := diffAlg_kg hHc
  have : NzUnit (AL M H) (LG M H L) := nzUnit_field
  have he' : GPoly.toPoly (algM M H) (liftK e) ≠ 0 := by
    rw [toPoly_liftK]; exact (Polynomial.map_ne_zero_iff (algebraMap K (AL M H)).injective).2 he
  obtain ⟨oW, hoW, G, hOW⟩ := intBasisT_spec (RatFunc (AL M H)) (setup_lg (M := M) (H := H) S) (span_lg hsp)
  have hoWH : oWH O (k + 1) fs H = oW := by rw [oWH, hoW]; rfl
  obtain ⟨oW₀, hoW₀, G₀, hOW₀⟩ := intBasisT_spec (RatFunc K) S hsp
  rw [oW0, hoW₀] at hg
  obtain ⟨oI, o, es, hI, hr, hgen⟩ := g0Chk_spec hg
  have hO : ∀ x, x ∈ integralClosure (AL M H)[X] (LG M H L) ↔ x ∈ ordOf (algM M H) (thG M H L θ) k oW :=
    fun x ↦ (mem_integralClosure_iff _ _).trans (hOW x).symm
  have hOb : ∀ x, x ∈ integralClosure (AL M H)[X] (LG M H L) ↔ IsIntegral (AL M H)[X] x :=
    fun x ↦ mem_integralClosure_iff _ _
  have hfac' := facAlg_spec M hfac H
  obtain ⟨hJ, dg, r, pl, s0, hR, hIv, hJv⟩ := wJs_spec (codeOf (algM M H)) (setup_lg S) (span_lg hsp) (liftK e) he' G
    _ hO hOb hfac'
  have hres := plcResCl_lg M H hfac hsol hHc S hsp e he hsplit
  have h := constCovers_g0 M H θ k hHc hconstL hcl S hsp e he G _ hO hOb G₀ (integralClosure K[X] L)
    (fun x ↦ (mem_integralClosure_iff _ _).trans (hOW₀ x).symm) (fun x ↦ mem_integralClosure_iff _ _) hI hr hgen dg r hR
    hres _ hJ pl s0 hIv hJv
  simpa only [covG0, ← hHd, hoWH, wUs, ExtOps.alg] using h

end Spec

end VerifiedRisch.R2
