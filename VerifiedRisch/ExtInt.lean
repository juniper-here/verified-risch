import VerifiedRisch.CurveSol
import VerifiedRisch.R2Decide

/-!
# Integration over the finite extensions of `K(t)`

`intL` integrates on a curve over `K(t)`: the traceless part with a solver of the parametric Risch equation for `a = 0` (`tlSolve`), the trace
with an integrator of `K(t)` (`finishL`). `ktInt`, `ktInt_spec`: the same for `K(t)[Z]/(F)`, in the codes of that field. The logarithms that cover the
units away from the poles are an argument (`Covers`), and `K` is algebraically closed in the extension.
-/

open Polynomial Differential

set_option linter.unusedSectionVars false

namespace VerifiedRisch

section Map

variable {α β : Type*}

/-- An answer with its codes translated. -/
def IntResult.map (φ : α → β) : IntResult α → IntResult β
  | .elem g logs => .elem (φ g) (logs.map fun l ↦ ⟨l.R.map φ, l.C.map φ, l.S.map φ⟩)
  | .nonElem => .nonElem

/-- All codes of an answer satisfy `p`. -/
def IntResult.All (p : α → Prop) : IntResult α → Prop
  | .elem g logs => p g ∧ ∀ l ∈ logs, (∀ a ∈ l.R, p a) ∧ (∀ a ∈ l.C, p a) ∧ ∀ a ∈ l.S, p a
  | .nonElem => True

lemma IntSpec.map_code {K : Type*} [Field K] [Differential K] {sem : α → K} {tp : GPoly α → K[X]} {sem' : β → K} {tp' : GPoly β → K[X]}
    {φ : α → β} {p : α → Prop} (h1 : ∀ a, p a → sem' (φ a) = sem a) (h2 : ∀ q : GPoly α, (∀ a ∈ q, p a) → tp' (q.map φ) = tp q) {f : K} {r : IntResult α}
    (hr : r.All p) (h : IntSpec sem tp f r) : IntSpec sem' tp' f (r.map φ) := by
  cases r with
  | nonElem => exact h
  | elem g logs =>
    obtain ⟨hg, hl⟩ := hr
    rw [IntResult.map, IntSpec, h1 g hg, List.map_map]
    rw [IntSpec] at h
    convert h using 1
    refine List.map_congr_left fun l hl' ↦ ?_
    obtain ⟨a, b, c⟩ := hl l hl'
    simp only [Function.comp_apply, h2 _ a, h2 _ b, h2 _ c]

end Map

namespace R2

open GPoly Ech

section Code

variable {α β : Type*}

/-- **A solution `(Z, cs)` of `f = Z′ + Σ cᵢ vᵢ`** with constants `cᵢ`, from the solutions of `z′ = c₀ f − Σ cᵢ vᵢ`. -/
def tlSolve (O : COps α) (E : LinOps α β) (T : ElCode α β) (sol : β → List β → List (List α × β)) (f : El α) (vs : List (El α)) :
    Option (El α × List α) :=
  ((sol E.Q.zero (T.ofEl f :: vs.map fun v ↦ E.Q.neg (T.ofEl v))).find? fun s ↦ !O.isZero (s.1.getD 0 O.zero)).map fun s ↦
    let i := O.inv (s.1.getD 0 O.zero)
    (T.toEl (E.Q.mul (E.emb i) s.2), s.1.tail.map (O.mul i))

/-- **Integration on the curve**, given the logarithms `us`, the integrator `int` of `K(t)` and the solver `sol`. -/
def intL (O : COps α) (n : ℕ) (fs : Row α) (w : GPoly α) (E : LinOps α β) (T : ElCode α β) (sol : β → List β → List (List α × β))
    (int : GFrac α → IntResult (GFrac α)) (us : List (El α)) (f : El α) : IntResult (El α) :=
  finishL O n fs w (O.nmonomial w) int us f (tlSolve O E T sol (elTl O n fs f) ((us.map (elLd O n fs w)).map (elTl O n fs)))

end Code

section Tl

variable {α β K : Type*} [Field K] [Differential K] [CharZero K] {O : COps α} {M : CField α K O} {L : Type*} [Field L] [Differential L]
  [Algebra K[X] L] [FaithfulSMul K[X] L] [Algebra K L] [IsScalarTower K K[X] L] [DifferentialAlgebra K L]
  {E : LinOps α β} {N : CField β L E.Q} {T : ElCode α β} {θ : L} {k : ℕ}

lemma tl_sum (hT : ElModel M N θ k T) {f : El α} (hf : ElOk M k f) {vs : List (El α)} (hvs : ∀ v ∈ vs, ElOk M k v) (c : ℕ → K) :
    ∑ j ∈ Finset.range (T.ofEl f :: vs.map fun v ↦ E.Q.neg (T.ofEl v)).length, algebraMap K L (c j) *
      N.sem ((T.ofEl f :: vs.map fun v ↦ E.Q.neg (T.ofEl v)).getD j E.Q.zero) =
      algebraMap K L (c 0) * esem M θ k f - ∑ i ∈ Finset.range vs.length, algebraMap K L (c (i + 1)) * esem M θ k (vs.getD i ([], [])) := by
  rw [List.length_cons, List.length_map, Finset.sum_range_succ', add_comm, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  · rw [List.getD_cons_zero, hT.of_sem f hf]
  · refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi := Finset.mem_range.1 hi
    rw [List.getD_cons_succ, List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map, N.sem_neg, hT.of_sem _ (hvs _ (List.getElem_mem hi)),
      List.getD_eq_getElem _ _ hi, mul_neg]

variable (hE : LinModel M E N) (hT : ElModel M N θ k T) {sol : β → List β → List (List α × β)}
  (hsol : ∀ bs, SolSpan M N E.Q.zero bs (sol E.Q.zero bs)) {f : El α} (hf : ElOk M k f) {vs : List (El α)} (hvs : ∀ v ∈ vs, ElOk M k v)

include hE hT hsol hf hvs in
lemma tlSolve_sound {Z : El α} {cs : List α} (h : tlSolve O E T sol f vs = some (Z, cs)) : ElOk M k Z ∧ (∀ i, (M.sem (cs.getD i O.zero))′ = 0) ∧
    esem M θ k f = (esem M θ k Z)′ + ∑ i ∈ Finset.range vs.length, algebraMap K L (M.sem (cs.getD i O.zero)) * esem M θ k (vs.getD i ([], [])) := by
  obtain ⟨⟨c, z⟩, hs, h⟩ := Option.map_eq_some_iff.1 h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
  have hc0 := List.find?_some hs
  have hmem := List.mem_of_find?_eq_some hs
  simp only [Bool.not_eq_true', ← Bool.not_eq_true, M.isZero_iff] at hc0 ⊢
  have hcc : ∀ j, (M.sem (c.getD j O.zero))′ = 0 := (hsol _).1 _ hmem
  have hget : ∀ i, M.sem ((c.tail.map (O.mul (O.inv (c.getD 0 O.zero)))).getD i O.zero) = (M.sem (c.getD 0 O.zero))⁻¹ * M.sem (c.getD (i + 1) O.zero) := fun i ↦ by
    have e : c.getD (i + 1) O.zero = c.tail.getD i O.zero := by cases c <;> simp
    rw [e]
    by_cases hi : i < c.tail.length
    · rw [getD_map_lt _ _ O.zero _ hi, M.sem_mul, M.sem_inv]
    · rw [List.getD_eq_default _ _ (by simpa using hi), List.getD_eq_default _ _ (not_lt.1 hi), M.sem_zero, mul_zero]
  have hinv : ((M.sem (c.getD 0 O.zero))⁻¹)′ = 0 := by rw [Derivation.leibniz_inv, hcc 0, smul_zero]
  have h := (hsol (T.ofEl f :: vs.map fun v ↦ E.Q.neg (T.ofEl v))).sol hmem
  rw [tl_sum hT hf hvs, N.sem_zero, zero_mul, add_zero] at h
  refine ⟨hT.to_ok _, fun i ↦ ?_, ?_⟩
  · rw [hget, Derivation.leibniz, hinv, hcc, smul_zero, smul_zero, add_zero]
  · have hz : esem M θ k (T.toEl (E.Q.mul (E.emb (O.inv (c.getD 0 O.zero))) z)) = algebraMap K L (M.sem (c.getD 0 O.zero))⁻¹ * N.sem z := by
      rw [hT.to_sem, N.sem_mul, hE.emb, M.sem_inv]
    rw [hz, Derivation.leibniz, deriv_algebraMap, hinv, map_zero, smul_zero, add_zero, smul_eq_mul, h, mul_sub, ← mul_assoc, ← map_mul,
      inv_mul_cancel₀ hc0, map_one, one_mul, Finset.mul_sum]
    simp only [hget, map_mul, mul_assoc, sub_add_cancel]

include hT hsol hf hvs in
lemma tlSolve_complete {Z : L} {c : ℕ → K} (hc : ∀ i < vs.length, (c i)′ = 0)
    (h : esem M θ k f = Z′ + ∑ i ∈ Finset.range vs.length, algebraMap K L (c i) * esem M θ k (vs.getD i ([], []))) :
    (tlSolve O E T sol f vs).isSome := by
  by_contra hn
  simp only [tlSolve, Option.isSome_map, List.find?_isSome, not_exists, not_and, Bool.not_eq_true', Bool.not_eq_false, M.isZero_iff] at hn
  have h1 := (hsol (T.ofEl f :: vs.map fun v ↦ E.Q.neg (T.ofEl v))).2 (fun j ↦ if j = 0 then 1 else c (j - 1)) Z fun j hj ↦ by
    split_ifs with h0
    · simp
    · exact hc _ (by simp at hj; omega)
  rw [tl_sum hT hf hvs, N.sem_zero, zero_mul, add_zero] at h1
  obtain ⟨π, -, h2, -⟩ := h1.1 (by simp [h])
  have h3 := h2 0 (by simp)
  rw [Finset.sum_eq_zero fun p hp ↦ ?_] at h3
  · simp at h3
  · rw [List.getD_eq_getElem _ _ (Finset.mem_range.1 hp), hn _ (List.getElem_mem _), mul_zero]

end Tl

section Int

variable {α β K : Type} [Field K] [Differential K] [CharZero K] {O : COps α} {M : CField α K O} {L : Type} [Field L] [Differential L]
  [Algebra K[X] L] [FaithfulSMul K[X] L] [Algebra K L] [IsScalarTower K K[X] L] [Algebra (RatFunc K) L] [IsScalarTower K[X] (RatFunc K) L]
  [DifferentialAlgebra K L] [NzUnit K L] {E : LinOps α β} {N : CField β L E.Q} {T : ElCode α β} {θ : L} {k : ℕ} {fs : Row α}

variable (θ) in
include θ in
lemma finishL_all {w : GPoly α} {int : GFrac α → IntResult (GFrac α)} {us : List (El α)} (hus : ∀ u ∈ us, ElOk M k u) {f : El α}
    {r : Option (El α × List α)} (hr : ∀ Z cs, r = some (Z, cs) → ElOk M k Z) :
    (finishL O (k + 1) fs w (O.nmonomial w) int us f r).All (ElOk M k) := by
  rcases r with _ | ⟨Z, cs⟩
  · trivial
  rw [finishL]
  split
  · trivial
  rename_i g logs _
  have hF : ∀ q : GFrac α, ElOk M k (elFrac O (k + 1) q) := fun q ↦ (elFrac_spec M (θ := θ) (k := k) q).1
  have hP : ∀ p : GPoly α, ElOk M k (elPoly O (k + 1) p) := fun p ↦ (elPoly_spec M θ k p).1
  refine ⟨(elAdd_spec M θ k _ _ (hr Z cs rfl) (hF g)).1, fun l hl ↦ ?_⟩
  rcases List.mem_append.1 hl with hl | hl
  · obtain ⟨l, -, rfl⟩ := List.mem_map.1 hl
    refine ⟨?_, ?_, ?_⟩ <;>
    · intro a ha
      obtain ⟨a, -, rfl⟩ := List.mem_map.1 ha
      exact hF a
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hl
    have hi := List.mem_range.1 hi
    refine ⟨?_, ?_, ?_⟩ <;> simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    · exact ⟨hP _, hP _⟩
    · exact hP _
    · rw [List.getD_eq_getElem _ _ hi]; exact hus _ (List.getElem_mem hi)

/-- **Integration on the curve**, in the codes of `L`. -/
theorem intL_spec (hc : CurveOk M E N T θ k fs) {sol : β → List β → List (List α × β)} (hsol : ∀ bs, SolSpan M N E.Q.zero bs (sol E.Q.zero bs))
    (exp : Bool) (η : α) (hW : NoNewConst (GPoly.toPoly M (ktW O exp η)))
    (hD : ∀ p : K[X], (algebraMap K[X] L p)′ = algebraMap K[X] L (implicitDeriv (GPoly.toPoly M (ktW O exp η)) p))
    (hcl : ∀ x : L, IsIntegral K x → ∃ c : K, x = algebraMap K[X] L (C c)) {int : GFrac α → IntResult (GFrac α)}
    (hint : letI := ratFuncOfDeriv (GPoly.toPoly M (ktW O exp η))
      ∀ g, IntSpec (GFrac.sem M) (GPoly.toPoly (CField.nmonomial M (ktW O exp η))) (GFrac.sem M g) (int g))
    {f : El α} (hf : ElOk M k f) {us : List (El α)} (hcover : Covers M θ k (poleDen O exp f) us) :
    IntSpec N.sem (GPoly.toPoly N) (esem M θ k f) ((intL O (k + 1) fs (ktW O exp η) E T sol int us f).map T.ofEl) := by
  have := hc.finite
  have hinv := invOk_of_sep M (RatFunc K) hc.setup
  obtain ⟨hus, hcov⟩ := id hcover
  obtain ⟨-, htok, hval⟩ := logs_spec M hc.setup hc.span _ hD hinv us hus hcov.1
  obtain ⟨hf1, hf2⟩ := elTl_spec M hc.setup hc.span f hf
  set vt := (us.map (elLd O (k + 1) fs (ktW O exp η))).map (elTl O (k + 1) fs) with hvt
  have hlen : vt.length = us.length := by simp [hvt]
  have hval' : ∀ c : ℕ → K, ∑ i ∈ Finset.range us.length, algebraMap K L (c i) * esem M θ k (vt.getD i ([], [])) =
      ∑ i ∈ Finset.range us.length, algebraMap K[X] L (C (c i)) *
        traceless (RatFunc K) (Differential.logDeriv (esem M θ k (us.getD i ([], [])))) := fun c ↦
    Finset.sum_congr rfl fun i hi ↦ by rw [(hval i (Finset.mem_range.1 hi)).2, IsScalarTower.algebraMap_apply K K[X] L]; rfl
  refine IntSpec.map_code (p := ElOk M k) (fun a ha ↦ hc.el.of_sem a ha) (fun q hq ↦ ?_)
    (finishL_all θ hus fun Z cs h ↦ (tlSolve_sound hc.lin hc.el hsol hf1 htok h).1)
    (finishL_spec M exp η hW hc.setup hc.span hD hcl hint f hf hcover (fun Z cs h ↦ ?_) fun Z c hcc hZ ↦ ?_)
  · induction q with
    | nil => simp [elPolyL]
    | cons a q ih =>
      rw [List.map_cons, GPoly.toPoly_cons, ih fun b hb ↦ hq b (List.mem_cons_of_mem _ hb), hc.el.of_sem a (hq a List.mem_cons_self)]
      rfl
  · obtain ⟨h1, h2, h3⟩ := tlSolve_sound hc.lin hc.el hsol hf1 htok h
    rw [hlen, hval', hf2] at h3
    exact ⟨h1, h2, h3⟩
  · exact tlSolve_complete hc.el hsol hf1 htok (fun i hi ↦ hcc i (hlen ▸ hi)) (by rw [hlen, hval', hf2, hZ])

end Int

section Kt

/-- **Integration over `K(t)[Z]/(F)`**: `cov n fs e` lists logarithms that cover the units away from `e` on the curve `fs` of degree `n`. -/
def ktInt {α : Type*} (P : RischOps α) (fac : GPoly α → List (GPoly α)) (sol : GPoly α → GPoly α → List (GPoly α) → List (List α × GPoly α))
    (exp : Bool) (η : α) (den : ℕ → Row α → El α → List (El α) → GPoly α) (int : GFrac α → IntResult (GFrac α))
    (cov : ℕ → Row α → GPoly α → List (El α)) (Fc f : GPoly (GFrac α)) : IntResult (GPoly (GFrac α)) :=
  let w := ktW P.O exp η
  let O₁ := P.O.nmonomial w
  let n := degOf O₁ Fc
  let l := scaleDen n P O₁ Fc
  let fs := scaleRow n P O₁ l Fc
  let T := algEl P O₁ Fc n l
  let E := ktLin P.O O₁ Fc
  (intL P.O n fs w E T (curveSol P fac sol exp η den n fs E T) int (cov n fs (poleDen P.O exp (T.toEl f))) (T.toEl f)).map T.ofEl

variable {α K : Type} [Field K] [Differential K] [CharZero K] {P : RischOps α} (R : RischField K P)

theorem ktInt_spec {fac : GPoly α → List (GPoly α)} (hfac : FacCl R.M fac)
    {sol : GPoly α → GPoly α → List (GPoly α) → List (List α × GPoly α)} (hsol : PrdeCl R.M sol) {exp : Bool} {η : α}
    (hW : NoNewConst (GPoly.toPoly R.M (ktW P.O exp η))) (hη : R.ldrOk (R.M.sem η)) {den : ℕ → Row α → El α → List (El α) → GPoly α}
    {int : GFrac α → IntResult (GFrac α)} {cov : ℕ → Row α → GPoly α → List (El α)} :
    letI := ratFuncOfDeriv (GPoly.toPoly R.M (ktW P.O exp η))
    let M₁ := CField.nmonomial R.M (ktW P.O exp η)
    ∀ (_ : ∀ g, IntSpec M₁.sem (GPoly.toPoly M₁) (M₁.sem g) (int g)) (Fc : GPoly (GFrac α)) [Fact (Irreducible (GPoly.toPoly M₁ Fc))]
      [Fact (GPoly.toPoly M₁ Fc).Monic] (k : ℕ) (_ : (GPoly.toPoly M₁ Fc).natDegree = k + 1)
      (_ : DenOk R exp (algTheta R M₁ Fc k) k (den (k + 1) (scaleRow (k + 1) P (P.O.nmonomial (ktW P.O exp η))
        (scaleDen (k + 1) P (P.O.nmonomial (ktW P.O exp η)) Fc) Fc)))
      (_ : ∀ e : GPoly α, GPoly.toPoly R.M e ≠ 0 → Covers R.M (algTheta R M₁ Fc k) k e (cov (k + 1) (scaleRow (k + 1) P (P.O.nmonomial (ktW P.O exp η))
        (scaleDen (k + 1) P (P.O.nmonomial (ktW P.O exp η)) Fc) Fc) e))
      (_ : ∀ x : AL M₁ Fc, IsIntegral K x → ∃ c : K, x = algebraMap K[X] (AL M₁ Fc) (C c)) (f : GPoly (GFrac α)),
      IntSpec (algM M₁ Fc).sem (GPoly.toPoly (algM M₁ Fc)) ((algM M₁ Fc).sem f) (ktInt P fac sol exp η den int cov Fc f) := by
  let _ := ratFuncOfDeriv (GPoly.toPoly R.M (ktW P.O exp η))
  intro M₁ hint Fc h1 h2 k hk hden hcov hcl f
  have hn : degOf (P.O.nmonomial (ktW P.O exp η)) Fc = k + 1 := (natDegree_eq_degOf M₁ Fc h2.out.ne_zero).symm.trans hk
  have := algDiffAlg M₁ Fc
  have : NzUnit K (AL M₁ Fc) := nzUnit_field
  have hc := algCurveOk R M₁ (fun _ ↦ rfl) Fc hk
  have hD := algCurve_deriv M₁ Fc fun p ↦ ratFuncOfDeriv_algebraMap (GPoly.toPoly R.M (ktW P.O exp η)) p
  have hf := hc.el.to_ok f
  rw [ktInt, ← hc.el.to_sem f]
  simp only [hn]
  refine intL_spec hc (fun bs ↦ curveSol_spec R hc hfac hsol hD hW hη hden _ bs) exp η hW hD hcl hint hf (hcov _ ?_)
  rw [poleDen]
  split_ifs
  · rw [toPoly_mul]
    exact mul_ne_zero (by simp [R.M.sem_one, R.M.sem_zero]) hf.1
  · exact hf.1

end Kt

end R2

end VerifiedRisch
