import VerifiedRisch.R2ConstCover

/-!
# Integration over the finite extensions of `K(t)`

`intL` integrates on a curve over `K(t)`: the traceless part with a solver of the parametric Risch equation for `a = 0` (`tlSolve`), the trace
with an integrator of `K(t)` (`finishL`). `extInt`, `extInt_spec`: the same for `K(t)[Z]/(F)`, in the codes of that field. The logarithms, over a
constant extension where they cover the units away from the poles that the integration uses (`ConstCoversOn`, `intSel`), are an argument, and
`K` is algebraically closed in `K(t)[Z]/(F)`.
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

/-- **Integration on the curve**, given the logarithms `us` over the roots of `H`, the integrator `int` of `K(t)` and the solver `sol`. -/
def intL (O : COps α) (n : ℕ) (fs : Row α) (w : GPoly α) (E : LinOps α β) (T : ElCode α β) (sol : β → List β → List (List α × β))
    (int : GFrac α → IntResult (GFrac α)) (H : GPoly α) (us : List (List (El α))) (f : El α) : IntResult (El α) :=
  let ts := conjItems E T H us
  finishL O n fs (O.nmonomial w) int ts f (tlSolve O E T sol (elTl O n fs f) (ts.map fun t ↦ elTl O n fs t.2))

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

lemma finishL_all (S : Setup M θ k fs) {w : GPoly α} {int : GFrac α → IntResult (GFrac α)} {ts : List (LogItem α)} (hts : ∀ t ∈ ts, ItemOk M θ k t)
    {f : El α} {r : Option (El α × List α)} (hr : ∀ Z cs, r = some (Z, cs) → ElOk M k Z) :
    (finishL O (k + 1) fs (O.nmonomial w) int ts f r).All (ElOk M k) := by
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
    obtain ⟨h1, h2, h3⟩ := (hts (ts.getD i (⟨[], [], []⟩, ([], []))) (by rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi)).codes
    refine ⟨h1, fun a ha ↦ ?_, h3⟩
    obtain ⟨a, ha', rfl⟩ := List.mem_map.1 ha
    exact (elMul_spec M θ k fs S.hfs S.hθ _ _ (hP _) (h2 a ha')).1

/-- The integrand of `tlSolve` in `intL`, in the field. -/
lemma tl_val (hc : CurveOk M E N T θ k fs) {f : El α} (hf : ElOk M k f) {ts : List (LogItem α)} (hts : ∀ t ∈ ts, ItemOk M θ k t) :
    (∀ v ∈ ts.map fun t ↦ elTl O (k + 1) fs t.2, ElOk M k v) ∧ (ElOk M k (elTl O (k + 1) fs f)) ∧ ∀ (c : ℕ → K) (Z : L),
      esem M θ k (elTl O (k + 1) fs f) = Z′ + ∑ i ∈ Finset.range (ts.map fun t ↦ elTl O (k + 1) fs t.2).length,
          algebraMap K L (c i) * esem M θ k ((ts.map fun t ↦ elTl O (k + 1) fs t.2).getD i ([], [])) ↔
        traceless (RatFunc K) (esem M θ k f) = Z′ + ∑ i ∈ Finset.range ts.length, algebraMap K[X] L (C (c i)) *
          traceless (RatFunc K) (esem M θ k (ts.getD i (⟨[], [], []⟩, ([], []))).2) := by
  have := hc.finite
  obtain ⟨hf1, hf2⟩ := elTl_spec M hc.setup hc.span f hf
  have hv : ∀ t ∈ ts, _ := fun t ht ↦ elTl_spec M hc.setup hc.span t.2 (hts t ht).val
  refine ⟨fun v hv' ↦ by obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hv'; exact (hv t ht).1, hf1, fun c Z ↦ ?_⟩
  rw [hf2, List.length_map, Finset.sum_congr rfl fun i hi ↦ ?_]
  have hi := Finset.mem_range.1 hi
  rw [getD_map_lt ts _ _ (⟨[], [], []⟩, ([], [])) hi, (hv _ (by rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi)).2,
    IsScalarTower.algebraMap_apply K K[X] L]
  rfl

section Run

variable (hc : CurveOk M E N T θ k fs) {sol : β → List β → List (List α × β)} (hsol : ∀ bs, SolSpan M N E.Q.zero bs (sol E.Q.zero bs))
  {w : GPoly α} (hD : ∀ p : K[X], (algebraMap K[X] L p)′ = algebraMap K[X] L (implicitDeriv (GPoly.toPoly M w) p))
  {int : GFrac α → IntResult (GFrac α)} (hint : letI := ratFuncOfDeriv (GPoly.toPoly M w)
    ∀ g, IntSpec (GFrac.sem M) (GPoly.toPoly (CField.nmonomial M w)) (GFrac.sem M g) (int g))
  {f : El α} (hf : ElOk M k f) {H : GPoly α} {us : List (List (El α))} (hcl : ∀ x : L, IsIntegral K x → ∃ c : K, x = algebraMap K[X] L (C c)) (hl : ListOk M k H us)

include hc hsol hD hint hf hcl hl in
/-- **What `intL` rests on**: with a usable list, only the answer "no solution" of `tlSolve` needs a reason. -/
theorem intL_of (hno : tlSolve O E T sol (elTl O (k + 1) fs f) ((conjItems E T H us).map fun t ↦ elTl O (k + 1) fs t.2) = none →
      ¬ HasElementaryIntegral (esem M θ k f)) :
    IntSpec N.sem (GPoly.toPoly N) (esem M θ k f) ((intL O (k + 1) fs w E T sol int H us f).map T.ofEl) := by
  have := hc.finite
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap (RatFunc K) L).injective
  have hts := conjItems_ok hc.lin hc.el hcl hl
  obtain ⟨htok, hf1, hval⟩ := tl_val hc hf hts
  rw [intL]
  cases hr : tlSolve O E T sol (elTl O (k + 1) fs f) ((conjItems E T H us).map fun t ↦ elTl O (k + 1) fs t.2) with
  | none => exact hno hr
  | some r =>
    have hs := tlSolve_sound hc.lin hc.el hsol hf1 htok (Z := r.1) (cs := r.2) hr
    have hs3 := (hval _ _).1 hs.2.2
    refine IntSpec.map_code (p := ElOk M k) (fun a ha ↦ hc.el.of_sem a ha) (fun q hq ↦ toPoly_ofEl hc.el hq)
      (finishL_all hc.setup hts fun Z cs h ↦ by cases h; exact hs.1)
      (finishL_spec M hc.setup hc.span hD hint f hf hts (fun _ ↦ ⟨_, _, fun i _ ↦ hs.2.1 i, hs3⟩) (fun Z cs h ↦ ?_) fun _ _ _ _ ↦ rfl)
    cases h
    exact ⟨hs.1, hs.2.1, hs3⟩

include hc hsol hD hint hf hcl hl in
/-- **An answer "elementary" of `intL` is right** for every usable list, also one that doesn't cover. -/
theorem intL_sound (h : (intL O (k + 1) fs w E T sol int H us f).map T.ofEl ≠ .nonElem) :
    IntSpec N.sem (GPoly.toPoly N) (esem M θ k f) ((intL O (k + 1) fs w E T sol int H us f).map T.ofEl) := by
  refine intL_of hc hsol hD hint hf hcl hl fun h0 ↦ ?_
  rw [intL, h0] at h
  exact absurd rfl h

end Run

/-- **Integration on the curve**, in the codes of `L`. -/
theorem intL_spec (hc : CurveOk M E N T θ k fs) {sol : β → List β → List (List α × β)} (hsol : ∀ bs, SolSpan M N E.Q.zero bs (sol E.Q.zero bs))
    (exp : Bool) (η : α) (hW : NoNewConst (GPoly.toPoly M (ktW O exp η)))
    (hD : ∀ p : K[X], (algebraMap K[X] L p)′ = algebraMap K[X] L (implicitDeriv (GPoly.toPoly M (ktW O exp η)) p))
    (hcl : ∀ x : L, IsIntegral K x → ∃ c : K, x = algebraMap K[X] L (C c)) {int : GFrac α → IntResult (GFrac α)}
    (hint : letI := ratFuncOfDeriv (GPoly.toPoly M (ktW O exp η))
      ∀ g, IntSpec (GFrac.sem M) (GPoly.toPoly (CField.nmonomial M (ktW O exp η))) (GFrac.sem M g) (int g))
    {f : El α} (hf : ElOk M k f) {H : GPoly α} {us : List (List (El α))}
    (hcover : ConstCoversOn M θ k (poleDen O exp f) H us (intSel (esem M θ k f))) :
    IntSpec N.sem (GPoly.toPoly N) (esem M θ k f) ((intL O (k + 1) fs (ktW O exp η) E T sol int H us f).map T.ofEl) := by
  have := hc.finite
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap (RatFunc K) L).injective
  obtain ⟨he0, hef, hnorm⟩ := poleDen_spec M exp η hW hf
  refine intL_of hc hsol hD hint hf hcl hcover.usable fun h0 hel ↦ ?_
  obtain ⟨Z, c, hc', hZ⟩ := conjItems_spec hc.lin hc.el _ hW hD hcl he0 hnorm hcover (awayInt_esem M hc.setup hf hef) hel
  obtain ⟨htok, hf1, hval⟩ := tl_val hc hf
    (conjItems_ok hc.lin hc.el hcl hcover.usable)
  have := tlSolve_complete hc.el hsol hf1 htok (fun i _ ↦ hc' i) ((hval _ _).2 hZ)
  rw [h0] at this
  exact absurd this (by simp)

end Int

section Kt

/-- The denominator for which integration of `f` over `K(t)[Z]/(F)` asks for logarithms. -/
def extPole {α : Type*} (P : RischOps α) (exp : Bool) (η : α) (Fc f : GPoly (GFrac α)) : GPoly α :=
  let O₁ := P.O.nmonomial (ktW P.O exp η)
  let n := degOf O₁ Fc
  poleDen P.O exp ((algEl P O₁ Fc n (scaleDen n P O₁ Fc)).toEl f)

/-- **Integration over `K(t)[Z]/(F)`**: `cov n fs e gs` is a polynomial `H` with a list of logarithms
that cover the units away from `e` on the curve `fs` of degree `n` that the integration of the element `gs = [f]` uses, over the roots of
`H` (`ConstCoversOn` with `useSel`). -/
def extInt {α : Type*} (P : RischOps α) (fac : GPoly α → List (GPoly α)) (sol : GPoly α → GPoly α → List (GPoly α) → List (List α × GPoly α))
    (exp : Bool) (η : α) (int : GFrac α → IntResult (GFrac α))
    (cov : ℕ → Row α → GPoly α → List (El α) → GPoly α × List (List (El α))) (Fc f : GPoly (GFrac α)) : IntResult (GPoly (GFrac α)) :=
  let w := ktW P.O exp η
  let O₁ := P.O.nmonomial w
  let n := degOf O₁ Fc
  let l := scaleDen n P O₁ Fc
  let fs := scaleRow n P O₁ l Fc
  let T := algEl P O₁ Fc n l
  let E := ktLin P.O O₁ Fc
  let us := cov n fs (extPole P exp η Fc f) [T.toEl f]
  (intL P.O n fs w E T (curveSol P fac sol exp η n fs E T) int us.1 us.2 (T.toEl f)).map T.ofEl

variable {α K : Type} [Field K] [Differential K] [CharZero K] {P : RischOps α} (R : RischField K P)

section Run

variable {fac : GPoly α → List (GPoly α)} (hfac : FacCl R.M fac) {sol : GPoly α → GPoly α → List (GPoly α) → List (List α × GPoly α)}
  (hsol : PrdeCl R.M sol) {exp : Bool} {η : α} (hW : NoNewConst (GPoly.toPoly R.M (ktW P.O exp η))) (hη : R.ldrOk (R.M.sem η))
  {int : GFrac α → IntResult (GFrac α)} {cov : ℕ → Row α → GPoly α → List (El α) → GPoly α × List (List (El α))}

include hfac hsol hW hη in
theorem extInt_spec : letI := ratFuncOfDeriv (GPoly.toPoly R.M (ktW P.O exp η))
    let M₁ := CField.nmonomial R.M (ktW P.O exp η)
    ∀ (_ : ∀ g, IntSpec M₁.sem (GPoly.toPoly M₁) (M₁.sem g) (int g)) (Fc : GPoly (GFrac α)) [Fact (Irreducible (GPoly.toPoly M₁ Fc))]
      [Fact (GPoly.toPoly M₁ Fc).Monic] (k : ℕ) (_ : (GPoly.toPoly M₁ Fc).natDegree = k + 1)
      (_ : ∀ x : AL M₁ Fc, IsIntegral K x → ∃ c : K, x = algebraMap K[X] (AL M₁ Fc) (C c)) (f : GPoly (GFrac α))
      (_ : let e := extPole P exp η Fc f
        let T := algEl P (P.O.nmonomial (ktW P.O exp η)) Fc (k + 1) (scaleDen (k + 1) P (P.O.nmonomial (ktW P.O exp η)) Fc)
        let us := cov (k + 1) (scaleRow (k + 1) P (P.O.nmonomial (ktW P.O exp η)) (scaleDen (k + 1) P (P.O.nmonomial (ktW P.O exp η)) Fc) Fc) e
          [T.toEl f]
        GPoly.toPoly R.M e ≠ 0 → ConstCoversOn R.M (algTheta P M₁ Fc k R.M) k e us.1 us.2 (useSel [(algM M₁ Fc).sem f])),
      IntSpec (algM M₁ Fc).sem (GPoly.toPoly (algM M₁ Fc)) ((algM M₁ Fc).sem f) (extInt P fac sol exp η int cov Fc f) := by
  let _ := ratFuncOfDeriv (GPoly.toPoly R.M (ktW P.O exp η))
  intro M₁ hint Fc h1 h2 k hk hcl f hcov
  have hn : degOf (P.O.nmonomial (ktW P.O exp η)) Fc = k + 1 := (natDegree_eq_degOf M₁ Fc h2.out.ne_zero).symm.trans hk
  have := algDiffAlg M₁ Fc
  have : NzUnit K (AL M₁ Fc) := nzUnit_field
  have hc := algCurveOk R M₁ (fun _ ↦ rfl) Fc hk
  have hD := algCurve_deriv M₁ Fc fun p ↦ ratFuncOfDeriv_algebraMap (GPoly.toPoly R.M (ktW P.O exp η)) p
  have hf := hc.el.to_ok f
  have hcov' := hcov
  rw [extInt, ← hc.el.to_sem f]
  simp only [extPole, hn] at hcov' ⊢
  refine intL_spec hc (fun bs ↦ curveSol_spec R hc hfac hsol hD hW hη _ bs) exp η hW hD hcl hint hf
    ((hcov' (poleDen_spec R.M exp η hW hf).1).mono fun B _ _ _ _ E _ _ _ _ u hu ↦ intSel_useSel _ B E u ?_)
  rwa [hc.el.to_sem f] at hu

include hfac hsol hW hη in
/-- **An answer "elementary" of `extInt` is right** for every usable list, also one that doesn't cover. -/
theorem extInt_sound : letI := ratFuncOfDeriv (GPoly.toPoly R.M (ktW P.O exp η))
    let M₁ := CField.nmonomial R.M (ktW P.O exp η)
    ∀ (_ : ∀ g, IntSpec M₁.sem (GPoly.toPoly M₁) (M₁.sem g) (int g)) (Fc : GPoly (GFrac α)) [Fact (Irreducible (GPoly.toPoly M₁ Fc))]
      [Fact (GPoly.toPoly M₁ Fc).Monic] (k : ℕ) (_ : (GPoly.toPoly M₁ Fc).natDegree = k + 1)
      (_ : ∀ x : AL M₁ Fc, IsIntegral K x → ∃ c : K, x = algebraMap K[X] (AL M₁ Fc) (C c)) (f : GPoly (GFrac α))
      (_ : let e := extPole P exp η Fc f
        let T := algEl P (P.O.nmonomial (ktW P.O exp η)) Fc (k + 1) (scaleDen (k + 1) P (P.O.nmonomial (ktW P.O exp η)) Fc)
        let us := cov (k + 1) (scaleRow (k + 1) P (P.O.nmonomial (ktW P.O exp η)) (scaleDen (k + 1) P (P.O.nmonomial (ktW P.O exp η)) Fc) Fc) e
          [T.toEl f]
        ListOk R.M k us.1 us.2) (_ : extInt P fac sol exp η int cov Fc f ≠ .nonElem),
      IntSpec (algM M₁ Fc).sem (GPoly.toPoly (algM M₁ Fc)) ((algM M₁ Fc).sem f) (extInt P fac sol exp η int cov Fc f) := by
  let _ := ratFuncOfDeriv (GPoly.toPoly R.M (ktW P.O exp η))
  intro M₁ hint Fc h1 h2 k hk hcl f hl
  have hn : degOf (P.O.nmonomial (ktW P.O exp η)) Fc = k + 1 := (natDegree_eq_degOf M₁ Fc h2.out.ne_zero).symm.trans hk
  have := algDiffAlg M₁ Fc
  have : NzUnit K (AL M₁ Fc) := nzUnit_field
  have hc := algCurveOk R M₁ (fun _ ↦ rfl) Fc hk
  have hD := algCurve_deriv M₁ Fc fun p ↦ ratFuncOfDeriv_algebraMap (GPoly.toPoly R.M (ktW P.O exp η)) p
  have hf := hc.el.to_ok f
  rw [extInt, ← hc.el.to_sem f]
  simp only [extPole, hn] at hl ⊢
  exact intL_sound hc (fun bs ↦ curveSol_spec R hc hfac hsol hD hW hη _ bs) hD hint hf hcl hl

end Run

end Kt

end R2

end VerifiedRisch
