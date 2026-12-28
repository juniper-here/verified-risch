import VerifiedRisch.ParHermite

/-!
# Projecting a parametric problem from `K(t)` to `K`

* `parLoop`: a list of conditions, each solved on the combinations of the basis found so far.
* `ProjSpec fs pr`: the result of one step down a tower. `pr` lists constant vectors `β` with
  elements `g_β ∈ K`. The `β` span the constants `x` for which `Σ xⱼ fⱼ − g` is elementary for some
  `g ∈ K`, and for `x = Σ z_β β` the element `g = Σ z_β g_β` is one.
* `ProjSpec.elem`: if an element of `K` is elementary over `K(t)` exactly when it is over `K` (true
  for `t = log u` and `t = exp u`), then solving the parametric problem for the `g_β` over `K`
  solves it for the `fⱼ` over `K(t)`.
-/

universe u

open Polynomial Differential

namespace VerifiedRisch

variable {α : Type*}

section Loop

/-- Conditions `sol j`, `j ∈ js`, added one at a time to the basis `Bs`. -/
def parLoop (O : COps α) (m : ℕ) (sol : ℕ → List (List α) → List (List α)) :
    List ℕ → List (List α) → List (List α)
  | [], Bs => Bs
  | j :: js, Bs => parLoop O m sol js ((sol j Bs).map (vcomb O m Bs))

/-- The coefficient of index `j` of `Σₗ βₗ Λsₗ`. -/
def coefAt (O : COps α) (Λs : List (GPoly α)) (j : ℕ) (β : List α) : α :=
  dotC O Λs.length β (Λs.map fun Λ ↦ Λ.getD j O.zero)

variable {O : COps α} {K : Type*} [Field K] [Differential K] {M : CField α K O}

theorem parLoop_spec {m : ℕ} {sol : ℕ → List (List α) → List (List α)} {P : ℕ → (ℕ → K) → Prop}
    (hP : ∀ j, ∀ x y : ℕ → K, (∀ i < m, x i = y i) → (P j x ↔ P j y))
    (hsol : ∀ j Bs, SpanSpec M (List.length Bs) (fun z ↦ P j (bval M Bs z)) (sol j Bs)) :
    ∀ (js : List ℕ) (adm : (ℕ → K) → Prop) (Bs : List (List α)), SpanSpec M m adm Bs →
      SpanSpec M m (fun x ↦ adm x ∧ ∀ j ∈ js, P j x) (parLoop O m sol js Bs) := by
  intro js
  induction js with
  | nil => intro adm Bs h; exact h.congr fun x _ ↦ by simp
  | cons j js ih =>
    intro adm Bs h
    exact (ih _ _ (spanSpec_comp h (hP j) (hsol j Bs))).congr fun x _ ↦ by
      simp only [List.mem_cons, forall_eq_or_imp, and_assoc]

variable (M)

lemma lin_dotC {β : Type*} (f : β → α) (l : List β) (v : List α) :
    M.sem (dotC O l.length v (l.map f)) = lin (fun b ↦ M.sem (f b)) l (vec M v) := by
  rw [← rapp_map M f l, sem_dotC, dotN, rapp]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [getD_map_sem, getD_map_sem, vec, mul_comm]

/-- A combination with coefficients `Σₗ zₗ Bsₗ` is a combination of combinations. -/
lemma lin_bval {β V : Type*} [AddCommGroup V] [Module K V] (f : β → V) (l : List β)
    (Bs : List (List α)) (z : ℕ → K) :
    lin f l (bval M Bs z) = lin (fun v ↦ lin f l (vec M v)) Bs z := by
  have hz : ∀ (l : List β), lin f l (fun _ ↦ (0 : K)) = 0 := fun l ↦ by
    induction l with
    | nil => rfl
    | cons b l ih => rw [lin_cons, ih, zero_smul, add_zero]
  have hadd : ∀ (l : List β) (c : K) (a b : ℕ → K),
      lin f l (fun j ↦ c * a j + b j) = c • lin f l a + lin f l b := fun l ↦ by
    induction l with
    | nil => intros; simp
    | cons e l ih =>
      intro c a b
      rw [lin_cons, lin_cons, lin_cons, ih c (fun j ↦ a (j + 1)) fun j ↦ b (j + 1), add_smul,
        smul_add, mul_smul]
      abel
  induction Bs generalizing z with
  | nil => rw [show bval M [] z = fun _ ↦ (0 : K) from funext fun j ↦ by simp [bval], hz]; rfl
  | cons v Bs ih =>
    have : bval M (v :: Bs) z = fun j ↦ z 0 * vec M v j + bval M Bs (fun l ↦ z (l + 1)) j := by
      funext j
      rw [bval, List.length_cons, Finset.sum_range_succ', add_comm]
      rfl
    rw [this, hadd, lin_cons, ih]

lemma sem_coefAt (Λs : List (GPoly α)) (j : ℕ) (β : List α) :
    M.sem (coefAt O Λs j β) = (lin (GPoly.toPoly M) Λs (vec M β)).coeff j := by
  rw [coefAt, lin_dotC, coeff_lin]

/-- The coefficients of the basis combinations, as one parametric right-hand side. -/
lemma lsum_coefAt (Λs : List (GPoly α)) (j : ℕ) (Bs : List (List α)) (z : ℕ → K) :
    lsum M (Bs.map (coefAt O Λs j)) z = (lin (GPoly.toPoly M) Λs (bval M Bs z)).coeff j := by
  rw [lsum_eq_lin, lin_map, lin_bval, map_lin (fun p : K[X] ↦ p.coeff j) (by simp) Bs _ z (by simp)]
  exact lin_congr (fun v _ ↦ sem_coefAt M Λs j v) fun _ _ ↦ rfl

end Loop

section Proj

variable {O : COps α} {K : Type u} [Field K] [Differential K] (M : CField α K O)

/-- A constant vector that agrees with `x` below `m`. -/
def trunc (m : ℕ) (x : ℕ → K) (j : ℕ) : K := if j < m then x j else 0

lemma trunc_const {m : ℕ} {x : ℕ → K} (hx : ∀ j < m, (x j)′ = 0) (j : ℕ) : (trunc m x j)′ = 0 := by
  unfold trunc
  split_ifs with h
  · exact hx j h
  · exact map_zero _

omit [Differential K] in
lemma lin_trunc {β V : Type*} [AddCommGroup V] [Module K V] (f : β → V) (l : List β) (x : ℕ → K) :
    lin f l (trunc l.length x) = lin f l x :=
  lin_congr (fun _ _ ↦ rfl) fun j hj ↦ by rw [trunc, ite_eq_left hj]

/-- **The specification of one step down**, from `K(t)` to `K`. -/
structure ProjSpec [Differential (RatFunc K)] (fs : List (GFrac α)) (pr : List (List α × α)) :
    Prop where
  span : SpanSpec M fs.length
    (fun x ↦ ∃ g : K, HasElementaryIntegral (lin (GFrac.sem M) fs x - algebraMap K (RatFunc K) g))
    (pr.map Prod.fst)
  proj : ∀ z : ℕ → K, (∀ l, (z l)′ = 0) →
    HasElementaryIntegral (lin (GFrac.sem M) fs (bval M (pr.map Prod.fst) z) -
      algebraMap K (RatFunc K) (lsum M (pr.map Prod.snd) z))

/-- The constants `x` for which `Σ xⱼ fⱼ` has an elementary integral, `fⱼ` codes of `K`. -/
def ElemSpan (fs : List α) (Bs : List (List α)) : Prop :=
  SpanSpec M fs.length (fun x ↦ HasElementaryIntegral (lsum M fs x)) Bs

variable {M}

/-- **The parametric problem over `K(t)` from the one over `K`.** -/
theorem ProjSpec.elem [CharZero K] [Differential (RatFunc K)] {fs : List (GFrac α)}
    {pr : List (List α × α)} (h : ProjSpec M fs pr)
    (hdown : ∀ c : K, HasElementaryIntegral (algebraMap K (RatFunc K) c) ↔ HasElementaryIntegral c)
    {Cs : List (List α)} (hC : ElemSpan M (pr.map Prod.snd) Cs) :
    SpanSpec M fs.length (fun x ↦ HasElementaryIntegral (lin (GFrac.sem M) fs x))
      (Cs.map (vcomb O fs.length (pr.map Prod.fst))) := by
  have hC' : SpanSpec M (pr.map Prod.fst).length (fun z ↦ HasElementaryIntegral
      (lin (GFrac.sem M) fs (bval M (pr.map Prod.fst) z))) Cs := by
    have hl : (pr.map Prod.fst).length = (pr.map Prod.snd).length := by simp
    rw [hl]
    refine SpanSpec.congr hC fun z hz ↦ ?_
    set z' := trunc (pr.map Prod.snd).length z
    have hz' := trunc_const hz
    have e1 : bval M (pr.map Prod.fst) z = bval M (pr.map Prod.fst) z' :=
      funext fun j ↦ bval_congr _ _ _ (fun l hl' ↦ by
        simp only [z', trunc]; rw [ite_eq_left (hl ▸ hl')]) j
    have e2 : lsum M (pr.map Prod.snd) z = lsum M (pr.map Prod.snd) z' :=
      lsum_congr M _ _ _ fun l hl' ↦ by simp only [z', trunc]; rw [ite_eq_left hl']
    rw [e1, e2, ← hdown]
    have hp := h.proj z' hz'
    constructor
    · intro h1
      have := h1.sub hp
      rwa [sub_sub_cancel] at this
    · intro h1
      have := hp.add h1
      rwa [sub_add_cancel] at this
  refine (spanSpec_comp (P := fun x ↦ HasElementaryIntegral (lin (GFrac.sem M) fs x)) h.span
    (fun x y hxy ↦ by rw [lin_congr (fun _ _ ↦ rfl) hxy]) hC').congr fun x _ ↦ ?_
  exact ⟨fun h1 ↦ ⟨⟨0, by rwa [map_zero, sub_zero]⟩, h1⟩, fun h1 ↦ h1.2⟩

/-- **A basis over `K`, read over `K(t)`** when `K(t)` has no constants outside `K`. -/
theorem ElemSpan.lift [CharZero K] (w : GPoly α)
    (hconst : letI := ratFuncOfDeriv (GPoly.toPoly M w)
      ∀ a : RatFunc K, a′ = 0 → a ∈ Set.range (algebraMap K (RatFunc K)))
    {fs : List (GFrac α)} {Bs : List (List α)}
    (h : letI := ratFuncOfDeriv (GPoly.toPoly M w)
      SpanSpec M fs.length (fun x ↦ HasElementaryIntegral (lin (GFrac.sem M) fs x)) Bs) :
    letI := ratFuncOfDeriv (GPoly.toPoly M w)
    ElemSpan (CField.nmonomial M w) fs (Bs.map (List.map (liftC O))) := by
  let _ := ratFuncOfDeriv (GPoly.toPoly M w)
  have _ := differentialAlgebra_ratFuncOfDeriv (GPoly.toPoly M w)
  have hinj := (algebraMap K (RatFunc K)).injective
  have hvec : ∀ (v : List α) j, vec (CField.nmonomial M w) (v.map (liftC O)) j =
      algebraMap K (RatFunc K) (vec M v j) := fun v j ↦ by
    change GFrac.sem M ((v.map (liftC O)).getD j ([], [O.one])) = _
    rw [vec]
    by_cases hj : j < v.length
    · rw [List.getD_eq_getElem _ _ (by simpa using hj), List.getElem_map, sem_liftC,
        List.getD_eq_getElem _ _ hj]
    · rw [List.getD_eq_default _ _ (by simpa using hj),
        List.getD_eq_default _ _ (by simpa using hj),
        M.sem_zero, map_zero]
      simp [GFrac.sem]
  have hbval : ∀ (z : ℕ → K) j, bval (CField.nmonomial M w) (Bs.map (List.map (liftC O)))
      (fun l ↦ algebraMap K (RatFunc K) (z l)) j = algebraMap K (RatFunc K) (bval M Bs z j) := by
    intro z j
    simp only [bval, List.length_map, map_sum, map_mul]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    rw [List.getD_eq_getElem _ _ (by simpa using hl), List.getElem_map, hvec,
      List.getD_eq_getElem _ _ (Finset.mem_range.1 hl)]
  have hsum : ∀ x : ℕ → K, lsum (CField.nmonomial M w) fs (fun j ↦ algebraMap K (RatFunc K) (x j)) =
      lin (GFrac.sem M) fs x := fun x ↦ by
    rw [lsum_eq_lin]
    clear h
    induction fs generalizing x with
    | nil => rfl
    | cons f fs ih => rw [lin_cons, lin_cons, ih fun j ↦ x (j + 1), Algebra.smul_def (x 0)]; rfl
  refine ⟨fun v hv j ↦ ?_, fun x hx ↦ ?_⟩
  · obtain ⟨v, hv', rfl⟩ := List.mem_map.1 hv
    rw [hvec, deriv_algebraMap, h.1 v hv' j, map_zero]
  · choose κ hκ hxκ using fun j ↦ const_preimage _ hconst _ (trunc_const hx j)
    have e : lsum (CField.nmonomial M w) fs x = lin (GFrac.sem M) fs κ := by
      rw [← hsum]
      exact lsum_congr _ _ _ _ fun j hj ↦ by rw [← hxκ j, trunc, ite_eq_left hj]
    change HasElementaryIntegral (lsum (CField.nmonomial M w) fs x) ↔ _
    rw [e, show HasElementaryIntegral (lin (GFrac.sem M) fs κ) ↔ _ from h.2 κ fun j _ ↦ hκ j]
    constructor
    · rintro ⟨z, hz, hzx⟩
      refine ⟨fun l ↦ algebraMap K (RatFunc K) (z l), fun l ↦ ?_, fun j hj ↦ ?_⟩
      · rw [deriv_algebraMap, hz l, map_zero]
      · rw [hbval, ← hzx j hj, ← hxκ j, trunc, ite_eq_left hj]
    · rintro ⟨z, hz, hzx⟩
      choose ζ hζ hzζ using fun l ↦ const_preimage _ hconst _ (hz l)
      refine ⟨ζ, hζ, fun j hj ↦ hinj ?_⟩
      rw [← hbval, ← hxκ j, trunc, ite_eq_left hj, hzx j hj]
      exact congrArg (fun y ↦ bval _ _ y j) (funext hzζ)

end Proj

end VerifiedRisch
