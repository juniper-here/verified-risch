import VerifiedRisch.TowerSupply

/-!
# Constants with a root of an element that is no monomial

The constants of `supply` are the field of a tower of constants (`towerR`): roots of algebraic numbers at the bottom,
logarithms and exponentials as parameters above. A root of an element of that field that is no monomial and not
algebraic, such as `√(b² − 4ac)` with `a`, `b`, `c` among the parameters, is not in it. Here it is one root on top:

* `rootFac T fac w n`: the code `D` of `w`, and `yⁿ − D` as its only factor (so it is irreducible; `n ≥ 2`, `D ≠ 0`);
* `rootCode`: the field `K[y]/(yⁿ − D)` (`ConstLevel.root`), `y` read as the principal `exp (log w / n)`; the codes of
  expressions written with `exp (log w · (1/n))` (`codeR`);
* `rootCode_ok`: it means what it says, assuming Schanuel's conjecture;
* `supplyR`: `supply` with at most one such root, added when a constant needs it (`supplyR_ok`);
* `towerAt x₀ steps fs` builds the tower of a list of steps at `x₀` with `supplyR`, with the constants in `fs`. `towerAt_decide`: there are germs at `x₀`
  that solve the equations of the steps, with the principal values, and the integrator of the tower decides there. `towerAt_stop` says when there is no
  tower. The number of starts has no limit, so a missing constant ends the run only when the tower of the constants has no code for it.
-/

open Polynomial Differential Filter Topology

namespace VerifiedRisch

open CTower RTB.Germ

section Root

variable {β : Type} (T : CTower.Tower β) (fac : GPoly β → List (GPoly β))

/-- **The radicand and the factor**: the code `D` of `w`, and `yⁿ − D` when it is its own only factor of degree `n`. -/
def rootFac (w : CExpr) (n : ℕ) : Option (PT β T.r × GPoly (PT β T.r)) :=
  match T.code w with
  | none => none
  | some D =>
    if (ops T.P T.r).O.isZero D ∨ n < 2 then none else
    match ptFac T.P fac T.r (binomC (ops T.P T.r).O D n) with
    | [F] => if degOf (ops T.P T.r).O F = n then some (D, F) else none
    | _ => none

variable (D : PT β T.r) (n : ℕ) (F : GPoly (PT β T.r))

/-- The operations of `K[y]/(F)`. -/
abbrev rOps : RischOps (GPoly (PT β T.r)) := rootOps (ops T.P T.r) (ptFac T.P fac T.r) F

/-- **The code of an expression in `K[y]/(F)`**: field operations, `y` for `exp (log u · (1/n))` with `u` of code `D`,
and the codes of the tower for the rest. -/
def codeR : CExpr → Option (GPoly (PT β T.r))
  | .add a b => do return (rOps T fac F).O.add (← codeR a) (← codeR b)
  | .mul a b => do return (rOps T fac F).O.mul (← codeR a) (← codeR b)
  | .neg a => do return (rOps T fac F).O.neg (← codeR a)
  | .inv a => do return (rOps T fac F).O.inv (← codeR a)
  | .exp z =>
    let dflt := (T.code (.exp z)).map fun c ↦ [c]
    match z with
    | .mul (.log u) (.num q) =>
      if q = ((1 : ℚ) / n, 0) ∧ (T.code u).any (fun c ↦ (ops T.P T.r).O.isZero ((ops T.P T.r).O.add c ((ops T.P T.r).O.neg D)))
      then some [(ops T.P T.r).O.zero, (ops T.P T.r).O.one] else dflt
    | _ => dflt
  | e => (T.code e).map fun c ↦ [c]

/-- The root `exp (log D · (1/n))`, as an expression. -/
def rootEx (b : β → CExpr) : CExpr := .exp (.mul (.log (T.ex b D)) (.num ((1 : ℚ) / n, 0)))

/-- **The field `K[y]/(F)` as code**, `y` the root of `D`. A constant expression is evaluated at `x₀`. -/
def rootCodeOf (b : β → CExpr) (x₀ : CExpr) (v : ℕ → CExpr) : ConstCode CExpr where
  α := GPoly (PT β T.r)
  P := rOps T fac F
  fac := facAlg (ops T.P T.r).O (ptFac T.P fac T.r) F
  toEx c := Ex.horner (.const (rootEx T D n b)) (c.map fun a ↦ .const (T.ex b a))
  ofEx e := if e.reg x₀ v then codeR T fac D n F (piNorm (e.at x₀ v)) else none

end Root

section RootOk

variable {β : Type} {T : CTower.Tower β} {ω : ℕ → ℂ} {M0 : Model T.P} (hs : T.Sound ω M0) (hS : RTB.Schanuel.Statement)
  {fac : GPoly β → List (GPoly β)} (hf : FacCl M0.R.M fac) (h1 : ∀ a, M0.R.ldrOk a) {b : β → CExpr}
  (hb : ∀ c, (b c).val = M0.val c)

local notation "L" => CTower.Tower.level hs hS hf h1
local notation "ev" => CTower.Tower.levelEv hs hS hf h1

variable {w : CExpr} {n : ℕ} {D : PT β T.r} {F : GPoly (PT β T.r)} (hr : rootFac T fac w n = some (D, F))
include hr

lemma rootFac_spec : T.code w = some D ∧ ¬ (ops T.P T.r).O.isZero D = true ∧ 2 ≤ n ∧
    ptFac T.P fac T.r (binomC (ops T.P T.r).O D n) = [F] ∧ degOf (ops T.P T.r).O F = n := by
  unfold rootFac at hr
  split at hr
  · cases hr
  · rename_i D' hD
    split_ifs at hr with h0
    push Not at h0
    split at hr
    · rename_i F' hF
      split_ifs at hr with hd
      cases hr
      exact ⟨hD, h0.1, by omega, hF, hd⟩
    · cases hr

include hs hS hf h1 in
lemma rootFac_mem : F ∈ (L).fac (binomC (L).P.O D n) := by
  show F ∈ ptFac T.P fac T.r (binomC (ops T.P T.r).O D n)
  rw [(rootFac_spec hr).2.2.2.1]; exact List.mem_singleton_self _

include hs hS hf h1 in
lemma rootFac_irr : Irreducible (GPoly.toPoly (L).R.M F) := (L).fac_spec.irr _ _ (rootFac_mem hs hS hf h1 hr)

include hs hS hf h1 in
lemma rootFac_monic : (GPoly.toPoly (L).R.M F).Monic := (L).fac_spec.monic _ _ (rootFac_mem hs hS hf h1 hr)

include hs hS hf h1 in
/-- The factor is `yⁿ − D` itself. -/
lemma rootFac_eq : GPoly.toPoly (L).R.M F = X ^ n - C ((L).R.M.sem D) := by
  obtain ⟨-, -, hn, -, hd⟩ := rootFac_spec hr
  have hdvd := (L).fac_spec.dvd _ _ (rootFac_mem hs hS hf h1 hr)
  rw [toPoly_binomC (L).R.M D (n := n) (by omega)] at hdvd
  have hm : (X ^ n - C ((L).R.M.sem D) : (L).K[X]).Monic := monic_X_pow_sub_C _ (by omega)
  have hdeg : (X ^ n - C ((L).R.M.sem D) : (L).K[X]).natDegree = n := natDegree_X_pow_sub_C
  refine (eq_of_monic_of_dvd_of_natDegree_le (rootFac_monic hs hS hf h1 hr) hm hdvd ?_).symm
  rw [hdeg, natDegree_eq_degOf _ _ (rootFac_irr hs hS hf h1 hr).ne_zero]; exact hd.ge

/-- The value of `D`. -/
noncomputable def rootD : ℂ := ev ((L).R.M.sem D)

/-- The principal root `exp (log D / n)`. -/
noncomputable def rootθ : ℂ := Complex.exp (Complex.log (rootD hs hS hf h1 (D := D)) / n)

omit hr in
include hb in
lemma rootD_eq : rootD hs hS hf h1 (D := D) = (T.ex b D).val := CTower.Tower.levelEv_sem hs hS hf h1 hb D

include hs hS hf h1 in
lemma rootD_ne : rootD hs hS hf h1 (D := D) ≠ 0 := by
  intro h0
  have := (rootFac_spec hr).2.1
  rw [rootD, map_eq_zero_iff _ (RingHom.injective _)] at h0
  exact this (((L).R.M.isZero_iff D).2 h0)

include hs hS hf h1 in
lemma rootθ_root : (GPoly.toPoly (L).R.M F).eval₂ ev (rootθ hs hS hf h1 (D := D) (n := n)) = 0 := by
  rw [rootFac_eq hs hS hf h1 hr, eval₂_sub, eval₂_X_pow, eval₂_C, rootθ, ← Complex.exp_nat_mul,
    mul_div_cancel₀ _ (by have := (rootFac_spec hr).2.2.1; exact_mod_cast (show n ≠ 0 by omega)),
    Complex.exp_log (rootD_ne hs hS hf h1 hr), rootD, sub_self]

include hs hS hf h1 in
/-- **The field with the root**, `K[y]/(yⁿ − D)`. -/
noncomputable def rootLevel : ConstLevel := (L).root F (rootFac_irr hs hS hf h1 hr) (rootFac_monic hs hS hf h1 hr)

include hs hS hf h1 in
/-- Its embedding into `ℂ`, `y ↦ exp (log D / n)`. -/
noncomputable def rootEv : (rootLevel hs hS hf h1 hr).K →+* ℂ :=
  haveI := Fact.mk (rootFac_irr hs hS hf h1 hr)
  AdjoinRoot.lift ev (rootθ hs hS hf h1 (D := D) (n := n)) (rootθ_root hs hS hf h1 hr)

lemma rootEv_sem (c : GPoly (PT β T.r)) :
    rootEv hs hS hf h1 hr ((rootLevel hs hS hf h1 hr).R.M.sem c) =
      (GPoly.toPoly (L).R.M c).eval₂ ev (rootθ hs hS hf h1 (D := D) (n := n)) := by
  haveI := Fact.mk (rootFac_irr hs hS hf h1 hr)
  exact AdjoinRoot.lift_mk _ _

lemma rootEv_const (a : PT β T.r) :
    rootEv hs hS hf h1 hr ((rootLevel hs hS hf h1 hr).R.M.sem [a]) = ev ((L).R.M.sem a) := by
  erw [rootEv_sem, GPoly.toPoly_cons, GPoly.toPoly_nil, mul_zero, add_zero, eval₂_C]

lemma rootEv_y : rootEv hs hS hf h1 hr ((rootLevel hs hS hf h1 hr).R.M.sem [(ops T.P T.r).O.zero, (ops T.P T.r).O.one]) =
    rootθ hs hS hf h1 (D := D) (n := n) := by
  erw [rootEv_sem, GPoly.toPoly_cons, GPoly.toPoly_cons, GPoly.toPoly_nil, mul_zero, add_zero,
    show (L).R.M.sem (ops T.P T.r).O.zero = 0 from (L).R.M.sem_zero,
    show (L).R.M.sem (ops T.P T.r).O.one = 1 from (L).R.M.sem_one]
  simp

include hb in
/-- **The code of an expression has its value.** -/
theorem codeR_val : ∀ {e : CExpr} {c : GPoly (PT β T.r)}, codeR T fac D n F e = some c →
    rootEv hs hS hf h1 hr ((rootLevel hs hS hf h1 hr).R.M.sem c) = e.val
  | .add a b, c, h => by
    simp only [codeR, Option.bind_eq_bind] at h
    obtain ⟨x, hx, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨y, hy, h⟩ := Option.bind_eq_some_iff.1 h
    cases h
    rw [show (rootLevel hs hS hf h1 hr).R.M.sem ((rOps T fac F).O.add x y) = _ from
      (rootLevel hs hS hf h1 hr).R.M.sem_add x y, map_add, codeR_val hx, codeR_val hy, CExpr.val]
  | .mul a b, c, h => by
    simp only [codeR, Option.bind_eq_bind] at h
    obtain ⟨x, hx, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨y, hy, h⟩ := Option.bind_eq_some_iff.1 h
    cases h
    rw [show (rootLevel hs hS hf h1 hr).R.M.sem ((rOps T fac F).O.mul x y) = _ from
      (rootLevel hs hS hf h1 hr).R.M.sem_mul x y, map_mul, codeR_val hx, codeR_val hy, CExpr.val]
  | .neg a, c, h => by
    simp only [codeR, Option.bind_eq_bind] at h
    obtain ⟨x, hx, h⟩ := Option.bind_eq_some_iff.1 h
    cases h
    rw [show (rootLevel hs hS hf h1 hr).R.M.sem ((rOps T fac F).O.neg x) = _ from
      (rootLevel hs hS hf h1 hr).R.M.sem_neg x, map_neg, codeR_val hx, CExpr.val]
  | .inv a, c, h => by
    simp only [codeR, Option.bind_eq_bind] at h
    obtain ⟨x, hx, h⟩ := Option.bind_eq_some_iff.1 h
    cases h
    rw [show (rootLevel hs hS hf h1 hr).R.M.sem ((rOps T fac F).O.inv x) = _ from
      (rootLevel hs hS hf h1 hr).R.M.sem_inv x, map_inv₀, codeR_val hx, CExpr.val]
  | .num q, c, h => by
    simp only [codeR] at h
    obtain ⟨d, hd, rfl⟩ := Option.map_eq_some_iff.1 h
    erw [rootEv_const, CTower.Tower.levelEv_sem hs hS hf h1 hb, CTower.Tower.ex_val hs hb hS,
      CTower.Tower.code_val hS hs _ hd]
  | .log z, c, h => by
    simp only [codeR] at h
    obtain ⟨d, hd, rfl⟩ := Option.map_eq_some_iff.1 h
    erw [rootEv_const, CTower.Tower.levelEv_sem hs hS hf h1 hb, CTower.Tower.ex_val hs hb hS,
      CTower.Tower.code_val hS hs _ hd]
  | .exp z, c, h => by
    have hdf : ∀ c, (T.code (.exp z)).map (fun c ↦ [c]) = some c →
        rootEv hs hS hf h1 hr ((rootLevel hs hS hf h1 hr).R.M.sem c) = (CExpr.exp z).val := fun c h ↦ by
      obtain ⟨d, hd, rfl⟩ := Option.map_eq_some_iff.1 h
      erw [rootEv_const, CTower.Tower.levelEv_sem hs hS hf h1 hb, CTower.Tower.ex_val hs hb hS,
        CTower.Tower.code_val hS hs _ hd]
    simp only [codeR] at h
    split at h
    · rename_i u q
      split_ifs at h with hq
      · cases h
        erw [rootEv_y]
        obtain ⟨hq1, hu⟩ := hq
        obtain ⟨cu, hcu, hz⟩ := (Option.any_eq_true _ _).1 hu
        have hcv := CTower.Tower.code_val hS hs _ hcu
        have hz' := ((CTower.Tower.level hs hS hf h1).R.M.isZero_iff _).1 hz
        erw [(CTower.Tower.level hs hS hf h1).R.M.sem_add, (CTower.Tower.level hs hS hf h1).R.M.sem_neg,
          add_neg_eq_zero] at hz'
        have hd : rootD hs hS hf h1 (D := D) = u.val := by
          rw [rootD, ← hz', CTower.Tower.levelEv_sem hs hS hf h1 hb, CTower.Tower.ex_val hs hb hS, hcv]
        rw [rootθ, hd, CExpr.val, CExpr.val, CExpr.val, CExpr.val, hq1, QI.toC_rat]
        congr 1; push_cast; ring
      · exact hdf c h
    · exact hdf c h

include hb in
lemma rootθ_eq : rootθ hs hS hf h1 (D := D) (n := n) = (rootEx T D n b).val := by
  rw [rootθ, rootD_eq hs hS hf h1 hb, rootEx, CExpr.val, CExpr.val, CExpr.val, CExpr.val, QI.toC_rat]
  congr 1; push_cast; ring

omit hr in
include hb in
lemma horner_rootEx {x₀ : CExpr} (s : ℕ → Mer x₀.val) (θ : ℂ) (hθ : θ = (rootEx T D n b).val) :
    ∀ c : GPoly (PT β T.r),
      Mer.cst ((GPoly.toPoly (towerModel M0 hs.alg (T.wv ω M0) T.r (hs.trans hS)).1.R.M c).eval₂
        (towerModel M0 hs.alg (T.wv ω M0) T.r (hs.trans hS)).1.ev θ) =
      Ex.val (cstOf x₀.val) (germX x₀.val) s (Ex.horner (.const (rootEx T D n b)) (c.map fun a ↦ .const (T.ex b a)))
  | [] => by simp [Ex.horner, Ex.val, GPoly.toPoly_nil]
  | a :: p => by
    have ih := horner_rootEx s θ hθ p
    have ha := (CTower.Tower.ex_val hs hb hS a).symm
    simp only [List.map_cons, Ex.horner, Ex.val, GPoly.toPoly_cons, eval₂_add, eval₂_C, eval₂_mul, eval₂_X,
      map_add, map_mul] at ih ⊢
    rw [ih, hθ]
    exact congrArg (· + _) (congrArg Mer.cst ha)

include hb in
/-- The expression of a code has its value. -/
lemma rootToEx_val {x₀ : CExpr} {v : ℕ → CExpr} (s : ℕ → Mer x₀.val) (c : GPoly (PT β T.r)) :
    Mer.cst (rootEv hs hS hf h1 hr ((rootLevel hs hS hf h1 hr).R.M.sem c)) =
      Ex.val (cstOf x₀.val) (germX x₀.val) s ((rootCodeOf T fac D n F b x₀ v).toEx c) := by
  erw [rootEv_sem]
  exact horner_rootEx hs hS hb s _ (rootθ_eq hs hS hf h1 hb hr) c

/-- The field of values of `K[y]/(yⁿ − D)`, as constant germs. -/
noncomputable def rootIm (z₀ : ℂ) : Subfield (Mer z₀) := ((Mer.cst (z₀ := z₀)).comp (rootEv hs hS hf h1 hr)).fieldRange

include hb in
/-- The field of values lies in every field that has the field below and the root. -/
lemma rootIm_le {z₀ : ℂ} {G : Subfield (Mer z₀)} (h0 : towerIm z₀ hS hs hf h1 ≤ G)
    (hθ : (Mer.cst (rootEx T D n b).val : Mer z₀) ∈ G) : rootIm hs hS hf h1 hr z₀ ≤ G := by
  haveI := Fact.mk (rootFac_irr hs hS hf h1 hr)
  rintro _ ⟨a, rfl⟩
  induction a using AdjoinRoot.induction_on with
  | ih p =>
    show Mer.cst (AdjoinRoot.lift ev (rootθ hs hS hf h1 (D := D) (n := n)) (rootθ_root hs hS hf h1 hr) (AdjoinRoot.mk _ p)) ∈ G
    rw [AdjoinRoot.lift_mk, eval₂_eq_sum_range, map_sum]
    refine Subfield.sum_mem _ fun i _ ↦ ?_
    rw [map_mul, map_pow]
    refine mul_mem (h0 ⟨p.coeff i, rfl⟩) (pow_mem ?_ _)
    rw [rootθ_eq hs hS hf h1 hb hr]; exact hθ

include hs hS hf h1 hb in
/-- **The field with the root means what it says**, assuming Schanuel's conjecture. -/
theorem rootCode_ok {x₀ : CExpr} {v : ℕ → CExpr} {s : ℕ → Mer x₀.val} (hsv : ∀ i, At (s i) (v i).val) :
    COk (cstOf x₀.val) (germX x₀.val) s (rootIm hs hS hf h1 hr x₀.val) (rootCodeOf T fac D n F b x₀ v) := by
  refine COk.mk (rootLevel hs hS hf h1 hr) ⟨Mer.cst.comp (rootEv hs hS hf h1 hr), fun a ↦ ?_⟩ _ _
    (fun c ↦ rootToEx_val hs hS hf h1 hb hr (v := v) s c) (fun e c he hc ↦ ?_) rfl
  · rw [ConstLevel.const, map_zero]; exact Mer.deriv_algebraMap _
  · obtain ⟨hre, hc⟩ : e.reg x₀ v = true ∧ codeR T fac D n F (piNorm (e.at x₀ v)) = some c := by
      revert hc
      show (if e.reg x₀ v then codeR T fac D n F (piNorm (e.at x₀ v)) else none) = some c → _
      split_ifs with hre
      · exact fun hc ↦ ⟨hre, hc⟩
      · exact fun hc ↦ by cases hc
    have h2 := (codeR_val hs hS hf h1 hb hr hc).trans (piNorm_val _)
    exact ((rootToEx_val hs hS hf h1 hb hr (v := v) s c).symm.trans (congrArg Mer.cst h2)).trans
      ((Ex.at_val hS hsv hre).const he).symm

end RootOk

/-! ### The supply -/

/-- The tower of the constants `es` (`CList`), and its operations' factoring. -/
abbrev CList.tw (es : CList) : CTower.Tower (RC (rootsFor es.1).length) := towerR (rootsFor es.1) es.1

set_option maxHeartbeats 1000000 in
/-- Constants whose tower passes its checks, and at most one root `exp (log w / n)` on top (`rootFac`). -/
structure RList where
  es : CList
  root : Option {wn : CExpr × ℕ // (rootFac es.tw (rcData (rootsFor es.1)).2 wn.1 wn.2).isSome}

/-- The field of the constants, as code. -/
def RList.code (x₀ : CExpr) (v : ℕ → CExpr) (t : RList) : ConstCode CExpr :=
  match t.root with
  | none => t.es.code x₀ v
  | some r =>
    let p := (rootFac t.es.tw (rcData (rootsFor t.es.1)).2 r.1.1 r.1.2).get r.2
    rootCodeOf t.es.tw (rcData (rootsFor t.es.1)).2 p.1 r.1.2 p.2 (rcEx _) x₀ v

/-- The roots `exp (q log w)` in an expression whose `q` is no integer, as `(w, n)` with `n` the denominator of `q`
(`n = 1/q` exactly is what `codeR` reads). -/
def rootCands (e : CExpr) : List (CExpr × ℕ) :=
  (nestIn e).filterMap fun t ↦ if t.2.num = 1 ∧ 2 ≤ t.2.den then some (t.1, t.2.den) else none

/-- The constants `es` with `e`, and the root `(w, n)` if it can be placed. -/
def RList.mk? (fs : List CExpr) (wn : Option (CExpr × ℕ)) : Option RList :=
  if h : rcOk (rootsFor fs) = true ∧ (towerR (rootsFor fs) fs).check = true then
    let es : CList := ⟨fs, h⟩
    match wn with
    | none => some ⟨es, none⟩
    | some wn => if hr : (rootFac es.tw (rcData (rootsFor fs)).2 wn.1 wn.2).isSome then some ⟨es, some ⟨wn, hr⟩⟩ else none
  else none

/-- The generators of the field: those of the tower, and the root. -/
def RList.gens (t : RList) : List CExpr :=
  t.es.gens ++ match t.root with
    | none => []
    | some r => [rootEx t.es.tw ((rootFac t.es.tw (rcData (rootsFor t.es.1)).2 r.1.1 r.1.2).get r.2).1 r.1.2 (rcEx _)]

/-- **Constants named by expressions that are constant near `x₀`**, with at most one root of an element of the field
that is no monomial (`supply` otherwise). A larger field has to have codes for the generators of the one before. -/
def supplyR (x₀ : CExpr) (v : ℕ → CExpr) : ConstSupply CExpr where
  S := RList
  code := RList.code x₀ v
  add t e :=
    let fs := piNorm (e.at x₀ v) :: t.es.1
    let ok : RList → Bool := fun t' ↦ ((t'.code x₀ v).ofEx e).isSome && t.gens.all fun g ↦ ((t'.code x₀ v).ofEx (.const g)).isSome
    match t.root with
    | some r => (RList.mk? fs (some r.1)).filter ok
    | none => ((RList.mk? fs none).filter ok).orElse fun _ ↦
        (rootCands (piNorm (e.at x₀ v))).findSome? fun wn ↦ (RList.mk? fs (some wn)).filter ok
  pick := (supply x₀ v).pick

section SupplyR

variable (hS : RTB.Schanuel.Statement)

/-- The field of values of the constants. -/
noncomputable def RList.im (z₀ : ℂ) (t : RList) : Subfield (Mer z₀) :=
  match t.root with
  | none => t.es.im z₀ hS
  | some r => rootIm (soundR _ t.es.2.1 t.es.1 t.es.2.2) hS (rcModel _ t.es.2.1).hfac (rcModel_ok _ t.es.2.1)
      (Option.some_get r.2).symm z₀

lemma RList.code_ok (t : RList) {x₀ : CExpr} {v : ℕ → CExpr} {s : ℕ → Mer x₀.val} (hs : ∀ i, At (s i) (v i).val) :
    COk (cstOf x₀.val) (germX x₀.val) s (t.im hS x₀.val) (t.code x₀ v) := by
  unfold RList.code RList.im
  split
  · exact t.es.code_ok hS hs
  · rename_i r _
    exact rootCode_ok (soundR _ t.es.2.1 t.es.1 t.es.2.2) hS (rcModel _ t.es.2.1).hfac (rcModel_ok _ t.es.2.1)
      (rcEx_val _ t.es.2.1) (Option.some_get r.2).symm hs

lemma RList.im_le {z₀ : ℂ} (t : RList) {G : Subfield (Mer z₀)} (h : ∀ g ∈ t.gens, (Mer.cst g.val : Mer z₀) ∈ G) :
    t.im hS z₀ ≤ G := by
  have h0 : t.es.im z₀ hS ≤ G := CList.im_le hS _ fun g hg ↦ h g (List.mem_append_left _ hg)
  unfold RList.im
  split
  · exact h0
  · rename_i r hr
    refine rootIm_le _ hS _ _ (rcEx_val _ t.es.2.1) _ h0 (h _ ?_)
    rw [RList.gens, hr]; exact List.mem_append_right _ (List.mem_singleton_self _)

omit hS in
lemma supplyR_add {x₀ : CExpr} {v : ℕ → CExpr} {t t' : RList} {e : Ex CExpr} (h : (supplyR x₀ v).add t e = some t') :
    ((t'.code x₀ v).ofEx e).isSome ∧ ∀ g ∈ t.gens, ((t'.code x₀ v).ofEx (.const g)).isSome := by
  have key : ∀ o : Option RList, o.filter (fun t' ↦ ((t'.code x₀ v).ofEx e).isSome &&
      t.gens.all fun g ↦ ((t'.code x₀ v).ofEx (.const g)).isSome) = some t' →
      ((t'.code x₀ v).ofEx e).isSome ∧ ∀ g ∈ t.gens, ((t'.code x₀ v).ofEx (.const g)).isSome := fun o ho ↦ by
    have := (Option.filter_eq_some_iff.1 ho).2
    rw [Bool.and_eq_true, List.all_eq_true] at this
    exact this
  unfold supplyR at h
  dsimp only at h
  split at h
  · exact key _ h
  · cases h1 : (RList.mk? (piNorm (e.at x₀ v) :: t.es.1) none).filter (fun t' ↦ ((t'.code x₀ v).ofEx e).isSome &&
        t.gens.all fun g ↦ ((t'.code x₀ v).ofEx (.const g)).isSome) with
    | some u => rw [h1, Option.orElse_some] at h; cases h; exact key _ h1
    | none =>
      rw [h1, Option.orElse_none] at h
      obtain ⟨wn, -, hw⟩ := List.exists_of_findSome?_eq_some h
      exact key _ hw

/-- **The supply is right**, assuming Schanuel's conjecture. -/
theorem supplyR_ok {x₀ : CExpr} {v : ℕ → CExpr} {s : ℕ → Mer x₀.val} (hs : ∀ i, At (s i) (v i).val) :
    SupplyOk (cstOf x₀.val) (germX x₀.val) s (supplyR x₀ v) (RList.im hS x₀.val) where
  deriv := cstOf_deriv
  code t := t.code_ok hS hs
  add t _ t' he h := ⟨RList.im_le hS t fun g hg ↦ (t'.code_ok hS hs).mem (e := .const g) (cstOf_deriv g) ((supplyR_add h).2 g hg),
    (t'.code_ok hS hs).mem he (supplyR_add h).1⟩
  pick := (supply_ok hS hs).pick

end SupplyR

/-! ### The tower at a point -/

/-- **The tower of a list of steps near `x₀`**, with principal values there. The constants named in the steps and in `fs`, the expressions that will be read
into the tower, are there from the start. -/
def towerAt (x₀ : CExpr) (steps : List (TStep CExpr)) (fs : List (Ex CExpr)) : AtResult :=
  let es := ((steps.flatMap TStep.args ++ fs).flatMap Ex.consts).map piNorm
  match stepVals x₀ [] steps with
  | none => .noValue
  | some vs => if h : rcOk (rootsFor es) = true ∧ (towerR (rootsFor es) es).check = true then
      match buildTower (supplyR x₀ (valFn vs)) steps ⟨⟨es, h⟩, none⟩ with
      | .ok B => .ok B
      | .stop w => .stop w
      | .need _ _ e => .stop (.noField e)
    else .noConsts

section Exist

variable (hS : RTB.Schanuel.Statement) {x₀ : CExpr}
include hS

local notation "V" => Ex.val (cstOf x₀.val) (germX x₀.val)

/-- **The tower at a point decides.** When `towerAt` returns a tower and the expression `f` has the code `a` in it: there are germs `s` at `x₀` that solve
the equations of the steps, with the principal values at `x₀`, and there is a field with the procedures of the tower, embedded into the germs, in which `a`
is `f` and the integrator's answer on `a` is exact. Schanuel's conjecture is assumed for the constants. -/
theorem towerAt_decide {steps : List (TStep CExpr)} {fs : List (Ex CExpr)} {B : BState CExpr} (h : towerAt x₀ steps fs = .ok B) {f : Ex CExpr} {a : B.T.α}
    (ha : B.code f = some a) : ∃ (vs : List CExpr) (s : ℕ → Mer x₀.val), stepVals x₀ [] steps = some vs ∧ (∀ i, At (s i) (valFn vs i).val) ∧
      (∀ (i : ℕ) (t : TStep CExpr), steps[i]? = some t → t.Holds (cstOf x₀.val) (germX x₀.val) s i) ∧
      ∃ (K : Type) (_ : Field K) (_ : Differential K) (_ : CharZero K) (R : RischField K B.T.P) (ρ : K →+* Mer x₀.val),
        (∀ z, (ρ z)′ = ρ z′) ∧ (∃ z, ρ z = germX x₀.val) ∧ ρ (R.M.sem a) = V s f ∧ (HasElementaryIntegral (R.M.sem a) ↔ B.T.P.integrate a ≠ .nonElem) := by
  unfold towerAt at h
  split at h
  · cases h
  · rename_i vs hvs
    dsimp only at h
    split_ifs at h with h0
    obtain ⟨s, h1, h3⟩ := exists_germs₀ hS hvs
    split at h <;> cases h
    rename_i hB
    exact ⟨vs, s, hvs, h1, h3, buildTower_decide germX_deriv (supplyR_ok hS h1) h3 hB ha⟩

/-- **When the builder stops at a point.** There is no limit on the number of starts: a missing constant ends the run only when the tower of the constants
refuses it. For `noCode e`, the constant `e` is named in the input, or it lies in the field of constants reached by then, but the tower of the constants
finds no code for it; for `noField e`, there is no tower that has the constants before and a code for `e`. -/
theorem towerAt_stop {steps : List (TStep CExpr)} {fs : List (Ex CExpr)} {w : Stop CExpr} (h : towerAt x₀ steps fs = .stop w) :
    ∃ (vs : List CExpr) (s : ℕ → Mer x₀.val), stepVals x₀ [] steps = some vs ∧ (∀ i, At (s i) (valFn vs i).val) ∧
      (∀ (i : ℕ) (t : TStep CExpr), steps[i]? = some t → t.Holds (cstOf x₀.val) (germX x₀.val) s i) ∧
      StopSpec (cstOf x₀.val) (germX x₀.val) s (supplyR x₀ (valFn vs)) (RList.im hS x₀.val) w := by
  unfold towerAt at h
  split at h
  · cases h
  · rename_i vs hvs
    dsimp only at h
    split_ifs at h with h0
    obtain ⟨s, h1, h3⟩ := exists_germs₀ hS hvs
    refine ⟨vs, s, hvs, h1, h3, ?_⟩
    rcases buildTower_ok germX_deriv (supplyR_ok hS h1) h3 ⟨⟨_, h0⟩, none⟩ with ⟨B, h4, -⟩ | ⟨w', h4, h5⟩ <;> rw [h4] at h <;> cases h
    exact h5

end Exist

end VerifiedRisch
