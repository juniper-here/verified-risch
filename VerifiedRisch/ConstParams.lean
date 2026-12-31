import VerifiedRisch.ConstTowerField

/-!
# Symbolic parameters in the constants

Constants with named parameters `a₀, a₁, …` (`PExpr`): the constants without parameters are read into the tower
(`cfTower`), and the `m` parameters are `m` more parameter levels above it, `C(a₀, …, a_{m−1})` (`pfOps`), with
`aᵢ ↦ νᵢ`. A parameter enters by the field operations only; `e^a`, `log a` and `√a` are levels above `x`, not
constants.

The hypothesis (`ParamsFree`): each `νᵢ` is transcendental over the field of the constants and **all the other**
parameters, so the order of the parameters does not matter. The model needs only that each is transcendental
over the constants and the parameters before it (`ParamsFree.seq`). Such values exist (`ParamsFree.exists`).

So the answers hold for generic values of the parameters and can fail at special ones: the answer for
`∫ dx/(x² + a)` is right for transcendental `a` and has no meaning at `a = 0`, where the integrand is `1/x²`; and
"no elementary antiderivative" for transcendental `a` says nothing about algebraic values of `a`.

* `pfCode`: the code of a constant with parameters, `none` when a constant can't be placed.
* `pfModel`: the field with its embedding into `ℂ`, assuming Schanuel's conjecture and `ParamsFree`;
  `pfCode_val`, `pfIsZero_iff`, and `PRat.integrate_spec` for rational functions of `x`.
-/

open Polynomial Differential

namespace VerifiedRisch.CTower

/-- Constants with named parameters. -/
inductive PExpr where
  | const (c : CExpr)
  | var (i : ℕ)
  | add (a b : PExpr)
  | neg (a : PExpr)
  | mul (a b : PExpr)
  | inv (a : PExpr)

namespace PExpr

/-- The value, with the parameters at `ν`. -/
noncomputable def val (ν : ℕ → ℂ) : PExpr → ℂ
  | const c => c.val
  | var i => ν i
  | add a b => a.val ν + b.val ν
  | neg a => -a.val ν
  | mul a b => a.val ν * b.val ν
  | inv a => (a.val ν)⁻¹

/-- The constants without parameters. -/
def consts : PExpr → List CExpr
  | const c => [c]
  | var _ => []
  | add a b | mul a b => a.consts ++ b.consts
  | neg a | inv a => a.consts

end PExpr

section Field

variable (es : List CExpr) (m : ℕ)

/-- The number of the tower's own parameters. -/
abbrev pfR : ℕ := (cfTower es).r

/-- **The field of constants with `m` parameters** above the tower of the constants `es`. -/
abbrev pfOps : RischOps (PT (RC (cfRoots es).length) (pfR es + m)) := ops (cfTower es).P (pfR es + m)

/-- **The code of a constant with parameters**: the constants through the tower, lifted; `aᵢ` the
`i`-th parameter above it. -/
def pfCode : PExpr → Option (PT (RC (cfRoots es).length) (pfR es + m))
  | .const c => (cfCode es c).map ((cfTower es).liftK (pfR es) m)
  | .var i => if i < m then some (gen (cfTower es).P (pfR es + m) (pfR es + i)) else none
  | .add a b => do return (pfOps es m).O.add (← pfCode a) (← pfCode b)
  | .neg a => do return (pfOps es m).O.neg (← pfCode a)
  | .mul a b => do return (pfOps es m).O.mul (← pfCode a) (← pfCode b)
  | .inv a => do return (pfOps es m).O.inv (← pfCode a)

end Field

section Model

variable {es : List CExpr} (h : cfOk es = true) (ν : ℕ → ℂ) (m : ℕ)

/-- The values of the tower's own parameters. -/
noncomputable def pfTw : ℕ → ℂ := (cfTower es).wv (rcω (cfRoots es)) (rcModel (cfRoots es) (cfOk_spec h).1).M

/-- The values of the parameters of the field: the tower's, then `ν`. -/
noncomputable def pfw : ℕ → ℂ := fun j ↦ if j < pfR es then pfTw h j else ν (j - pfR es)

/-- The field of the constants and of the parameters other than the `i`-th. -/
noncomputable def pfOthers (i : ℕ) : IntermediateField Alg ℂ :=
  IntermediateField.adjoin Alg (pfw h ν '' {j | j < pfR es + m ∧ j ≠ pfR es + i})

/-- **The parameters are free**: each `νᵢ` is transcendental over the field of the constants and all the
other parameters. -/
def ParamsFree : Prop := ∀ i < m, Transcendental (pfOthers h ν m i) (ν i)

lemma Ef_pw_le {i : ℕ} (hi : i < m) : Ef (pfw h ν) (pfR es + i) ≤ pfOthers h ν m i :=
  IntermediateField.adjoin.mono _ _ _ (Set.image_mono fun j (hj : j < pfR es + i) ↦
    ⟨by omega, by omega⟩)

lemma pfw_lt {j : ℕ} (hj : j < pfR es) : pfw h ν j = pfTw h j := if_pos hj

lemma pfw_add (i : ℕ) : pfw h ν (pfR es + i) = ν i := by
  unfold pfw; rw [if_neg (by omega), Nat.add_sub_cancel_left]

lemma Ef_pw_eq (j : ℕ) (hj : j ≤ pfR es) : Ef (pfw h ν) j = Ef (pfTw h) j := by
  unfold Ef
  rw [Set.image_congr fun a (ha : a ∈ {j' | j' < j}) ↦ pfw_lt h ν (lt_of_lt_of_le (show a < j from ha) hj)]

variable {h ν m} in
/-- **The order does not matter**: free parameters are transcendental over the constants and the
parameters before them, which is what the model needs. -/
theorem ParamsFree.seq (hp : ParamsFree h ν m) (hS : RTB.Schanuel.Statement) :
    ∀ j < pfR es + m, Transcendental (Ef (pfw h ν) j) (pfw h ν j) := by
  intro j hj
  by_cases hjr : j < pfR es
  · rw [Ef_pw_eq h ν j hjr.le, pfw_lt h ν hjr]
    exact (cfSound h).trans hS j hjr
  · obtain ⟨i, rfl⟩ : ∃ i, j = pfR es + i := ⟨j - pfR es, by omega⟩
    have hi : i < m := by omega
    rw [pfw_add h ν i]
    have hle := Ef_pw_le h ν m hi
    exact Transcendental.of_tower_top_of_subalgebra_le (A := (Ef (pfw h ν) (pfR es + i)).toSubalgebra)
      (B := (pfOthers h ν m i).toSubalgebra) hle (hp i hi)

/-- **The field with the parameters, embedded into `ℂ`**, assuming Schanuel's conjecture and that the
parameters are free. -/
noncomputable def pfModel (hS : RTB.Schanuel.Statement) (hp : ParamsFree h ν m) : Model (pfOps es m) :=
  (towerModel _ (cfSound h).alg (pfw h ν) (pfR es + m) (hp.seq hS)).1

variable {h ν m}

/-- **The code of a constant with parameters has its value.** -/
theorem pfCode_val (hS : RTB.Schanuel.Statement) (hp : ParamsFree h ν m) : ∀ {e : PExpr} {c : PT (RC (cfRoots es).length) (pfR es + m)},
    pfCode es m e = some c → (pfModel h ν m hS hp).val c = e.val ν
  | .const e, c, hc => by
    obtain ⟨c0, hc0, rfl⟩ := Option.map_eq_some_iff.1 hc
    refine (Tower.towerModel_liftK (cfSound h) (pfw h ν) (pfR es) m (hp.seq hS) c0).trans ?_
    refine (towerModel_val_eq _ (cfSound h).alg _ _ _ c0).trans ?_
    refine (evalCode_congr _ (pfR es) (w' := pfTw h) (fun j hj ↦ pfw_lt h ν hj) c0).trans ?_
    refine (towerModel_val_eq _ (cfSound h).alg _ _ ((cfSound h).trans hS) c0).symm.trans ?_
    exact cfCode_val hS h hc0
  | .var i, c, hc => by
    simp only [pfCode] at hc
    split_ifs at hc with hi
    cases hc
    refine (towerModel_gen _ _ _ _ _ (by omega)).trans ?_
    exact pfw_add h ν i
  | .add a b, c, hc => by
    simp only [pfCode, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hc
    obtain ⟨x, hx, y, hy, rfl⟩ := hc
    rw [Model.val_add, pfCode_val hS hp hx, pfCode_val hS hp hy]; rfl
  | .neg a, c, hc => by
    simp only [pfCode, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hc
    obtain ⟨x, hx, rfl⟩ := hc
    rw [Model.val_neg, pfCode_val hS hp hx]; rfl
  | .mul a b, c, hc => by
    simp only [pfCode, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hc
    obtain ⟨x, hx, y, hy, rfl⟩ := hc
    rw [Model.val_mul, pfCode_val hS hp hx, pfCode_val hS hp hy]; rfl
  | .inv a, c, hc => by
    simp only [pfCode, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hc
    obtain ⟨x, hx, rfl⟩ := hc
    rw [Model.val_inv, pfCode_val hS hp hx]; rfl

/-- **The zero test is right**: a code is `0` exactly when its value is. -/
theorem pfIsZero_iff (hS : RTB.Schanuel.Statement) (hp : ParamsFree h ν m) (c : PT (RC (cfRoots es).length) (pfR es + m)) :
    (pfOps es m).O.isZero c = true ↔ (pfModel h ν m hS hp).val c = 0 := by
  unfold Model.val
  rw [map_eq_zero_iff _ (RingHom.injective _)]
  exact CField.isZero_iff _ c

end Model

/-! ### Rational functions of `x` with parameters -/

/-- A rational function of `x` whose coefficients are constants with parameters, lowest first. -/
structure PRat where
  num : List PExpr
  den : List PExpr
  /-- the number of parameters -/
  m : ℕ

/-- Its constants without parameters. -/
def PRat.consts (f : PRat) : List CExpr := (f.num ++ f.den).flatMap PExpr.consts

/-- The codes of a list of constants with parameters. -/
def pfCodes (es : List CExpr) (m : ℕ) : List PExpr → Option (List (PT (RC (cfRoots es).length) (pfR es + m)))
  | [] => some []
  | e :: l => do
    let c ← pfCode es m e
    let cs ← pfCodes es m l
    return c :: cs

lemma pfCodes_val (hS : RTB.Schanuel.Statement) {es : List CExpr} {h : cfOk es = true} {ν : ℕ → ℂ} {m : ℕ}
    (hp : ParamsFree h ν m) : ∀ {l : List PExpr} {cs}, pfCodes es m l = some cs →
      List.Forall₂ (fun c e ↦ (pfModel h ν m hS hp).val c = e.val ν) cs l
  | [], cs, hc => by cases hc; exact .nil
  | e :: l, cs, hc => by
    simp only [pfCodes, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hc
    obtain ⟨c, hc1, cs', hc2, rfl⟩ := hc
    exact .cons (pfCode_val hS hp hc1) (pfCodes_val hS hp hc2)

/-- The code of `f` in `C(a₀, …, a_{m−1})(x)`. -/
def PRat.code (f : PRat) : Option (GFrac (PT (RC (cfRoots f.consts).length) (pfR f.consts + f.m))) := do
  let n ← pfCodes f.consts f.m f.num
  let d ← pfCodes f.consts f.m f.den
  return (n, d)

/-- **`∫ f dx`** over `C(a₀, …, a_{m−1})(x)`; `none` when a constant can't be placed or the check fails. -/
def PRat.integrate (f : PRat) : Option (IntResult (GFrac (PT (RC (cfRoots f.consts).length) (pfR f.consts + f.m)))) :=
  if cfOk f.consts then f.code.map (xOps (pfOps f.consts f.m)).integrate else none

/-- **The answer is right** for every value of the parameters that are free, assuming Schanuel's conjecture:
over the field with the parameters, the coefficients of `f`'s code have the values of `f`'s coefficients,
and the answer meets the specification of an integral. -/
theorem PRat.integrate_spec (hS : RTB.Schanuel.Statement) {f : PRat} {r} (hr : f.integrate = some r)
    (ν : ℕ → ℂ) :
    ∃ (h : cfOk f.consts = true) (F : GFrac _), f.code = some F ∧ ∀ hp : ParamsFree h ν f.m,
      List.Forall₂ (fun c e ↦ (pfModel h ν f.m hS hp).val c = e.val ν) F.1 f.num ∧
      List.Forall₂ (fun c e ↦ (pfModel h ν f.m hS hp).val c = e.val ν) F.2 f.den ∧
      letI := ratFuncOfDeriv (GPoly.toPoly (pfModel h ν f.m hS hp).R.M (xW (pfOps f.consts f.m).O))
      IntSpec (GFrac.sem (pfModel h ν f.m hS hp).R.M)
        (GPoly.toPoly (CField.nmonomial (pfModel h ν f.m hS hp).R.M (xW (pfOps f.consts f.m).O)))
        (GFrac.sem (pfModel h ν f.m hS hp).R.M F) r := by
  unfold PRat.integrate at hr
  split_ifs at hr with h
  obtain ⟨F, hF, rfl⟩ := Option.map_eq_some_iff.1 hr
  refine ⟨h, F, hF, fun hp ↦ ⟨?_, ?_, xOps_integrate_spec (pfModel h ν f.m hS hp).R (pfModel h ν f.m hS hp).hK F⟩⟩
  all_goals
    simp only [PRat.code, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hF
    obtain ⟨n, hn, d, hd, rfl⟩ := hF
  · exact pfCodes_val hS hp hn
  · exact pfCodes_val hS hp hd

/-! ### Free values exist -/

section Free

open Cardinal

/-- Values algebraically independent over a field of constants that is countable. -/
lemma exists_algInd (K : IntermediateField Alg ℂ) (hK : #K ≤ ℵ₀) : ∃ y : ℕ → ℂ, AlgebraicIndependent K y := by
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis K ℂ
  have hinf : Infinite s := by
    by_contra hfin
    rw [not_infinite_iff_finite] at hfin
    have : Algebra.IsAlgebraic (Algebra.adjoin K (Set.range ((↑) : s → ℂ))) ℂ := hs.isAlgebraic
    have h1 := Algebra.IsAlgebraic.cardinalMk_le_max (Algebra.adjoin K (Set.range ((↑) : s → ℂ))) ℂ
    have h2 := Algebra.cardinalMk_adjoin_le (R := K) (Set.range ((↑) : s → ℂ))
    have h3 : #(Set.range ((↑) : s → ℂ)) ≤ ℵ₀ := (Cardinal.mk_le_aleph0_iff.2 (Set.finite_range _).countable.to_subtype)
    rw [Cardinal.mk_complex] at h1
    have : 𝔠 ≤ ℵ₀ := h1.trans (max_le (h2.trans (max_le (max_le hK h3) le_rfl)) le_rfl)
    exact absurd this (not_le.2 Cardinal.aleph0_lt_continuum)
  obtain e := Infinite.natEmbedding s
  exact ⟨fun n ↦ (e n : ℂ), hs.1.comp e e.injective⟩

lemma alg_countable : #Alg ≤ ℵ₀ := by
  have := Algebra.IsAlgebraic.cardinalMk_le_max ℚ Alg
  rw [Cardinal.mkRat, max_self] at this
  exact this

/-- Values algebraically independent over the field of finitely many numbers `w j`, `j < R`: each is transcendental
over the field of those numbers and the others. -/
lemma exists_free (R : ℕ) (w : ℕ → ℂ) (m : ℕ) : ∃ y : ℕ → ℂ, ∀ i < m,
    Transcendental (IntermediateField.adjoin Alg ((fun j ↦ if j < R then w j else y (j - R)) ''
      {j | j < R + m ∧ j ≠ R + i})) (y i) := by
  obtain ⟨y, hy⟩ := exists_algInd (IntermediateField.adjoin Alg (w '' {j | j < R})) <|
    (IntermediateField.cardinalMk_adjoin_le Alg _).trans (max_le (max_le alg_countable
      (Cardinal.mk_le_aleph0_iff.2 ((Set.finite_lt_nat _).image _).countable.to_subtype)) le_rfl)
  refine ⟨y, fun i _ ↦ ?_⟩
  have ht := hy.transcendental_adjoin (s := {i}ᶜ) (i := i) (by simp)
  rw [← IntermediateField.transcendental_adjoin_iff] at ht
  have ht' : Transcendental ((IntermediateField.adjoin _ (y '' {i}ᶜ)).restrictScalars Alg) (y i) := ht
  refine Transcendental.of_tower_top_of_subalgebra_le
    (B := ((IntermediateField.adjoin _ (y '' {i}ᶜ)).restrictScalars Alg).toSubalgebra) ?_ ht'
  show IntermediateField.adjoin Alg _ ≤ (IntermediateField.adjoin _ (y '' {i}ᶜ)).restrictScalars Alg
  rw [IntermediateField.adjoin_le_iff]
  rintro _ ⟨j, ⟨hj, hji⟩, rfl⟩
  by_cases hjr : j < R
  · simp only [hjr, ite_true]
    exact (IntermediateField.mem_restrictScalars Alg).2 (IntermediateField.algebraMap_mem
      (IntermediateField.adjoin (IntermediateField.adjoin Alg (w '' {j | j < R})) (y '' {i}ᶜ))
      (⟨w j, IntermediateField.subset_adjoin _ _ ⟨j, hjr, rfl⟩⟩ : IntermediateField.adjoin Alg (w '' {j | j < R})))
  · simp only [hjr, ite_false]
    exact (IntermediateField.mem_restrictScalars Alg).2
      (IntermediateField.subset_adjoin _ _ ⟨j - R, fun h' ↦ hji (by simp at h'; omega), rfl⟩)

/-- **Free values of the parameters exist**: `ParamsFree` can be met (by values algebraically independent
over the field of the constants), so the results that assume it are about something. -/
theorem ParamsFree.exists {es : List CExpr} (h : cfOk es = true) (m : ℕ) : ∃ ν : ℕ → ℂ, ParamsFree h ν m :=
  exists_free (pfR es) (pfTw h) m

end Free

end VerifiedRisch.CTower
