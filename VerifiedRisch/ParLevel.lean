import VerifiedRisch.ParExp
import VerifiedRisch.ParPrim
import VerifiedRisch.TowerCheck
import VerifiedRisch.NfField

/-!
# Parametric elementary integration on exp/log towers

A `ParLevel` is a tower `Level` with a procedure `pe` for the parametric problem: for elements
`f₀, …, f_{m-1}`, a basis of all constants `x` for which `Σ xⱼ fⱼ` has an elementary integral
(`pe_spec`, in the form `ElemSpan`).

* `ParLevel.ofConst`: `C(x)`, over any field `C` of constants with procedures (`ℚ`, a number field).
  Everything there is elementary; `primProj` finds that out by itself.
* `ParLevel.ext`: from `K` to `K(t)`, `t = log u` or `t = exp u`, by the one-step projections
  `primProj` and `expProj` and the procedure of `K` (`ProjSpec.elem`).
* `ParLevel.ext?`: the checked step, as `Level.ext?`.

`ParLevel.elemMod f ωs` answers the question "is there a constant combination of the `ωⱼ` that makes
`f − Σ dⱼ ωⱼ` elementary?", with the constants and an antiderivative, or a proof that there is none
(`ParLevel.elemMod_some`, `ParLevel.elemMod_eq_none`). It is total: no fuel and no "gave up".
-/

open Polynomial Differential

namespace VerifiedRisch

section Step

variable {α : Type*}

/-- The one-step projection from `K(t)` to `K`, `t = log u` or `t = exp u`. -/
def ktProj (P : RischOps α) (exp : Bool) (u : α) (fs : List (GFrac α)) : List (List α × α) :=
  if exp then expProj P u fs else primProj P (logCoef P.O u) fs

/-- The parametric problem over `K(t)`, from `pe` over `K`. -/
def ktPe (P : RischOps α) (pe : List α → List (List α)) (exp : Bool) (u : α)
    (fs : List (GFrac α)) : List (List (GFrac α)) :=
  let pr := ktProj P exp u fs
  ((pe (pr.map Prod.snd)).map (vcomb P.O fs.length (pr.map Prod.fst))).map (List.map (liftC P.O))

/-- The parametric problem over `K(x)`, `x′ = 1`, `K` a field of constants. -/
def xPe (P : RischOps α) (fs : List (GFrac α)) : List (List (GFrac α)) :=
  ((primProj P P.O.one fs).map Prod.fst).map (List.map (liftC P.O))

variable {P : RischOps α} {K : Type} [Field K] [Differential K] [CharZero K]
  (R : RischField K P)

/-- **The one-step projection is correct**, `t = log u` or `t = exp u`. -/
theorem ktProj_spec (exp : Bool) (u : α)
    (hconst : letI := ratFuncOfDeriv (GPoly.toPoly R.M (ktW P.O exp (ktEta P.O exp u)))
      ∀ a : RatFunc K, a′ = 0 → a ∈ Set.range (algebraMap K (RatFunc K)))
    (fs : List (GFrac α)) :
    letI := ratFuncOfDeriv (GPoly.toPoly R.M (ktW P.O exp (ktEta P.O exp u)))
    ProjSpec R.M fs (ktProj P exp u fs) := by
  cases exp
  · exact primProj_spec R (logCoef P.O u) hconst fs
  · exact expProj_spec R u hconst fs

/-- **The parametric problem at a new level.** -/
theorem ktPe_spec {pe : List α → List (List α)} (hpe : ∀ fs, ElemSpan R.M fs (pe fs)) (exp : Bool)
    (u : α) (hu : exp = false → R.M.sem u ≠ 0)
    (hconst : letI := ratFuncOfDeriv (GPoly.toPoly R.M (ktW P.O exp (ktEta P.O exp u)))
      ∀ a : RatFunc K, a′ = 0 → a ∈ Set.range (algebraMap K (RatFunc K)))
    (fs : List (GFrac α)) :
    letI := ratFuncOfDeriv (GPoly.toPoly R.M (ktW P.O exp (ktEta P.O exp u)))
    ElemSpan (CField.nmonomial R.M (ktW P.O exp (ktEta P.O exp u))) fs (ktPe P pe exp u fs) := by
  let _ := ratFuncOfDeriv (GPoly.toPoly R.M (ktW P.O exp (ktEta P.O exp u)))
  refine ElemSpan.lift _ hconst (ProjSpec.elem (ktProj_spec R exp u hconst fs) (fun c ↦ ?_) (hpe _))
  cases exp
  · have key : ∀ W : K[X], W = C (logDeriv (R.M.sem u)) →
        letI := ratFuncOfDeriv W
        (HasElementaryIntegral (algebraMap K (RatFunc K) c) ↔ HasElementaryIntegral c) := by
      rintro _ rfl
      exact hasElementaryIntegral_ratFunc_log_iff (R.M.sem u) (hu rfl) c
    exact key _ (toPoly_ktW_log R u)
  · have key : ∀ W : K[X], W = C (R.M.sem u)′ * X →
        letI := ratFuncOfDeriv W
        (HasElementaryIntegral (algebraMap K (RatFunc K) c) ↔ HasElementaryIntegral c) := by
      rintro _ rfl
      exact hasElementaryIntegral_ratFunc_exp_iff (R.M.sem u) c
    exact key _ (toPoly_ktW_exp' R u)

/-- Over a field of constants, every element of `K(x)`, `x′ = 1`, is elementary up to nothing: the
basis found by the projection is a basis of all constants. -/
theorem xPe_spec (hK : ∀ a : K, a′ = 0) (fs : List (GFrac α)) :
    letI := ratFuncOfDeriv (GPoly.toPoly R.M (xW P.O))
    ElemSpan (CField.nmonomial R.M (xW P.O)) fs (xPe P fs) := by
  let _ := ratFuncOfDeriv (GPoly.toPoly R.M (xW P.O))
  have _ := differentialAlgebra_ratFuncOfDeriv (GPoly.toPoly R.M (xW P.O))
  refine ElemSpan.lift _ (xConst R.M hK) ((primProj_spec R P.O.one (xConst R.M hK) fs).span.congr
    fun x _ ↦ ⟨fun h ↦ ⟨0, by rwa [map_zero, sub_zero]⟩, ?_⟩)
  rintro ⟨g, hg⟩
  have hX : (RatFunc.X : RatFunc K)′ = 1 := by rw [ratFuncOfDeriv_X, toPoly_xW, map_one]
  have h1 : HasElementaryIntegral (algebraMap K (RatFunc K) g) := by
    have := hasElementaryIntegral_of_deriv (algebraMap K (RatFunc K) g * RatFunc.X)
    rwa [deriv_const_mul (by rw [deriv_algebraMap, hK, map_zero]), hX, mul_one] at this
  have := hg.add h1
  rwa [sub_add_cancel] at this

end Step

/-- **A level of a tower with parametric elementary integration.** -/
structure ParLevel extends Level where
  pe : List α → List (List α)
  pe_spec : ∀ fs, ElemSpan R.M fs (pe fs)

/-- **The base level `C(x)`** (`x′ = 1`), `C` a field of constants. -/
noncomputable def ParLevel.ofConst {α : Type} {C : Type} [Field C] [Differential C] [CharZero C]
    {P : RischOps α} (R : RischField C P) (hK : ∀ a : C, a′ = 0) (h1 : R.ldrOk 1) : ParLevel where
  α := GFrac α
  K := RatFunc C
  diff := ratFuncOfDeriv (GPoly.toPoly R.M (xW P.O))
  P := xOps P
  R := xField R hK h1
  pe := xPe P
  pe_spec := xPe_spec R hK

/-- **The base level `ℚ(x)`** (`Level.base`). -/
noncomputable def ParLevel.base : ParLevel := ParLevel.ofConst ratRischField rat_deriv trivial

theorem ParLevel.base_toLevel : ParLevel.base.toLevel = Level.base := rfl

open Nf in
/-- **The base level `ℚ(θ)(x)`** (`Level.baseNf`). -/
noncomputable def ParLevel.baseNf (f : CPoly ℚ) [Fact (Irreducible (CPoly.toPoly f))] : ParLevel :=
  ParLevel.ofConst (nfRischField f) (nf_deriv f) trivial

open Nf in
theorem ParLevel.baseNf_toLevel (f : CPoly ℚ) [Fact (Irreducible (CPoly.toPoly f))] :
    (ParLevel.baseNf f).toLevel = Level.baseNf f := rfl

/-- **A new level** `t = log u` or `t = exp u` (as `Level.ext`). -/
noncomputable def ParLevel.ext (L : ParLevel) (exp : Bool) (u : L.α)
    (hu : exp = false → L.R.M.sem u ≠ 0)
    (hconst : letI := ratFuncOfDeriv (GPoly.toPoly L.R.M (ktW L.P.O exp (ktEta L.P.O exp u)))
      ∀ a : RatFunc L.K, a′ = 0 → a ∈ Set.range (algebraMap L.K (RatFunc L.K))) : ParLevel where
  toLevel := L.toLevel.ext exp u hu hconst
  pe := ktPe L.P L.pe exp u
  pe_spec := ktPe_spec L.R L.pe_spec exp u hu hconst

/-- **A checked tower step** (as `Level.ext?`): adjoin `t = log u` or `t = exp u` when it is a
genuine level. -/
noncomputable def ParLevel.ext? (L : ParLevel) (exp : Bool) (u : L.α) : Option ParLevel :=
  if h : newLevelOk L.P exp u = true then
    some (L.ext exp u ((newLevelOk_iff L.R exp u).1 h).1 ((newLevelOk_iff L.R exp u).1 h).2)
  else none

/-- `ParLevel.ext?` adjoins the same level as `Level.ext?`. -/
theorem ParLevel.ext?_toLevel (L : ParLevel) (exp : Bool) (u : L.α) :
    (L.ext? exp u).map ParLevel.toLevel = L.toLevel.ext? exp u := by
  unfold ParLevel.ext? Level.ext?
  split_ifs <;> rfl

section ElemMod

/-- `f − Σ dⱼ ωⱼ`, as a code. -/
def subComb {α : Type*} (O : COps α) (f : α) (ωs ds : List α) : α :=
  O.add f (O.neg (dotC O ωs.length ds ωs))

/-- **Elementary integration with prescribed extra terms**, from the parametric procedure `pe` and
the integrator: constants `d` with `f − Σ dⱼ ωⱼ` elementary, and its antiderivative. `none`: no such
constants exist. -/
def elemModCode {α : Type*} (P : RischOps α) (pe : List α → List (List α)) (f : α) (ωs : List α) :
    Option (List α × α × List (LogTerm α)) :=
  match (pe (f :: ωs)).find? fun β ↦ !P.O.isZero (β.getD 0 P.O.zero) with
  | none => none
  | some β =>
    let c := P.O.neg (P.O.inv (β.getD 0 P.O.zero))
    let ds := (List.range ωs.length).map fun j ↦ P.O.mul c (β.getD (j + 1) P.O.zero)
    match P.integrate (subComb P.O f ωs ds) with
    | .nonElem => none
    | .elem g logs => some (ds, g, logs)

variable {α : Type*} {K : Type} [Field K] [Differential K] [CharZero K] {P : RischOps α}
  (R : RischField K P)

lemma sem_subComb (f : α) (ωs ds : List α) :
    R.M.sem (subComb P.O f ωs ds) = R.M.sem f - lsum R.M ωs (vec R.M ds) := by
  have := lin_dotC R.M id ωs ds
  rw [List.map_id] at this
  rw [subComb, R.M.sem_add, R.M.sem_neg, this, lsum_eq_lin, sub_eq_add_neg]
  rfl

/-- **`elemModCode` is correct and total.** An answer consists of constants `d` and an
antiderivative of `f − Σ dⱼ ωⱼ`; the answer `none` means that no constants make it elementary. -/
theorem elemModCode_spec {pe : List α → List (List α)} (hpe : ∀ fs, ElemSpan R.M fs (pe fs)) (f : α)
    (ωs : List α) :
    match elemModCode P pe f ωs with
    | some (ds, g, logs) => ds.length = ωs.length ∧ (∀ d ∈ ds, (R.M.sem d)′ = 0) ∧
        IntSpec R.M.sem (GPoly.toPoly R.M) (R.M.sem f - lsum R.M ωs (vec R.M ds)) (.elem g logs)
    | none => ∀ x : ℕ → K, (∀ j < ωs.length, (x j)′ = 0) →
        ¬ HasElementaryIntegral (R.M.sem f - lsum R.M ωs x) := by
  obtain ⟨h1, h2⟩ := hpe (f :: ωs)
  have hcons : ∀ x : ℕ → K, lsum R.M (f :: ωs) x =
      x 0 * R.M.sem f + lsum R.M ωs fun j ↦ x (j + 1) := fun x ↦ by
    rw [lsum_eq_lin, lin_cons, ← lsum_eq_lin, smul_eq_mul]
  have hsmul : ∀ (c : K) (x : ℕ → K), lsum R.M ωs (fun j ↦ c * x j) = c * lsum R.M ωs x :=
    fun c x ↦ by simp only [lsum, Finset.mul_sum, mul_assoc]
  unfold elemModCode
  cases hfind : (pe (f :: ωs)).find? fun β ↦ !P.O.isZero (β.getD 0 P.O.zero) with
  | none =>
    intro x hx hel
    set X : ℕ → K := fun j ↦ Nat.casesOn j 1 fun j ↦ -x j with hX
    have hel' : HasElementaryIntegral (lsum R.M (f :: ωs) X) := by
      have : lsum R.M ωs (fun j ↦ X (j + 1)) = -lsum R.M ωs x := by
        have := hsmul (-1) x
        simp only [neg_mul, one_mul] at this
        exact this
      rw [hcons, this]
      change HasElementaryIntegral (1 * _ + _)
      rwa [one_mul, ← sub_eq_add_neg]
    obtain ⟨z, -, hz⟩ := (h2 X fun j hj ↦ by
      cases j with
      | zero => change (1 : K)′ = 0; exact Derivation.map_one_eq_zero _
      | succ j =>
        change (-x j)′ = 0
        rw [map_neg, hx j (by simpa using hj), neg_zero]).1 hel'
    have h0 := hz 0 (by simp)
    rw [bval, Finset.sum_eq_zero fun l hl ↦ ?_] at h0
    · exact one_ne_zero h0
    · have hl' := Finset.mem_range.1 hl
      have := List.find?_eq_none.1 hfind _ (List.getElem_mem hl')
      simp only [Bool.not_eq_true', Bool.not_eq_false, R.M.isZero_iff] at this
      rw [List.getD_eq_getElem _ _ hl', vec, this, mul_zero]
  | some β =>
    have hβ := List.mem_of_find?_eq_some hfind
    have hβ0 : vec R.M β 0 ≠ 0 := by
      have := List.find?_some hfind
      simpa [← R.M.isZero_iff, vec] using this
    dsimp only
    set c := P.O.neg (P.O.inv (β.getD 0 P.O.zero))
    set ds := (List.range ωs.length).map fun j ↦ P.O.mul c (β.getD (j + 1) P.O.zero) with hds
    have hc : R.M.sem c = -(vec R.M β 0)⁻¹ := by simp only [c, R.M.sem_neg, R.M.sem_inv, vec]
    have hc' : (R.M.sem c)′ = 0 := by
      rw [hc, map_neg, deriv_inv_eq_zero (h1 β hβ 0), neg_zero]
    have hvec : ∀ j < ωs.length, vec R.M ds j = R.M.sem c * vec R.M β (j + 1) := fun j hj ↦ by
      rw [vec, hds, List.getD_eq_getElem _ _ (by simpa using hj), List.getElem_map,
        List.getElem_range, R.M.sem_mul, vec]
    have hel : HasElementaryIntegral (lsum R.M (f :: ωs) (vec R.M β)) := by
      obtain ⟨l, hl, rfl⟩ := List.getElem_of_mem hβ
      refine (h2 _ fun j _ ↦ h1 _ hβ j).2 ⟨fun k ↦ if k = l then 1 else 0, fun k ↦ ?_, fun j _ ↦ ?_⟩
      · dsimp only
        split_ifs
        · exact Derivation.map_one_eq_zero _
        · exact map_zero _
      · rw [bval, Finset.sum_eq_single l (fun k _ hk ↦ by rw [ite_eq_right hk, zero_mul])
          fun h ↦ absurd (Finset.mem_range.2 hl) h, ite_eq_left rfl, one_mul,
          List.getD_eq_getElem _ _ hl]
    have hval : R.M.sem (subComb P.O f ωs ds) =
        (vec R.M β 0)⁻¹ * lsum R.M (f :: ωs) (vec R.M β) := by
      rw [sem_subComb, lsum_congr R.M ωs _ _ hvec, hsmul, hcons, hc, mul_add,
        inv_mul_cancel_left₀ hβ0]
      ring
    have hspec := R.integrate_spec (subComb P.O f ωs ds)
    cases hr : P.integrate (subComb P.O f ωs ds) with
    | nonElem =>
      rw [hr] at hspec
      refine absurd ?_ hspec
      rw [hval]
      exact hel.const_mul _ (deriv_inv_eq_zero (h1 β hβ 0))
    | elem g logs =>
      rw [hr, sem_subComb] at hspec
      refine ⟨by simp [ds], fun d hd ↦ ?_, hspec⟩
      obtain ⟨j, -, rfl⟩ := List.mem_map.1 hd
      rw [R.M.sem_mul]
      exact deriv_mul_const hc' (h1 β hβ (j + 1))

/-- **Elementary integration with prescribed extra terms on a tower.** -/
def ParLevel.elemMod (L : ParLevel) (f : L.α) (ωs : List L.α) :
    Option (List L.α × L.α × List (LogTerm L.α)) := elemModCode L.P L.pe f ωs

/-- On a new level, `elemMod` is the code `elemModCode` with the level's procedures, which runs. -/
theorem ParLevel.elemMod_ext (L : ParLevel) (exp : Bool) (u : L.α)
    (hu : exp = false → L.R.M.sem u ≠ 0)
    (hconst : letI := ratFuncOfDeriv (GPoly.toPoly L.R.M (ktW L.P.O exp (ktEta L.P.O exp u)))
      ∀ a : RatFunc L.K, a′ = 0 → a ∈ Set.range (algebraMap L.K (RatFunc L.K)))
    (f : GFrac L.α) (ωs : List (GFrac L.α)) :
    (L.ext exp u hu hconst).elemMod f ωs =
      elemModCode (ktOps L.P exp u) (ktPe L.P L.pe exp u) f ωs := rfl

/-- An answer gives constants `d` and an antiderivative of `f − Σ dⱼ ωⱼ`. -/
theorem ParLevel.elemMod_some (L : ParLevel) {f : L.α} {ωs ds : List L.α} {g : L.α}
    {logs : List (LogTerm L.α)} (h : L.elemMod f ωs = some (ds, g, logs)) :
    ds.length = ωs.length ∧ (∀ d ∈ ds, (L.R.M.sem d)′ = 0) ∧
      IntSpec L.R.M.sem (GPoly.toPoly L.R.M) (L.R.M.sem f - lsum L.R.M ωs (vec L.R.M ds))
        (.elem g logs) := by
  have := elemModCode_spec L.R L.pe_spec f ωs
  rw [show elemModCode L.P L.pe f ωs = some (ds, g, logs) from h] at this
  exact this

/-- **`none` is exact**: some constants make `f − Σ dⱼ ωⱼ` elementary iff `elemMod` finds them. -/
theorem ParLevel.elemMod_eq_none (L : ParLevel) (f : L.α) (ωs : List L.α) :
    L.elemMod f ωs = none ↔ ∀ x : ℕ → L.K, (∀ j < ωs.length, (x j)′ = 0) →
      ¬ HasElementaryIntegral (L.R.M.sem f - lsum L.R.M ωs x) := by
  constructor
  · intro h
    have := elemModCode_spec L.R L.pe_spec f ωs
    rwa [show elemModCode L.P L.pe f ωs = none from h] at this
  · intro h
    by_contra hne
    obtain ⟨⟨ds, g, logs⟩, hs⟩ := Option.ne_none_iff_exists'.1 hne
    obtain ⟨hl, hd, hi⟩ := L.elemMod_some hs
    refine h (vec L.R.M ds) (fun j hj ↦ ?_) (hasElementaryIntegral_of_holds hi)
    rw [vec, List.getD_eq_getElem _ _ (hl ▸ hj)]
    exact hd _ (List.getElem_mem _)

/-- `ParLevel.elemMod_eq_none` for one extra term. -/
theorem ParLevel.elemMod_single_eq_none (L : ParLevel) (f ω : L.α) :
    L.elemMod f [ω] = none ↔ ∀ d : L.K, d′ = 0 →
      ¬ HasElementaryIntegral (L.R.M.sem f - d * L.R.M.sem ω) := by
  have hsum : ∀ x : ℕ → L.K, lsum L.R.M [ω] x = x 0 * L.R.M.sem ω := fun x ↦ by
    rw [lsum_eq_lin, lin_cons, lin_nil, add_zero, smul_eq_mul]
  rw [L.elemMod_eq_none]
  refine ⟨fun h d hd ↦ ?_, fun h x hx ↦ ?_⟩
  · rw [← hsum fun _ ↦ d]
    exact h _ fun _ _ ↦ hd
  · rw [hsum]
    exact h _ (hx 0 Nat.zero_lt_one)

end ElemMod

end VerifiedRisch
