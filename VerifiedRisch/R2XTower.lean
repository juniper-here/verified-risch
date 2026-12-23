import VerifiedRisch.R2XOracleRed
import VerifiedRisch.R2CurveConst
import VerifiedRisch.R2AutoCompleteRed
import VerifiedRisch.Tower
import VerifiedRisch.TowerCheck
import VerifiedRisch.NfField

/-!
# The oracle at infinity, wired into the tower (milestone 2, step 7 (D))

The Risch equation on a curve over `K(t)` (`rdeAuto`) takes an oracle that solves the residue
equations at `t = ∞`. This file builds that oracle for every level of an exp/log tower over
`ℚ(x)`, and proves it meets its spec, so that `rdeAuto` on a curve over any level is complete.

* `OrcSpec R exp η orc`: for every curve over `K(t)` (`t′ = η` or `η t`) with a `Setup` in a
  reduced algebra, `orc` meets `OSpec` for its residue algebra at `t = ∞`.
* `orcSpec_const`: over a field of constants the oracle is `constR`.
* `orcSpec_step`: if `orc₀` meets the spec over `κ` (for `x`), then `xOracle` with `mkR = orc₀`
  meets it over `κ(x)`, for every next level `t`. This is the tower recursion: `mkR` is the
  oracle one level down.
* `XLevel`: a tower `Level` with its oracle. `XLevel.base`, `XLevel.baseNf`, `XLevel.ext` and
  `XLevel.ext?` mirror `Level.base`, `Level.baseNf`, `Level.ext` and `Level.ext?` (same levels,
  `XLevel.base_toLevel`, `XLevel.ext?_toLevel`). `XLevel.curveRde` is the Risch equation on a curve
  over a level with the level's oracle, and `XLevel.rde_complete` its completeness: the call site
  of `xOracle_spec`.
-/

open Polynomial Differential

set_option linter.unusedSectionVars false

namespace VerifiedRisch

open R2 GPoly Ech Round2

universe u v

/-- An oracle at infinity, as a function of the curve: `orc n fs o e` solves the residue
equations of the curve `fs` (normal basis `o`, `e`). -/
abbrev Orc (α : Type*) :=
  ℕ → Row α → R2.Ord α → List ℤ → α → List (List α) → List (List α) × List (List α)

/-- `OSpec` depends only on the entries of the matrix below `n`. -/
lemma oSpec_congr {α K : Type*} [Field K] [Differential K] {O : COps α} (M : CField α K O)
    {n : ℕ} {p : α → List (List α) → List (List α) × List (List α)} {d d' : ℕ → ℕ → K}
    (h : OSpec M n p d) (hd : ∀ i < n, ∀ k < n, d i k = d' i k) : OSpec M n p d' := by
  intro f hs π V hπ hV
  refine h f hs π V hπ fun k hk ↦ ?_
  rw [Finset.sum_congr rfl fun i hi ↦ by rw [hd i (Finset.mem_range.1 hi) k hk]]
  exact hV k hk

section Spec

variable {α : Type*} {K : Type u} [Field K] [Differential K] [CharZero K] {P : RischOps α}

/-- **The oracle meets its spec on every curve over `K(t)`**, `t′ = η` (`exp = false`) or
`η t`: for every curve `fs` with a `Setup` in a reduced algebra `L` (a finite product of
fields), `orc` meets `OSpec` for the derivation of its residue algebra at `t = ∞`. -/
def OrcSpec (R : RischField K P) (exp : Bool) (η : α) (orc : Orc α) : Prop :=
  ∀ (k : ℕ) (L : Type u) [CommRing L] [IsReduced L] [IsArtinianRing L] [Differential L]
    [Algebra K[X] L] [FaithfulSMul K[X] L] [NzUnit K L] [Algebra K L] [IsScalarTower K K[X] L]
    (F : Type u) [Field F] [Algebra K[X] F] [IsFractionRing K[X] F] [Algebra F L]
    [IsScalarTower K[X] F L] [Algebra.IsSeparable F L] [FiniteDimensional F L]
    (θ : L) (fs : Row α) (o : R2.Ord α) (e : List ℤ), Setup R.M θ k fs →
    ⊤ ≤ Submodule.span F (Set.range fun i : Fin (k + 1) ↦ θ ^ (i : ℕ)) →
    invOk P.O (k + 1) fs ([P.O.one], fYRow P.O (k + 1) fs) = true →
    normBasis P.O (k + 1) fs = some (o, e) →
    (∀ p : K[X], (algebraMap K[X] L p)′ =
      algebraMap K[X] L (implicitDeriv (GPoly.toPoly R.M (ktW P.O exp η)) p)) →
    OSpec R.M (k + 1) (orc (k + 1) fs o e)
      (fun i l ↦ R.M.sem (((resDeriv P.O (k + 1) fs (ktW P.O exp η) o e).getD i []).getD l
        P.O.zero))

/-- **The oracle over a field of constants** (`constR`, linear algebra on `R̄`) meets its spec. -/
theorem orcSpec_const (R : RischField K P) (hk : ∀ a : K, a′ = 0) (exp : Bool) (η : α) :
    OrcSpec R exp η (fun n fs o e ↦ constR P.O n exp η fs o e) := by
  intro k L _ _ _ _ _ _ _ _ _ F _ _ _ _ _ _ _ θ fs o e _ _ _ _ _
  exact constPrde_spec R.M (k + 1) hk _ _ fun _ _ _ _ ↦ rfl

end Spec

section Step

variable {β : Type v} {κ : Type u} [Field κ] [Differential κ] [CharZero κ] {Pi : RischOps β}

/-- **The tower step.** If `orc₀` meets the spec over `κ` for `x` (`x′ = ηx` or `ηx x`), then
`xOracle` with `mkR = orc₀` meets it over `K = κ(x)`, for every `t` over `K`. -/
theorem orcSpec_step (R₀ : RischField κ Pi) [Differential (RatFunc κ)]
    {P : RischOps (GFrac β)} (R : RischField (RatFunc κ) P) (expx : Bool) (ηx : β) (orc₀ : Orc β)
    (hinst : ‹Differential (RatFunc κ)› =
      ratFuncOfDeriv (GPoly.toPoly R₀.M (ktW Pi.O expx ηx)))
    (hsem : ∀ q, R.M.sem q = GFrac.sem R₀.M q)
    (hconst : ∀ a : RatFunc κ, a′ = 0 → a ∈ Set.range (algebraMap κ (RatFunc κ)))
    (hηok : expx = true → R₀.ldrOk (R₀.M.sem ηx))
    (h₀ : OrcSpec R₀ expx ηx orc₀) (exp : Bool) (η : GFrac β) :
    OrcSpec R exp η (fun n fs o e ↦ xOracle n Pi P.O exp η expx ηx orc₀ fs o e) := by
  have hW : NoNewConst (GPoly.toPoly R₀.M (ktW Pi.O expx ηx)) := by
    subst hinst
    exact hconst
  have hDx : ∀ p : κ[X], (algebraMap κ[X] (RatFunc κ) p)′ =
      algebraMap κ[X] (RatFunc κ) (implicitDeriv (GPoly.toPoly R₀.M (ktW Pi.O expx ηx)) p) := by
    subst hinst
    intro p
    rw [ratFuncOfDeriv_algebraMap]
  intro k L _ _ _ _ _ _ _ _ _ F _ _ _ _ _ _ _ θ fs o e S hsp hinv hnb hD
  have hcurve : CurveSpec (K := RatFunc κ) Pi R.M (k + 1) expx ηx orc₀ :=
    curvePrde_spec_of R₀ R.M k expx ηx orc₀ hsem hconst hDx hW hηok
      fun A _ _ _ _ _ _ _ _ _ _ _ _ _ θ' fs' o' e' S' hsp' hinv' hnb' hD' hM ↦
        oSpec_congr R₀.M (h₀ k A (RatFunc κ) θ' fs' o' e' S' hsp' hinv' hnb' hD')
          fun i hi j hj ↦ resDeriv_sem_dTop R₀.M (k + 1) fs' expx ηx o' e' i j hi hj (hM i hi j hj)
  exact xOracle_spec_red Pi R.M expx ηx orc₀ exp η S hsp hinv hnb hD hcurve

end Step

/-- **A level of the tower with its oracle at infinity**: `orc exp η` is the oracle for curves
over `K(t)`, `t′ = η` or `η t`, and it meets its spec (`OrcSpec`). -/
structure XLevel extends Level where
  orc : Bool → α → Orc α
  orc_spec : ∀ exp η, OrcSpec R exp η (orc exp η)

/-- **The base level `C(x)`** (`x′ = 1`, `C` a field of constants) with its oracle: `xOracle`
over `C(x)`, whose own oracle at `x = ∞` (`mkR`) is `constR` over `C`. -/
noncomputable def XLevel.ofConst {α : Type} {C : Type} [Field C] [Differential C] [CharZero C]
    {P : RischOps α} (R : RischField C P) (hK : ∀ a : C, a′ = 0) (h1 : R.ldrOk 1) : XLevel where
  α := GFrac α
  K := RatFunc C
  diff := ratFuncOfDeriv (GPoly.toPoly R.M (xW P.O))
  P := xOps P
  R := xField R hK h1
  orc exp η n fs o e := xOracle n P (xOps P).O exp η false P.O.one
    (fun n fs o e ↦ constR P.O n false P.O.one fs o e) fs o e
  orc_spec exp η := by
    let _ := ratFuncOfDeriv (GPoly.toPoly R.M (xW P.O))
    exact orcSpec_step R (xField R hK h1) false P.O.one _ rfl (fun _ ↦ rfl) (xConst R.M hK)
      (fun h ↦ absurd h Bool.false_ne_true) (orcSpec_const R hK false _) exp η

/-- **The base level `ℚ(x)`** with its oracle (`Level.base`). -/
noncomputable def XLevel.base : XLevel := XLevel.ofConst ratRischField rat_deriv trivial

theorem XLevel.base_toLevel : XLevel.base.toLevel = Level.base := rfl

open Nf in
/-- **The base level `ℚ(θ)(x)`** with its oracle (`Level.baseNf`). -/
noncomputable def XLevel.baseNf (f : CPoly ℚ) [Fact (Irreducible (CPoly.toPoly f))] : XLevel :=
  XLevel.ofConst (nfRischField f) (nf_deriv f) trivial

open Nf in
theorem XLevel.baseNf_toLevel (f : CPoly ℚ) [Fact (Irreducible (CPoly.toPoly f))] :
    (XLevel.baseNf f).toLevel = Level.baseNf f := rfl

/-- **A new level** `t = log u` or `t = exp u` (as `Level.ext`), with its oracle: `xOracle` over
`K(t)`, whose own oracle at `t = ∞` is the oracle of the level below. -/
noncomputable def XLevel.ext (T : XLevel) (exp : Bool) (u : T.α)
    (hu : exp = false → T.R.M.sem u ≠ 0)
    (hconst : letI := ratFuncOfDeriv (GPoly.toPoly T.R.M (ktW T.P.O exp (ktEta T.P.O exp u)))
      ∀ a : RatFunc T.K, a′ = 0 → a ∈ Set.range (algebraMap T.K (RatFunc T.K))) : XLevel where
  toLevel := T.toLevel.ext exp u hu hconst
  orc exp' η' n fs o e := xOracle n T.P (ktOps T.P exp u).O exp' η' exp (ktEta T.P.O exp u)
    (T.orc exp (ktEta T.P.O exp u)) fs o e
  orc_spec exp' η' := by
    let _ := ratFuncOfDeriv (GPoly.toPoly T.R.M (ktW T.P.O exp (ktEta T.P.O exp u)))
    exact orcSpec_step T.R (ktField T.R exp u hu hconst (ktEta_ok T.R exp u)) exp
      (ktEta T.P.O exp u) _ rfl (fun _ ↦ rfl) hconst (fun _ ↦ ktEta_ok T.R exp u)
      (T.orc_spec exp _) exp' η'

/-- The oracle of a new level is `xOracle` with the oracle of the level below as `mkR`. -/
theorem XLevel.ext_orc (T : XLevel) (exp : Bool) (u : T.α) (hu : exp = false → T.R.M.sem u ≠ 0)
    (hconst : letI := ratFuncOfDeriv (GPoly.toPoly T.R.M (ktW T.P.O exp (ktEta T.P.O exp u)))
      ∀ a : RatFunc T.K, a′ = 0 → a ∈ Set.range (algebraMap T.K (RatFunc T.K))) (exp' : Bool)
    (η' : GFrac T.α) :
    (T.ext exp u hu hconst).orc exp' η' = fun n fs o e ↦ xOracle n T.P (ktOps T.P exp u).O exp'
      η' exp (ktEta T.P.O exp u) (T.orc exp (ktEta T.P.O exp u)) fs o e := rfl

/-- **A checked tower step with its oracle** (as `Level.ext?`): adjoin `t = log u` or
`t = exp u` when it is a genuine level. -/
noncomputable def XLevel.ext? (T : XLevel) (exp : Bool) (u : T.α) : Option XLevel :=
  if h : newLevelOk T.P exp u = true then
    some (T.ext exp u ((newLevelOk_iff T.R exp u).1 h).1 ((newLevelOk_iff T.R exp u).1 h).2)
  else none

/-- `XLevel.ext?` adjoins the same level as `Level.ext?`. -/
theorem XLevel.ext?_toLevel (T : XLevel) (exp : Bool) (u : T.α) :
    (T.ext? exp u).map XLevel.toLevel = T.toLevel.ext? exp u := by
  unfold XLevel.ext? Level.ext?
  split_ifs <;> rfl

/-- **The Risch equation on a curve over a level**: `rdeAuto` with the level's oracle at
infinity. -/
def XLevel.curveRde (T : XLevel) (n : ℕ) (fs : Row T.α) (exp : Bool) (η : T.α) (o : R2.Ord T.α)
    (e : List ℤ) (fr : GPoly T.α × GPoly T.α) (gs : List (El T.α)) : GPoly T.α × ISt T.α :=
  rdeAuto n fs T.P (T.orc exp η n fs o e) exp η o e fr gs

section Call

variable (T : XLevel) {L : Type} [CommRing L] [IsReduced L] [IsArtinianRing L] [Differential L]
  [Algebra T.K[X] L] [FaithfulSMul T.K[X] L] [NzUnit T.K L] [Algebra T.K L]
  [IsScalarTower T.K T.K[X] L]
  (F : Type) [Field F] [Algebra T.K[X] F] [IsFractionRing T.K[X] F] [Algebra F L]
  [IsScalarTower T.K[X] F L] [Algebra.IsSeparable F L] [FiniteDimensional F L]
  {θ : L} {k : ℕ}

local notation "tp" => GPoly.toPoly T.R.M

/-- **The call site: the Risch equation on a curve over a level is complete.** For a curve
`fs` over `K(t)` (`K` the level, `t′ = η` or `η t`, no new constants) with a `Setup` in a
reduced algebra `L`, every solution `Z` of `Z′ + f Z = Σ cₘ gₘ` with constant `cₘ` is found by
`rdeAuto` with the level's oracle at infinity (`AutoFindsR`). -/
theorem XLevel.rde_complete {fs : Row T.α}
    (S : Setup T.R.M θ k fs)
    (hsp : ⊤ ≤ Submodule.span F (Set.range fun i : Fin (k + 1) ↦ θ ^ (i : ℕ)))
    (exp : Bool) (η : T.α) (o : R2.Ord T.α) (e : List ℤ)
    (hnb : normBasis T.P.O (k + 1) fs = some (o, e))
    (fr : GPoly T.α × GPoly T.α) (gs : List (El T.α))
    (hD : ∀ p : T.K[X], (algebraMap T.K[X] L p)′ =
      algebraMap T.K[X] L (implicitDeriv (tp (ktW T.P.O exp η)) p))
    (hW : NoNewConst (tp (ktW T.P.O exp η))) (hηok : exp = true → T.R.ldrOk (T.R.M.sem η))
    (hinv : invOk T.P.O (k + 1) fs ([T.P.O.one], fYRow T.P.O (k + 1) fs) = true)
    (hgs : ∀ g ∈ gs, ElOk T.R.M k g) (hfr : tp fr.2 ≠ 0)
    (Z : L) (c : ℕ → T.K) (hc' : ∀ m < gs.length, (c m)′ = 0)
    (hZ : Z′ + algebraMap T.K[X] L (tp fr.1) * Ring.inverse (algebraMap T.K[X] L (tp fr.2)) * Z =
      ∑ m ∈ Finset.range gs.length,
        algebraMap T.K[X] L (C (c m)) * esem T.R.M θ k (gs.getD m ([], []))) :
    AutoFindsR T.R (θ := θ) (k := k) fs (T.orc exp η (k + 1) fs o e) exp η o e fr gs Z c :=
  rdeAuto_complete_nb_red T.R F S hsp _ exp η o e hnb fr gs hD hW hηok hinv hgs hfr
    (fun hM ↦ oSpec_congr T.R.M (T.orc_spec exp η k L F θ fs o e S hsp hinv hnb hD)
      fun i hi j hj ↦ resDeriv_sem_dTop T.R.M (k + 1) fs exp η o e i j hi hj (hM i hi j hj))
    Z c hc' hZ

end Call

end VerifiedRisch
