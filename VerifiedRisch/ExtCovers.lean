import VerifiedRisch.ExtTower
import VerifiedRisch.R2CoverCodes
import VerifiedRisch.SqrtLevel

/-!
# The covering logarithms of a step exist

`exists_covOk`: over a field whose elements all have codes, there are lists that cover on every curve. So over every such level there are steps
`RootLevel.x` and `RootLevel.ext` for which every extension is `Covered` (`RootLevel.adjoinX`, `RootLevel.adjoinExt`). The steps keep both properties
(`RootLevel.alg_surjective`, `RootLevel.alg_covered` and the like).
-/

open Polynomial Differential

namespace VerifiedRisch

open R2 Ech

variable {α K : Type} [Field K] [Differential K] [CharZero K] {P : RischOps α} (R : RischField K P) {X : ExtOps α} {A : GPoly α → Prop} (hX : ExtSpec R X A) (exp : Bool)

include hX in
lemma exists_covAt (hM : Function.Surjective R.M.sem) (D : StepData α) (G : GPoly α) [Fact (Irreducible (GPoly.toPoly R.M G))]
    [Fact (GPoly.toPoly R.M G).Monic] (hA : A G) :
    ∃ c : ℕ → Row (GPoly α) → GPoly (GPoly α) → GPoly (GPoly α) × List (List (El (GPoly α))),
      ∀ cov : CovFun α, cov G = (fun n fs e _ ↦ c n fs e) → ∀ Fc e, CovAt R X exp { D with cov := cov } G Fc e := by
  classical
  by_cases hG : NoNewAlg R.M G
  swap
  · exact ⟨fun _ _ _ ↦ ([], []), fun _ _ _ _ h ↦ absurd h hG⟩
  by_cases hW : NoNewConst (GPoly.toPoly (algM R.M G) (ktW (P.O.algExt G) exp (D.eta G)))
  swap
  · exact ⟨fun _ _ _ ↦ ([], []), fun _ _ _ _ _ h ↦ absurd h hW⟩
  let _ := ratFuncOfDeriv (GPoly.toPoly (algM R.M G) (ktW (P.O.algExt G) exp (D.eta G)))
  let Q := algOps P X G
  let O₂ := (P.O.algExt G).nmonomial (ktW (P.O.algExt G) exp (D.eta G))
  let M₂ := CField.nmonomial (algM R.M G) (ktW (P.O.algExt G) exp (D.eta G))
  have key : ∀ (n : ℕ) (fs : Row (GPoly α)) (e : GPoly (GPoly α)), ∃ us : GPoly (GPoly α) × List (List (El (GPoly α))),
      ∀ (Fc : GPoly (GFrac (GPoly α))) [Fact (Irreducible (GPoly.toPoly M₂ Fc))] [Fact (GPoly.toPoly M₂ Fc).Monic] (k : ℕ),
      (GPoly.toPoly M₂ Fc).natDegree = k + 1 → n = k + 1 → fs = scaleRow (k + 1) Q O₂ (scaleDen (k + 1) Q O₂ Fc) Fc →
      (∀ x : AL M₂ Fc, IsIntegral (AL R.M G) x → ∃ c : AL R.M G, x = algebraMap (AL R.M G)[X] (AL M₂ Fc) (C c)) →
      GPoly.toPoly (algM R.M G) e ≠ 0 → ConstCovers (algM R.M G) (algTheta Q M₂ Fc k (algM R.M G)) k e us.1 us.2 := by
    intro n fs e
    by_cases h : GPoly.toPoly (algM R.M G) e ≠ 0 ∧ ∃ (Fc : GPoly (GFrac (GPoly α))) (_ : Fact (Irreducible (GPoly.toPoly M₂ Fc)))
      (_ : Fact (GPoly.toPoly M₂ Fc).Monic) (k : ℕ), (GPoly.toPoly M₂ Fc).natDegree = k + 1 ∧ n = k + 1 ∧
        fs = scaleRow (k + 1) Q O₂ (scaleDen (k + 1) Q O₂ Fc) Fc ∧
        ∀ x : AL M₂ Fc, IsIntegral (AL R.M G) x → ∃ c : AL R.M G, x = algebraMap (AL R.M G)[X] (AL M₂ Fc) (C c)
    swap
    · exact ⟨([], []), fun Fc i1 i2 k h1 h2 h3 h4 h5 ↦ absurd ⟨h5, Fc, i1, i2, k, h1, h2, h3, h4⟩ h⟩
    obtain ⟨he, Fc, _, _, k, hk, hn, hfs, hcl⟩ := h
    have hD : ∀ (Fc : GPoly (GFrac (GPoly α))) [Fact (Irreducible (GPoly.toPoly M₂ Fc))] [Fact (GPoly.toPoly M₂ Fc).Monic], _ := fun Fc _ _ ↦
      algCurve_deriv M₂ Fc fun p ↦ ratFuncOfDeriv_algebraMap (GPoly.toPoly (algM R.M G) (ktW (P.O.algExt G) exp (D.eta G))) p
    have : NzUnit (AL R.M G) (AL M₂ Fc) := nzUnit_field
    have hc := algCurveOk (algField R hX G hA hG) M₂ (fun _ ↦ rfl) Fc hk
    obtain ⟨us, hus⟩ := exists_constCovers (algM_surjective hM G) hc.setup hc.span _ hW (hD Fc) hcl he
    refine ⟨us, fun Fc' _ _ k' hk' hn' hfs' _ _ ↦ ?_⟩
    obtain rfl : k' = k := by omega
    have : NzUnit (AL R.M G) (AL M₂ Fc') := nzUnit_field
    have hc' := algCurveOk (algField R hX G hA hG) M₂ (fun _ ↦ rfl) Fc' hk'
    have hS' := hc'.setup
    rw [← hfs', hfs] at hS'
    obtain ⟨i, hi⟩ := exists_equiv_of_setup hS' hc.setup hc'.span hc.span
    exact constCovers_congr i (fun x ↦ algHom_deriv' (i : AL M₂ Fc' →ₐ[RatFunc (AL R.M G)] AL M₂ Fc) i.injective x) hi hus
  choose c hc using key
  refine ⟨c, fun cov hcov Fc e _ _ _ _ k hk hcl he gs ↦ ?_⟩
  have := hc (k + 1) _ e Fc k hk rfl rfl hcl he
  have e1 : ∀ n fs e gs, cov G n fs e gs = c n fs e := fun n fs e gs ↦ by rw [hcov]
  show ConstCovers _ _ k e (cov G _ _ e gs).1 (cov G _ _ e gs).2
  rw [e1]
  exact this

include hX in
/-- **The covering logarithms of a step exist**, for all curves at once. -/
theorem exists_covOk (hM : Function.Surjective R.M.sem) (η : α) (D : StepData α) :
    ∃ cov : CovFun α, ∀ Fc, A (closExt P exp η Fc).1 → stepSet R X A exp η { D with cov := cov } Fc := by
  classical
  have h : ∀ G : GPoly α, ∃ c : ℕ → Row (GPoly α) → GPoly (GPoly α) → GPoly (GPoly α) × List (List (El (GPoly α))),
      ∀ [Fact (Irreducible (GPoly.toPoly R.M G))] [Fact (GPoly.toPoly R.M G).Monic] (_ : A G) (cov : CovFun α), cov G = (fun n fs e _ ↦ c n fs e) →
        ∀ Fc e, CovAt R X exp { D with cov := cov } G Fc e := fun G ↦ by
    by_cases h : ∃ (_ : Fact (Irreducible (GPoly.toPoly R.M G))) (_ : Fact (GPoly.toPoly R.M G).Monic), A G
    · obtain ⟨_, _, hA⟩ := h
      obtain ⟨c, hc⟩ := exists_covAt R hX exp hM D G hA
      exact ⟨c, fun _ ↦ hc⟩
    · exact ⟨fun _ _ _ ↦ ([], []), fun hA ↦ absurd ⟨‹_›, ‹_›, hA⟩ h⟩
  choose c hc using h
  exact ⟨fun G n fs e _ ↦ c G n fs e, fun Fc hA ↦ ⟨hA, CovOk.on R fun e ↦ hc _ hA _ rfl _ e⟩⟩

/-! ### The steps of a tower without hypotheses on the logarithms -/

/-- `RootLevel.x` with covering logarithms from `exists_covOk` (chosen, not computed). -/
noncomputable def RootLevel.adjoinX (L : RootLevel) (hM : Function.Surjective L.R.M.sem) (hK : ∀ a : L.K, a′ = 0) : RootLevel :=
  L.x hK (exists_covOk L.R L.spec false hM L.P.O.one (xStep L.P L.X fun _ _ _ _ _ ↦ ([], []))).choose

/-- `RootLevel.ext` with covering logarithms from `exists_covOk` (chosen, not computed). -/
noncomputable def RootLevel.adjoinExt (L : RootLevel) (hM : Function.Surjective L.R.M.sem) (exp : Bool) (u : L.α)
    (hu : exp = false → L.R.M.sem u ≠ 0) (hW : NoNewConst (GPoly.toPoly L.R.M (ktW L.P.O exp (ktEta L.P.O exp u)))) : RootLevel :=
  L.ext exp u hu hW (exists_covOk L.R L.spec exp hM (ktEta L.P.O exp u) (ktStep L.P L.X exp u fun _ _ _ _ _ ↦ ([], []))).choose

lemma RootLevel.adjoinX_covered (L : RootLevel) (hM : Function.Surjective L.R.M.sem) (hK : ∀ a : L.K, a′ = 0) (h : ∀ G, L.Covered G)
    (Fc : GPoly (GFrac L.α)) : (L.adjoinX hM hK).Covered Fc :=
  (exists_covOk L.R L.spec false hM L.P.O.one (xStep L.P L.X fun _ _ _ _ _ ↦ ([], []))).choose_spec Fc (h _)

lemma RootLevel.adjoinExt_covered (L : RootLevel) (hM : Function.Surjective L.R.M.sem) (exp : Bool) (u : L.α)
    (hu : exp = false → L.R.M.sem u ≠ 0) (hW : NoNewConst (GPoly.toPoly L.R.M (ktW L.P.O exp (ktEta L.P.O exp u)))) (h : ∀ G, L.Covered G)
    (Fc : GPoly (GFrac L.α)) : (L.adjoinExt hM exp u hu hW).Covered Fc :=
  (exists_covOk L.R L.spec exp hM (ktEta L.P.O exp u) (ktStep L.P L.X exp u fun _ _ _ _ _ ↦ ([], []))).choose_spec Fc (h _)

lemma RootLevel.alg_covered (L : RootLevel) (h : ∀ G, L.Covered G) (Fc : GPoly L.α) (h1 : Irreducible (GPoly.toPoly L.R.M Fc))
    (h2 : (GPoly.toPoly L.R.M Fc).Monic) (hA : L.Covered Fc) (hF : haveI := Fact.mk h1; haveI := Fact.mk h2; NoNewAlg L.R.M Fc)
    (Gc : GPoly (GPoly L.α)) : (L.alg Fc h1 h2 hA hF).Covered Gc := fun _ H _ ↦ h H

/-- Every rational number has a code. -/
lemma RootLevel.rat_surjective : Function.Surjective RootLevel.rat.R.M.sem := fun a ↦ ⟨a, rfl⟩

lemma RootLevel.alg_surjective (L : RootLevel) (hM : Function.Surjective L.R.M.sem) (Fc : GPoly L.α) (h1 : Irreducible (GPoly.toPoly L.R.M Fc))
    (h2 : (GPoly.toPoly L.R.M Fc).Monic) (hA : L.Covered Fc) (hF : haveI := Fact.mk h1; haveI := Fact.mk h2; NoNewAlg L.R.M Fc) :
    Function.Surjective (L.alg Fc h1 h2 hA hF).R.M.sem :=
  haveI := Fact.mk h1
  haveI := Fact.mk h2
  algM_surjective hM Fc

lemma toPoly_exp_of_deriv {α K : Type*} [Field K] [Differential K] [CharZero K] {O : COps α} (M : CField α K O) (u : α) {c : K} (h : (M.sem u)′ = c) :
    GPoly.toPoly M (ktW O true (ktEta O true u)) = C c * Polynomial.X := by
  rw [toPoly_ktW_true, sem_ktEta, ← h, C_0, zero_add]
  rfl

/-- Adjoin `√a`, for `a` not a constant times a square. -/
noncomputable def RootLevel.sqrt (L : RootLevel) (a : L.α) (h : ∀ c b : L.K, c′ = 0 → c * b ^ 2 ≠ L.R.M.sem a) (hA : L.Covered (sqrtC L.P.O a)) :
    RootLevel :=
  L.alg (sqrtC L.P.O a) (irreducible_sqrt h) (monic_sqrt _ _) hA
    (haveI := Fact.mk (irreducible_sqrt h); haveI := Fact.mk (monic_sqrt L.R.M a); noNewAlg_sqrt h)

lemma RootLevel.sqrt_surjective (L : RootLevel) (hM : Function.Surjective L.R.M.sem) (a : L.α) (h : ∀ c b : L.K, c′ = 0 → c * b ^ 2 ≠ L.R.M.sem a)
    (hA : L.Covered (sqrtC L.P.O a)) : Function.Surjective (L.sqrt a h hA).R.M.sem := L.alg_surjective hM _ (irreducible_sqrt h) (monic_sqrt _ _) hA _

lemma RootLevel.adjoinX_surjective (L : RootLevel) (hM : Function.Surjective L.R.M.sem) (hK : ∀ a : L.K, a′ = 0) :
    Function.Surjective (L.adjoinX hM hK).R.M.sem := gfrac_surjective hM

lemma RootLevel.adjoinExt_surjective (L : RootLevel) (hM : Function.Surjective L.R.M.sem) (exp : Bool) (u : L.α)
    (hu : exp = false → L.R.M.sem u ≠ 0) (hW : NoNewConst (GPoly.toPoly L.R.M (ktW L.P.O exp (ktEta L.P.O exp u)))) :
    Function.Surjective (L.adjoinExt hM exp u hu hW).R.M.sem := gfrac_surjective hM

end VerifiedRisch
