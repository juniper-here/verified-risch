import VerifiedRisch.ExtTower
import VerifiedRisch.R2CoverCodes
import VerifiedRisch.SqrtLevel

/-!
# The covering logarithms of a step exist

`exists_covAll`: over a field whose elements all have codes, `CovAll` can be met, so the levels `RootLevel.x` and `RootLevel.ext` exist over every such
level (`RootLevel.adjoinX`, `RootLevel.adjoinExt`). The steps keep this property (`RootLevel.alg_surjective` and the like).
-/

open Polynomial Differential

namespace VerifiedRisch

open R2 Ech

variable {α K : Type} [Field K] [Differential K] [CharZero K] {P : RischOps α} (R : RischField K P) {X : ExtOps α} (hX : ExtSpec R X) (exp : Bool)

lemma exists_covOk (hM : Function.Surjective R.M.sem) (D : StepData α) (G : GPoly α) [Fact (Irreducible (GPoly.toPoly R.M G))]
    [Fact (GPoly.toPoly R.M G).Monic] (hG : NoNewAlg R.M G) :
    ∃ c : ℕ → Row (GPoly α) → GPoly (GPoly α) → GPoly (GPoly α) × List (List (El (GPoly α))),
      ∀ cov : CovFun α, cov G = c → CovOk R X hX exp { D with cov := cov } G hG := by
  classical
  by_cases hW : NoNewConst (GPoly.toPoly (algM R.M G) (ktW (P.O.algExt G) exp (D.eta G)))
  swap
  · exact ⟨fun _ _ _ ↦ ([], []), fun _ _ h ↦ absurd h hW⟩
  let _ := ratFuncOfDeriv (GPoly.toPoly (algM R.M G) (ktW (P.O.algExt G) exp (D.eta G)))
  let Q := algOps P X G
  let O₂ := (P.O.algExt G).nmonomial (ktW (P.O.algExt G) exp (D.eta G))
  let M₂ := CField.nmonomial (algM R.M G) (ktW (P.O.algExt G) exp (D.eta G))
  have key : ∀ (n : ℕ) (fs : Row (GPoly α)) (e : GPoly (GPoly α)), ∃ us : GPoly (GPoly α) × List (List (El (GPoly α))),
      ∀ (Fc : GPoly (GFrac (GPoly α))) [Fact (Irreducible (GPoly.toPoly M₂ Fc))] [Fact (GPoly.toPoly M₂ Fc).Monic] (k : ℕ),
      (GPoly.toPoly M₂ Fc).natDegree = k + 1 → n = k + 1 → fs = scaleRow (k + 1) Q O₂ (scaleDen (k + 1) Q O₂ Fc) Fc →
      (∀ x : AL M₂ Fc, IsIntegral (AL R.M G) x → ∃ c : AL R.M G, x = algebraMap (AL R.M G)[X] (AL M₂ Fc) (C c)) →
      GPoly.toPoly (algM R.M G) e ≠ 0 → ConstCovers (algM R.M G) (algTheta (algField R hX G hG) M₂ Fc k) k e us.1 us.2 := by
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
    have hc := algCurveOk (algField R hX G hG) M₂ (fun _ ↦ rfl) Fc hk
    obtain ⟨us, hus⟩ := exists_constCovers (algM_surjective hM G) hc.setup hc.span _ hW (hD Fc) hcl he
    refine ⟨us, fun Fc' _ _ k' hk' hn' hfs' _ _ ↦ ?_⟩
    obtain rfl : k' = k := by omega
    have : NzUnit (AL R.M G) (AL M₂ Fc') := nzUnit_field
    have hc' := algCurveOk (algField R hX G hG) M₂ (fun _ ↦ rfl) Fc' hk'
    have hS' := hc'.setup
    rw [← hfs', hfs] at hS'
    obtain ⟨i, hi⟩ := exists_equiv_of_setup hS' hc.setup hc'.span hc.span
    exact constCovers_congr i (fun x ↦ algHom_deriv' (i : AL M₂ Fc' →ₐ[RatFunc (AL R.M G)] AL M₂ Fc) i.injective x) hi hus
  choose c hc using key
  refine ⟨c, fun cov hcov _ Fc _ _ k hk hcl e he ↦ ?_⟩
  have := hc (k + 1) _ e Fc k hk rfl rfl hcl he
  rw [← hcov] at this
  exact this

/-- **The covering logarithms of a step exist.** -/
theorem exists_covAll (hM : Function.Surjective R.M.sem) (D : StepData α) : ∃ cov : CovFun α, CovAll R X hX exp { D with cov := cov } := by
  classical
  have h : ∀ G : GPoly α, ∃ c : ℕ → Row (GPoly α) → GPoly (GPoly α) → GPoly (GPoly α) × List (List (El (GPoly α))),
      ∀ [Fact (Irreducible (GPoly.toPoly R.M G))] [Fact (GPoly.toPoly R.M G).Monic] (hG : NoNewAlg R.M G) (cov : CovFun α), cov G = c →
        CovOk R X hX exp { D with cov := cov } G hG := fun G ↦ by
    by_cases h : ∃ (_ : Fact (Irreducible (GPoly.toPoly R.M G))) (_ : Fact (GPoly.toPoly R.M G).Monic), NoNewAlg R.M G
    · obtain ⟨_, _, hG⟩ := h
      obtain ⟨c, hc⟩ := exists_covOk R hX exp hM D G hG
      exact ⟨c, fun _ ↦ hc⟩
    · exact ⟨fun _ _ _ ↦ ([], []), fun hG ↦ absurd ⟨_, _, hG⟩ h⟩
  choose cov hcov using h
  exact ⟨cov, fun G _ _ hG ↦ hcov G hG cov rfl⟩

/-! ### The steps of a tower without hypotheses on the logarithms -/

/-- `RootLevel.x` with covering logarithms from `exists_covAll` (chosen, not computed). -/
noncomputable def RootLevel.adjoinX (L : RootLevel) (hM : Function.Surjective L.R.M.sem) (hK : ∀ a : L.K, a′ = 0) : RootLevel :=
  L.x hK _ (exists_covAll L.R L.spec false hM (xStep L.P L.X fun _ _ _ _ ↦ ([], []))).choose_spec

/-- `RootLevel.ext` with covering logarithms from `exists_covAll` (chosen, not computed). -/
noncomputable def RootLevel.adjoinExt (L : RootLevel) (hM : Function.Surjective L.R.M.sem) (exp : Bool) (u : L.α)
    (hu : exp = false → L.R.M.sem u ≠ 0) (hW : NoNewConst (GPoly.toPoly L.R.M (ktW L.P.O exp (ktEta L.P.O exp u)))) : RootLevel :=
  L.ext exp u hu hW _ (exists_covAll L.R L.spec exp hM (ktStep L.P L.X exp u fun _ _ _ _ ↦ ([], []))).choose_spec

/-- Every rational number has a code. -/
lemma RootLevel.rat_surjective : Function.Surjective RootLevel.rat.R.M.sem := fun a ↦ ⟨a, rfl⟩

lemma RootLevel.alg_surjective (L : RootLevel) (hM : Function.Surjective L.R.M.sem) (Fc : GPoly L.α) (h1 : Irreducible (GPoly.toPoly L.R.M Fc))
    (h2 : (GPoly.toPoly L.R.M Fc).Monic) (hF : haveI := Fact.mk h1; haveI := Fact.mk h2; NoNewAlg L.R.M Fc) :
    Function.Surjective (L.alg Fc h1 h2 hF).R.M.sem :=
  haveI := Fact.mk h1
  haveI := Fact.mk h2
  algM_surjective hM Fc

lemma toPoly_exp_of_deriv {α K : Type*} [Field K] [Differential K] [CharZero K] {O : COps α} (M : CField α K O) (u : α) {c : K} (h : (M.sem u)′ = c) :
    GPoly.toPoly M (ktW O true (ktEta O true u)) = C c * Polynomial.X := by
  rw [toPoly_ktW_true, sem_ktEta, ← h, C_0, zero_add]
  rfl

/-- Adjoin `√a`, for `a` not a constant times a square. -/
noncomputable def RootLevel.sqrt (L : RootLevel) (a : L.α) (h : ∀ c b : L.K, c′ = 0 → c * b ^ 2 ≠ L.R.M.sem a) : RootLevel :=
  L.alg (sqrtC L.P.O a) (irreducible_sqrt h) (monic_sqrt _ _)
    (haveI := Fact.mk (irreducible_sqrt h); haveI := Fact.mk (monic_sqrt L.R.M a); noNewAlg_sqrt h)

lemma RootLevel.sqrt_surjective (L : RootLevel) (hM : Function.Surjective L.R.M.sem) (a : L.α) (h : ∀ c b : L.K, c′ = 0 → c * b ^ 2 ≠ L.R.M.sem a) :
    Function.Surjective (L.sqrt a h).R.M.sem := L.alg_surjective hM _ (irreducible_sqrt h) (monic_sqrt _ _) _

lemma RootLevel.adjoinX_surjective (L : RootLevel) (hM : Function.Surjective L.R.M.sem) (hK : ∀ a : L.K, a′ = 0) :
    Function.Surjective (L.adjoinX hM hK).R.M.sem := gfrac_surjective hM

lemma RootLevel.adjoinExt_surjective (L : RootLevel) (hM : Function.Surjective L.R.M.sem) (exp : Bool) (u : L.α)
    (hu : exp = false → L.R.M.sem u ≠ 0) (hW : NoNewConst (GPoly.toPoly L.R.M (ktW L.P.O exp (ktEta L.P.O exp u)))) :
    Function.Surjective (L.adjoinExt hM exp u hu hW).R.M.sem := gfrac_surjective hM

end VerifiedRisch
