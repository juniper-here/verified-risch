import VerifiedRisch.AlgCurve
import VerifiedRisch.AlgLin
import VerifiedRisch.CurveRde
import VerifiedRisch.ResFields
import VerifiedRisch.StepTable
import VerifiedRisch.PrdeAlg

/-!
# The parametric Risch equation over the finite extensions of `K(t)`

* `curveSol`: `rdeCurve` with the data at infinity and at `t = 0` filled in: the basis from `normBasis`, the residue fields from `resFields`.
* `ktSol`, `ktSol_spec`: `PrdeCl` goes from `K` to `K(t)`, given a denominator for the solutions at the finite places (`den`).
-/

open Polynomial Differential

set_option linter.unusedSectionVars false

namespace VerifiedRisch.R2

open GPoly Ech

section Code

variable {α β : Type*}

/-- The residue algebra at infinity and its residue fields, from the basis `(o, es)` that is normal at infinity. -/
def infData (O : COps α) (fac : GPoly α → List (GPoly α)) (n : ℕ) (fs : Row α) (T : ElCode α β) (o : Ord α) (es : List ℤ) : InfData α β :=
  ⟨infRes O n o es T, resFields O fac n (resTableG O n fs o es) (resOne O n o es)⟩

/-- **All solutions of `y′ + a y = Σ cⱼ bⱼ`** on the curve; `den` gives a denominator at the finite places. -/
def curveSol (P : RischOps α) (fac : GPoly α → List (GPoly α)) (sol : GPoly α → GPoly α → List (GPoly α) → List (List α × GPoly α)) (exp : Bool)
    (η : α) (den : ℕ → Row α → El α → List (El α) → GPoly α) (n : ℕ) (fs : Row α) (E : LinOps α β) (T : ElCode α β) (a : β) (bs : List β) :
    List (List α × β) :=
  match normBasis P.O n fs with
  | none => []
  | some (o, es) =>
    let I := infData P.O fac n fs T o es
    let I₀ := if exp then
      match normBasis P.O n (infFs P.O n fs) with
      | none => I
      | some (o₀, es₀) => infData P.O fac n (infFs P.O n fs) (flipCode P.O n (mInf fs) T) o₀ es₀
      else I
    rdeCurve P sol exp η n fs E T o es I I₀ (den n fs (T.toEl a) (bs.map T.toEl)) a bs

/-- **The equation over the extensions `K(t)[Z]/(F)`**; `O₁` are the operations of `K(t)`. -/
def ktSol (P : RischOps α) (O₁ : COps (GFrac α)) (fac : GPoly α → List (GPoly α))
    (sol : GPoly α → GPoly α → List (GPoly α) → List (List α × GPoly α)) (exp : Bool) (η : α)
    (den : ℕ → Row α → El α → List (El α) → GPoly α) (Fc a : GPoly (GFrac α)) (bs : List (GPoly (GFrac α))) :
    List (List (GFrac α) × GPoly (GFrac α)) :=
  let n := degOf O₁ Fc
  let l := scaleDen n P O₁ Fc
  (curveSol P fac sol exp η den n (scaleRow n P O₁ l Fc) (ktLin P.O O₁ Fc) (algEl P O₁ Fc n l) a bs).map fun p ↦ (p.1.map (liftC P.O), p.2)

end Code

section Curve

variable {α β K : Type*} [Field K] [Differential K] [CharZero K] {P : RischOps α} (R : RischField K P) {L : Type*} [Field L] [Differential L]
  [Algebra K[X] L] [FaithfulSMul K[X] L] [Algebra K L] [IsScalarTower K K[X] L] [Algebra (RatFunc K) L]
  [IsScalarTower K[X] (RatFunc K) L] {E : LinOps α β} {N : CField β L E.Q} {T : ElCode α β} {θ : L} {k : ℕ} {fs : Row α}

/-- **A denominator at the finite places** for the solutions on the curve, up to powers of `t` at an exponential level. -/
def DenOk (exp : Bool) (θ : L) (k : ℕ) (den : El α → List (El α) → GPoly α) : Prop :=
  ∀ (a : El α) (gs : List (El α)), ElOk R.M k a → (∀ g ∈ gs, ElOk R.M k g) → ∀ (c : ℕ → K) (y : L),
    y′ + esem R.M θ k a * y = ∑ j ∈ Finset.range gs.length, algebraMap K L (c j) * esem R.M θ k (gs.getD j ([P.O.one], [])) →
      GPoly.toPoly R.M (den a gs) ≠ 0 ∧ ∃ m : ℕ, (exp = false → m = 0) ∧
        IsIntegral K[X] (algebraMap K[X] L (GPoly.toPoly R.M (den a gs) * X ^ m) * y)

variable [NzUnit K L]

lemma infData_ok (hc : CurveOk R.M E N T θ k fs) {fac : GPoly α → List (GPoly α)} (hfac : FacCl R.M fac) :
    ∃ o es, normBasis P.O (k + 1) fs = some (o, es) ∧ InfOk R.M N k (infData P.O fac (k + 1) fs T o es) ∧
      ∃ B : ND K (RatFunc K) L (k + 1), NBasis R.M θ k o es B := by
  obtain ⟨o, es, hN, B, hB, hC, ht, h1⟩ := curve_res hc
  exact ⟨o, es, hN, ⟨B.rbarBasis, hC, placesOk_of _ _ (length_resFields fac _ _ _) (resFields_spec R.M hfac _ _ ht _ h1)⟩, B, hB⟩

variable [DifferentialAlgebra K L]

/-- **`curveSol` solves the parametric Risch equation on the curve.** -/
theorem curveSol_spec (hc : CurveOk R.M E N T θ k fs) {fac : GPoly α → List (GPoly α)} (hfac : FacCl R.M fac)
    {sol : GPoly α → GPoly α → List (GPoly α) → List (List α × GPoly α)} (hsol : PrdeCl R.M sol) {exp : Bool} {η : α}
    (hD : ∀ p : K[X], (algebraMap K[X] L p)′ = algebraMap K[X] L (implicitDeriv (GPoly.toPoly R.M (ktW P.O exp η)) p))
    (hW : NoNewConst (GPoly.toPoly R.M (ktW P.O exp η))) (hη : R.ldrOk (R.M.sem η))
    {den : ℕ → Row α → El α → List (El α) → GPoly α} (hden : DenOk R exp θ k (den (k + 1) fs)) (a : β) (bs : List β) :
    SolSpan R.M N a bs (curveSol P fac sol exp η den (k + 1) fs E T a bs) := by
  obtain ⟨o, es, hN, hI, B, hB⟩ := infData_ok R hc hfac
  have hk : ∀ b ∈ bs.map T.toEl, ElOk R.M k b := fun b hb ↦ by
    obtain ⟨b, -, rfl⟩ := List.mem_map.1 hb
    exact hc.el.to_ok b
  have hd := hden (T.toEl a) (bs.map T.toEl) (hc.el.to_ok a) hk
  have hsum : ∀ c : ℕ → K, ∑ j ∈ Finset.range (bs.map T.toEl).length, algebraMap K L (c j) * esem R.M θ k ((bs.map T.toEl).getD j ([P.O.one], [])) =
      ysum N c bs := fun c ↦ by
    rw [List.length_map]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj := Finset.mem_range.1 hj
    rw [List.getD_eq_getElem _ _ (by simpa using hj), List.getElem_map, hc.el.to_sem, List.getD_eq_getElem _ _ hj, Algebra.smul_def]
  simp only [hsum, hc.el.to_sem] at hd
  have hd0 := (hd (fun _ ↦ 0) 0 (by simp [ysum])).1
  rw [curveSol, hN]
  refine rdeCurve_spec R hc hsol hD hW hη hB hI (fun h ↦ ?_) hd0 a bs fun c y h ↦ (hd c y h).2
  subst h
  let _ := algKFlip K L; let _ := algFlip K L; have _ := towerKFlip (K := K) (L := L); have _ := towerFlip (K := K) (L := L)
  have := hc.finite
  obtain ⟨i1, i2, i3⟩ := atInf_inst (K := K) (RatFunc K) (E := L)
  obtain ⟨o₀, es₀, hN₀, hI₀, -⟩ := infData_ok (L := AtInf L) R (curve_flip hc) hfac
  simp only [hN₀, ↓reduceIte]
  exact hI₀

end Curve

section Kt

variable {α K : Type*} [Field K] [Differential K] [CharZero K] {P : RischOps α} (R : RischField K P)

/-- **`K(t)[Z]/(F)` is a curve.** -/
lemma algCurveOk [Differential (RatFunc K)] {O : COps (GFrac α)} (M : CField (GFrac α) (RatFunc K) O) (hsem : ∀ q, M.sem q = GFrac.sem R.M q)
    (Fc : GPoly (GFrac α)) [Fact (Irreducible (GPoly.toPoly M Fc))] [Fact (GPoly.toPoly M Fc).Monic] [NzUnit K (AL M Fc)] {k : ℕ}
    (hk : (GPoly.toPoly M Fc).natDegree = k + 1) :
    CurveOk R.M (ktLin P.O O Fc) (algM M Fc) (algEl P O Fc (k + 1) (scaleDen (k + 1) P O Fc)) (algTheta R M Fc k) k
      (scaleRow (k + 1) P O (scaleDen (k + 1) P O Fc) Fc) :=
  ⟨ktLin_model R.M M hsem Fc, algEl_model R M hsem Fc hk, algCurve_setup R M hsem Fc hk, algCurve_span R M Fc hk⟩

/-- Constants of `K` in `K(t)[Z]/(F)`. -/
lemma algDiffAlg {w : K[X]} {O : COps (GFrac α)} : letI := ratFuncOfDeriv w; ∀ (M : CField (GFrac α) (RatFunc K) O) (Fc : GPoly (GFrac α))
    [Fact (Irreducible (GPoly.toPoly M Fc))] [Fact (GPoly.toPoly M Fc).Monic], DifferentialAlgebra K (AL M Fc) := by
  let _ := ratFuncOfDeriv w
  have : DifferentialAlgebra K (RatFunc K) := differentialAlgebra_ratFuncOfDeriv _
  exact fun M Fc _ _ ↦ ⟨fun c ↦ by
    rw [IsScalarTower.algebraMap_apply K (RatFunc K) (AL M Fc), deriv_algebraMap, deriv_algebraMap, ← IsScalarTower.algebraMap_apply]⟩

/-- **The parametric Risch equation over the finite extensions of `K(t)`.** -/
theorem ktSol_spec {fac : GPoly α → List (GPoly α)} (hfac : FacCl R.M fac)
    {sol : GPoly α → GPoly α → List (GPoly α) → List (List α × GPoly α)} (hsol : PrdeCl R.M sol) {exp : Bool} {η : α}
    (hW : NoNewConst (GPoly.toPoly R.M (ktW P.O exp η))) (hη : R.ldrOk (R.M.sem η)) {den : ℕ → Row α → El α → List (El α) → GPoly α}
    (hden : letI := ratFuncOfDeriv (GPoly.toPoly R.M (ktW P.O exp η))
      ∀ (Fc : GPoly (GFrac α)) [Fact (Irreducible (GPoly.toPoly (CField.nmonomial R.M (ktW P.O exp η)) Fc))]
        [Fact (GPoly.toPoly (CField.nmonomial R.M (ktW P.O exp η)) Fc).Monic] (k : ℕ),
        (GPoly.toPoly (CField.nmonomial R.M (ktW P.O exp η)) Fc).natDegree = k + 1 →
        DenOk R exp (algTheta R (CField.nmonomial R.M (ktW P.O exp η)) Fc k) k
          (den (k + 1) (scaleRow (k + 1) P (P.O.nmonomial (ktW P.O exp η)) (scaleDen (k + 1) P (P.O.nmonomial (ktW P.O exp η)) Fc) Fc))) :
    letI := ratFuncOfDeriv (GPoly.toPoly R.M (ktW P.O exp η))
    PrdeCl (CField.nmonomial R.M (ktW P.O exp η)) (ktSol P (P.O.nmonomial (ktW P.O exp η)) fac sol exp η den) := by
  let _ := ratFuncOfDeriv (GPoly.toPoly R.M (ktW P.O exp η))
  set M₁ := CField.nmonomial R.M (ktW P.O exp η) with hM₁
  intro Fc h1 h2 a bs
  have hsem : ∀ q, M₁.sem q = GFrac.sem R.M q := fun q ↦ rfl
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Fact.out : Irreducible (GPoly.toPoly M₁ Fc)).natDegree_pos.ne'
  have hn : degOf (P.O.nmonomial (ktW P.O exp η)) Fc = k + 1 := (natDegree_eq_degOf M₁ Fc h2.out.ne_zero).symm.trans hk
  have hKF : DifferentialAlgebra K (RatFunc K) := differentialAlgebra_ratFuncOfDeriv _
  have := algDiffAlg M₁ Fc
  have : NzUnit K (AL M₁ Fc) := nzUnit_field
  have hc := algCurveOk R M₁ hsem Fc hk
  have h := curveSol_spec R hc hfac hsol (algCurve_deriv M₁ Fc fun p ↦ ratFuncOfDeriv_algebraMap _ p) hW hη (hden Fc k hk) a bs
  rw [ktSol]
  simp only [hn]
  exact solSpan_transport R.M M₁ (algM M₁ Fc) (algM M₁ Fc) AlgEquiv.refl (fun _ ↦ rfl) (fun c ↦ DifferentialAlgebra.deriv_algebraMap c) hW
    (liftC P.O) (fun x ↦ (hsem _).trans (sem_liftC R.M x)) id (fun _ ↦ rfl) h rfl rfl fun _ _ ↦ rfl

end Kt

end VerifiedRisch.R2
