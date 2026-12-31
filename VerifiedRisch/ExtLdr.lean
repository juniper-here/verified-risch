import VerifiedRisch.AlgLdr
import VerifiedRisch.R2ConstCover

/-!
# The logarithmic derivative test over the finite extensions of `K(t)`

`extLdr`, `extLdr_spec`: `algLdr` over `K(t)[Z]/(F)`, with the norms of logarithms that cover the units away from the poles of the
arguments that the relations of `f`, `ws` use (`ConstCoversOn`, `ldrSel`) as generators. If `v′/v` has no pole away from `e`, `v` is a unit there (`awayUnit_of_logDeriv`).
-/

open Polynomial Differential

set_option linter.unusedSectionVars false

namespace VerifiedRisch.R2

open GPoly Ech

section Unit

variable {K L : Type} [Field K] [Differential K] [CharZero K] [Field L] [Differential L] [Algebra K[X] L] [FaithfulSMul K[X] L] [Algebra K L]
  [IsScalarTower K K[X] L] [Algebra (RatFunc K) L] [IsScalarTower K[X] (RatFunc K) L] [FiniteDimensional (RatFunc K) L]

/-- **An element whose logarithmic derivative has no pole away from `e`** is a unit there. -/
theorem awayUnit_of_logDeriv (w : K[X]) (hD : ∀ p : K[X], (algebraMap K[X] L p)′ = algebraMap K[X] L (implicitDeriv w p)) {e : K[X]} (he : e ≠ 0)
    (hnorm : ∀ p : K[X], Irreducible p → ¬ p ∣ e → ¬ p ∣ implicitDeriv w p) {v : L} (hv : v ≠ 0)
    (h : AwayInt (algebraMap K[X] L) e (logDeriv v)) : AwayUnit (algebraMap K[X] L) e v := by
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap (RatFunc K) L).injective
  obtain ⟨iD, iF, iFr⟩ := intClosure_insts (K := K) (L := L) (RatFunc K)
  exact awayUnit_of_liouville w hD he hnorm {()} (fun _ ↦ 1) (fun _ ↦ v) (by simp) (by simpa using hv) h (Z := 0) (by simp)
    (fun m hm i _ ↦ by simpa using hm) () (by simp)

end Unit

/-- What the units may live over: the denominators of the `gs`, times `t` at an exponential level. -/
def ldrDen {α : Type*} (O : COps α) (exp : Bool) (gs : List (El α)) : GPoly α :=
  gs.foldr (fun g e ↦ GPoly.mul O g.1 e) (if exp then [O.zero, O.one] else [O.one])

/-- **The logarithmic derivative test over `K(t)[Z]/(F)`**: `P₁` are the operations of `K(t)`, and `cov n fs e gs` is a polynomial `H` with a
list of logarithms that cover the units away from `e` on the curve `fs` of degree `n` that the relations of the elements `gs = f :: ws` use, over
the roots of `H` (`ConstCoversOn` with `useSel`). -/
def extLdr {α : Type*} (P : RischOps α) (P₁ : RischOps (GFrac α)) (exp : Bool) (cov : ℕ → Row α → GPoly α → List (El α) → GPoly α × List (List (El α)))
    (Fc f : GPoly (GFrac α))
    (ws : List (GPoly (GFrac α))) : Option (ℤ × List ℚ × GPoly (GFrac α)) :=
  let n := degOf P₁.O Fc
  let l := scaleDen n P P₁.O Fc
  let T := algEl P P₁.O Fc n l
  let us := cov n (scaleRow n P P₁.O l Fc) (ldrDen P.O exp (T.toEl f :: ws.map T.toEl)) (T.toEl f :: ws.map T.toEl)
  algLdr P₁ Fc (conjUnits (ktLin P.O P₁.O Fc) T us.1 us.2) f ws

section Spec

variable {α K : Type*} [Field K] [Differential K] [CharZero K] {O : COps α} (M : CField α K O) {k : ℕ}

lemma ldrDen_spec (exp : Bool) {gs : List (El α)} (hgs : ∀ g ∈ gs, ElOk M k g) : toPoly M (ldrDen O exp gs) ≠ 0 ∧
    (exp = true → X ∣ toPoly M (ldrDen O exp gs)) ∧ ∀ g ∈ gs, toPoly M g.1 ∣ toPoly M (ldrDen O exp gs) := by
  induction gs with
  | nil => cases exp <;> simp [ldrDen, M.sem_one, M.sem_zero]
  | cons g gs ih =>
    obtain ⟨h1, h2, h3⟩ := ih fun g hg ↦ hgs g (List.mem_cons_of_mem _ hg)
    have e : toPoly M (ldrDen O exp (g :: gs)) = toPoly M g.1 * toPoly M (ldrDen O exp gs) := by
      rw [ldrDen, List.foldr_cons, toPoly_mul]; rfl
    rw [e]
    refine ⟨mul_ne_zero (hgs g List.mem_cons_self).1 h1, fun h ↦ dvd_mul_of_dvd_right (h2 h) _, fun g' hg' ↦ ?_⟩
    rcases List.mem_cons.1 hg' with rfl | hg'
    · exact dvd_mul_right _ _
    · exact dvd_mul_of_dvd_right (h3 g' hg') _

end Spec

section Kt

variable {α K : Type} [Field K] [Differential K] [CharZero K] {P : RischOps α} (R : RischField K P)

/-- **`extLdr` decides logarithmic derivative relations.** -/
theorem extLdr_spec (exp : Bool) (η : α) (hW : NoNewConst (GPoly.toPoly R.M (ktW P.O exp η))) {P₁ : RischOps (GFrac α)}
    {cov : ℕ → Row α → GPoly α → List (El α) → GPoly α × List (List (El α))} : letI := ratFuncOfDeriv (GPoly.toPoly R.M (ktW P.O exp η))
    ∀ (R₁ : RischField (RatFunc K) P₁) (_ : ∀ q, R₁.M.sem q = GFrac.sem R.M q) (_ : ∀ a, IsEC (RatFunc K) a → R₁.ldrOk a)
      (Fc : GPoly (GFrac α)) [Fact (Irreducible (GPoly.toPoly R₁.M Fc))] [Fact (GPoly.toPoly R₁.M Fc).Monic] (k : ℕ)
      (_ : (GPoly.toPoly R₁.M Fc).natDegree = k + 1)
      (_ : ∀ x : AL R₁.M Fc, IsIntegral K x → ∃ c : K, x = algebraMap K[X] (AL R₁.M Fc) (C c)) (f : GPoly (GFrac α)) (ws : List (GPoly (GFrac α)))
      (_ : let T := algEl P P₁.O Fc (k + 1) (scaleDen (k + 1) P P₁.O Fc)
        let e := ldrDen P.O exp (T.toEl f :: ws.map T.toEl)
        let us := cov (k + 1) (scaleRow (k + 1) P P₁.O (scaleDen (k + 1) P P₁.O Fc) Fc) e (T.toEl f :: ws.map T.toEl)
        GPoly.toPoly R.M e ≠ 0 →
          ConstCoversOn R.M (algTheta P R₁.M Fc k R.M) k e us.1 us.2 (useSel ((algM R₁.M Fc).sem f :: ws.map (algM R₁.M Fc).sem)))
      (_ : ∀ w ∈ ws, IsEC (AL R₁.M Fc) ((algM R₁.M Fc).sem w)),
      LogDerivRelSpec ((algM R₁.M Fc).sem f) (ws.map (algM R₁.M Fc).sem)
        ((extLdr P P₁ exp cov Fc f ws).map fun r ↦ (r.1, r.2.1, (algM R₁.M Fc).sem r.2.2)) := by
  let _ := ratFuncOfDeriv (GPoly.toPoly R.M (ktW P.O exp η))
  intro R₁ hsem hEC Fc h1 h2 k hk hcl f ws hcov hws
  have hn : degOf P₁.O Fc = k + 1 := (natDegree_eq_degOf R₁.M Fc h2.out.ne_zero).symm.trans hk
  have : NzUnit K (AL R₁.M Fc) := nzUnit_field
  have := algDiffAlg R₁.M Fc
  have hc := algCurveOk R R₁.M hsem Fc hk
  have hD := algCurve_deriv R₁.M Fc fun p ↦ ratFuncOfDeriv_algebraMap (GPoly.toPoly R.M (ktW P.O exp η)) p
  set T := algEl P P₁.O Fc (k + 1) (scaleDen (k + 1) P P₁.O Fc) with hT
  have hok : ∀ g ∈ T.toEl f :: ws.map T.toEl, ElOk R.M k g := by
    simp only [List.mem_cons, List.mem_map, forall_eq_or_imp, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
    exact ⟨hc.el.to_ok f, fun w _ ↦ hc.el.to_ok w⟩
  obtain ⟨he0, heX, hed⟩ := ldrDen_spec R.M exp hok
  set e := ldrDen P.O exp (T.toEl f :: ws.map T.toEl) with he
  have : CharZero (AL R₁.M Fc) := charZero_of_injective_algebraMap (algebraMap (RatFunc K) (AL R₁.M Fc)).injective
  obtain ⟨hus0, hus⟩ := conjUnits_spec hc.lin hc.el ((hcov he0).mono fun B _ _ _ _ E _ _ _ _ u hu ↦ ldrSel_useSel _ _ B E u hu)
  have haway : ∀ g : GPoly (GFrac α), T.toEl g ∈ T.toEl f :: ws.map T.toEl →
      AwayInt (algebraMap K[X] (AL R₁.M Fc)) (toPoly R.M e) ((algM R₁.M Fc).sem g) := fun g hg ↦ by
    rw [← hc.el.to_sem g]
    exact awayInt_esem R.M hc.setup (hc.el.to_ok g) (hed _ hg)
  have hKL : ∀ c : K, algebraMap K (AL R₁.M Fc) c = algebraMap K[X] (AL R₁.M Fc) (C c) := fun c ↦ IsScalarTower.algebraMap_apply K K[X] _ c
  rw [extLdr]
  simp only [hn]
  refine algLdr_spec R₁ hEC Fc (fun a ha ↦ ?_) _ f ws hws hus0 fun n c v hv ↦ ?_
  · have h3 := isIntegral_of_const (K := K) (F := RatFunc K) hW ha (Algebra.IsIntegral.isIntegral a)
    obtain ⟨c, rfl⟩ := hcl a h3
    exact ⟨algebraMap K[X] (RatFunc K) (C c), (IsScalarTower.algebraMap_apply _ _ _ _).symm⟩
  · have hrel := hv
    obtain ⟨-, hlen, hv0, hv⟩ := hv
    rw [combo_cast_sum c _ hlen, List.length_map] at hv
    obtain ⟨N, hN, a, ha, hai, m, hm⟩ := hus n c v hrel (awayUnit_of_logDeriv _ hD he0 (fun p hp hpe ↦ normal_of_not_X R.M exp η hW p hp fun h hX ↦
      hpe ((irreducible_X.associated_of_dvd hp hX).symm.dvd.trans (heX h))) hv0 (by
        have hQ : ∀ q : ℚ, AwayInt (algebraMap K[X] (AL R₁.M Fc)) (toPoly R.M e) (q : AL R₁.M Fc) := fun q ↦ by
          have : (q : AL R₁.M Fc) = algebraMap K[X] (AL R₁.M Fc) (C (q : K)) := by rw [← hKL, map_ratCast]
          rw [this]; exact awayInt_base _ _ _
        have e1 : logDeriv v = ((n : ℚ) : AL R₁.M Fc) * (algM R₁.M Fc).sem f +
            ∑ j ∈ Finset.range ws.length, ((-c.getD j 0 : ℚ) : AL R₁.M Fc) * (ws.map (algM R₁.M Fc).sem).getD j 0 := by
          push_cast
          simp only [neg_mul, Finset.sum_neg_distrib]
          rw [hv]; ring
        rw [e1]
        refine awayInt_add _ _ (awayInt_mul _ _ (hQ _) (haway f List.mem_cons_self)) (awayInt_sum _ _ _ _ fun j hj ↦ awayInt_mul _ _ (hQ _) ?_)
        have hj := Finset.mem_range.1 hj
        rw [List.getD_eq_getElem _ _ (by simpa using hj), List.getElem_map]
        exact haway _ (List.mem_cons_of_mem _ (List.mem_map_of_mem (List.getElem_mem hj)))))
    obtain ⟨a, rfl⟩ := hcl a hai
    refine ⟨N, hN, algebraMap K[X] (RatFunc K) (C a), (map_ne_zero_iff _ (RatFunc.algebraMap_injective K)).2 fun h0 ↦ ha (by rw [h0, map_zero]), m, ?_⟩
    rw [hm, ← IsScalarTower.algebraMap_apply]
    rfl

end Kt

end VerifiedRisch.R2
