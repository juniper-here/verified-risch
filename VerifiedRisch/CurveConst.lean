import VerifiedRisch.CurveBarMap
import VerifiedRisch.IrrTransfer

/-!
# No new algebraic constants on the curve

When the curve is absolutely irreducible (`AbsIrr`), every element of the curve field
`L = AdjoinRoot (FX C0)` that is integral over `K = ℚ(θ)` lies in `K` (`intClosed`). Through
`ψbar : L → K̄(x)[y]/(F)`, such an element lands in `K̄` (algebraically closed), so its reduced
representative `Σ aᵢ(x) yⁱ` has `aᵢ = 0` for `i > 0` (`1, y, …, yⁿ⁻¹` is a basis over `K̄(x)`)
and `a₀` is a constant of `K(x)`, hence in `K`. A monic irreducible polynomial over `K` therefore
stays irreducible over `L` (`irreducible_over_L`).
-/

open Polynomial CPoly Differential

namespace VerifiedRisch

namespace CurveBar

open Nf

variable (f : CPoly ℚ) [Fact (Irreducible (toPoly f))]

lemma vx_eq : vx f = 1 := by
  simp [vx, xW, GPoly.toPoly, (nfRischField f).M.sem_one]

variable {f} in
/-- Constants of `K(x)` are `K`. -/
lemma ratFunc_const_nf (r : RatFunc (NFK.NF f)) (hr : r′ = 0) :
    ∃ c, algebraMap (NFK.NF f) (RatFunc (NFK.NF f)) c = r := by
  have h := (ratFunc_constants (F := NFK.NF f) (nf_deriv f) r).1
  have e : (inferInstance : Differential (RatFunc (NFK.NF f))) = ratFuncOfDeriv (1 : (NFK.NF f)[X])
    := by rw [← vx_eq f]; rfl
  obtain ⟨c, hc⟩ := h (by rw [← e]; exact hr)
  exact ⟨c, hc⟩

variable (C0 : Curves.CurveProb (NFC.NF f))

section Const

attribute [local instance] ρAlg

variable [Fact (Irreducible (FX f C0))] [Fact (FX f C0).Monic] [Fact (Irreducible (FbarX f C0))]
  [Fact (FbarX f C0).Monic]

omit [Fact (Irreducible (FX f C0))] [Fact (FX f C0).Monic] [Fact (Irreducible (FbarX f C0))]
  [Fact (FbarX f C0).Monic] in
lemma ebar_algebraMap_eq : algebraMap (RatFunc (NFK.NF f)) (Ebar f C0) =
    (algebraMap (RatFunc (Kbar f)) (Ebar f C0)).comp (ρ f) :=
  RingHom.ext fun r ↦ by rw [ebar_algebraMapX, RingHom.comp_apply, AdjoinRoot.algebraMap_eq]

omit [Fact (FX f C0).Monic] [Fact (FbarX f C0).Monic] in
lemma ψbar_mk (q : (RatFunc (NFK.NF f))[X]) :
    ψbar f C0 (AdjoinRoot.mk _ q) = AdjoinRoot.mk _ (q.map (ρ f)) := by
  rw [← AdjoinRoot.aeval_eq, ← Polynomial.aeval_algHom_apply, ψbar_root, ← AdjoinRoot.aeval_eq,
    aeval_def, aeval_def, eval₂_map, ebar_algebraMap_eq, AdjoinRoot.algebraMap_eq]

omit [Fact (FX f C0).Monic] [Fact (FbarX f C0).Monic] in
lemma ψbar_algebraMap (c : NFK.NF f) :
    ψbar f C0 (algebraMap (NFK.NF f) (AdjoinRoot (FX f C0)) c) =
      algebraMap (Kbar f) (Ebar f C0) (algebraMap (NFK.NF f) (Kbar f) c) := by
  rw [IsScalarTower.algebraMap_apply (NFK.NF f) (RatFunc (NFK.NF f)), AlgHom.commutes,
    ebar_algebraMapX, ratFuncMap_C, ebar_algebraMap, AdjoinRoot.algebraMap_eq]

omit [Fact (FbarX f C0).Monic] in
/-- **`K` is integrally closed in the curve field.** -/
theorem intClosed (a : AdjoinRoot (FX f C0)) (ha : IsIntegral (NFK.NF f) a) :
    ∃ c, algebraMap (NFK.NF f) (AdjoinRoot (FX f C0)) c = a := by
  -- `ψbar a` is integral over `K̄`, hence in `K̄`
  obtain ⟨p, hpm, hp⟩ := ha
  have hb : IsIntegral (Kbar f) (ψbar f C0 a) := by
    refine ⟨p.map (algebraMap (NFK.NF f) (Kbar f)), hpm.map _, ?_⟩
    rw [eval₂_map, ← IsScalarTower.algebraMap_eq]
    have : (algebraMap (NFK.NF f) (Ebar f C0)) =
        (ψbar f C0).toRingHom.comp (algebraMap (NFK.NF f) (AdjoinRoot (FX f C0))) :=
      RingHom.ext fun c ↦ by
        rw [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, ψbar_algebraMap,
          ← IsScalarTower.algebraMap_apply]
    rw [this]
    have h2 := hom_eval₂ p (algebraMap (NFK.NF f) (AdjoinRoot (FX f C0))) (ψbar f C0).toRingHom a
    rw [hp, map_zero] at h2
    exact h2.symm
  obtain ⟨κ, hκ⟩ : ∃ κ, algebraMap (Kbar f) (Ebar f C0) κ = ψbar f C0 a := by
    have h1 := IsAlgClosed.degree_eq_one_of_irreducible (Kbar f) (minpoly.irreducible hb)
    exact (minpoly.natDegree_eq_one_iff).1 (natDegree_eq_of_degree_eq_some h1)
  -- the reduced representative of `a`
  have hFm : (FX f C0).Monic := Fact.out
  have hF0 : 0 < (FX f C0).natDegree := (Fact.out : Irreducible (FX f C0)).natDegree_pos
  obtain ⟨q, rfl⟩ := AdjoinRoot.mk_surjective a
  set q' := q %ₘ FX f C0
  have hqq : AdjoinRoot.mk (FX f C0) q = AdjoinRoot.mk _ q' := by
    rw [AdjoinRoot.mk_eq_mk]
    refine ⟨q /ₘ FX f C0, ?_⟩
    rw [sub_eq_iff_eq_add, add_comm, modByMonic_add_div q (FX f C0)]
  rw [hqq] at hκ ⊢
  have hdeg : (q'.map (ρ f)).degree < (FbarX f C0).degree := by
    rw [degree_map, ← fx_map, degree_map]
    exact degree_modByMonic_lt q hFm
  -- `q'` is constant in `y`
  have hC : q'.map (ρ f) = C (algebraMap (Kbar f) (RatFunc (Kbar f)) κ) := by
    rw [ψbar_mk, ebar_algebraMap, AdjoinRoot.algebraMap_eq, ← AdjoinRoot.mk_C, eq_comm,
      AdjoinRoot.mk_eq_mk] at hκ
    refine (sub_eq_zero.1 (eq_zero_of_dvd_of_degree_lt hκ ?_))
    refine lt_of_le_of_lt (degree_sub_le _ _) (max_lt hdeg ?_)
    rw [← fx_map, degree_map, degree_eq_natDegree hFm.ne_zero]
    exact lt_of_le_of_lt degree_C_le (by exact_mod_cast hF0)
  have hinj := (ρ f).injective
  have hq' : q' = C (q'.coeff 0) := by
    ext i
    rcases i with _ | i
    · simp
    · rw [coeff_C_succ]
      apply hinj
      rw [map_zero, ← coeff_map, hC, coeff_C_succ]
  have h0 : ρ f (q'.coeff 0) = algebraMap (Kbar f) (RatFunc (Kbar f)) κ := by
    rw [← coeff_map, hC, coeff_C_zero]
  -- `a₀` is a constant, so in `K`
  obtain ⟨c, hc⟩ := ratFunc_const_nf (q'.coeff 0) (hinj (by
    have := differentialAlgebra_ratFuncOfDeriv (vb f)
    rw [ρ_deriv, h0, deriv_algebraMap, kbar_deriv, map_zero, map_zero]))
  refine ⟨c, ?_⟩
  rw [hq', AdjoinRoot.mk_C, ← hc, ← AdjoinRoot.algebraMap_eq, ← IsScalarTower.algebraMap_apply]

omit [Fact (FbarX f C0).Monic] in
/-- **A monic irreducible polynomial over `K` stays irreducible on the curve.** -/
theorem irreducible_over_L (R : (NFK.NF f)[X]) (hR : R.Monic) (hirr : Irreducible R) :
    Irreducible (R.map (algebraMap (NFK.NF f) (AdjoinRoot (FX f C0)))) :=
  irreducible_map_of_intClosed (intClosed f C0) R hR hirr

end Const

end CurveBar

end VerifiedRisch
