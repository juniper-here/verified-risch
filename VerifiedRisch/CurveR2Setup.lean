import VerifiedRisch.CurveLevel
import VerifiedRisch.R2AnsNorm

/-!
# Milestone 1's curve field as an R2 `Setup`

The curve field `L = ℚ(θ)(x)[y]/(F)` of milestone 1 (`LC`), seen through milestone 2's
representation: `L` is an algebra over `ℚ(θ)[x]` with `θ = y` a root of
`F = yⁿ + Σ fⱼ yʲ` (`fsRow`), so `lc_setup` makes it a `Setup`. Also: `L / ℚ(θ)(x)` is finite
and separable, `p′ = ∂p/∂x` on `ℚ(θ)[x]` (`lc_hD`), the constants are `ℚ(θ)` (`lc_hK`) and the
powers of `θ` span `L` (`lc_powers`). These are the hypotheses of `prdeNB_spec`.
-/

open Polynomial CPoly Differential

set_option linter.unusedSectionVars false

namespace VerifiedRisch
namespace CurveBar
open Nf R2 Ech

variable {f : CPoly ℚ} [Fact (Irreducible (toPoly f))] {C0 : Curves.CurveProb (NFC.NF f)}
variable [Fact (Irreducible (FX f C0))] [Fact (FX f C0).Monic]

instance : DifferentialAlgebra (NFK.NF f) (LC f C0) :=
  ⟨fun c ↦ by rw [nfL_deriv, nf_deriv, map_zero]⟩

instance : FaithfulSMul (NFK.NF f)[X] (LC f C0) :=
  (faithfulSMul_iff_algebraMap_injective _ _).2 <| by
    rw [IsScalarTower.algebraMap_eq (NFK.NF f)[X] (RatFunc (NFK.NF f)) (LC f C0)]
    exact (algebraMap (RatFunc (NFK.NF f)) (LC f C0)).injective.comp
      (IsFractionRing.injective _ _)

instance : Module.Finite (RatFunc (NFK.NF f)) (LC f C0) :=
  (AdjoinRoot.powerBasis (Fact.out : Irreducible (FX f C0)).ne_zero).finite

lemma implicitDeriv_one_of_const {K : Type*} [Field K] [Differential K] (hC : ∀ c : K, c′ = 0)
    (p : K[X]) : implicitDeriv (1 : K[X]) p = derivative p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, hp, hq]
  | monomial n c =>
    rw [← C_mul_X_pow_eq_monomial, Derivation.leibniz, Derivation.leibniz_pow, implicitDeriv_C,
      implicitDeriv_X, hC, C_0, smul_zero, add_zero, derivative_C_mul_X_pow]
    simp [smul_eq_mul]; ring

lemma lc_hD (p : (NFK.NF f)[X]) : (algebraMap (NFK.NF f)[X] (LC f C0) p)′ =
    algebraMap (NFK.NF f)[X] (LC f C0) (derivative p) := by
  rw [IsScalarTower.algebraMap_apply (NFK.NF f)[X] (RatFunc (NFK.NF f)) (LC f C0),
    IsScalarTower.algebraMap_apply (NFK.NF f)[X] (RatFunc (NFK.NF f)) (LC f C0), deriv_algebraMap]
  congr 1
  rw [ratFuncOfDeriv_algebraMap, vx_eq, implicitDeriv_one_of_const (nf_deriv f)]

lemma lc_hK [Fact (Irreducible (FbarX f C0))] [Fact (FbarX f C0).Monic] (y : LC f C0)
    (hy : y′ = 0) :
    ∃ c : NFK.NF f, y = algebraMap (NFK.NF f) (LC f C0) c := by
  obtain ⟨r, rfl⟩ := curve_hconst f C0 y hy
  rw [deriv_algebraMap] at hy
  replace hy := (map_eq_zero_iff _ (algebraMap (RatFunc (NFK.NF f)) (LC f C0)).injective).1 hy
  obtain ⟨c, rfl⟩ := ratFunc_const_nf r hy
  exact ⟨c, (IsScalarTower.algebraMap_apply _ _ _ c).symm⟩

/-- The curve's equation as a row over `ℚ(θ)[x]`: the coefficients of `F` below the leading one. -/
def fsRow (C0 : Curves.CurveProb (NFC.NF f)) : Row (NFK.NF f) :=
  (C0.Fc.take C0.n).map (·.map (nfcToNfk f))

lemma rsem_fsRow (j : ℕ) :
    rsem (nfRischField f).M (fsRow C0) j =
      if j < C0.n then (CPoly.toPoly (C0.Fc.getD j [])).map (nfConv f).symm.toRingHom else 0 := by
  simp only [rsem, ent, fsRow]
  split_ifs with hj
  · rcases lt_or_ge j C0.Fc.length with hl | hl
    · rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_map, List.getElem_take,
        List.getD_eq_getElem _ _ hl, toPoly_nfM, toPoly_map_nfc]
    · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ hl]; simp
  · rw [List.getD_eq_default _ _ (by simp; omega)]; rfl

lemma fx_coeff (j : ℕ) : (FX f C0).coeff j =
    algebraMap (NFK.NF f)[X] (RatFunc (NFK.NF f))
      ((CPoly.toPoly (C0.Fc.getD j [])).map (nfConv f).symm.toRingHom) := by
  rw [FX, coeff_map, Sup.coeff_toB]; rfl

lemma fx_natDegree (hS : C0.shapeOK = true) : (FX f C0).natDegree = C0.n := by
  have h := (CurveNF.shapeFacts C0 hS).2.1.2.1
  rw [FX, natDegree_map_eq_of_injective, h]
  exact (IsFractionRing.injective _ _).comp
    (Polynomial.map_injective (nfConv f).symm.toRingHom (nfConv f).symm.injective)

/-- `θ`: the root of the curve's equation. -/
noncomputable abbrev θL : LC f C0 := AdjoinRoot.root (FX f C0)

variable (hS : C0.shapeOK = true)
include hS

lemma fx_coeff_L (j : ℕ) (hj : j < C0.n - 1 + 1) :
    algebraMap (RatFunc (NFK.NF f)) (LC f C0) ((FX f C0).coeff j) =
      algebraMap (NFK.NF f)[X] (LC f C0) (rsem (nfRischField f).M (fsRow C0) j) := by
  have hn := (CurveNF.shapeFacts C0 hS).1
  rw [fx_coeff, rsem_fsRow, if_pos (by omega),
    ← IsScalarTower.algebraMap_apply (NFK.NF f)[X] (RatFunc (NFK.NF f)) (LC f C0)]

/-- The powers `θʲ`, `j < n`, are a basis of `L` over `ℚ(θ)(x)`. -/
lemma lc_powers : LinearIndependent (RatFunc (NFK.NF f))
      (fun j : Fin (C0.n - 1 + 1) ↦ (θL (C0 := C0)) ^ (j : ℕ)) ∧
    ⊤ ≤ Submodule.span (RatFunc (NFK.NF f))
      (Set.range fun j : Fin (C0.n - 1 + 1) ↦ (θL (C0 := C0)) ^ (j : ℕ)) := by
  have hn := (CurveNF.shapeFacts C0 hS).1
  set pb := AdjoinRoot.powerBasis (Fact.out : Irreducible (FX f C0)).ne_zero
  have hd : pb.dim = C0.n - 1 + 1 := by
    simp only [pb, AdjoinRoot.powerBasis_dim, fx_natDegree hS]; omega
  set e : Fin (C0.n - 1 + 1) ≃ Fin pb.dim := finCongr hd.symm
  have hb : (fun j : Fin (C0.n - 1 + 1) ↦ (θL (C0 := C0)) ^ (j : ℕ)) = pb.basis ∘ e := by
    funext j; rw [Function.comp_apply, pb.basis_eq_pow]; rfl
  rw [hb]
  refine ⟨pb.basis.linearIndependent.comp e e.injective, ?_⟩
  rw [e.surjective.range_comp, pb.basis.span_eq]

/-- **The curve field is an R2 `Setup`.** -/
theorem lc_setup : Setup (nfRischField f).M (θL (C0 := C0)) (C0.n - 1) (fsRow C0) where
  hfs j hj := by rw [rsem_fsRow, if_neg (by have := (CurveNF.shapeFacts C0 hS).1; omega)]
  hθ := by
    have hn := (CurveNF.shapeFacts C0 hS).1
    have h0 := congrArg (aeval (θL (C0 := C0))) (Fact.out : (FX f C0).Monic).as_sum
    rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self, map_add, map_pow, aeval_X, map_sum,
      fx_natDegree hS, show C0.n = C0.n - 1 + 1 by omega] at h0
    rw [eq_neg_iff_add_eq_zero, h0]
    congr 1
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [map_mul, aeval_C, map_pow, aeval_X, fx_coeff_L hS j (Finset.mem_range.1 hj)]
  hli := (lc_powers hS).1.restrict_scalars' (R := (NFK.NF f)[X])

end CurveBar
end VerifiedRisch
