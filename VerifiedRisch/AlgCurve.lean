import VerifiedRisch.PlaceInfCurve
import VerifiedRisch.R2CurveSpec
import VerifiedRisch.KtDeg
import VerifiedRisch.AlgLevel
import VerifiedRisch.R2RedInf
import VerifiedRisch.R2ResAlg

/-!
# `K(t)[Z]/(F)` as a curve

For a monic irreducible `F` over `K(t)` with codes `Fc`, `θ = L Z` with a common denominator `L` satisfies an equation over `K[t]`
(`scaleRow`). So `AL M₁ Fc`, `M₁` the model of `K(t)`, is a curve as the `R2` files use it: `algCurve_setup`, `algCurve_span`, `algCurve_invOk`,
`algCurve_deriv`, and `algEl` with `algEl_model` for the codes.
-/

open Polynomial Differential

set_option linter.unusedSectionVars false

namespace VerifiedRisch.R2

open GPoly Ech

section Code

variable {α : Type*} (P : RischOps α) (O : COps (GFrac α))

/-- The codes of `K(t)[Z]/(F)` as elements of the curve of `θ = L Z`, and back. -/
def algEl (Fc : GPoly (GFrac α)) (n : ℕ) (L : GPoly α) : ElCode α (GPoly (GFrac α)) where
  toEl y := toInner n P O L (GPoly.algRed O Fc y)
  ofEl z := ofInner n P O L z

end Code

section Sem

variable {α K : Type*} [Field K] [Differential K] [CharZero K] {P : RischOps α} (R : RischField K P) [Differential (RatFunc K)]
  {O : COps (GFrac α)} (M : CField (GFrac α) (RatFunc K) O) (hsem : ∀ q, M.sem q = GFrac.sem R.M q) (Fc : GPoly (GFrac α))
  [Fact (Irreducible (GPoly.toPoly M Fc))] [Fact (GPoly.toPoly M Fc).Monic] {k : ℕ} (hk : (GPoly.toPoly M Fc).natDegree = k + 1)

instance : FaithfulSMul K[X] (AL M Fc) := by
  refine (faithfulSMul_iff_algebraMap_injective _ _).2 ?_
  rw [IsScalarTower.algebraMap_eq K[X] (RatFunc K) (AL M Fc)]
  exact (algebraMap (RatFunc K) (AL M Fc)).injective.comp (RatFunc.algebraMap_injective K)

instance : FiniteDimensional (RatFunc K) (AL M Fc) :=
  (AdjoinRoot.powerBasis (Fact.out : (GPoly.toPoly M Fc).Monic).ne_zero).finite

/-- The denominator `L`. -/
local notation "LL" => scaleDen (k + 1) P O Fc

variable (k) in
/-- The generator `θ = L Z`. -/
noncomputable def algTheta : AL M Fc := algebraMap K[X] (AL M Fc) (GPoly.toPoly R.M (scaleDen (k + 1) P O Fc)) * AdjoinRoot.root _

include hk in
lemma algRoot_li : LinearIndependent (RatFunc K) fun j : Fin (k + 1) ↦ (AdjoinRoot.root (GPoly.toPoly M Fc) : AL M Fc) ^ (j : ℕ) := by
  have hne := (Fact.out : (GPoly.toPoly M Fc).Monic).ne_zero
  have h := (AdjoinRoot.powerBasis hne).basis.linearIndependent
  have hd : (AdjoinRoot.powerBasis hne).dim = k + 1 := (AdjoinRoot.powerBasis_dim hne).trans hk
  have h2 := h.comp (Fin.cast hd.symm) (Fin.cast_injective _)
  convert h2 using 1
  funext j
  simp

include hsem hk in
theorem algCurve_setup : Setup R.M (algTheta R M Fc k) k (scaleRow (k + 1) P O LL Fc) :=
  scaled_setup P R M k hsem Fact.out hk (by rw [aeval_def]; exact AdjoinRoot.eval₂_root _) (algRoot_li M Fc hk) _ rfl _ rfl

lemma algL_ne_zero : GPoly.toPoly R.M LL ≠ 0 :=
  (tp_foldl_lcm P (k + 1) R _ (fun _ ↦ toPoly_fixDen_snd_ne P R.M _)).1

include hk in
theorem algCurve_span : ⊤ ≤ Submodule.span (RatFunc K) (Set.range fun i : Fin (k + 1) ↦ algTheta R M Fc k ^ (i : ℕ)) := by
  have h := (scaled_li P (k + 1) R (algRoot_li M Fc hk) (algL_ne_zero (O := O) (k := k) R Fc)).span_eq_top_of_card_eq_finrank' (by
    rw [Fintype.card_fin, (AdjoinRoot.powerBasis (Fact.out : (GPoly.toPoly M Fc).Monic).ne_zero).finrank, AdjoinRoot.powerBasis_dim, hk])
  exact h.ge

include hsem hk in
/-- **The codes.** -/
theorem algEl_model : ElModel R.M (algM M Fc) (algTheta R M Fc k) k (algEl P O Fc (k + 1) LL) := by
  have hL := algL_ne_zero (P := P) (O := O) (k := k) R Fc
  have hsum : ∀ u : GPoly (GFrac α), u.length ≤ k + 1 ∨ (GPoly.toPoly M u).natDegree < k + 1 → (algM M Fc).sem u =
      ∑ l ∈ Finset.range (k + 1), algebraMap (RatFunc K) (AL M Fc) (M.sem (u.getD l O.zero)) *
        (AdjoinRoot.root (GPoly.toPoly M Fc) : AL M Fc) ^ l := fun u hu ↦ by
    have hd : (GPoly.toPoly M u).natDegree < k + 1 :=
      hu.elim (fun h ↦ by have := natDegree_toPoly_le M u; omega) id
    rw [algM_sem, (GPoly.toPoly M u).as_sum_range' (k + 1) hd, map_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, AdjoinRoot.mk_X, AdjoinRoot.mk_C, coeff_toPoly_sem M]
    rfl
  refine ⟨fun y ↦ ⟨(toInner_den R k _ hL _).1, ?_⟩, fun y ↦ ?_, fun a ha ↦ ?_⟩
  · exact rsem_mem_supp_of_length R _ _ (by simp [algEl, toInner])
  · rw [algTheta, algEl, esem_toInner R k _ hL, ← algM_sem_algRed, hsum _ (Or.inr (hk ▸ natDegree_algRed_lt M Fc y))]
    simp only [hsem]
  · rw [algEl, hsum _ (Or.inl (by simp [ofInner])), sum_ofInner R M hsem k _ hL _ a ha.1, algTheta]

/-- The derivation on polynomials in `t`. -/
lemma algCurve_deriv [DifferentialAlgebra (RatFunc K) (AL M Fc)] {w : K[X]}
    (hw : ∀ p : K[X], (algebraMap K[X] (RatFunc K) p)′ = algebraMap K[X] (RatFunc K) (implicitDeriv w p)) (p : K[X]) :
    (algebraMap K[X] (AL M Fc) p)′ = algebraMap K[X] (AL M Fc) (implicitDeriv w p) := by
  rw [IsScalarTower.algebraMap_apply K[X] (RatFunc K), deriv_algebraMap, hw, ← IsScalarTower.algebraMap_apply]

include hsem hk in
/-- **The residue algebra at infinity**, with the basis that `normBasis` computes. -/
theorem algCurve_res : ∃ o es, normBasis P.O (k + 1) (scaleRow (k + 1) P O LL Fc) = some (o, es) ∧
    ∃ B : ND K (RatFunc K) (AL M Fc) (k + 1),
      ResModel R.M (infRes P.O (k + 1) o es (algEl P O Fc (k + 1) LL)) (algM M Fc) B.rbarBasis ∧
      IsTable R.M (k + 1) B.rbarBasis (resTableG P.O (k + 1) (scaleRow (k + 1) P O LL Fc) o es) ∧
      ∀ l : Fin (k + 1), R.M.sem ((resOne P.O (k + 1) o es).getD l P.O.zero) = B.rbarBasis.repr 1 l := by
  have S := algCurve_setup R M hsem Fc hk
  have hsp := algCurve_span R M Fc hk
  obtain ⟨o, es, hN, hd, -, ⟨hl, hs⟩, -, hli, hnorm⟩ := normBasis_spec (RatFunc K) S hsp
  have hdet := det_ne_zero_of_li R.M hl hs hd hli
  obtain ⟨B, hb, he⟩ := exists_ND (RatFunc K) hsp hli hnorm
  exact ⟨o, es, hN, B, infRes_model (algEl_model R M hsem Fc hk) hl hs hd hdet B hb he,
    resTableG_isTable S es hl hs hd hdet B hb he, resOne_spec es hl hs hd hdet B hb he⟩

end Sem

end VerifiedRisch.R2
