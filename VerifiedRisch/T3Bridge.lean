import VerifiedRisch.R2Bridge
import VerifiedRisch.R2Table
import VerifiedRisch.T3BasisLoc

/-!
# Our integral basis in RTB's local certificate format (milestone 2, T3a)

For an order `o` that Round 2 returns (a basis `w_i = N_i(θ)/d` of the functions with no
finite pole), the numerators `rowB N_i ∈ K[x][y]` and the denominator `d` satisfy RTB's
local conditions at every finite point with a split fibre: regularity (`RegAt`) and
independence modulo `x − a` (`IndepAt`).
-/

open Polynomial IntermediateField Curves

set_option linter.unusedSectionVars false

namespace VerifiedRisch.R2

open GPoly Ech

variable {α K : Type*} [Field K] [Differential K] {O : COps α} {M : CField α K O}
variable {L : Type*} [Field L] [Algebra K[X] L] [FaithfulSMul K[X] L] [Algebra K L]
  [IsScalarTower K K[X] L] {θ : L} {k : ℕ}

variable (M k) in
/-- The numerator `Σ_l N_l Yˡ` of a row, as a bivariate polynomial. -/
noncomputable def rowB (r : Row α) : K[X][X] :=
  ∑ l ∈ Finset.range (k + 1), Polynomial.C (rsem M r l) * X ^ l

variable (fs : Row α) (S : Setup M θ k fs)

lemma Setup.evXY_rowB (r : Row α) : (S.curve fs).evXY (rowB M k r) = ev M θ (k + 1) r := by
  simp only [CurveData.evXY, rowB, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C,
    Polynomial.map_pow, Polynomial.map_X, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X,
    AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Setup.curve_x, Setup.curve_y, aeval_t, ev]

lemma Setup.coe_fnWQ_rowB (o : Ord α) (i : ℕ) :
    ((S.curve fs).fnWQ (rowB M k (o.2.getD i [])) (toPoly M o.1) : L) = wv M θ k o i := by
  rw [CurveData.coe_fnWQ, S.evXY_rowB, Setup.curve_x, aeval_t, wv_eq_inv, mul_comm]

variable [CharZero K] [CharZero L]

/-- **Round 2's basis meets RTB's local conditions** at every finite point with a split fibre:
the numerators `rowB N_i` over `d` are regular there and independent modulo `x − a`. -/
theorem Setup.regAt_indepAt (o : Ord α)
    (hO : ∀ x, x ∈ ordOf M θ k o ↔ IsIntegral K[X] x)
    (hli : LinearIndependent K[X] (fun i : Fin (k + 1) ↦ wv M θ k o i))
    (σ : (S.curve fs).LocSys) :
    CurveData.RegAt σ (fun j ↦ rowB M k (o.2.getD j [])) (toPoly M o.1) ∧
      CurveData.IndepAt σ (fun j ↦ rowB M k (o.2.getD j [])) (toPoly M o.1) := by
  let K' := AlgebraicClosure K
  have : NoZeroSMulDivisors K[X] L := ⟨fun {c x} h ↦ by
    rw [Algebra.smul_def] at h
    rcases mul_eq_zero.1 h with h | h
    · exact Or.inl ((map_eq_zero_iff _ (FaithfulSMul.algebraMap_injective K[X] L)).1 h)
    · exact Or.inr h⟩
  have hn : (S.curve fs).F.natDegree = k + 1 := curveF_natDegree fs
  have hreg : ∀ j : Fin (S.curve fs).F.natDegree,
      RegAll K' ((S.curve fs).fnWQ (rowB M k (o.2.getD j [])) (toPoly M o.1)) := fun j ↦ by
    rw [← S.isIntegral_iff_regAll fs K', S.coe_fnWQ_rowB]
    exact (hO _).1 (Submodule.subset_span ⟨⟨j, hn ▸ j.2⟩, rfl⟩)
  have hcoe : ∀ p : Fin (S.curve fs).F.natDegree → K[X],
      ((∑ j, (S.curve fs).polyF (p j) *
        (S.curve fs).fnWQ (rowB M k (o.2.getD j [])) (toPoly M o.1) :
          K⟮(S.curve fs).x⟯⟮(S.curve fs).y⟯) : L) =
        ∑ i : Fin (k + 1), p (finCongr hn.symm i) • wv M θ k o i := fun p ↦ by
    rw [IntermediateField.coe_sum]
    refine (Fintype.sum_equiv (finCongr hn.symm) _ _ fun i ↦ ?_).symm
    rw [IntermediateField.coe_mul, CurveData.coe_polyF, S.coe_fnWQ_rowB, Algebra.smul_def]
    simp only [Setup.curve_x, aeval_t]
    rfl
  refine ⟨(S.curve fs).regAt_of_regAll K' σ _ _ hreg,
    (S.curve fs).indepAt_of_span K' σ _ _ hreg (fun v hv ↦ ?_) (fun p hp ↦ ?_)⟩
  · obtain ⟨c, hc⟩ := (mem_ordOf_iff o _).1 ((hO _).2 ((S.isIntegral_iff_regAll fs K' v).2 hv))
    refine ⟨fun j ↦ c j, Subtype.ext ?_⟩
    rw [hcoe, hc, Finset.sum_range fun m ↦ c m • wv M θ k o m]
    rfl
  · have h := congrArg (fun z : K⟮(S.curve fs).x⟯⟮(S.curve fs).y⟯ ↦ (z : L)) hp
    simp only [hcoe, ZeroMemClass.coe_zero] at h
    have := Fintype.linearIndependent_iff.1 hli _ h
    funext j
    exact this (finCongr hn j)

end VerifiedRisch.R2
