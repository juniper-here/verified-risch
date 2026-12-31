import VerifiedRisch.PlaceSolve
import VerifiedRisch.AlgLevel

/-!
# Extensions `K[y]/(F)` and `K(t)[Z]/(F)` as spaces over `K`

`algLin` and `ktLin` give the linear conditions over `K` for a combination to vanish: reduce modulo `F`, expand in powers of the generator,
and for `K(t)` clear denominators and expand in powers of `t`.
-/

open Polynomial Differential

namespace VerifiedRisch

variable {α : Type*}

/-- `K[y]/(F)` over `K`. -/
abbrev algLin (O : COps α) (Fc : GPoly α) : LinOps α (GPoly α) where
  Q := O.algExt Fc
  emb a := [a]
  rows ys := expandRows O ys.length (ys.map (GPoly.algRed O Fc))

/-- `K(t)[Z]/(F)` over `K`; `O₁` are the operations of `K(t)`. -/
abbrev ktLin (O : COps α) (O₁ : COps (GFrac α)) (Fc : GPoly (GFrac α)) : LinOps α (GPoly (GFrac α)) where
  Q := O₁.algExt Fc
  emb a := [liftC O a]
  rows ys := (expandRows O₁ ys.length (ys.map (GPoly.algRed O₁ Fc))).flatMap fun ρ ↦
    expandRows O ys.length (comDen O (ρ.map (normFrac O))).2

variable {O : COps α} {K : Type*} [Field K] [Differential K] [CharZero K] (M : CField α K O)

lemma algLin_model (Fc : GPoly α) [Fact (Irreducible (GPoly.toPoly M Fc))] [Fact (GPoly.toPoly M Fc).Monic] :
    LinModel M (algLin O Fc) (algM M Fc) where
  emb a := by
    change AdjoinRoot.mk _ (GPoly.toPoly M [a]) = _
    simp
  rows ys x := by
    have h := algRow_iff M Fc ys ys.length x
    rw [← expandRows_iff M] at h
    refine Iff.trans (iff_of_eq (congrArg (· = 0) (Finset.sum_congr rfl fun j _ ↦ ?_))) h
    rw [Algebra.smul_def, mul_comm]
    rfl

variable [Differential (RatFunc K)] {O₁ : COps (GFrac α)} (M₁ : CField (GFrac α) (RatFunc K) O₁)
  (hsem : ∀ q, M₁.sem q = GFrac.sem M q)

include hsem in
lemma ktLin_model (Fc : GPoly (GFrac α)) [Fact (Irreducible (GPoly.toPoly M₁ Fc))] [Fact (GPoly.toPoly M₁ Fc).Monic] :
    LinModel M (ktLin O O₁ Fc) (algM M₁ Fc) where
  emb a := by
    change AdjoinRoot.mk _ (GPoly.toPoly M₁ [liftC O a]) = _
    rw [GPoly.toPoly_cons, GPoly.toPoly_nil, mul_zero, add_zero, AdjoinRoot.mk_C, hsem, sem_liftC]
    exact (IsScalarTower.algebraMap_apply K (RatFunc K) (AL M₁ Fc) _).symm
  rows ys x := by
    have h := algRow_iff M₁ Fc ys ys.length fun j ↦ algebraMap K (RatFunc K) (x j)
    rw [← expandRows_iff M₁] at h
    have key : ∀ row : List (GFrac α), (∑ j ∈ Finset.range ys.length, M₁.sem (row.getD j O₁.zero) * algebraMap K (RatFunc K) (x j) = 0) ↔
        ∀ ρ ∈ expandRows O ys.length (comDen O (row.map (normFrac O))).2, rapp M ys.length ρ x = 0 := fun row ↦ by
      have e1 : ∀ j, M₁.sem (row.getD j O₁.zero) = (row.map (GFrac.sem M)).getD j 0 := fun j ↦ by
        rw [← getD_map_sem M₁ row j, List.map_congr_left fun q _ ↦ hsem q]
      simp only [e1]
      rw [row_iff M row ys.length x, ← expandRows_iff M]
      rfl
    have hl : ∑ j ∈ Finset.range ys.length, x j • (algM M₁ Fc).sem (ys.getD j []) =
        ∑ j ∈ Finset.range ys.length, (algM M₁ Fc).sem (ys.getD j []) * algebraMap (RatFunc K) (AL M₁ Fc) (algebraMap K (RatFunc K) (x j)) :=
      Finset.sum_congr rfl fun j _ ↦ by rw [Algebra.smul_def, mul_comm, IsScalarTower.algebraMap_apply K (RatFunc K)]
    change ∑ j ∈ Finset.range ys.length, x j • (algM M₁ Fc).sem (ys.getD j []) = 0 ↔ _
    rw [hl, h]
    simp only [List.mem_flatMap, forall_exists_index, and_imp]
    exact ⟨fun h ρ row hrow hρ ↦ (key row).1 (h row hrow) ρ hρ, fun h row hrow ↦ (key row).2 fun ρ hρ ↦ h ρ row hrow hρ⟩

end VerifiedRisch
