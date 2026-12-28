import VerifiedRisch.R2Final
import VerifiedRisch.R2InvOk
import VerifiedRisch.R2ElDeriv
import VerifiedRisch.R2Cover

/-!
# The normalized trace on a curve, computed

For `a ∈ L = K(t)(θ)`, `elTr a` is a fraction code for `Tr(a)/[L : K(t)]` (`elTr_spec`): the trace
of the multiplication by `a` in the basis `1, θ, …, θᵏ`, from the rows `θⁱ a` that `elInv` also
uses. `elFrac` reads a fraction of `K(t)` as an element of `L`, and `elTl a = a − Tr(a)/[L : K(t)]`
(`elTl_spec`).

`HasElementaryIntegral.trace`: the trace of an elementary integrand is elementary.
-/

open Polynomial Differential

set_option linter.unusedSectionVars false

namespace VerifiedRisch.R2

open GPoly Ech

section Code

variable {α : Type*} (O : COps α) (n : ℕ) (fs : Row α)

/-- The trace of the multiplication by `r(θ)`. -/
def trRow (r : Row α) : GPoly α :=
  (List.range n).foldr (fun i s ↦ GPoly.add O (ent i (pmul O n fs (eRow O n i) r)) s) []

/-- `Tr(a)/n`, as a fraction of `K(t)`. -/
def elTr (a : El α) : GFrac α := normFrac O (trRow O n fs a.2, GPoly.smul O (O.natCast n) a.1)

/-- A fraction of `K(t)`, as an element of `L`. -/
def elFrac (q : GFrac α) : El α :=
  if GPoly.isZero O q.2 then elPoly O n [] else (q.2, (elPoly O n q.1).2)

/-- `a − Tr(a)/n`. -/
def elTl (a : El α) : El α := elAdd O a (elNeg O (elFrac O n (elTr O n fs a)))

end Code

section Spec

variable {α K : Type*} [Field K] [Differential K] [CharZero K] {O : COps α} (M : CField α K O)
  {L : Type*} [Field L] [Algebra K[X] L] [FaithfulSMul K[X] L] {θ : L} {k : ℕ} {fs : Row α}

lemma toPoly_foldr_add {ι : Type*} (l : List ι) (f : ι → GPoly α) :
    toPoly M (l.foldr (fun i s ↦ GPoly.add O (f i) s) []) = (l.map fun i ↦ toPoly M (f i)).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih]

variable [Algebra (RatFunc K) L] [IsScalarTower K[X] (RatFunc K) L]

/-- `elFrac` keeps the value. -/
theorem elFrac_spec (q : GFrac α) :
    ElOk M k (elFrac O (k + 1) q) ∧
      esem M θ k (elFrac O (k + 1) q) = algebraMap (RatFunc K) L (GFrac.sem M q) := by
  have : NzUnit K L := nzUnit_field
  unfold elFrac
  split_ifs with h
  · rw [GPoly.isZero_iff M] at h
    obtain ⟨h1, h2⟩ := elPoly_spec M θ k (O := O) []
    exact ⟨h1, by rw [h2, GFrac.sem, h]; simp⟩
  · rw [GPoly.isZero_iff M] at h
    obtain ⟨h1, h2⟩ := elPoly_spec M θ k (O := O) q.1
    refine ⟨⟨h, h1.2⟩, ?_⟩
    rw [esem_eq_div] at h2 ⊢
    have h3 : toPoly M (elPoly O (k + 1) q.1).1 = 1 := by simp [elPoly, M.sem_one]
    rw [h3, map_one, div_one] at h2
    rw [h2, GFrac.sem, map_div₀, ← IsScalarTower.algebraMap_apply,
      ← IsScalarTower.algebraMap_apply]

variable (S : Setup M θ k fs)
  (hsp : ⊤ ≤ Submodule.span (RatFunc K) (Set.range fun i : Fin (k + 1) ↦ θ ^ (i : ℕ)))
include S hsp

lemma finrank_curve : Module.finrank (RatFunc K) L = k + 1 := by
  have : NzUnit K L := nzUnit_field
  rw [Module.finrank_eq_card_basis (fbasis (RatFunc K) S hsp), Fintype.card_fin]

/-- **The normalized trace, computed.** -/
theorem elTr_spec (a : El α) (ha : ElOk M k a) :
    GFrac.sem M (elTr O (k + 1) fs a) =
      (Module.finrank (RatFunc K) L : RatFunc K)⁻¹ *
        Algebra.trace (RatFunc K) L (esem M θ k a) := by
  classical
  have : NzUnit K L := nzUnit_field
  set b := fbasis (RatFunc K) S hsp with hb
  have hbi : ∀ i, b i = θ ^ (i : ℕ) := fun i ↦ by simp [hb, fbasis]
  have hd : algebraMap K[X] (RatFunc K) (toPoly M a.1) ≠ 0 := RatFunc.algebraMap_ne_zero ha.1
  -- the rows `θⁱ a`
  have hrow : ∀ i : Fin (k + 1), b.repr (esem M θ k a * b i) i =
      algebraMap K[X] (RatFunc K) (rsem M (pmul O (k + 1) fs (eRow O (k + 1) i) a.2) i) /
        algebraMap K[X] (RatFunc K) (toPoly M a.1) := fun i ↦ by
    obtain ⟨-, h2⟩ := mulRows_spec M S a.2 ha.2 i i.2
    rw [getD_map_range _ _ _ i.2] at h2
    set r := pmul O (k + 1) fs (eRow O (k + 1) i) a.2 with hr
    have h3 : esem M θ k a * b i = ∑ j : Fin (k + 1), (algebraMap K[X] (RatFunc K) (rsem M r j) /
        algebraMap K[X] (RatFunc K) (toPoly M a.1)) • b j := by
      rw [hbi, esem_eq_div, div_mul_eq_mul_div, mul_comm _ (θ ^ (i : ℕ)), ← h2, ev,
        Finset.sum_div, ← Fin.sum_univ_eq_sum_range
          (fun j ↦ algebraMap K[X] L (rsem M r j) * θ ^ j / algebraMap K[X] L (toPoly M a.1))]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hbi, Algebra.smul_def, map_div₀, ← IsScalarTower.algebraMap_apply,
        ← IsScalarTower.algebraMap_apply]
      ring
    rw [h3, b.repr_sum_self]
  have htr : Algebra.trace (RatFunc K) L (esem M θ k a) =
      algebraMap K[X] (RatFunc K) (toPoly M (trRow O (k + 1) fs a.2)) /
        algebraMap K[X] (RatFunc K) (toPoly M a.1) := by
    rw [Algebra.trace_eq_matrix_trace b, Matrix.trace, trRow, toPoly_foldr_add, map_list_sum,
      List.map_map]
    have h4 : ∀ i : Fin (k + 1), (Algebra.leftMulMatrix b (esem M θ k a)).diag i =
        algebraMap K[X] (RatFunc K) (rsem M (pmul O (k + 1) fs (eRow O (k + 1) i) a.2) i) /
          algebraMap K[X] (RatFunc K) (toPoly M a.1) := fun i ↦ by
      rw [Matrix.diag_apply, Algebra.leftMulMatrix_eq_repr_mul, hrow i]
    rw [Finset.sum_congr rfl fun i _ ↦ h4 i, ← Finset.sum_div]
    congr 1
    rw [Fin.sum_univ_eq_sum_range (fun i ↦ algebraMap K[X] (RatFunc K)
      (rsem M (pmul O (k + 1) fs (eRow O (k + 1) i) a.2) i))]
    rfl
  rw [elTr, CField.sem_normFrac, GFrac.sem, htr, finrank_curve M S hsp, toPoly_smul,
    M.sem_natCast, map_mul, map_natCast, map_natCast]
  field_simp

/-- **`elTl` subtracts the normalized trace.** -/
theorem elTl_spec (a : El α) (ha : ElOk M k a) :
    ElOk M k (elTl O (k + 1) fs a) ∧
      esem M θ k (elTl O (k + 1) fs a) = traceless (RatFunc K) (esem M θ k a) := by
  have : NzUnit K L := nzUnit_field
  obtain ⟨f1, f2⟩ := elFrac_spec M (θ := θ) (k := k) (elTr O (k + 1) fs a)
  obtain ⟨n1, n2⟩ := elNeg_spec M θ k _ f1
  obtain ⟨h1, h2⟩ := elAdd_spec M θ k _ _ ha n1
  exact ⟨h1, by rw [elTl, h2, n2, f2, elTr_spec M S hsp a ha, traceless, sub_eq_add_neg]⟩

end Spec

/-- **The trace of an elementary integrand is elementary.** -/
theorem hasElementaryIntegral_trace {F L : Type} [Field F] [Differential F] [CharZero F] [Field L]
    [Differential L] [Algebra F L] [DifferentialAlgebra F L] [FiniteDimensional F L] {f : L}
    (h : HasElementaryIntegral f) : HasElementaryIntegral (Algebra.trace F L f) := by
  classical
  have _ : CharZero L := charZero_of_injective_algebraMap (algebraMap F L).injective
  refine HasElementaryIntegral.of_isAlgebraic (K := AlgebraicClosure F) inferInstance ?_
  rw [trace_eq_sum_embeddings (AlgebraicClosure F)]
  refine HasElementaryIntegral.sum _ _ fun σ _ ↦ ?_
  let _ : Algebra L (AlgebraicClosure F) := σ.toRingHom.toAlgebra
  have _ : DifferentialAlgebra L (AlgebraicClosure F) := ⟨fun z ↦ (algHom_deriv_emb σ z).symm⟩
  exact h.over_ext (AlgebraicClosure F)

end VerifiedRisch.R2
