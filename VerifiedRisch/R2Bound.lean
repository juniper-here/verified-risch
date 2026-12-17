import VerifiedRisch.R2Final
import VerifiedRisch.R2RedDiscr

/-!
# Round 2 halts within an explicit fuel (milestone 2, step 4)

Each order `Ō` met by Round 2 has a discriminant `disc Ō` over `K[t]`. When `Ō ⊊ Ō'`, the
change of basis `P` has `disc Ō = (det P)² disc Ō'` with `det P` not a unit, so the degree
of the discriminant drops (`mu_lt`). Round 2 starts at `deg D`, so `deg D + 1` steps are
enough (`loop_bound`), and `intBasisT`, which runs with the length of `D` as fuel, always returns
the integral closure (`intBasisT_spec`).
-/

open Polynomial

set_option linter.unusedSectionVars false

namespace VerifiedRisch.R2

open GPoly Ech Round2

variable {α K : Type*} [Field K] [Differential K] [CharZero K] {O : COps α} {M : CField α K O}
variable {L : Type*} [CommRing L] [IsReduced L] [Algebra K[X] L] [NzUnit K L] {θ : L} {k : ℕ}
variable (F : Type*) [Field F] [Algebra K[X] F] [IsFractionRing K[X] F] [Algebra F L]
  [IsScalarTower K[X] F L]
variable {fs : Row α} (S : Setup M θ k fs)
  (hsp : ⊤ ≤ Submodule.span F (Set.range fun i : Fin (k + 1) ↦ θ ^ (i : ℕ)))

/-- The degree of the discriminant of an order. -/
noncomputable def mu {o : Ord α} {Ob : Subalgebra K[X] L} (I : Inv M θ k o Ob) : ℕ :=
  (Algebra.discr K[X] (obasis S I.good Ob I.span)).natDegree

/-- An order of Round 2 has its basis as an `F`-basis of `L`. -/
noncomputable def fbasisOf {o : Ord α} {Ob : Subalgebra K[X] L} (I : Inv M θ k o Ob) :
    Module.Basis (Fin (k + 1)) F L := by
  refine Module.Basis.mk (v := fun i ↦ (obasis S I.good Ob I.span i : L))
    ((LinearIndependent.iff_fractionRing K[X] F).1 ?_) (hsp.trans (Submodule.span_le.2 ?_))
  · exact (obasis S I.good Ob I.span).linearIndependent.map' Ob.val.toLinearMap
      (LinearMap.ker_eq_bot.2 Subtype.val_injective)
  · rintro _ ⟨i, rfl⟩
    have hi : θ ^ (i : ℕ) ∈ Ob := Ob.pow_mem I.hθ _
    have := congrArg Subtype.val ((obasis S I.good Ob I.span).sum_repr ⟨_, hi⟩)
    simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul] at this
    show θ ^ (i : ℕ) ∈ _
    rw [← this]
    refine Submodule.sum_mem _ fun j _ ↦ ?_
    rw [← algebraMap_smul F]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

lemma fbasisOf_apply {o : Ord α} {Ob : Subalgebra K[X] L} (I : Inv M θ k o Ob) (i : Fin (k + 1)) :
    fbasisOf F S hsp I i = (obasis S I.good Ob I.span i : L) := by
  simp [fbasisOf]

variable [Algebra.IsSeparable F L]

include hsp in
lemma discr_ne_zero {o : Ord α} {Ob : Subalgebra K[X] L} (I : Inv M θ k o Ob) :
    Algebra.discr K[X] (obasis S I.good Ob I.span) ≠ 0 := by
  have := Module.Finite.of_basis (fbasis F S hsp)
  have := IsArtinianRing.of_finite F L
  have : CharZero F := charZero_of_injective_algebraMap (IsFractionRing.injective K[X] F)
  intro h0
  apply discr_ne_zero_red (fbasisOf F S hsp I)
  rw [discr_coe _ _ (fbasisOf_apply F S hsp I), h0, map_zero]

include hsp in
/-- **The discriminant's degree drops** along a strict inclusion of orders. -/
theorem mu_lt {o o' : Ord α} {Ob Ob' : Subalgebra K[X] L} (I : Inv M θ k o Ob)
    (I' : Inv M θ k o' Ob') (hlt : Ob < Ob') : mu S I' < mu S I := by
  set b := obasis S I.good Ob I.span
  set b' := obasis S I'.good Ob' I'.span
  let P : Matrix (Fin (k + 1)) (Fin (k + 1)) K[X] := fun i j ↦ b'.repr ⟨b i, hlt.le (b i).2⟩ j
  have hb : ∀ i, (b i : L) = ∑ j, P i j • (b' j : L) := fun i ↦ by
    have := congrArg Subtype.val (b'.sum_repr ⟨b i, hlt.le (b i).2⟩)
    simpa only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul] using this.symm
  -- `disc Ō = (det P)² disc Ō'`
  have hd : Algebra.discr K[X] b = P.det ^ 2 * Algebra.discr K[X] b' := by
    apply IsFractionRing.injective K[X] F
    rw [map_mul, map_pow, ← discr_coe b (fbasisOf F S hsp I) (fbasisOf_apply F S hsp I),
      ← discr_coe b' (fbasisOf F S hsp I') (fbasisOf_apply F S hsp I'), RingHom.map_det,
      ← Algebra.discr_of_matrix_mulVec]
    congr 1
    funext i
    simp only [fbasisOf_apply, Matrix.mulVec, dotProduct, RingHom.mapMatrix_apply,
      Matrix.map_apply]
    change (b i : L) = _
    rw [hb i]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Algebra.smul_def, ← IsScalarTower.algebraMap_apply]
  -- `det P` is not a unit, or `Ō' ≤ Ō`
  have hP : ¬ IsUnit P.det := by
    intro hu
    apply hlt.not_ge
    intro x hx
    have hx' := congrArg Subtype.val (b'.sum_repr ⟨x, hx⟩)
    simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul] at hx'
    rw [← hx']
    refine Subalgebra.sum_mem _ fun j _ ↦ Subalgebra.smul_mem _ ?_ _
    have : (b' j : L) = ∑ i, P⁻¹ j i • (b i : L) := by
      simp only [hb, Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      simp only [← Finset.sum_smul, ← Matrix.mul_apply, Matrix.nonsing_inv_mul P hu,
        Matrix.one_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ,
        ite_true]
    rw [this]
    exact Subalgebra.sum_mem _ fun i _ ↦ Subalgebra.smul_mem _ (b i).2 _
  have h0 : Algebra.discr K[X] b ≠ 0 := discr_ne_zero F S hsp I
  have h0' : Algebra.discr K[X] b' ≠ 0 := discr_ne_zero F S hsp I'
  have hdet : P.det ≠ 0 := fun h ↦ h0 (by rw [hd, h, zero_pow two_ne_zero, zero_mul])
  have hdeg : 0 < P.det.natDegree := by
    rw [Nat.pos_iff_ne_zero]
    intro h
    exact hP (isUnit_iff_degree_eq_zero.2 (by rw [degree_eq_natDegree hdet, h]; rfl))
  show (Algebra.discr K[X] b').natDegree < (Algebra.discr K[X] b).natDegree
  rw [hd, natDegree_mul (pow_ne_zero _ hdet) h0', natDegree_pow]
  omega

section Loop

variable (p : K[X]) [IsReduced (K[X] ⧸ Ideal.span {p})] [Algebra ℚ (K[X] ⧸ Ideal.span {p})]
  (hp : p ≠ 0) (pc : GPoly α) (hpc : toPoly M pc = p)
include S hsp hp hpc

/-- **Fuel above the discriminant's degree is enough.** -/
theorem loop_bound (fuel : ℕ) {o : Ord α} {Ob : Subalgebra K[X] L} (I : Inv M θ k o Ob)
    (hf : mu S I < fuel) : ∃ o', loop O (k + 1) fs pc fuel o = some o' := by
  induction fuel generalizing o Ob with
  | zero => omega
  | succ fuel ih =>
    rw [loop]
    cases hs : step O (k + 1) fs pc o with
    | none => exact ⟨o, rfl⟩
    | some o₁ =>
      obtain ⟨I₁, hlt⟩ := inv_step S p hp pc hpc I hs
      have := mu_lt F S hsp I I₁ hlt
      exact ih I₁ (by omega)

end Loop

include S hsp in
/-- **Round 2, total**: `intBasisT` always returns, and what it returns is a good order whose
span is exactly the integral closure of `K[t]` in `L`. -/
theorem intBasisT_spec : ∃ o, intBasisT O (k + 1) fs = some o ∧
    Good M k o ∧ ∀ x, x ∈ ordOf M θ k o ↔ IsIntegral K[X] x := by
  have hD := disc_ne_zero F S hsp
  obtain ⟨hp0, hsq, -⟩ := sqf_spec M _ hD
  have := isReduced_quot hsq
  have hlen : mu S (inv_ord0 S) < (disc O (k + 1) fs).length := by
    have h1 : mu S (inv_ord0 S) = (toPoly M (disc O (k + 1) fs)).natDegree := by
      rw [disc_eq S]; rfl
    rw [h1, ← Nat.cast_lt (α := WithBot ℕ), ← degree_eq_natDegree hD]
    exact degree_toPoly_lt M _
  obtain ⟨o, ho⟩ := loop_bound F S hsp _ hp0 (discRad O (k + 1) fs) rfl _ (inv_ord0 S) hlen
  exact ⟨o, ho, intBasis_spec F S hsp ho⟩

end VerifiedRisch.R2
