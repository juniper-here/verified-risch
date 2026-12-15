import VerifiedRisch.LdrPi
import VerifiedRisch.RootSum
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.AdjoinRoot

/-!
# The normalized trace at a root of a rational polynomial

For `P ∈ ℚ[X]` irreducible and `δ` any of its roots in an algebraically closed field, the normalized
trace `π(p(δ))` is the mean of `p` over the roots of `P`, which the root-sum formula turns into one
coefficient of `(p·P′) mod P` (`trPoly`, `piQf_aeval`). It does not depend on the chosen root.
-/

open Polynomial Module

namespace VerifiedRisch

/-- The normalized trace of `p(γ)`, `γ` a root of `P`, through a sum over the roots of `P`. -/
noncomputable def trPoly (P p : ℚ[X]) : ℚ :=
  ((p * derivative (P * C P.leadingCoeff⁻¹)) %ₘ (P * C P.leadingCoeff⁻¹)).coeff
    (P.natDegree - 1) / P.natDegree

lemma piQf_eq_trace' {F : Type*} [Field F] [CharZero F] [inst : Algebra ℚ F]
    [FiniteDimensional ℚ F] (x : F) : piQf x = Algebra.trace ℚ F x / finrank ℚ F := by
  obtain rfl : inst = DivisionRing.toRatAlgebra := Subsingleton.elim _ _
  exact piQf_eq_trace x

theorem piQf_aeval {P : ℚ[X]} (hP : Irreducible P) {A : Type*} [Field A] [CharZero A]
    [IsAlgClosed A] (δ : A) (hδ : aeval δ P = 0) (p : ℚ[X]) :
    piQf (aeval δ p) = trPoly P p := by
  classical
  have hP0 : P ≠ 0 := hP.ne_zero
  have : Fact (Irreducible P) := ⟨hP⟩
  set F := AdjoinRoot P
  set e := AdjoinRoot.equiv A ℚ P hP0 with he
  have hmem : δ ∈ P.aroots A := (mem_aroots.2 ⟨hP0, hδ⟩)
  have heσ : ∀ σ : F →ₐ[ℚ] A, (e σ).1 = σ (AdjoinRoot.root P) := fun σ ↦ by
    simp [he, AdjoinRoot.equiv, PowerBasis.liftEquiv']
  have hev : ∀ σ : F →ₐ[ℚ] A, σ (AdjoinRoot.mk P p) = aeval (e σ).1 p := fun σ ↦ by
    rw [heσ, ← AdjoinRoot.aeval_eq, Polynomial.aeval_algHom_apply]
  set ι := e.symm ⟨δ, hmem⟩
  have hx : ι (AdjoinRoot.mk P p) = aeval δ p := by
    rw [hev, Equiv.apply_symm_apply]
  have : FiniteDimensional ℚ F := (AdjoinRoot.powerBasis hP0).finite
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap ℚ F).injective
  have hfr : finrank ℚ F = P.natDegree := by
    rw [(AdjoinRoot.powerBasis hP0).finrank, AdjoinRoot.powerBasis_dim]
  rw [← hx, show ι (AdjoinRoot.mk P p) = ι.toRingHom (AdjoinRoot.mk P p) from rfl,
    piQf_map ι.toRingHom, piQf_eq_trace', hfr, trPoly]
  congr 1
  have hsum := trace_eq_sum_embeddings (K := ℚ) (L := F) (E := A)
    (x := AdjoinRoot.mk P p)
  have h2 : ∑ σ : F →ₐ[ℚ] A, σ (AdjoinRoot.mk P p) = ∑ r : {x // x ∈ P.aroots A}, aeval r.1 p :=
    Fintype.sum_equiv e _ (fun r ↦ aeval r.1 p) (fun σ ↦ hev σ)
  replace hsum := hsum.trans h2
  rw [← Finset.sum_subtype (P.aroots A).toFinset (fun r ↦ Multiset.mem_toFinset)
    (fun r ↦ aeval r p)] at hsum
  have hnd : (P.aroots A).Nodup := nodup_roots (hP.separable.map)
  rw [Finset.sum_eq_multiset_sum, Multiset.toFinset_val, hnd.dedup] at hsum
  have hmon : (P * C P.leadingCoeff⁻¹).Monic := monic_mul_leadingCoeff_inv hP0
  have hlc : P.leadingCoeff⁻¹ ≠ 0 := inv_ne_zero (leadingCoeff_ne_zero.2 hP0)
  have hroots : ((P * C P.leadingCoeff⁻¹).map (algebraMap ℚ A)).roots = P.aroots A := by
    rw [Polynomial.map_mul, map_C, mul_comm, roots_C_mul _ (by simpa using hlc)]
  have hdeg : (P * C P.leadingCoeff⁻¹).natDegree = P.natDegree := natDegree_mul_C hlc
  have hc : Multiset.card ((P * C P.leadingCoeff⁻¹).map (algebraMap ℚ A)).roots =
      (P * C P.leadingCoeff⁻¹).natDegree := by
    rw [← natDegree_map (f := algebraMap ℚ A)]
    exact splits_iff_card_roots.1 (IsAlgClosed.splits _)
  have hrs := sum_roots_eval_map (algebraMap ℚ A) _ p hmon hc
  rw [hroots, hdeg] at hrs
  simp only [eval_map_algebraMap] at hrs
  exact (algebraMap ℚ A).injective (hsum.trans hrs)

end VerifiedRisch
