import Mathlib.FieldTheory.Differential.Basic
import Mathlib.FieldTheory.SplittingField.Construction
import VerifiedRisch.RootSum
import VerifiedRisch.DiffMaps
import VerifiedRisch.LdrBasic

/-!
# Summing an identity over the conjugates of an adjoined root

Let `R` be monic irreducible of degree `d` over a differential field `L` of characteristic zero,
and `LR = L[z]/(R)`. An identity `F = v′ + Σⱼ cⱼ uⱼ′/uⱼ` in `LR` with `F ∈ L` gives, in any
differential extension `E` of `L` in which `R` splits,
`F = g′ + Σⱼ Σ_δ (cⱼ(δ)/d) · uⱼ(δ)′/uⱼ(δ)`, where `δ` runs over the roots of `R` in `E` and
`g = coeff_{d−1}((h·R′) mod R)/d ∈ L` for `v = h(z)` (`conj_sum`). Each root `δ` gives a
differential `L`-embedding `σ δ : LR → E`, `z ↦ δ` (`σ_deriv`), and the sum of `σ δ v` over the
roots is `d·g` (`sum_roots_eval_map`), so no trace is needed.
-/

open Polynomial Differential

namespace VerifiedRisch

namespace ConjSum

variable {L : Type*} [Field L] [Differential L] [CharZero L]
variable (R : L[X]) [hRi : Fact (Irreducible R)] [hRm : Fact R.Monic]
variable {E : Type*} [Field E] [Differential E] [Algebra L E] [DifferentialAlgebra L E]

/-- **The embedding `z ↦ δ`** of `L[z]/(R)` at a root `δ` of `R` in `E`. -/
noncomputable def σ (δ : E) (hδ : δ ∈ (R.map (algebraMap L E)).roots) : AdjoinRoot R →ₐ[L] E :=
  AdjoinRoot.liftAlgHom R (Algebra.ofId L E) δ (by
    have h0 : aeval δ R = 0 := by
      rw [aeval_def, ← eval_map]
      exact (mem_roots (map_ne_zero hRi.out.ne_zero)).1 hδ
    rw [← h0, aeval_def]; rfl)

omit [CharZero L] [Differential L] [Differential E] [DifferentialAlgebra L E] hRm in
lemma σ_mk (δ : E) hδ (h : L[X]) : σ R δ hδ (AdjoinRoot.mk R h) = (h.map (algebraMap L E)).eval δ := by
  rw [σ, ← AdjoinRoot.aeval_eq, ← aeval_algHom_apply, AdjoinRoot.liftAlgHom_root, eval_map,
    ← aeval_def]

omit [Differential L] [Differential E] [DifferentialAlgebra L E] in
lemma root_separable : IsSeparable L (AdjoinRoot.root R) := by
  change (minpoly _ _).Separable
  rw [AdjoinRoot.minpoly_root hRi.out.ne_zero, hRm.out.leadingCoeff, inv_one, map_one, mul_one]
  exact hRi.out.separable

/-- **`σ δ` commutes with the derivations.** -/
lemma σ_deriv (δ : E) hδ (a : AdjoinRoot R) : σ R δ hδ a′ = (σ R δ hδ a)′ := by
  refine algHom_deriv_of_aeval _ (σ R δ hδ).toRingHom.injective _ (root_separable R) a ?_
  obtain ⟨Q, rfl⟩ := AdjoinRoot.mk_surjective a
  exact ⟨Q, (AdjoinRoot.aeval_eq Q).symm⟩

/-- The exact part: `coeff_{d−1}((h·R′) mod R)/d`, the mean of `h` over the roots of `R`. -/
noncomputable def mean (h : L[X]) : L :=
  ((h * derivative R) %ₘ R).coeff (R.natDegree - 1) / R.natDegree

/-- **The identity in `LR`, at one root `δ`.** -/
lemma at_root {ι : Type*} [Fintype ι] (F : L) (h : L[X]) (cp up : ι → L[X])
    (hid : algebraMap L (AdjoinRoot R) F = (AdjoinRoot.mk R h)′ +
      ∑ j, AdjoinRoot.mk R (cp j) * ((AdjoinRoot.mk R (up j))′ / AdjoinRoot.mk R (up j)))
    (δ : E) (hδ : δ ∈ (R.map (algebraMap L E)).roots) :
    algebraMap L E F = ((h.map (algebraMap L E)).eval δ)′ +
      ∑ j, ((cp j).map (algebraMap L E)).eval δ * logDeriv (((up j).map (algebraMap L E)).eval δ) := by
  have := congrArg (σ R δ hδ) hid
  rw [AlgHom.commutes] at this
  rw [this, map_add, σ_deriv, σ_mk, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_mul, map_div₀, σ_deriv, σ_mk, σ_mk, logDeriv]

/-- **Summed over the conjugates**: in `E`, where `R` splits,
`F = (mean h)′ + Σⱼ Σ_δ (cⱼ(δ)/d) · logDeriv (uⱼ(δ))`. -/
theorem conj_sum {ι : Type*} [Fintype ι] (F : L) (h : L[X]) (cp up : ι → L[X])
    (hid : algebraMap L (AdjoinRoot R) F = (AdjoinRoot.mk R h)′ +
      ∑ j, AdjoinRoot.mk R (cp j) * ((AdjoinRoot.mk R (up j))′ / AdjoinRoot.mk R (up j)))
    (hc : Multiset.card (R.map (algebraMap L E)).roots = R.natDegree) :
    algebraMap L E F = (algebraMap L E (mean R h))′ +
      ∑ j, ((R.map (algebraMap L E)).roots.map fun δ ↦
        ((C (R.natDegree : L)⁻¹ * cp j).map (algebraMap L E)).eval δ *
          logDeriv (((up j).map (algebraMap L E)).eval δ)).sum := by
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap L E).injective
  set rts := (R.map (algebraMap L E)).roots
  have hd0 : R.natDegree ≠ 0 := (Irreducible.natDegree_pos hRi.out).ne'
  have hd : (R.natDegree : E) ≠ 0 := Nat.cast_ne_zero.2 hd0
  have hsum := Multiset.map_congr (rfl : rts = rts) (at_root R F h cp up hid)
  have hs := congrArg Multiset.sum hsum
  have hder : ∀ T : E → E, (rts.map fun x ↦ (T x)′).sum = (rts.map T).sum′ := fun T ↦ by
    rw [map_multiset_sum, Multiset.map_map]; rfl
  rw [Multiset.map_const', Multiset.sum_replicate, hc, Multiset.sum_map_add, hder,
    Multiset.sum_map_sum, sum_roots_eval_map (algebraMap L E) R h hRm.out hc, nsmul_eq_mul] at hs
  have hm : algebraMap L E (mean R h) = (((R.natDegree : ℚ)⁻¹ : ℚ) : E) *
      algebraMap L E (((h * derivative R) %ₘ R).coeff (R.natDegree - 1)) := by
    rw [mean, map_div₀, map_natCast, div_eq_inv_mul, Rat.cast_inv, Rat.cast_natCast]
  rw [hm, Derivation.leibniz, deriv_ratCast, smul_zero, add_zero, smul_eq_mul]
  simp only [Polynomial.map_mul, map_C, eval_mul, eval_C, map_inv₀, map_natCast, mul_assoc,
    Multiset.sum_map_mul_left, ← Finset.mul_sum, Rat.cast_inv, Rat.cast_natCast]
  rw [← mul_add, ← hs, inv_mul_cancel_left₀ hd]

/-- **The coefficients are constants**: if `c = cp(z)` is a constant of `LR`, then so is
`(cp(δ)/d)` at every root `δ`. -/
lemma const_at_root (cp : L[X]) (hcp : (AdjoinRoot.mk R cp)′ = 0) (δ : E)
    (hδ : δ ∈ (R.map (algebraMap L E)).roots) :
    (((C (R.natDegree : L)⁻¹ * cp).map (algebraMap L E)).eval δ)′ = 0 := by
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap L E).injective
  rw [Polynomial.map_mul, map_C, eval_mul, eval_C, ← σ_mk R δ hδ, Derivation.leibniz,
    ← σ_deriv, hcp, map_zero, smul_zero, zero_add, map_inv₀, map_natCast, ← Rat.cast_natCast,
    ← Rat.cast_inv, deriv_ratCast, smul_zero]

/-- **No logarithms**: `F = (mean h)′` in `L` itself, read in a splitting field of `R`. -/
theorem conj_sum_nil (F : L) (h : L[X])
    (hid : algebraMap L (AdjoinRoot R) F = (AdjoinRoot.mk R h)′) : F = (mean R h)′ := by
  let _ := differentialFiniteDimensional L R.SplittingField
  have _ := differentialAlgebraFiniteDimensional (F := L) (K := R.SplittingField)
  have hc : Multiset.card (R.map (algebraMap L R.SplittingField)).roots = R.natDegree := by
    rw [splits_iff_card_roots.1 (SplittingField.splits R), hRm.out.natDegree_map]
  have := conj_sum R (E := R.SplittingField) (ι := Fin 0) F h (fun _ ↦ 0) (fun _ ↦ 0)
    (by simpa using hid) hc
  rw [Finset.univ_eq_empty, Finset.sum_empty, add_zero, ← algebraMap.coe_deriv]
    at this
  exact (algebraMap L R.SplittingField).injective this

end ConjSum

end VerifiedRisch
