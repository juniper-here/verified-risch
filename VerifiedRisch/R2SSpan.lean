import VerifiedRisch.R2SLev0
import VerifiedRisch.R2SEmb

/-!
# The powers of `θ` span `L` (milestone S5)

If the `wᵢ` of an order with `d ≠ 0` form an `F`-basis of `L` then the powers `1, …, θᵏ` span.
-/

open Polynomial

set_option linter.unusedSectionVars false

namespace VerifiedRisch.R2

open GPoly Ech

variable {α K : Type*} [Field K] [Differential K] {O : COps α} {M : CField α K O}
variable {F : Type*} [Field F] [Algebra K[X] F] [FaithfulSMul K[X] F]
  {L : Type*} [CommRing L] [Algebra K[X] L] [FaithfulSMul K[X] L] [NzUnit K L]
  [Algebra F L] [IsScalarTower K[X] F L] [Algebra K L] [IsScalarTower K K[X] L]
  {θ : L} {k : ℕ}

local notation "tp" => GPoly.toPoly M

lemma wv_mem_span {o : Ord α} (hd : tp o.1 ≠ 0) (i : ℕ) :
    wv M θ k o i ∈ Submodule.span F (Set.range fun j : Fin (k + 1) ↦ θ ^ (j : ℕ)) := by
  have haF0 : algebraMap K[X] F (tp o.1) ≠ 0 :=
    (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective _ _)).2 hd
  have hmap : ∀ p, algebraMap F L (algebraMap K[X] F p) = algebraMap K[X] L p := fun p ↦
    (IsScalarTower.algebraMap_apply K[X] F L p).symm
  have hu : algebraMap F L (algebraMap K[X] F (tp o.1))⁻¹ * algebraMap K[X] L (tp o.1) = 1 := by
    rw [← hmap, ← map_mul, inv_mul_cancel₀ haF0, map_one]
  have hU : IsUnit (algebraMap K[X] L (tp o.1)) := IsUnit.of_mul_eq_one _ (by
    rw [mul_comm]; exact hu)
  have hinv : Ring.inverse (algebraMap K[X] L (tp o.1)) =
      algebraMap F L (algebraMap K[X] F (tp o.1))⁻¹ :=
    (hU.mul_left_inj).1 ((Ring.inverse_mul_cancel _ hU).trans hu.symm)
  rw [wv, hinv, ev, Finset.mul_sum, Finset.sum_range]
  refine Submodule.sum_mem _ fun j _ ↦ ?_
  have : algebraMap F L (algebraMap K[X] F (tp o.1))⁻¹ *
      (algebraMap K[X] L (rsem M (o.2.getD i []) j) * θ ^ (j : ℕ)) =
      ((algebraMap K[X] F (tp o.1))⁻¹ * algebraMap K[X] F (rsem M (o.2.getD i []) j)) •
        θ ^ (j : ℕ) := by
    rw [Algebra.smul_def, map_mul, hmap]; ring
  rw [this]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

lemma span_theta {o : Ord α} (hd : tp o.1 ≠ 0) (N : ND K F L (k + 1))
    (hb : ∀ i : Fin (k + 1), N.b i = wv M θ k o i) :
    ⊤ ≤ Submodule.span F (Set.range fun j : Fin (k + 1) ↦ θ ^ (j : ℕ)) := by
  rw [← N.b.span_eq]
  refine Submodule.span_le.2 ?_
  rintro _ ⟨i, rfl⟩
  rw [hb]
  exact wv_mem_span hd _

end VerifiedRisch.R2
