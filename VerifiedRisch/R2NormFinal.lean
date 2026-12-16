import VerifiedRisch.R2NormLat

/-!
# A basis normal at infinity (milestone 2, step 4e)

`normBasis_spec`: `normBasis` always returns an order `o` and exponents `e_i` such that

* the `w_i` of `o` are a basis of the integral closure of `K[t]` in `L`, and
* `Σ y_i w_i` (`y_i ∈ K(t)`) is integral at infinity exactly when every `y_i t^(-e_i)` has no
  pole at infinity: the basis is *normal at infinity*.
-/

open Polynomial

set_option linter.unusedSectionVars false

namespace VerifiedRisch.R2

open GPoly Ech Round2

variable {α K : Type*} [Field K] [Differential K] [CharZero K] {O : COps α} {M : CField α K O}
variable {L : Type*} [Field L] [Algebra K[X] L] [FaithfulSMul K[X] L] {θ : L} {k : ℕ}
variable (F : Type*) [Field F] [Algebra K[X] F] [IsFractionRing K[X] F] [Algebra F L]
  [IsScalarTower K[X] F L] [Algebra.IsSeparable F L]
variable {fs : Row α} (S : Setup M θ k fs)
  (hsp : ⊤ ≤ Submodule.span F (Set.range fun i : Fin (k + 1) ↦ θ ^ (i : ℕ)))

include S hsp in
/-- **A basis normal at infinity.** `normBasis` always returns; its order is a basis of the
integral closure of `K[t]` in `L`, and it is normal at infinity with the exponents it returns. -/
theorem normBasis_spec : ∃ o es, normBasis O (k + 1) fs = some (o, es) ∧
    toPoly M o.1 ≠ 0 ∧ es.length = k + 1 ∧
    (o.2.length = k + 1 ∧ ∀ r ∈ o.2, rsem M r ∈ supp (k + 1)) ∧
    (∀ x, x ∈ ordOf M θ k o ↔ IsIntegral K[X] x) ∧
    LinearIndependent K[X] (fun i : Fin (k + 1) ↦ wv M θ k o i) ∧
    ∀ y : Fin (k + 1) → F, IntInf K L (∑ i, algebraMap F L (y i) * wv M θ k o i) ↔
      ∀ i : Fin (k + 1), y i * tE K F ^ (-es.getD i 0) ∈ infRing K F := by
  have : NoZeroSMulDivisors K[X] L := ⟨fun {c x} h ↦ by
    rw [Algebra.smul_def] at h
    rcases mul_eq_zero.1 h with h | h
    · exact Or.inl ((map_eq_zero_iff _ (FaithfulSMul.algebraMap_injective K[X] L)).1 h)
    · exact Or.inr h⟩
  obtain ⟨oW, hW, GW, hOW⟩ := intBasisT_spec F S hsp
  obtain ⟨oI, hI, ObI, II, hPI⟩ := infBasis_spec M F S hsp
  have hO' : ∀ x, x ∈ integralClosure K[X] L ↔ x ∈ ordOf M θ k oW := fun x ↦ by
    rw [mem_integralClosure_iff, hOW]
  have hliW : LinearIndependent K[X] fun i : Fin (k + 1) ↦ wv M θ k oW i := by
    have := (obasis S GW _ hO').linearIndependent.map' (integralClosure K[X] L).val.toLinearMap
      (LinearMap.ker_eq_bot.2 Subtype.val_injective)
    convert this using 1
    funext i
    exact (obasis_apply S GW _ hO' i).symm
  obtain ⟨o, es, ho, ho1, hlen, hrows, hspan, hli, hnorm⟩ := normLat_spec (fs := fs) F oW oI GW.d0
    II.good.d0 hliW (fun g h j ↦ vInf_li F S hsp II g h j) (IntInf K L)
    (intInf_coord_iff F S hsp II hPI)
  refine ⟨o, es, ?_, by rw [ho1]; exact GW.d0, hlen, hrows, fun x ↦ ?_, hli, hnorm⟩
  · simp only [normBasis, hW, hI, Option.bind_eq_bind, Option.bind_some]
    exact ho
  · rw [hspan]; exact hOW x

end VerifiedRisch.R2
