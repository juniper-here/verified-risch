import VerifiedRisch.ParDescent
import VerifiedRisch.NewConst
import RischTragerBronstein.Elementary.TraceDeriv

/-!
# A new level stays new over an algebraic extension

If `E/F` is algebraic, `a ∈ F` is a derivative in `E` only if it is one in `F` (trace), and a
logarithmic derivative in `E` only if a positive multiple of it is one in `F` (norm). So a
logarithm or exponential that is new over `F` is new over `E` (`noNewConst_map`).
-/

universe u v

open Polynomial Differential IntermediateField

namespace VerifiedRisch

variable {F : Type u} {E : Type v} [Field F] [Differential F] [CharZero F] [Field E]
  [Differential E] [Algebra F E] [DifferentialAlgebra F E] [Algebra.IsAlgebraic F E]

/-- `F(y)` is closed under the derivation, for `y` algebraic. -/
lemma derivClosed_adjoin_algebraic (y : E) : DerivClosed F⟮y⟯ := by
  have hy : IsIntegral F y := Algebra.IsIntegral.isIntegral y
  have hmem : ∀ p : F[X], aeval y p ∈ F⟮y⟯ := fun p ↦ by
    rw [aeval_eq_sum_range]
    exact sum_mem fun i _ ↦ F⟮y⟯.smul_mem (pow_mem (mem_adjoin_simple_self F y) i)
  have h : y′ ∈ F⟮y⟯ := by
    rw [deriv_eq_algDerivFun y hy]
    exact div_mem (neg_mem (hmem _)) (hmem _)
  obtain ⟨w, hw⟩ : ∃ w : F[X], aeval y w = y′ := by
    rw [← mem_toSubalgebra, adjoin_simple_toSubalgebra_of_isAlgebraic hy.isAlgebraic,
      Algebra.adjoin_singleton_eq_range_aeval] at h
    exact h
  exact derivClosed_adjoin_simple y w hw.symm

theorem exists_deriv_of_algebraic {a : F} {y : E} (h : y′ = algebraMap F E a) :
    ∃ z : F, z′ = a := by
  have hcl := derivClosed_adjoin_algebraic (F := F) y
  let _ : Differential F⟮y⟯ := differentialOfDerivClosed hcl
  have _ : DifferentialAlgebra F F⟮y⟯ :=
    ⟨fun b ↦ Subtype.ext (deriv_algebraMap (A := F) (B := E) b)⟩
  have _ : FiniteDimensional F F⟮y⟯ :=
    adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral y)
  have hy : (AdjoinSimple.gen F y)′ = algebraMap F F⟮y⟯ a := Subtype.ext h
  have hn : (Module.finrank F F⟮y⟯ : F) ≠ 0 := Nat.cast_ne_zero.2 Module.finrank_pos.ne'
  have ht := trace_deriv (K := F) (AdjoinSimple.gen F y)
  rw [hy, Algebra.trace_algebraMap, nsmul_eq_mul] at ht
  refine ⟨Algebra.trace F F⟮y⟯ (AdjoinSimple.gen F y) / Module.finrank F F⟮y⟯, ?_⟩
  rw [Derivation.leibniz_div, ← ht]
  simp only [Derivation.map_natCast, smul_eq_mul]
  field_simp
  ring

theorem exists_logDeriv_of_algebraic {a : F} {y : E} (hy : y ≠ 0)
    (h : Differential.logDeriv y = algebraMap F E a) :
    ∃ m : ℕ, m ≠ 0 ∧ ∃ z : F, z ≠ 0 ∧ Differential.logDeriv z = m * a := by
  have hcl := derivClosed_adjoin_algebraic (F := F) y
  let _ : Differential F⟮y⟯ := differentialOfDerivClosed hcl
  have _ : DifferentialAlgebra F F⟮y⟯ :=
    ⟨fun b ↦ Subtype.ext (deriv_algebraMap (A := F) (B := E) b)⟩
  have _ : FiniteDimensional F F⟮y⟯ :=
    adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral y)
  have hg : AdjoinSimple.gen F y ≠ 0 := fun h0 ↦ hy (congrArg Subtype.val h0)
  have hl : (AdjoinSimple.gen F y)′ / AdjoinSimple.gen F y = algebraMap F F⟮y⟯ a :=
    Subtype.ext h
  refine ⟨Module.finrank F F⟮y⟯, Module.finrank_pos.ne', Algebra.norm F (AdjoinSimple.gen F y),
    Algebra.norm_ne_zero_iff.2 hg, ?_⟩
  rw [Differential.logDeriv, ← trace_logDeriv _ hg, hl, Algebra.trace_algebraMap, nsmul_eq_mul]

/-- **A new level over `F` is new over an algebraic extension `E`.** -/
theorem noNewConst_map (exp : Bool) (η : F)
    (h : NoNewConst (if exp then C η * X else C η)) :
    NoNewConst (if exp then C (algebraMap F E η) * X else C (algebraMap F E η)) := by
  have _ : CharZero E := charZero_of_injective_algebraMap (algebraMap F E).injective
  cases exp
  · simp only [Bool.false_eq_true, ite_false, noNewConst_prim_iff] at h ⊢
    exact fun y hy ↦ (exists_deriv_of_algebraic hy).elim h
  · simp only [ite_true, noNewConst_exp_iff] at h ⊢
    intro m y hm hy hl
    obtain ⟨n, hn, z, hz, hzl⟩ := exists_logDeriv_of_algebraic (F := F) (a := m * η) hy
      (by rw [hl, map_mul, map_intCast])
    exact h (n * m) z (mul_ne_zero (Int.natCast_ne_zero.2 hn) hm) hz
      (by rw [hzl]; push_cast; ring)

end VerifiedRisch
