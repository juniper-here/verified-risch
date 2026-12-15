import Mathlib.RingTheory.Trace.Basic
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.Algebra.Algebra.Hom.Rat

/-!
# The normalized trace to `ℚ`

`piQf a = Tr_{ℚ(a)/ℚ}(a) / [ℚ(a) : ℚ]`, written with the minimal polynomial as
`−nextCoeff / natDegree`. In any finite extension `F` of `ℚ` it is `Tr_{F/ℚ} / [F : ℚ]`
(`piQf_eq_trace`), so on a field algebraic over `ℚ` it is `ℚ`-linear (`piQ`). It fixes `ℚ`
(`piQf_algebraMap`) and is unchanged by field embeddings (`piQf_map`). The log-derivative test
on the curve keeps, of each log coefficient `c`, the rational part `π(c)`.
-/

open Polynomial IntermediateField Module

namespace VerifiedRisch

section Pi

variable {A : Type*} [Field A] [CharZero A]

/-- **The normalized trace** `Tr(a)/deg(a)` over `ℚ`. -/
noncomputable def piQf (a : A) : ℚ := -(minpoly ℚ a).nextCoeff / (minpoly ℚ a).natDegree

/-- In a finite extension `F`, `π = Tr_{F/ℚ}/[F : ℚ]`. -/
lemma piQf_eq_trace {F : Type*} [Field F] [CharZero F] [FiniteDimensional ℚ F] (x : F) :
    piQf x = Algebra.trace ℚ F x / finrank ℚ F := by
  have hint : IsIntegral ℚ x := IsIntegral.of_finite ℚ x
  rw [piQf, trace_eq_finrank_mul_minpoly_nextCoeff, ← finrank_mul_finrank ℚ ℚ⟮x⟯ F,
    IntermediateField.adjoin.finrank hint]
  have h1 : (finrank ℚ⟮x⟯ F : ℚ) ≠ 0 := by exact_mod_cast (finrank_pos (R := ℚ⟮x⟯) (M := F)).ne'
  have h2 : ((minpoly ℚ x).natDegree : ℚ) ≠ 0 := by
    exact_mod_cast (minpoly.natDegree_pos hint).ne'
  push_cast
  field_simp

/-- `π` does not see field embeddings. -/
lemma piQf_map {B : Type*} [Field B] [CharZero B] (φ : A →+* B) (a : A) :
    piQf (φ a) = piQf a := by
  rw [piQf, piQf, ← minpoly.algHom_eq φ.toRatAlgHom φ.injective a]
  rfl

/-- `π` fixes `ℚ`. -/
lemma piQf_algebraMap (q : ℚ) : piQf (algebraMap ℚ A q) = q := by
  rw [piQf, minpoly.eq_X_sub_C A q, nextCoeff_X_sub_C, natDegree_X_sub_C]
  simp

/-- `π` of an element of an intermediate field. -/
lemma piQf_coe (E : IntermediateField ℚ A) (x : E) : piQf (x : A) = piQf x :=
  piQf_map E.toSubfield.subtype x

variable [Algebra.IsAlgebraic ℚ A]

lemma piQf_add (a b : A) : piQf (a + b) = piQf a + piQf b := by
  set E := ℚ⟮a, b⟯
  have : FiniteDimensional ℚ E := by
    have h : FiniteDimensional ℚ E := by
      refine IntermediateField.finiteDimensional_adjoin fun x hx ↦ ?_
      exact (Algebra.IsAlgebraic.isAlgebraic x).isIntegral
    convert h
  have ha : a ∈ E := subset_adjoin ℚ _ (by simp)
  have hb : b ∈ E := subset_adjoin ℚ _ (by simp)
  have h := piQf_coe E (⟨a, ha⟩ + ⟨b, hb⟩)
  rw [piQf_eq_trace (F := E), map_add, add_div, ← piQf_eq_trace, ← piQf_eq_trace, ← piQf_coe,
    ← piQf_coe] at h
  exact h

lemma piQf_smul (q : ℚ) (a : A) : piQf (q • a) = q * piQf a := by
  set E := ℚ⟮a⟯
  have : FiniteDimensional ℚ E := by
    have h : FiniteDimensional ℚ E :=
      IntermediateField.adjoin.finiteDimensional (Algebra.IsAlgebraic.isAlgebraic a).isIntegral
    convert h
  have ha : a ∈ E := mem_adjoin_simple_self ℚ a
  have h := piQf_coe E (q • ⟨a, ha⟩)
  rw [piQf_eq_trace (F := E), map_smul, smul_eq_mul, mul_div_assoc, ← piQf_eq_trace,
    ← piQf_coe] at h
  exact h

/-- **`π` as a `ℚ`-linear map.** -/
noncomputable def piQ : A →ₗ[ℚ] ℚ where
  toFun := piQf
  map_add' := piQf_add
  map_smul' := piQf_smul

lemma piQ_apply (a : A) : piQ a = piQf a := rfl

end Pi

end VerifiedRisch
