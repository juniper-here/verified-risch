import Mathlib.RingTheory.Artinian.Module
import Mathlib.RingTheory.Derivation.DifferentialRing
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Reduced Artinian rings: the factors and the derivation (milestone H1)

A reduced Artinian ring `R` is the product of the fields `R ⧸ 𝔪` (`IsArtinianRing.equivPi`). The
idempotent `facIdem 𝔪` of a factor is `1` there and `0` elsewhere; an idempotent is a constant
(`deriv_idem`), so a derivation of `R` preserves every maximal ideal (`deriv_mem_maxIdeal`) and
descends to each factor (`quotDeriv`).
-/

open Differential

namespace VerifiedRisch.R2

section Generic

variable {R : Type*} [CommRing R] [IsReduced R] [IsArtinianRing R]

open Classical in
/-- The idempotent of the factor `R ⧸ I` of a reduced Artinian ring: `1` there, `0` elsewhere. -/
noncomputable def facIdem (I : MaximalSpectrum R) : R :=
  (IsArtinianRing.equivPi R).symm (Pi.single I 1)

lemma facIdem_mul_self (I : MaximalSpectrum R) : facIdem I * facIdem I = facIdem I := by
  classical
  simp only [facIdem, ← map_mul, ← Pi.single_mul_left, Pi.single_eq_same, mul_one]

/-- **`x ∈ 𝔪` iff `x` vanishes in the factor**: `x · eᵢ = 0`. -/
lemma mem_iff_mul_facIdem (I : MaximalSpectrum R) (x : R) :
    x ∈ I.asIdeal ↔ x * facIdem I = 0 := by
  classical
  rw [← (IsArtinianRing.equivPi R).injective.eq_iff, map_mul, map_zero, facIdem,
    AlgEquiv.apply_symm_apply, funext_iff]
  constructor
  · intro hx J
    by_cases hJ : J = I
    · subst hJ
      have : Ideal.Quotient.mk J.asIdeal x = 0 := Ideal.Quotient.eq_zero_iff_mem.2 hx
      simp [this]
    · simp [Pi.single_eq_of_ne hJ]
  · intro h
    have := h I
    simpa [Ideal.Quotient.eq_zero_iff_mem] using this

/-- Two elements of a reduced Artinian ring agree when they agree in every factor. -/
lemma eq_of_forall_mk (x y : R) (h : ∀ I : MaximalSpectrum R, Ideal.Quotient.mk I.asIdeal x =
    Ideal.Quotient.mk I.asIdeal y) : x = y :=
  (IsArtinianRing.equivPi R).injective (funext h)

section Deriv

variable [Differential R]

omit [IsReduced R] [IsArtinianRing R] in
/-- An idempotent is a constant. -/
lemma deriv_idem {e : R} (h : e * e = e) : e′ = 0 := by
  have h1 : e′ = 2 * e * e′ := by
    have := congrArg (fun y ↦ y′) h
    simp only [Derivation.leibniz, smul_eq_mul] at this
    linear_combination -this
  have h2 : (1 - 2 * e) * (1 - 2 * e) = 1 := by linear_combination 4 * h
  calc e′ = e′ * ((1 - 2 * e) * (1 - 2 * e)) := by rw [h2, mul_one]
    _ = (e′ - 2 * e * e′) * (1 - 2 * e) := by ring
    _ = 0 := by rw [← h1, sub_self, zero_mul]

lemma facIdem_deriv (I : MaximalSpectrum R) : (facIdem I)′ = 0 := deriv_idem (facIdem_mul_self I)

/-- **The derivation preserves each maximal ideal** (idempotents are constants). -/
lemma deriv_mem_maxIdeal (I : MaximalSpectrum R) {x : R} (hx : x ∈ I.asIdeal) :
    x′ ∈ I.asIdeal := by
  rw [mem_iff_mul_facIdem] at hx ⊢
  have h' : (x * facIdem I)′ = 0 := by rw [hx]; exact map_zero _
  rw [Derivation.leibniz, facIdem_deriv, smul_zero, zero_add, smul_eq_mul] at h'
  rwa [mul_comm]

end Deriv

end Generic

section Quot

variable {R : Type*} [CommRing R] [Differential R] (I : Ideal R) (h : ∀ x ∈ I, x′ ∈ I)

/-- The function `x + I ↦ x′ + I`. -/
noncomputable def quotDerivFun (q : R ⧸ I) : R ⧸ I := Ideal.Quotient.mk I (Quotient.out q)′

include h in
lemma quotDerivFun_mk (x : R) :
    quotDerivFun I (Ideal.Quotient.mk I x) = Ideal.Quotient.mk I x′ := by
  rw [quotDerivFun, Ideal.Quotient.eq, ← map_sub]
  exact h _ (Ideal.Quotient.eq.1 (Ideal.Quotient.mk_out _))

/-- **The derivation of a quotient by an ideal it preserves.** -/
noncomputable def quotDeriv : Derivation ℤ (R ⧸ I) (R ⧸ I) where
  toFun := quotDerivFun I
  map_add' := by
    intro p q
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective p
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective q
    rw [← map_add (Ideal.Quotient.mk I), quotDerivFun_mk I h, quotDerivFun_mk I h,
      quotDerivFun_mk I h, map_add, map_add]
  map_smul' := by
    intro c p
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective p
    simp only [RingHom.id_apply]
    rw [← map_zsmul (Ideal.Quotient.mk I), quotDerivFun_mk I h, quotDerivFun_mk I h, map_zsmul,
      map_zsmul]
  map_one_eq_zero' := by
    show quotDerivFun I 1 = 0
    rw [← map_one (Ideal.Quotient.mk I), quotDerivFun_mk I h]
    simp
  leibniz' := by
    intro p q
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective p
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective q
    show quotDerivFun I (Ideal.Quotient.mk I x * Ideal.Quotient.mk I y) = _
    change quotDerivFun I (Ideal.Quotient.mk I x * Ideal.Quotient.mk I y) =
      Ideal.Quotient.mk I x • quotDerivFun I (Ideal.Quotient.mk I y) +
        Ideal.Quotient.mk I y • quotDerivFun I (Ideal.Quotient.mk I x)
    rw [← map_mul, quotDerivFun_mk I h, quotDerivFun_mk I h, quotDerivFun_mk I h,
      Derivation.leibniz]
    simp

end Quot

end VerifiedRisch.R2
