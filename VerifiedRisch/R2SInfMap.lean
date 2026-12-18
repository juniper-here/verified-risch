import VerifiedRisch.R2SDesc

/-!
# Integrality at infinity is preserved by `t ↦ sᴱ` (milestone S5)
-/

open Polynomial

set_option linter.unusedSectionVars false

namespace VerifiedRisch.R2

variable {K : Type*} [Field K] {L B : Type*} [CommRing L] [CommRing B] [Algebra K[X] L]
  [Algebra K[X] B] {E : ℕ} {ι : L →+* B}

lemma intInf_ram (hE : 0 < E)
    (hι : ∀ p : K[X], ι (algebraMap K[X] L p) = algebraMap K[X] B (p.comp (X ^ E)))
    (hu : IsUnit (tE K L)) {x : L} (h : IntInf K L x) : IntInf K B (ι x) := by
  obtain ⟨σ, hσ, q, hq, hx⟩ := h
  refine ⟨σ.comp (X ^ E), ?_, q.map (expand K E).toRingHom, hq.map _, ?_⟩
  · rw [← expand_eq_comp_X_pow]; rw [coeff_expand hE]; simpa using hσ
  · have hw : zMap K B (σ.comp (X ^ E)) * ι x = ι (zMap K L σ * x) := by
      rw [map_mul, zMap_ram E ι hι hu]
    rw [hw, eval₂_map]
    have hc : (zMap K B).comp (expand K E).toRingHom = ι.comp (zMap K L) := by
      refine RingHom.ext fun g ↦ ?_
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      rw [expand_eq_comp_X_pow, zMap_ram E ι hι hu]
    rw [hc, ← Polynomial.hom_eval₂, hx, map_zero]

end VerifiedRisch.R2
