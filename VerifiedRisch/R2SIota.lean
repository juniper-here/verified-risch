import VerifiedRisch.R2RedProj
import VerifiedRisch.R2SModel

/-!
# The ramified analogue of `zMap_tower` (milestone S5)

For a ring map `ι : L → B` with `ι (p(t)) = p(sᴱ)` (that is, `t ↦ sᴱ`):
`ι (zMap L g) = zMap B (g.comp (X ^ E))` (`zMap_ram`): `1/t ↦ (1/s)ᴱ`.
-/

open Polynomial

set_option linter.unusedSectionVars false

namespace VerifiedRisch.R2

variable {K : Type*} [Field K]

/-- `zMap` along `t ↦ sᴱ`. -/
lemma zMap_ram {L B : Type*} [CommRing L] [CommRing B] [Algebra K[X] L] [Algebra K[X] B]
    (E : ℕ) (ι : L →+* B)
    (hι : ∀ p : K[X], ι (algebraMap K[X] L p) = algebraMap K[X] B (p.comp (X ^ E)))
    (hu : IsUnit (tE K L)) (g : K[X]) :
    ι (zMap K L g) = zMap K B (g.comp (X ^ E)) := by
  have ht : ι (tE K L) = tE K B ^ E := by
    rw [tE, hι, X_comp, map_pow]
    rfl
  have i1 := hu.nonempty_invertible.some
  have i2 : Invertible (ι (tE K L)) := i1.map ι
  have hinv : ι (Ring.inverse (tE K L)) = Ring.inverse (tE K B) ^ E := by
    rw [Ring.inverse_invertible, map_invOf, ← Ring.inverse_invertible, ht, Ring.inverse_pow]
  rw [zMap, coe_eval₂RingHom, Polynomial.hom_eval₂, hinv, zMap, coe_eval₂RingHom,
    Polynomial.eval₂_comp, eval₂_X_pow]
  congr 1
  ext a
  simp [hι]

end VerifiedRisch.R2
