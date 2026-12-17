import VerifiedRisch.R2InfCurve

/-!
# The zero-denominator guard `fixDen` (milestone H6)

`fixDen` does not change the meaning of a fraction code, and its denominator is nonzero.
-/

open Polynomial Differential

namespace VerifiedRisch.R2

variable {β : Type*} (Pi : RischOps β) {k : Type*} [Field k] [Differential k]
  (M : CField β k Pi.O)

/-- `fixDen` does not change the meaning of a fraction. -/
lemma sem_fixDen (x : GFrac β) : GFrac.sem M (fixDen Pi x) = GFrac.sem M x := by
  unfold fixDen
  split_ifs with h
  · have h0 := (GPoly.isZero_iff M _).1 h
    simp [GFrac.sem, h0]
  · rfl

/-- The denominator after `fixDen` is nonzero. -/
lemma toPoly_fixDen_snd_ne (x : GFrac β) : GPoly.toPoly M (fixDen Pi x).2 ≠ 0 := by
  unfold fixDen
  split_ifs with h
  · simp [M.sem_one]
  · exact fun h0 ↦ h ((GPoly.isZero_iff M _).2 h0)

end VerifiedRisch.R2
