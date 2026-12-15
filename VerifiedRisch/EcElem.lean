import VerifiedRisch.LdrBasic
import RischTragerBronstein.Algebraic.EllQuadOrbit

/-!
# Elementary-constant combinations have elementary integrals

`h = G′ + Σ cᵢ uᵢ′/uᵢ` with constants `cᵢ` integrates to `G + Σ cᵢ log uᵢ` (`IsEC.hasElementaryIntegral`,
from RTB's `hasElementaryIntegralIn_logSum`).
-/

open Differential

namespace VerifiedRisch

variable {L : Type*} [Field L] [Differential L] [CharZero L]

theorem IsEC.hasElementaryIntegral {h : L} (e : IsEC L h) : HasElementaryIntegral h := by
  obtain ⟨G, l, hl, rfl⟩ := e
  have := CPoly.hasElementaryIntegralIn_logSum (fun x : L × L ↦ x.1) (fun x ↦ x.2) l hl
  exact ((hasElementaryIntegralIn_deriv G).add this).hasElementaryIntegral

end VerifiedRisch
