import VerifiedRisch.R2SSetup
import VerifiedRisch.R2SInfMap

/-!
# `spreadEl` denotes the image under `ι` (milestone S5)

`esem_spreadEl`: with `ι (p(t)) = p(sᴱ)` and `ι θ = Y`, the element `spreadEl a` of the `s`-curve
denotes `ι (esem a)`.
-/

open Polynomial

set_option linter.unusedSectionVars false

namespace VerifiedRisch.R2

open GPoly Ech

variable {α K : Type*} [Field K] [Differential K] {O : COps α} (M : CField α K O)
  {L B : Type*} [CommRing L] [Algebra K[X] L] [NzUnit K L] [CommRing B] [Algebra K[X] B]
  {E : ℕ} {ι : L →+* B} {θ : L} {Y : B} {k : ℕ}

lemma map_ringInverse_isUnit {a : L} (ha : IsUnit a) :
    ι (Ring.inverse a) = Ring.inverse (ι a) := by
  obtain ⟨u, rfl⟩ := ha
  rw [Ring.inverse_unit]
  have : ι (u : L) = ((Units.map ι.toMonoidHom u : Bˣ) : B) := rfl
  rw [this, Ring.inverse_unit]
  rfl

include M in
lemma elOk_spreadEl (hE : 0 < E) {a : El α} (ha : ElOk M k a) : ElOk M k (spreadEl O E a) := by
  refine ⟨?_, ?_⟩
  · simp only [spreadEl, toPoly_spread M hE]
    exact (Polynomial.expand_ne_zero hE).2 ha.1
  · intro j hj
    simp only [spreadEl, rsem_spread_row M hE]
    rw [ha.2 j hj, map_zero]

lemma esem_spreadEl (hE : 0 < E)
    (hι : ∀ p : K[X], ι (algebraMap K[X] L p) = algebraMap K[X] B (p.comp (X ^ E)))
    (hθ : ι θ = Y) {a : El α} (ha : ElOk M k a) :
    esem M Y k (spreadEl O E a) = ι (esem M θ k a) := by
  have hu : IsUnit (algebraMap K[X] L (toPoly M a.1)) := NzUnit.isUnit_algebraMap ha.1
  have hpoly : algebraMap K[X] B (toPoly M (spreadEl O E a).1) =
      ι (algebraMap K[X] L (toPoly M a.1)) := by
    simp only [spreadEl, toPoly_spread M hE, hι, expand_eq_comp_X_pow]
  unfold esem
  rw [hpoly, ← map_ringInverse_isUnit hu, map_mul]
  congr 1
  simp only [ev, spreadEl, rsem_spread_row M hE, map_sum, map_mul, hι, map_pow, hθ,
    expand_eq_comp_X_pow]

end VerifiedRisch.R2
