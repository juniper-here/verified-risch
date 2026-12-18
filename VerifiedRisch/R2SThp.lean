import VerifiedRisch.R2SSetup
import VerifiedRisch.R2SSpread
import VerifiedRisch.R2DerivMat

/-!
# `m θ′` on the `s`-curve (milestone S5)

`ramThp_spec`: the code `ramThp` denotes `m Y′` in `B` for a derivation of `B` compatible with
`ι`.
-/

open Polynomial Differential

set_option linter.unusedSectionVars false

namespace VerifiedRisch.R2

open GPoly Ech

variable {α K : Type*} [Field K] [Differential K] {O : COps α} {M : CField α K O}
variable {F : Type*} [Field F] [Algebra K[X] F] [FaithfulSMul K[X] F]
  {L : Type*} [CommRing L] [Algebra K[X] L] [FaithfulSMul K[X] L] [NzUnit K L] [Differential L]
  [Algebra F L] [IsScalarTower K[X] F L] {θ : L} {k E : ℕ} {fs : Row α}

theorem ramThp_spec (hE : 0 < E) (exp : Bool) (η : α) (hfs : rsem M fs ∈ supp (k + 1))
    (hθ : θ ^ (k + 1) = -∑ j ∈ Finset.range (k + 1), algebraMap K[X] L (rsem M fs j) * θ ^ j)
    (hD : ∀ p : K[X], (algebraMap K[X] L p)′ =
      algebraMap K[X] L (implicitDeriv (GPoly.toPoly M (ktW O exp η)) p))
    (hinv : invOk O (k + 1) fs ([O.one], fYRow O (k + 1) fs) = true)
    [Differential (SB K k E (rsem M fs))] {ι : L →+* SB K k E (rsem M fs)}
    (hι : ∀ q : K[X], ι (algebraMap K[X] L q) = algebraMap K[X] (SB K k E (rsem M fs))
      (q.comp (X ^ E)))
    (hιθ : ι θ = SB.Y) (hιD : ∀ x : L, (ι x)′ = ι x′) :
    ElOk M k (ramThp O exp η E (k + 1) fs) ∧
      esem M (SB.Y : SB K k E (rsem M fs)) k (ramThp O exp η E (k + 1) fs) =
        algebraMap K[X] (SB K k E (rsem M fs)) (GPoly.toPoly M (ramM O exp E)) * SB.Y′ := by
  obtain ⟨h1, h2⟩ := thetaD_spec_w M θ k (ktW O exp η) fs hfs hθ hD hinv
  unfold ramThp
  generalize thetaD O (k + 1) fs (ktW O exp η) = a0 at h1 h2 ⊢
  have h3 := esem_spreadEl (O := O) M hE hι hιθ h1
  have h4 := elOk_spreadEl (O := O) M hE h1
  have h5 : esem M (SB.Y : SB K k E (rsem M fs)) k (spreadEl O E a0) = SB.Y′ := by
    rw [h3, h2, ← hιD, hιθ]
  generalize spreadEl O E a0 = a at h4 h5
  refine ⟨⟨h4.1, ?_⟩, ?_⟩
  · intro j hj
    show rsem M (rSmul O _ a.2) j = 0
    rw [rsem_rSmul]; simp [h4.2 j hj]
  · rw [← h5]
    simp only [esem, ev_rSmul]
    ring

end VerifiedRisch.R2
