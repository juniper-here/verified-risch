import VerifiedRisch.CurveWitId
import VerifiedRisch.ConjSum
import RischTragerBronstein.Computable.GEuclidDegree

/-!
# The exact part as a code of `L`

`dR r` is the degree `d` of `R`, read off its trimmed coefficient list; `meanCode r h` computes
`coeff_{d−1}((h·R′) mod R)/d` with `L`'s operations, the mean of `h` over the conjugates of `γ`
(`sem_meanCode`).
-/

open Polynomial CPoly Differential

set_option linter.unusedSectionVars false

namespace VerifiedRisch

namespace CurveBar

open Nf

variable (f : CPoly ℚ) [Fact (Irreducible (toPoly f))] (C0 : Curves.CurveProb (NFC.NF f))
variable {M : CPoly ℚ} (r : NFC.NF M)

/-- The degree of `R`. -/
def dR : ℕ := (GPoly.trim (nfOps f).O (CurveR.RK f M r)).length - 1

/-- **The mean of `h` over the roots of `R`**, as a code of `L`. -/
def meanCode (hc : αR f) : GPoly (GFrac (NFK.NF f)) :=
  (OL f C0).mul ((GPoly.algRed (OL f C0) (rCode f r)
      (GPoly.mul (OL f C0) hc (GPoly.derivX (OL f C0) (rCode f r)))).getD (dR f r - 1)
      (OL f C0).zero)
    ((OL f C0).inv ((OL f C0).natCast (dR f r)))

variable [Fact (Irreducible (FX f C0))] [Fact (FX f C0).Monic] [Fact (Irreducible (toPoly M))]

lemma dR_eq : dR f r = (RL f C0 r).natDegree := by
  have hne : GPoly.trim (nfOps f).O (CurveR.RK f M r) ≠ [] := by
    intro h
    have h0 := (GPoly.trim_eq_nil_iff (nfRischField f).M (CurveR.RK f M r)).1 h
    rw [toPoly_nfM] at h0
    exact (CurveR.RK_monic f r).ne_zero h0
  rw [dR, GPoly.length_trim (nfRischField f).M hne, toPoly_nfM, RL, natDegree_map]
  simp

lemma toPoly_remCode (hc : αR f) :
    GPoly.toPoly (ML f C0) (GPoly.algRed (OL f C0) (rCode f r)
        (GPoly.mul (OL f C0) hc (GPoly.derivX (OL f C0) (rCode f r)))) =
      (GPoly.toPoly (ML f C0) hc * derivative (RL f C0 r)) %ₘ RL f C0 r := by
  have hm : (RL f C0 r).Monic := RL_monic f C0 r
  have hspec := GPoly.divMod_spec (ML f C0) (GPoly.mul (OL f C0) hc
    (GPoly.derivX (OL f C0) (rCode f r))) (rCode f r)
  have hlt := GPoly.divMod_degree_lt (ML f C0) (GPoly.mul (OL f C0) hc
    (GPoly.derivX (OL f C0) (rCode f r))) (rCode f r) (by rw [toPoly_rCode]; exact hm.ne_zero)
  rw [toPoly_rCode] at hlt
  rw [GPoly.toPoly_mul, GPoly.toPoly_derivX, toPoly_rCode] at hspec
  rw [GPoly.algRed]
  generalize GPoly.divMod (OL f C0) (GPoly.mul (OL f C0) hc (GPoly.derivX (OL f C0) (rCode f r)))
    (rCode f r) = qr at hspec hlt ⊢
  rw [hspec, modByMonic_eq_of_dvd_sub hm (p₂ := GPoly.toPoly (ML f C0) qr.2)
    ⟨GPoly.toPoly (ML f C0) qr.1, by ring⟩, (modByMonic_eq_self_iff hm).2 hlt]

lemma sem_meanCode (hc : αR f) :
    (ML f C0).sem (meanCode f C0 r hc) =
      ConjSum.mean (RL f C0 r) (GPoly.toPoly (ML f C0) hc) := by
  rw [meanCode, (ML f C0).sem_mul, (ML f C0).sem_inv, (ML f C0).sem_natCast, ConjSum.mean,
    dR_eq f C0 r, div_eq_mul_inv, ← toPoly_remCode, GPoly.coeff_toPoly, ← (ML f C0).sem_zero,
    List.getD_map]

end CurveBar

end VerifiedRisch
