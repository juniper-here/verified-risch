import VerifiedRisch.R2AutoPrim
import VerifiedRisch.R2InfMBound

/-!
# `rdeAuto` is complete for the computed basis (milestone 2, step 7)

`rdeAuto_complete_nb`: the completeness theorems of `R2AutoPrim` with `(o, e)` the output of
`normBasis`. The facts about `o` and `e` (`hl`, `hs`, `hd`, `hli`, `hint`, `hnorm`) come from
`normBasis_spec`, and the degree bound on the derivation matrix `hM` from Seidenberg's bound
(`derivMat_degBound`; `t′ = η t` or `η` has degree at most one), so none of them is a hypothesis.
-/

open Polynomial Differential IsDedekindDomain

set_option linter.unusedSectionVars false

namespace VerifiedRisch.R2

open GPoly Ech Round2

variable {α K : Type*} [Field K] [Differential K] [CharZero K] {P : RischOps α}
  (R : RischField K P) {L : Type*} [Field L] [Algebra K[X] L] [Differential L]
  [FaithfulSMul K[X] L] {θ : L} {k : ℕ}
  [IsDedekindDomain (integralClosure K[X] (AtInf L))]
  [IsFractionRing (integralClosure K[X] (AtInf L)) (AtInf L)]
  [Module.Finite K[X] (integralClosure K[X] (AtInf L))]
  [NoZeroSMulDivisors K[X] L] [Algebra K L] [IsScalarTower K K[X] L] [CharZero L]
  [DifferentialAlgebra K L]
  [IsDedekindDomain (integralClosure K[X] L)] [Module.Finite K[X] (integralClosure K[X] L)]
  [IsFractionRing (integralClosure K[X] L) L]
  (F : Type*) [Field F] [Algebra K[X] F] [IsFractionRing K[X] F] [Algebra F L]
  [IsScalarTower K[X] F L] [Algebra.IsSeparable F L]

local notation "alg" => algebraMap K[X] L
local notation "tp" => GPoly.toPoly R.M

/-- **`rdeAuto` is complete, for the basis `normBasis` computes.** -/
theorem rdeAuto_complete_nb {fs : Row α} (S : Setup R.M θ k fs)
    (hsp : ⊤ ≤ Submodule.span F (Set.range fun i : Fin (k + 1) ↦ θ ^ (i : ℕ)))
    (prdeR : α → List (List α) → List (List α) × List (List α)) (exp : Bool) (η : α)
    (o : Ord α) (e : List ℤ) (hnb : normBasis P.O (k + 1) fs = some (o, e))
    (fr : GPoly α × GPoly α) (gs : List (El α))
    (hD : ∀ p : K[X], (alg p)′ = alg (implicitDeriv (tp (ktW P.O exp η)) p))
    (hW : NoNewConst (tp (ktW P.O exp η))) (hηok : exp = true → R.ldrOk (R.M.sem η))
    (hinv : invOk P.O (k + 1) fs ([P.O.one], fYRow P.O (k + 1) fs) = true)
    (hgs : ∀ g ∈ gs, ElOk R.M k g) (hfr : tp fr.2 ≠ 0)
    (hO : OSpec R.M (k + 1) prdeR (dTop (R.M.sem (ktW1 P.O exp η))
      (tp (derivMat P.O (k + 1) fs (ktW P.O exp η) o).1)
      (fun i j ↦ tp (mat (derivMat P.O (k + 1) fs (ktW P.O exp η) o).2 i j)) e))
    (Z : L) (c : ℕ → K) (hc' : ∀ m < gs.length, (c m)′ = 0)
    (hZ : Z′ + alg (tp fr.1) / alg (tp fr.2) * Z =
      ∑ m ∈ Finset.range gs.length, alg (C (c m)) * esem R.M θ k (gs.getD m ([], []))) :
    AutoFinds R (θ := θ) (k := k) fs prdeR exp η o e fr gs Z c := by
  obtain ⟨o', e', hnb', hd, he, ⟨hl, hs⟩, hint, hli, hnorm⟩ := normBasis_spec F S hsp
  have hfd : FiniteDimensional F L := by
    have hfg := Submodule.fg_span (R := F) (Set.finite_range fun i : Fin (k + 1) ↦ θ ^ (i : ℕ))
    rw [top_le_iff.1 hsp] at hfg
    exact Module.finite_def.2 hfg
  obtain ⟨o'', e'', hnb'', hM⟩ := derivMat_degBound F S hsp hinv (ktW P.O exp η) hD (by
    rw [tp_ktW]
    cases exp
    · simp
    · exact (natDegree_C_mul_le _ _).trans natDegree_X_le)
  rw [hnb] at hnb' hnb''
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hnb')
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hnb'')
  cases exp
  · exact rdeAuto_complete_prim R F fs prdeR η o e fr gs S.hfs S.hθ hD hW hinv hl hs hd hli hint
      hnorm hgs hfr hM hO he Z c hc' hZ
  · exact rdeAuto_complete_exp R F fs prdeR η o e fr gs S.hfs S.hθ hD hW (hηok rfl) hinv hl hs hd
      hli hint hnorm hgs hfr hM hO he Z c hc' hZ

end VerifiedRisch.R2
