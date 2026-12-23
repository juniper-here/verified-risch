import VerifiedRisch.R2InfXSpec
import VerifiedRisch.R2SRes
import VerifiedRisch.R2AbhFac
import VerifiedRisch.R2AbhLcm

/-!
# Abhyankar, part B3: the Abhyankar property holds

`abhyankar`: for a curve with a `Setup` of degree `n = k + 1 ≥ 2`, `E = lcm(1, …, n)` is in
`eCands n`, `ramData` succeeds for it, and the residue algebra `R̄ₛ` of the `s`-curve (with the
basis `sResAlg` gives, whose table is `resTableG` of the `s`-curve) is reduced
(`SB.rbar_isReduced`). This discharges the hypothesis `hab` of `xOracle_spec`.
-/

open Polynomial

set_option linter.unusedSectionVars false

namespace VerifiedRisch.R2

open GPoly Ech Round2

universe u

variable {β : Type*} {K : Type u} [Field K] [Differential K] {O : COps (GFrac β)}
  (M : CField (GFrac β) K O)

/-- `ramData` succeeds as soon as the normal basis of the `s`-curve is found. -/
lemma ramData_eq_some {n : ℕ} {fs : Row (GFrac β)} {exp : Bool} {η : GFrac β}
    {o : Ord (GFrac β)} {e : List ℤ} {E : ℕ} {oS : Ord (GFrac β)} {eS : List ℤ}
    (h : normBasis O n (fs.map (spread O E)) = some (oS, eS)) :
    ∃ r, ramData O n fs exp η o e E = some r ∧ r.fsS = fs.map (spread O E) ∧ r.oS = oS ∧
      r.eS = eS := by
  unfold ramData
  simp only [Option.pure_def, Option.bind_eq_bind, h, Option.bind_some]
  exact ⟨_, rfl, rfl, rfl, rfl⟩

variable [CharZero K] {L : Type u} [CommRing L] [IsReduced L] [IsArtinianRing L]
  [Algebra K[X] L] [FaithfulSMul K[X] L]
  {θ : L} {k : ℕ} {fs : Row (GFrac β)}
  (F : Type*) [Field F] [Algebra K[X] F] [IsFractionRing K[X] F] [Algebra F L]
  [IsScalarTower K[X] F L] [Algebra.IsSeparable F L] [FiniteDimensional F L]

include F in
/-- **Abhyankar** (B3): for a curve with a `Setup` (in a reduced algebra, a field or a finite
product of fields) of degree `k + 1 ≥ 2`, some `E ∈ eCands (k + 1)`
(namely `lcm(1, …, k + 1)`) has an `s`-curve whose residue algebra is reduced. -/
theorem abhyankar (S : Setup M θ k fs) (hk : 1 ≤ k) (o : Ord (GFrac β)) (e : List ℤ)
    (exp : Bool) (η : GFrac β) : AbhyankarProp (K := K) M (k + 1) fs o e exp η := by
  have hE : 0 < lcmUpTo (k + 1) := lcmUpTo_pos _
  have hsep := sPoly_separable M hE F S
  obtain ⟨oS, eS, hnbS, N, hres, -⟩ := sResAlg M hE fs S.hfs hsep exp η
  obtain ⟨r, hr, h1, h2, h3⟩ :=
    ramData_eq_some (O := O) (n := k + 1) (exp := exp) (η := η) (o := o) (e := e) hnbS
  refine ⟨lcmUpTo (k + 1), lcmUpTo_mem_eCands (by omega), r, hr,
    RBar K (SB K k (lcmUpTo (k + 1)) (rsem M fs)), _, _, N.rbarBasis, ?_,
    SB.rbar_isReduced hsep⟩
  rw [h1, h2, h3]
  exact hres.table

end VerifiedRisch.R2
