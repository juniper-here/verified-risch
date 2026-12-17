import VerifiedRisch.R2Frac
import VerifiedRisch.R2RedDiscr
import Mathlib.RingTheory.DedekindDomain.IntegralClosure

/-!
# Round 2 computes an integral basis (milestone 2, step 4)

Let `L = F(θ)`, with `F` the fraction field of `K[t]`, `θ` a root of the monic
`F(Y) = Yⁿ + Σ f_j Y^j` over `K[t]` whose powers `1, θ, …, θ^(n-1)` span `L` over `F`
(`Setup` and `hsp`), and `L/F` separable.

* `intBasis_spec`: whatever `intBasis` returns is a good order whose span is exactly the
  integral closure of `K[t]` in `L`.
* `intBasis_halts`: some fuel makes `intBasis` return.
-/

open Polynomial

set_option linter.unusedSectionVars false

namespace VerifiedRisch.R2

open GPoly Ech Round2

variable {α K : Type*} [Field K] [Differential K] [CharZero K] {O : COps α} {M : CField α K O}
variable {L : Type*} [CommRing L] [IsReduced L] [Algebra K[X] L] [NzUnit K L] {θ : L} {k : ℕ}
variable (F : Type*) [Field F] [Algebra K[X] F] [IsFractionRing K[X] F] [Algebra F L]
  [IsScalarTower K[X] F L]
variable {fs : Row α} (S : Setup M θ k fs)
  (hsp : ⊤ ≤ Submodule.span F (Set.range fun i : Fin (k + 1) ↦ θ ^ (i : ℕ)))

/-- The basis `1, θ, …, θ^(n-1)` of `L` over `F`. -/
noncomputable def fbasis : Module.Basis (Fin (k + 1)) F L :=
  Module.Basis.mk ((LinearIndependent.iff_fractionRing K[X] F).1 S.hli) hsp

/-- The power basis `θ` of `L` over `F`. -/
noncomputable def fpb : PowerBasis F L where
  gen := θ
  dim := k + 1
  basis := fbasis F S hsp
  basis_eq_pow i := by simp [fbasis]

lemma fbasis_eq (i : Fin (k + 1)) : fbasis F S hsp i = (pbasis S i : L) := by
  simp [fbasis, pbasis_apply]

lemma discr_fbasis :
    Algebra.discr F (fbasis F S hsp) = algebraMap K[X] F (toPoly M (disc O (k + 1) fs)) := by
  rw [disc_eq S, discr_coe (pbasis S) (fbasis F S hsp) (fbasis_eq F S hsp)]

variable [Algebra.IsSeparable F L]

include S hsp in
lemma disc_ne_zero : toPoly M (disc O (k + 1) fs) ≠ 0 := by
  have := Module.Finite.of_basis (fbasis F S hsp)
  have := IsArtinianRing.of_finite F L
  have : CharZero F := charZero_of_injective_algebraMap (IsFractionRing.injective K[X] F)
  intro h0
  apply discr_ne_zero_red (fbasis F S hsp)
  rw [discr_fbasis, h0, map_zero]

include S hsp in
/-- **The discriminant puts every integral element into `K[t][θ]`.** -/
lemma disc_mul_mem {x : L} (hx : IsIntegral K[X] x) :
    algebraMap K[X] L (toPoly M (disc O (k + 1) fs)) * x ∈ Algebra.adjoin K[X] {θ} := by
  have := Module.Finite.of_basis (fbasis F S hsp)
  have := IsArtinianRing.of_finite F L
  have : CharZero F := charZero_of_injective_algebraMap (IsFractionRing.injective K[X] F)
  have hint : IsIntegral K[X] (fpb F S hsp).gen := (inv_ord0 S).int θ (inv_ord0 S).hθ
  have h : Algebra.discr F (fbasis F S hsp) • x ∈ Algebra.adjoin K[X] {θ} :=
    discr_mul_isIntegral_mem_adjoin_red (R := K[X]) (F := F) hint hx
  rw [discr_fbasis, algebraMap_smul, Algebra.smul_def] at h
  exact h

include S hsp in
/-- **Round 2 is correct**: what `intBasis` returns spans the integral closure of `K[t]`. -/
theorem intBasis_spec {fuel : ℕ} {o : Ord α} (h : intBasis O (k + 1) fs fuel = some o) :
    Good M k o ∧ ∀ x, x ∈ ordOf M θ k o ↔ IsIntegral K[X] x := by
  obtain ⟨hp0, hsq, s, hDs⟩ := sqf_spec M _ (disc_ne_zero F S hsp)
  have := isReduced_quot hsq
  obtain ⟨Ob', I', hle, hP⟩ := loop_spec S _ hp0 (discRad O (k + 1) fs) rfl fuel (inv_ord0 S) h
  refine ⟨I'.good, fun x ↦ ⟨fun hx ↦ I'.int x ((I'.span x).2 hx), fun hx ↦ ?_⟩⟩
  exact (I'.span x).1 (mem_of_pMax hP hDs hx (hle (disc_mul_mem F S hsp hx)))

include S hsp in
/-- **Round 2 halts**: some fuel makes `intBasis` return. -/
theorem intBasis_halts : ∃ fuel o, intBasis O (k + 1) fs fuel = some o := by
  obtain ⟨hp0, hsq, -⟩ := sqf_spec M _ (disc_ne_zero F S hsp)
  have := isReduced_quot hsq
  have := Module.Finite.of_basis (fbasis F S hsp)
  have := IsArtinianRing.of_finite F L
  have : CharZero F := charZero_of_injective_algebraMap (IsFractionRing.injective K[X] F)
  have : IsNoetherian K[X] (integralClosure K[X] L) :=
    isNoetherian_integralClosure_red ((inv_ord0 S).int θ (inv_ord0 S).hθ)
      (d := toPoly M (disc O (k + 1) fs))
      (NzUnit.isUnit_algebraMap (disc_ne_zero F S hsp))
      fun x hx ↦ disc_mul_mem F S hsp hx
  exact loop_halts S _ hp0 (discRad O (k + 1) fs) rfl (inv_ord0 S)

end VerifiedRisch.R2
