import VerifiedRisch.R2AbhRbar
import VerifiedRisch.R2RedProj
import VerifiedRisch.R2SModel

/-!
# Abhyankar, parts B1 and B2: the residue algebra of the `s`-curve is reduced

B1 (`SB.fac_rbar_isReduced`): every factor field of the `s`-curve ring
`B = K(s)[Y]/(f(sᴱ, Y))` (`SB`), with `E = lcm(1, …, n)`, is generated over `K(s)` by the image of
`Y`, a root of the monic `f(sᴱ, Y) ∈ K[s][Y]`; so its residue algebra at infinity is reduced
(`abhyankar_field`).

B2 (`rbar_isReduced_of_factors`): for a reduced Artinian algebra over `K[t]` in which every nonzero
polynomial is a unit, `R̄ = O_∞/(1/t)` is reduced as soon as the `R̄` of every factor field is
(integrality at infinity is checked factor by factor, `intInf_iff_forall_factor`).
Together: `SB.rbar_isReduced`.
-/

open Polynomial IntermediateField

set_option linter.unusedSectionVars false

namespace VerifiedRisch.R2

section Factors

variable {K : Type*} [Field K] {R : Type*} [CommRing R] [Algebra K[X] R] [NzUnit K R]

/-- Nonzero polynomials stay units, hence nonzero, in a factor field. -/
instance Fac.nzUnit (I : MaximalSpectrum R) : NzUnit K (Fac R I) :=
  ⟨fun _ hp ↦ (NzUnit.isUnit_algebraMap (L := R) hp).map (Fac.mk I)⟩

instance Fac.faithfulSMul_poly (I : MaximalSpectrum R) : FaithfulSMul K[X] (Fac R I) := by
  rw [faithfulSMul_iff_algebraMap_injective, injective_iff_map_eq_zero]
  intro p hp
  by_contra h
  exact (NzUnit.isUnit_algebraMap (L := Fac R I) h).ne_zero hp

lemma Fac.mk_tE (I : MaximalSpectrum R) : Fac.mk I (tE K R) = tE K (Fac R I) := rfl

variable [FaithfulSMul K[X] R] [Algebra K R] [IsScalarTower K K[X] R] [IsReduced R]
  [IsArtinianRing R]

/-- **B2: `R̄` is reduced when the `R̄` of every factor field is.** -/
theorem rbar_isReduced_of_factors (h : ∀ I : MaximalSpectrum R, IsReduced (RBar K (Fac R I))) :
    IsReduced (RBar K R) := by
  rw [isReduced_iff]
  rintro x ⟨m, hm⟩
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton'] at hm
  obtain ⟨w, hw⟩ := hm
  have hw' : (w : R) * zMap K R X = (x : R) ^ m := congrArg Subtype.val hw
  have key : ∀ I : MaximalSpectrum R, IntInf K (Fac R I) (Fac.mk I ((x : R) * tE K R)) := by
    intro I
    have hxI : Fac.mk I (x : R) ∈ oInf K (Fac R I) := (intInf_iff_forall_factor (x : R)).1 x.2 I
    have hwI : Fac.mk I (w : R) ∈ oInf K (Fac R I) := (intInf_iff_forall_factor (w : R)).1 w.2 I
    set xI : oInf K (Fac R I) := ⟨_, hxI⟩
    set wI : oInf K (Fac R I) := ⟨_, hwI⟩
    have hpow : xI ^ m = wI * zO K (Fac R I) := Subtype.ext (by
      show Fac.mk I (x : R) ^ m = Fac.mk I (w : R) * zMap K (Fac R I) X
      rw [← map_pow, ← hw', map_mul, zMap_mk])
    have hnil : IsNilpotent (Ideal.Quotient.mk (Ideal.span {zO K (Fac R I)}) xI) :=
      ⟨m, by rw [← map_pow, hpow, Ideal.Quotient.eq_zero_iff_mem]
             exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)⟩
    have h0 := (h I).eq_zero _ hnil
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton'] at h0
    obtain ⟨a, ha⟩ := h0
    have ha' : (a : Fac R I) * zMap K (Fac R I) X = Fac.mk I (x : R) := congrArg Subtype.val ha
    have hu : zMap K (Fac R I) X * tE K (Fac R I) = 1 := by
      rw [zMap_X]; exact Ring.inverse_mul_cancel _ tE_isUnit
    have : Fac.mk I ((x : R) * tE K R) = a := by
      rw [map_mul, Fac.mk_tE, ← ha', mul_assoc, hu, mul_one]
    rw [this]; exact a.2
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton']
  refine ⟨⟨(x : R) * tE K R, (intInf_iff_forall_factor _).2 key⟩, Subtype.ext ?_⟩
  show (x : R) * tE K R * zMap K R X = x
  rw [zMap_X, mul_assoc, Ring.mul_inverse_cancel _ tE_isUnit, mul_one]

end Factors

section SCurve

variable (K : Type*) [Field K] (k : ℕ) (p : ℕ → K[X])

/-- The monic equation `Yᵏ⁺¹ + Σ pⱼ(t) Yʲ` over `K[t]`. -/
noncomputable def gPoly : K[X][X] :=
  X ^ (k + 1) + ∑ j ∈ Finset.range (k + 1), C (p j) * X ^ j

lemma gPoly_tail_lt : (∑ j ∈ Finset.range (k + 1), C (p j) * X ^ j).degree <
    ((k + 1 : ℕ) : WithBot ℕ) := by
  refine lt_of_le_of_lt (Polynomial.degree_sum_le _ _) ?_
  rw [Finset.sup_lt_iff (WithBot.bot_lt_coe _)]
  intro j hj
  refine lt_of_le_of_lt (Polynomial.degree_C_mul_X_pow_le _ _) ?_
  exact_mod_cast Finset.mem_range.1 hj

lemma gPoly_monic : (gPoly K k p).Monic :=
  Polynomial.monic_X_pow_add (by simpa using gPoly_tail_lt K k p)

lemma gPoly_natDegree : (gPoly K k p).natDegree = k + 1 := by
  unfold gPoly
  rw [Polynomial.natDegree_add_eq_left_of_degree_lt (by
    rw [Polynomial.degree_X_pow]; exact gPoly_tail_lt K k p), Polynomial.natDegree_X_pow]

/-- `sPoly` is `gPoly` spread (`t ↦ sᴱ`) and read over `K(s)`. -/
lemma sPoly_eq_gPoly (E : ℕ) :
    sPoly K k E p = ((gPoly K k p).map (expand K E : K[X] →+* K[X])).map
      (algebraMap K[X] (RatFunc K)) := by
  simp [sPoly, gPoly, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_sum,
    Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X]

variable {K k p} {E : ℕ}

/-- In a factor field of `B`, the image of `Y` is a root of `gPoly(sᴱ, Y)`. -/
lemma SB.aeval_fac_Y (I : MaximalSpectrum (SB K k E p)) :
    aeval (Fac.mk I (SB.Y : SB K k E p)) ((gPoly K k p).map (expand K E : K[X] →+* K[X])) = 0 := by
  rw [← Fac.mkₐ_apply I K[X], Polynomial.aeval_algHom_apply,
    ← Polynomial.aeval_map_algebraMap (RatFunc K), ← sPoly_eq_gPoly, SB.Y,
    AdjoinRoot.aeval_eq, AdjoinRoot.mk_self, map_zero]

/-- A factor field of `B` is generated over `K(s)` by the image of `Y`. -/
lemma SB.fac_mem_adjoin (I : MaximalSpectrum (SB K k E p)) (z : Fac (SB K k E p) I) :
    z ∈ K⟮algebraMap K[X] (Fac (SB K k E p) I) X⟯⟮Fac.mk I (SB.Y : SB K k E p)⟯ := by
  obtain ⟨T, hTy, -⟩ := TCurve.ofRoot (L := Fac (SB K k E p) I) _
    ((gPoly_monic K k p).map _) _ (SB.aeval_fac_Y I)
  have hpol : ∀ q : K[X], algebraMap K[X] (Fac (SB K k E p) I) q ∈
      K⟮algebraMap K[X] (Fac (SB K k E p) I) X⟯⟮Fac.mk I (SB.Y : SB K k E p)⟯ := by
    intro q; have := T.alg_mem q; rwa [T.hx, hTy] at this
  have hY : Fac.mk I (SB.Y : SB K k E p) ∈
      K⟮algebraMap K[X] (Fac (SB K k E p) I) X⟯⟮Fac.mk I (SB.Y : SB K k E p)⟯ :=
    mem_adjoin_simple_self _ _
  have hrat : ∀ c : RatFunc K, algebraMap (RatFunc K) (Fac (SB K k E p) I) c ∈
      K⟮algebraMap K[X] (Fac (SB K k E p) I) X⟯⟮Fac.mk I (SB.Y : SB K k E p)⟯ := by
    intro c
    rw [← RatFunc.num_div_denom c, map_div₀, ← IsScalarTower.algebraMap_apply,
      ← IsScalarTower.algebraMap_apply]
    exact div_mem (hpol _) (hpol _)
  obtain ⟨b, rfl⟩ := Fac.mk_surjective I z
  obtain ⟨q, rfl⟩ := AdjoinRoot.mk_surjective b
  rw [← AdjoinRoot.aeval_eq]
  change Fac.mkₐ I (RatFunc K) (aeval (AdjoinRoot.root (sPoly K k E p)) q) ∈ _
  rw [← Polynomial.aeval_algHom_apply, aeval_eq_sum_range]
  refine sum_mem fun i _ ↦ ?_
  rw [Algebra.smul_def]
  exact mul_mem (hrat _) (pow_mem hY _)

variable [Differential K] [CharZero K]

/-- **B1: every factor field of the `s`-curve ring has a reduced `R̄`** (`E = lcm(1, …, k + 1)`). -/
theorem SB.fac_rbar_isReduced (I : MaximalSpectrum (SB K k (lcmUpTo (k + 1)) p)) :
    IsReduced (RBar K (Fac (SB K k (lcmUpTo (k + 1)) p) I)) := by
  have : CharZero (Fac (SB K k (lcmUpTo (k + 1)) p) I) :=
    charZero_of_injective_algebraMap (algebraMap K _).injective
  have h := abhyankar_field (gPoly K k p) (gPoly_monic K k p) (Fac.mk I SB.Y)
    (by rw [gPoly_natDegree]; exact SB.aeval_fac_Y I) (SB.fac_mem_adjoin I)
  exact h

/-- **B1 + B2: the residue algebra at infinity of the `s`-curve is reduced** for
`E = lcm(1, …, k + 1)`, when its equation is separable. -/
theorem SB.rbar_isReduced (hsep : (sPoly K k (lcmUpTo (k + 1)) p).Separable) :
    IsReduced (RBar K (SB K k (lcmUpTo (k + 1)) p)) := by
  have : IsReduced (SB K k (lcmUpTo (k + 1)) p) := SB.isReduced_of_squarefree _ hsep.squarefree
  exact rbar_isReduced_of_factors SB.fac_rbar_isReduced

end SCurve

end VerifiedRisch.R2
