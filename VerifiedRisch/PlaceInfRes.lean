import VerifiedRisch.PlaceInf
import VerifiedRisch.R2RbarBasis

/-!
# Reading residues at one place over infinity

Let `u ∈ O_∞` be `1` at the place `P` and `0` at the other places over infinity. An element `y` without a pole at `P` can have poles at the
others. If `zᴮ y ∈ O_∞` (`z = 1/t`), then `uⁿᴮ y ∈ O_∞`, with `n` the dimension of the residue algebra, and its residue at `P` is that of
`y` (`residue_mul_pow`). The reason: `uⁿ` vanishes at the other places at least as much as `z` (`val_pow_le`).
-/

open Polynomial Differential IsDedekindDomain WithZero

set_option linter.unusedSectionVars false

namespace VerifiedRisch.R2

variable {K : Type*} [Field K] [Differential K] [CharZero K] {L : Type*} [Field L] [Differential L] [Algebra K[X] L] [FaithfulSMul K[X] L] [NzUnit K L] [Algebra K L]
  [IsScalarTower K K[X] L] [IsDedekindDomain (integralClosure K[X] (AtInf L))]
  [IsFractionRing (integralClosure K[X] (AtInf L)) (AtInf L)]

local notation "BI" => integralClosure K[X] (AtInf L)
local notation "aX" => algebraMap K[X] (integralClosure K[X] (AtInf L)) X
local notation "mkR" => Ideal.Quotient.mk (Ideal.span {zO K L})

/-- A place over infinity contains `p(1/t)` exactly when `p(0) = 0`. -/
lemma atZ_of_mem {v : HeightOneSpectrum BI} (hv : aX ∈ v.asIdeal) : AtZ v := fun q ↦ by
  constructor
  · intro hq
    rw [X_dvd_iff]
    by_contra h0
    have h1 : algebraMap K[X] BI (C (q.coeff 0)) ∈ v.asIdeal := by
      have : algebraMap K[X] BI (C (q.coeff 0)) = algebraMap K[X] BI q - aX * algebraMap K[X] BI (divX q) := by
        rw [← map_mul, ← map_sub]; congr 1; linear_combination X_mul_divX_add q
      rw [this]; exact v.asIdeal.sub_mem hq (v.asIdeal.mul_mem_right _ hv)
    refine v.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h1 ?_)
    exact (isUnit_C.2 (isUnit_iff_ne_zero.2 h0)).map _
  · rintro ⟨r, rfl⟩
    rw [map_mul]; exact v.asIdeal.mul_mem_right _ hv

/-- The ideal of the residue algebra that a place over infinity defines. -/
noncomputable def idealOfPlace (v : HeightOneSpectrum BI) (hv : aX ∈ v.asIdeal) : Ideal (oInf K L) where
  carrier := {x | v.valuation (AtInf L) (toInf (x : L)) < 1}
  zero_mem' := by
    change v.valuation (AtInf L) (0 : AtInf L) < 1
    simp
  add_mem' {x y} hx hy := (Valuation.map_add (v.valuation (AtInf L)) (toInf (x : L)) (toInf (y : L))).trans_lt (max_lt hx hy)
  smul_mem' c x hx := by
    change v.valuation (AtInf L) (toInf (c : L) * toInf (x : L)) < 1
    rw [Valuation.map_mul]
    exact (mul_le_of_le_one_left' (val_le_one_of_intInf c.2 v (atZ_of_mem hv))).trans_lt hx

lemma mem_idealOfPlace {v : HeightOneSpectrum BI} (hv : aX ∈ v.asIdeal) {x : oInf K L} :
    x ∈ idealOfPlace v hv ↔ v.valuation (AtInf L) (toInf (x : L)) < 1 := Iff.rfl

/-- Modulo the place, every element of `O_∞` is integral over `K[1/t]`. -/
lemma exists_biO_sub_mem {v : HeightOneSpectrum BI} (hv : aX ∈ v.asIdeal) (x : oInf K L) :
    ∃ b : BI, x - biO b ∈ idealOfPlace v hv := by
  obtain ⟨s, hs, h⟩ := x.2
  set b' : BI := ⟨toInf (zMap K L s * x), h⟩
  set c : K[X] := C (s.coeff 0)⁻¹
  have hq : algebraMap K[X] BI (1 - c * s) ∈ v.asIdeal := (atZ_of_mem hv _).2 (X_dvd_iff.2 (by
    simp [c, mul_coeff_zero, inv_mul_cancel₀ hs]))
  refine ⟨algebraMap K[X] BI c * b', ?_⟩
  have e : toInf ((x - biO (algebraMap K[X] BI c * b') : oInf K L) : L) =
      algebraMap BI (AtInf L) (algebraMap K[X] BI (1 - c * s)) * toInf (x : L) := by
    show (x : L) - zMap K L c * (zMap K L s * x) = zMap K L (1 - c * s) * x
    rw [map_sub, map_one, map_mul]; ring
  rw [mem_idealOfPlace, e, Valuation.map_mul]
  exact mul_lt_one_of_lt_of_le ((v.valuation_lt_one_iff_mem (K := AtInf L) _).2 hq) (val_le_one_of_intInf x.2 v (atZ_of_mem hv))

lemma biO_mem_idealOfPlace {v : HeightOneSpectrum BI} (hv : aX ∈ v.asIdeal) {b : BI} :
    biO b ∈ idealOfPlace v hv ↔ b ∈ v.asIdeal := v.valuation_lt_one_iff_mem (K := AtInf L) b

lemma idealOfPlace_isMaximal (v : HeightOneSpectrum BI) (hv : aX ∈ v.asIdeal) : (idealOfPlace v hv).IsMaximal := by
  rw [Ideal.isMaximal_iff]
  refine ⟨fun h ↦ ?_, fun J x hJ hx hxJ ↦ ?_⟩
  · have : v.valuation (AtInf L) (1 : AtInf L) < 1 := h
    simp at this
  obtain ⟨b, hb⟩ := exists_biO_sub_mem hv x
  have hbv : b ∉ v.asIdeal := fun h ↦ hx (by
    have := (idealOfPlace v hv).add_mem hb ((biO_mem_idealOfPlace hv).2 h)
    rwa [sub_add_cancel] at this)
  obtain ⟨-, hmax⟩ := Ideal.isMaximal_iff.1 v.isMaximal
  have h1 := hmax (v.asIdeal ⊔ Ideal.span {b}) b le_sup_left hbv (Ideal.mem_sup_right (Ideal.mem_span_singleton_self b))
  obtain ⟨m, hm, y, hy, hmy⟩ := Submodule.mem_sup.1 h1
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 hy
  have e : (1 : oInf K L) = biO m + (biO c * x - biO c * (x - biO b)) := by
    rw [← map_one biO, ← hmy, map_add, map_mul]; ring
  rw [e]
  exact J.add_mem (hJ ((biO_mem_idealOfPlace hv).2 hm)) (J.sub_mem (J.mul_mem_left _ hxJ) (J.mul_mem_left _ (hJ hb)))

/-- The maximal ideal of the residue algebra that a place over infinity defines. -/
lemma exists_rbar_maximal (v : HeightOneSpectrum BI) (hv : aX ∈ v.asIdeal) :
    ∃ I : Ideal (RBar K L), I.IsMaximal ∧ ∀ x : oInf K L, mkR x ∈ I ↔ v.valuation (AtInf L) (toInf (x : L)) < 1 := by
  have hz : Ideal.span {zO K L} ≤ idealOfPlace v hv := by
    rw [Ideal.span_singleton_le_iff_mem]
    exact (biO_mem_idealOfPlace hv).2 hv
  have hker : RingHom.ker mkR ≤ idealOfPlace v hv := by rwa [Ideal.mk_ker]
  have := idealOfPlace_isMaximal v hv
  have hc : (Ideal.map mkR (idealOfPlace v hv)).comap mkR = idealOfPlace v hv :=
    (Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective _).trans (by
      rw [sup_eq_left]; exact hker)
  refine ⟨Ideal.map mkR (idealOfPlace v hv), ?_, fun x ↦ ?_⟩
  · refine (Ideal.map_eq_top_or_isMaximal_of_surjective _ Ideal.Quotient.mk_surjective this).resolve_left fun h ↦ ?_
    rw [h, Ideal.comap_top] at hc
    exact this.ne_top hc.symm
  · rw [← Ideal.mem_comap, hc, mem_idealOfPlace]

lemma val_oInf_const {v : HeightOneSpectrum BI} (hv : aX ∈ v.asIdeal) {c : K} (hc : c ≠ 0) :
    v.valuation (AtInf L) (toInf ((algebraMap K (oInf K L) c : oInf K L) : L)) = 1 := by
  have hle : ∀ d : K, v.valuation (AtInf L) (toInf ((algebraMap K (oInf K L) d : oInf K L) : L)) ≤ 1 := fun d ↦
    val_le_one_of_intInf (algebraMap K (oInf K L) d).2 v (atZ_of_mem hv)
  refine le_antisymm (hle c) (not_lt.1 fun h ↦ ?_)
  have h1 := mul_lt_one_of_lt_of_le h (hle c⁻¹)
  rw [← Valuation.map_mul] at h1
  have : toInf ((algebraMap K (oInf K L) c : oInf K L) : L) * toInf ((algebraMap K (oInf K L) c⁻¹ : oInf K L) : L) = 1 := by
    show ((algebraMap K (oInf K L) c * algebraMap K (oInf K L) c⁻¹ : oInf K L) : L) = 1
    rw [← map_mul, mul_inv_cancel₀ hc, map_one]; rfl
  rw [this, map_one] at h1
  exact lt_irrefl _ h1

/-- `u` vanishes at the place, so `uⁿ` vanishes there at least as much as `1/t`. -/
lemma val_pow_le [Module.Finite K (RBar K L)] {v : HeightOneSpectrum BI} (hv : aX ∈ v.asIdeal) {u : oInf K L}
    (hu : v.valuation (AtInf L) (toInf (u : L)) < 1) {n : ℕ} (hn : Module.finrank K (RBar K L) ≤ n) :
    v.valuation (AtInf L) (toInf (u : L)) ^ n ≤ v.valuation (AtInf L) (toInf (zO K L : L)) := by
  set ν := v.valuation (AtInf L)
  have hle : ∀ x : oInf K L, ν (toInf (x : L)) ≤ 1 := fun x ↦ val_le_one_of_intInf x.2 v (atZ_of_mem hv)
  have hmul : ∀ x y : oInf K L, ν (toInf ((x * y : oInf K L) : L)) = ν (toInf (x : L)) * ν (toInf (y : L)) := fun x y ↦
    Valuation.map_mul ν _ _
  have hpow : ∀ (x : oInf K L) (m : ℕ), ν (toInf ((x ^ m : oInf K L) : L)) = ν (toInf (x : L)) ^ m := fun x m ↦
    map_pow ν _ _
  have hint : IsIntegral K (mkR u) := Algebra.IsIntegral.isIntegral _
  have hp0 := minpoly.ne_zero hint
  have hdeg : (minpoly K (mkR u)).natDegree ≤ n := (minpoly.natDegree_le _).trans hn
  have hroot := minpoly.aeval K (mkR u)
  obtain ⟨s, g, hg, hpg⟩ := WfDvdMonoid.max_power_factor hp0 (irreducible_X (R := K))
  rw [hpg] at hdeg hroot
  have hg0 : g ≠ 0 := by rintro rfl; exact hg (dvd_zero _)
  have hs : s ≤ n := by
    rw [natDegree_mul (pow_ne_zero _ X_ne_zero) hg0, natDegree_X_pow] at hdeg; omega
  -- `uˢ g(u)` is a multiple of `1/t`
  have h1 : mkR (u ^ s * aeval u g) = 0 := by
    have : mkR (aeval u (X ^ s * g)) = aeval (mkR u) (X ^ s * g) :=
      (Polynomial.aeval_algHom_apply (Ideal.Quotient.mkₐ K (Ideal.span {zO K L})) u _).symm
    rw [hroot, map_mul, map_pow, aeval_X] at this
    exact this
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 (Ideal.Quotient.eq_zero_iff_mem.1 h1)
  -- `g(u)` is a unit at the place
  have h2 : ν (toInf ((aeval u g : oInf K L) : L)) = 1 := by
    have e : aeval u g = algebraMap K (oInf K L) (g.coeff 0) + u * aeval u (divX g) := by
      conv_lhs => rw [← X_mul_divX_add g]
      rw [map_add, map_mul, aeval_X, aeval_C, add_comm]
    have h3 : ν (toInf ((u * aeval u (divX g) : oInf K L) : L)) < 1 := by
      rw [hmul]; exact mul_lt_one_of_lt_of_le hu (hle _)
    have h4 := val_oInf_const hv (c := g.coeff 0) fun h ↦ hg (X_dvd_iff.2 h)
    rw [e]
    show ν (toInf ((algebraMap K (oInf K L) (g.coeff 0) : oInf K L) : L) + toInf ((u * aeval u (divX g) : oInf K L) : L)) = 1
    rw [Valuation.map_add_eq_of_lt_left _ (by rw [h4]; exact h3), h4]
  have h5 := congrArg (fun x : oInf K L ↦ ν (toInf (x : L))) hc
  simp only [hmul, hpow, h2, mul_one] at h5
  calc ν (toInf (u : L)) ^ n ≤ ν (toInf (u : L)) ^ s := pow_le_pow_right_of_le_one' (hle u) hs
    _ = ν (toInf (c : L)) * ν (toInf (zO K L : L)) := h5.symm
    _ ≤ _ := mul_le_of_le_one_left' (hle c)

variable [Module.Finite K[X] (integralClosure K[X] (AtInf L))] {k : Type*} [Field k] [Algebra K k] {ρ : oInf K L →ₐ[K] k}
  (hz : ρ (zO K L) = 0)

include hz in
/-- **Reading the residue at one place.** -/
theorem residue_mul_pow [Module.Finite K (RBar K L)] {u : oInf K L} (hu1 : ρ u = 1)
    (hu0 : ∀ v : HeightOneSpectrum BI, aX ∈ v.asIdeal → v ≠ placeOfRes ρ hz → v.valuation (AtInf L) (toInf (u : L)) < 1)
    {n : ℕ} (hn : Module.finrank K (RBar K L) ≤ n) {y : L} (hy : valOfRes hz y ≤ 1) {B : ℕ} (hB : (zO K L : L) ^ B * y ∈ oInf K L) :
    ∃ h : (u : L) ^ (n * B) * y ∈ oInf K L, resOfRes ρ y = ρ ⟨_, h⟩ := by
  have hmem : (u : L) ^ (n * B) * y ∈ oInf K L := by
    refine intInf_of_val fun v hv ↦ ?_
    have hvX : aX ∈ v.asIdeal := (hv X).2 dvd_rfl
    set ν := v.valuation (AtInf L)
    show ν (toInf (u : L) ^ (n * B) * toInf y) ≤ 1
    rw [Valuation.map_mul, map_pow]
    by_cases h : v = placeOfRes ρ hz
    · subst h
      exact mul_le_one' (pow_le_one' (val_le_one_of_intInf u.2 _ hv) _) hy
    · have h1 : ν (toInf (zO K L : L) ^ B * toInf y) ≤ 1 := val_le_one_of_intInf hB v hv
      rw [Valuation.map_mul, map_pow] at h1
      refine le_trans ?_ h1
      rw [pow_mul]
      exact mul_le_mul_left (pow_le_pow_left' (val_pow_le hvX (hu0 v hvX h) hn) B) _
  refine ⟨hmem, ?_⟩
  obtain ⟨m, d, hd, h⟩ := exists_frac hz hy
  rw [resOfRes_eq hd h, eq_comm, eq_div_iff hd, ← map_mul]
  have e : (⟨_, hmem⟩ * biO d : oInf K L) = u ^ (n * B) * biO m := by
    ext
    push_cast
    rw [← h]; ring
  rw [e, map_mul, map_pow, hu1, one_pow, one_mul]

end VerifiedRisch.R2
