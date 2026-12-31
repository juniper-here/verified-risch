import VerifiedRisch.R2CoverWDiv
import VerifiedRisch.R2ConstBase
import VerifiedRisch.R2CoverResB
import VerifiedRisch.ExtLevel

/-!
# Residue fields without new constants

`PlcResCl` asks that the residue field of every place over `e` and infinity keep the monic irreducible
polynomials with constant coefficients irreducible. It follows when the residue fields, presented as `K[Y]/(m)`
(`resFields`), have no constants outside `K` (`NoNewAlg`).

* `irreducible_map_of_const`: over a differential field `E ⊇ K` whose constants lie in `K`, a monic
  irreducible `f` with constant coefficients stays irreducible. A monic factor `g` of `f = g h` has
  `g ∣ g^D h` (`D` the derivation of the coefficients, `f^D = 0`), `g` and `h` are coprime (`f` is
  separable), so `g ∣ g^D`, and `g^D = 0` by degree: the coefficients of `g` are constants, so in `K`.
* `resCl_of_surj`: if `B → E` is onto with kernel the elements of valuation `< 1`, and every element without
  pole is congruent to one of `B`, the residue field of the valuation is `E`.
* `resW`: the residue polynomials `m` of the places over the factors of `e` and over infinity, monic and
  irreducible (`resW_irr`); **`plcResCl_of_places`**: if the `K[Y]/(m)` that present the residue fields of the places
  over `e` and infinity have no new constants, `PlcResCl` holds.
-/

open Polynomial Differential IsDedekindDomain

set_option linter.unusedSectionVars false

namespace VerifiedRisch.R2

open GPoly Ech

/-! ### Polynomials with constant coefficients -/

/-- **Over a differential field whose constants lie in `K`, a monic irreducible polynomial with
constant coefficients stays irreducible.** -/
theorem irreducible_map_of_const {K E : Type*} [Field K] [Differential K] [CharZero K] [Field E]
    [Differential E] [Algebra K E] [DifferentialAlgebra K E]
    (hE : ∀ a : E, a′ = 0 → a ∈ Set.range (algebraMap K E)) {f : K[X]} (hm : f.Monic)
    (hi : Irreducible f) (hc : ∀ n, (f.coeff n)′ = 0) : Irreducible (f.map (algebraMap K E)) := by
  refine irreducible_map_of_lifts hm hi fun g hg hdvd ↦ ?_
  obtain ⟨h, hgh⟩ := hdvd
  have hsep : (g * h).Separable := hgh ▸ hi.separable.map
  have hcop : IsCoprime g h := hsep.isCoprime
  have h0 : Differential.mapCoeffs (g * h) = 0 := by
    rw [← hgh]
    exact Polynomial.ext fun n ↦ by
      rw [Differential.coeff_mapCoeffs, coeff_map, deriv_algebraMap, hc, map_zero, coeff_zero]
  have hD : Differential.mapCoeffs g = 0 := by
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul] at h0
    have hd : g ∣ h * Differential.mapCoeffs g := ⟨-Differential.mapCoeffs h, by linear_combination h0⟩
    have hd' : g ∣ Differential.mapCoeffs g := hcop.dvd_of_dvd_mul_left hd
    have hz : ∀ N, g.natDegree ≤ N → (Differential.mapCoeffs g).coeff N = 0 := fun N hN ↦ by
      rw [Differential.coeff_mapCoeffs]
      rcases hN.lt_or_eq with hN | rfl
      · rw [coeff_eq_zero_of_natDegree_lt hN, map_zero]
      · rw [← leadingCoeff, hg.leadingCoeff]; exact Derivation.map_one_eq_zero _
    by_contra hne
    have h1 := natDegree_le_of_dvd hd' hne
    rcases Nat.eq_zero_or_pos g.natDegree with h2 | h2
    · exact hne (Polynomial.ext fun N ↦ by rw [hz N (by omega), coeff_zero])
    · have h3 : (Differential.mapCoeffs g).natDegree ≤ g.natDegree - 1 :=
        natDegree_le_iff_coeff_eq_zero.2 fun N hN ↦ hz N (by
          have : g.natDegree - 1 < N := by exact_mod_cast hN
          omega)
      omega
  exact (lifts_iff_coeff_lifts g).2 fun n ↦ hE _ (by
    rw [← Differential.coeff_mapCoeffs, hD, coeff_zero])

/-! ### The residue field of a valuation, from a surjection -/

/-- **A residue field without new constants.** `ψ : B → E` is onto, with kernel the elements of
valuation `< 1`, `B` has no pole, every element without pole is congruent to one of `B`, and `E` has no
constants outside `K`: then the residue field of `ν` adds no constants. -/
theorem resCl_of_surj {K F E B : Type*} [Field K] [Differential K] [CharZero K] [Field F] [Field E]
    [Differential E] [Algebra K E] [DifferentialAlgebra K E] [CommRing B] {Γ : Type*}
    [LinearOrderedCommGroupWithZero Γ] (ν : Valuation F Γ) (κ : K →+* F) (hκ : ∀ a, a ≠ 0 → ν (κ a) = 1)
    (ι : B →+* F) (κB : K →+* B) (hικ : ∀ a, ι (κB a) = κ a) (ψ : B →+* E) (hψ : Function.Surjective ψ)
    (hψκ : ∀ a, ψ (κB a) = algebraMap K E a) (hker : ∀ b, ψ b = 0 ↔ ν (ι b) < 1)
    (hle : ∀ b, ν (ι b) ≤ 1) (hcg : ∀ x, ν x ≤ 1 → ∃ b, ν (x - ι b) < 1)
    (hE : ∀ a : E, a′ = 0 → a ∈ Set.range (algebraMap K E)) : ResCl ν κ hκ := by
  set R := ν.valuationSubring
  let ιR : B →+* R := ι.codRestrict R fun b ↦ (ν.mem_valuationSubring_iff _).2 (hle b)
  let ρ : B →+* IsLocalRing.ResidueField R := (IsLocalRing.residue R).comp ιR
  have hρ : RingHom.ker ψ ≤ RingHom.ker ρ := fun b hb ↦ by
    rw [RingHom.mem_ker] at hb ⊢
    exact residue_eq_zero_iff_val.2 ((hker b).1 hb)
  let χ : E →+* IsLocalRing.ResidueField R :=
    (Ideal.Quotient.lift _ ρ hρ).comp (RingHom.quotientKerEquivOfSurjective hψ).symm.toRingHom
  have hχ : ∀ b, χ (ψ b) = ρ b := fun b ↦ by
    have : (RingHom.quotientKerEquivOfSurjective hψ).symm (ψ b) = Ideal.Quotient.mk _ b :=
      (RingEquiv.symm_apply_eq _).2 rfl
    simp only [χ, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, this]
    exact Ideal.Quotient.lift_mk _ _ _
  have hsurj : Function.Surjective χ := fun y ↦ by
    obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective y
    obtain ⟨b, hb⟩ := hcg x ((ν.mem_valuationSubring_iff _).1 x.2)
    refine ⟨ψ b, ?_⟩
    rw [hχ, ← sub_eq_zero]
    change IsLocalRing.residue R (ιR b) - IsLocalRing.residue R x = 0
    rw [← map_sub, residue_eq_zero_iff_val, ← Valuation.map_neg]
    simpa [ιR] using hb
  let χe : E ≃+* IsLocalRing.ResidueField R := RingEquiv.ofBijective χ ⟨χ.injective, hsurj⟩
  have hcomp : ∀ a, χ (algebraMap K E a) = vresK ν κ hκ a := fun a ↦ by
    rw [← hψκ, hχ]
    exact congrArg (IsLocalRing.residue R) (Subtype.ext (hικ a))
  intro f hm hi hc
  have h1 := irreducible_map_of_const hE hm hi hc
  have h2 : f.map (vresK ν κ hκ) = (Polynomial.mapEquiv χe) (f.map (algebraMap K E)) := by
    have : vresK ν κ hκ = (χe : E →+* IsLocalRing.ResidueField R).comp (algebraMap K E) :=
      RingHom.ext fun a ↦ (hcomp a).symm
    rw [Polynomial.mapEquiv_apply, Polynomial.map_map, this]
  rw [h2]
  exact (MulEquiv.irreducible_iff (Polynomial.mapEquiv χe)).2 h1

/-! ### The residue polynomials of the places -/

section Code

variable {α : Type*} (O : COps α) (n : ℕ)

/-- The residue polynomials `mⱼ` of the places over `p` (`Ō / Pⱼ = K[Y]/(mⱼ)`). -/
def resPolysP (fac : GPoly α → List (GPoly α)) (fs : Row α) (o : Ord α) (p : GPoly α) : List (GPoly α) :=
  (resFields O fac (n * degOf O p) (tabP O n (table O n fs o) p (degOf O p)) (oneP O n o p (degOf O p))).map
    (·.1)

/-- The residue polynomials of the places over the factors of `e` and over infinity. -/
def resW (fac : GPoly α → List (GPoly α)) (fs : Row α) (oW : Ord α) (e : GPoly α) : List (GPoly α) :=
  (ResF.dedupP O (fac e)).flatMap (resPolysP O n fac fs oW) ++
    resPolysP O n fac (infFs O n fs) (oBInf O n fs) [O.zero, O.one]

end Code

section Place

variable {α K : Type*} [Field K] [Differential K] [CharZero K] {O : COps α} {M : CField α K O}
variable {L : Type*} [Field L] [Algebra K[X] L] [NoZeroSMulDivisors K[X] L] [FaithfulSMul K[X] L]
  {θ : L} {k : ℕ} {fs : Row α} (S : Setup M θ k fs) {o : Ord α} (G : Good M k o)
  (hO : ∀ x, x ∈ integralClosure K[X] L ↔ x ∈ ordOf M θ k o)
  [IsDedekindDomain (integralClosure K[X] L)] [IsFractionRing (integralClosure K[X] L) L]
  {fac : GPoly α → List (GPoly α)}

local notation "Bc" => integralClosure K[X] L
local notation "bw" => obasis S G (integralClosure K[X] L) hO
local notation "tp" => GPoly.toPoly M

include S G hO in
/-- **Every place over `p` has residue field `K[Y]/(m)` for some `m ∈ resPolysP p`**, by a surjection
`Ō → K[Y]/(m)` over `K` with kernel the prime. -/
theorem exists_resPolysP (hfac : FacCl M fac) {p : GPoly α} (hp : (tp p).Monic) (v : HeightOneSpectrum Bc)
    (hv : algebraMap K[X] Bc (tp p) ∈ v.asIdeal) :
    ∃ m ∈ resPolysP O (k + 1) fac fs o p, (tp m).Monic ∧ Irreducible (tp m) ∧
      ∃ ψ : Bc →+* AdjoinRoot (tp m), Function.Surjective ψ ∧
        (∀ d : K, ψ (algebraMap K[X] Bc (C d)) = algebraMap K _ d) ∧ RingHom.ker ψ = v.asIdeal := by
  have hδ : degOf O p = (tp p).natDegree := (natDegree_eq_degOf M p hp.ne_zero).symm
  have hT : ∀ i j l : Fin (k + 1), tp (ent l (tab (table O (k + 1) fs o) i j)) = (bw).repr (bw i * bw j) l := by
    intro i j l; rw [← elt_tab S G Bc hO i j, repr_elt]; rfl
  have h1 : ∀ i : Fin (k + 1), tp (ent i (oneW O (k + 1) o)) = (bw).repr 1 i := by
    intro i; rw [← elt_oneW S G Bc hO, repr_elt]; rfl
  obtain ⟨φ, hmon, hsurj, -, hφC, -, -, hall⟩ := primesP_of_resFields M bw hfac hp _ _
    (isTable_tabP M bw hp _ hT) (isOne_oneP M bw hp o h1)
  obtain ⟨j, hj⟩ := hall v.asIdeal v.isMaximal hv
  refine ⟨_, ?_, (hmon j).1, (hmon j).2, φ j, hsurj j, hφC j, hj⟩
  rw [resPolysP, hδ]
  exact List.mem_map.2 ⟨_, List.get_mem _ _, rfl⟩

include S G hO in
/-- **The residue polynomials over `p` are monic and irreducible.** -/
theorem resPolysP_irr (hfac : FacCl M fac) {p : GPoly α} (hp : (tp p).Monic) :
    ∀ m ∈ resPolysP O (k + 1) fac fs o p, (tp m).Monic ∧ Irreducible (tp m) := by
  have hδ : degOf O p = (tp p).natDegree := (natDegree_eq_degOf M p hp.ne_zero).symm
  have hT : ∀ i j l : Fin (k + 1), tp (ent l (tab (table O (k + 1) fs o) i j)) = (bw).repr (bw i * bw j) l := by
    intro i j l; rw [← elt_tab S G Bc hO i j, repr_elt]; rfl
  have h1 : ∀ i : Fin (k + 1), tp (ent i (oneW O (k + 1) o)) = (bw).repr 1 i := by
    intro i; rw [← elt_oneW S G Bc hO, repr_elt]; rfl
  obtain ⟨φ, hmon, -⟩ := primesP_of_resFields M bw hfac hp _ _
    (isTable_tabP M bw hp _ hT) (isOne_oneP M bw hp o h1)
  intro m hm
  rw [resPolysP, hδ] at hm
  obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hm
  obtain ⟨j, rfl⟩ := List.mem_iff_get.1 hr
  exact hmon j

/-- A prime over `e ≠ 0` contains a distinct monic irreducible factor of `e`. -/
theorem exists_dedupP_mem (hfac : FacCl M fac) {e : GPoly α} (he : tp e ≠ 0) (v : HeightOneSpectrum Bc)
    (hv : algebraMap K[X] Bc (tp e) ∈ v.asIdeal) :
    ∃ q ∈ ResF.dedupP O (fac e), algebraMap K[X] Bc (tp q) ∈ v.asIdeal := by
  classical
  set P := v.asIdeal.comap (algebraMap K[X] Bc)
  have hP : P.IsPrime := Ideal.IsPrime.comap _
  obtain ⟨u, hu⟩ := (UniqueFactorizationMonoid.prod_normalizedFactors he).symm
  have hmem : (UniqueFactorizationMonoid.normalizedFactors (tp e)).prod ∈ P := by
    rw [← hu]; exact P.mul_mem_right _ hv
  obtain ⟨g, hg, hgP⟩ := (hP.multiset_prod_mem_iff_exists_mem _).1 hmem
  have hgi : Irreducible g := UniqueFactorizationMonoid.irreducible_of_normalized_factor g hg
  have hgm : g.Monic := by
    rw [← UniqueFactorizationMonoid.normalize_normalized_factor g hg]
    exact Polynomial.monic_normalize hgi.ne_zero
  obtain ⟨q, hq, hqg⟩ := hfac.complete e he g hgm hgi
    (UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hg)
  obtain ⟨q', hq', hqq⟩ := ResF.dedupP_complete M (fac e) q hq
  exact ⟨q', hq', by rw [← hqq, hqg]; exact hgP⟩

end Place

section Res

variable (T : CodeField) {L : Type} [Field L] [Differential L] [Algebra T.K[X] L] [Algebra T.K L] [DifferentialAlgebra T.K L] [FaithfulSMul T.K[X] L]
  [NoZeroSMulDivisors T.K[X] L] [IsScalarTower T.K T.K[X] L]
  [Algebra (RatFunc T.K) L] [IsScalarTower T.K[X] (RatFunc T.K) L] [FiniteDimensional (RatFunc T.K) L]
  [IsDedekindDomain (integralClosure T.K[X] L)] [IsFractionRing (integralClosure T.K[X] L) L]
  [IsDedekindDomain (integralClosure T.K[X] (AtInf L))]
  [IsFractionRing (integralClosure T.K[X] (AtInf L)) (AtInf L)]
  [Module.Finite T.K[X] (integralClosure T.K[X] (AtInf L))] {θ : L} {k : ℕ} {fs : Row T.α}

local notation "tp" => GPoly.toPoly T.M
local notation "BI" => integralClosure T.K[X] (AtInf L)

/-- **The residue fields add no constants when those of the places over `e` and infinity, presented as `K[Y]/(m)` by a
residue map, have none** (`hfin`, `hinf`). -/
theorem plcResCl_of_places (S : Setup T.M θ k fs)
    (hsp : ⊤ ≤ Submodule.span (RatFunc T.K) (Set.range fun i : Fin (k + 1) ↦ θ ^ (i : ℕ)))
    {oW : Ord T.α} (G : Good T.M k oW) (hO : ∀ x, x ∈ integralClosure T.K[X] L ↔ x ∈ ordOf T.M θ k oW)
    {fac : GPoly T.α → List (GPoly T.α)} (hfac : FacCl T.M fac) {e : GPoly T.α} (he : tp e ≠ 0)
    (hfin : ∀ v : HeightOneSpectrum (integralClosure T.K[X] L), algebraMap T.K[X] _ (tp e) ∈ v.asIdeal →
      ∀ (m : GPoly T.α) [Fact (Irreducible (tp m))] [Fact (tp m).Monic] (ψ : integralClosure T.K[X] L →+* AdjoinRoot (tp m)),
        Function.Surjective ψ → (∀ d : T.K, ψ (algebraMap T.K[X] _ (C d)) = algebraMap T.K _ d) →
        RingHom.ker ψ = v.asIdeal → NoNewAlg T.M m)
    (hinf : ∀ v : HeightOneSpectrum BI, algebraMap T.K[X] BI X ∈ v.asIdeal →
      ∀ (m : GPoly T.α) [Fact (Irreducible (tp m))] [Fact (tp m).Monic] (ψ : BI →+* AdjoinRoot (tp m)),
        Function.Surjective ψ → (∀ d : T.K, ψ (algebraMap T.K[X] BI (C d)) = algebraMap T.K _ d) →
        RingHom.ker ψ = v.asIdeal → NoNewAlg T.M m) :
    PlcResCl T.K L (tp e) := by
  have : NzUnit T.K L := nzUnit_field
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap T.K L).injective
  rintro (⟨v, hv⟩ | ⟨v, hv⟩) h
  · obtain ⟨q, hq, hqv⟩ := exists_dedupP_mem hfac he v hv
    obtain ⟨m, hm, hmm, hmi, ψ, hψ, hψC, hker⟩ := exists_resPolysP S G hO hfac
      (hfac.monic e q (ResF.dedupP_subset _ q hq)) v hqv
    have : Fact (Irreducible (tp m)) := ⟨hmi⟩
    have : Fact (tp m).Monic := ⟨hmm⟩
    refine resCl_of_surj _ _ h (algebraMap (integralClosure T.K[X] L) L)
      ((algebraMap T.K[X] (integralClosure T.K[X] L)).comp C) (fun a ↦ ?_) ψ hψ hψC (fun b ↦ ?_)
      (fun b ↦ v.valuation_le_one (K := L) b) (fun x hx ↦ exists_int_congr v hx)
      (hfin v hv m ψ hψ hψC hker)
    · rw [RingHom.comp_apply, ← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply T.K T.K[X] L]; rfl
    · rw [← RingHom.mem_ker, hker]
      exact (v.valuation_lt_one_iff_mem (K := L) b).symm
  · let _ : CharZero T.K := inferInstance
    have hX : (tp [T.O.zero, T.O.one]).Monic := by
      rw [show tp [T.O.zero, T.O.one] = X by simp [GPoly.toPoly_cons, T.M.sem_zero, T.M.sem_one]]
      exact monic_X
    have hXv : algebraMap T.K[X] BI (tp [T.O.zero, T.O.one]) ∈ v.asIdeal := by
      rw [show tp [T.O.zero, T.O.one] = X by simp [GPoly.toPoly_cons, T.M.sem_zero, T.M.sem_one]]
      exact (atZ_iff v).1 hv
    set S' := setupInf T.M (RatFunc T.K) S
    obtain ⟨oB, hoB, GB, hOB⟩ := intBasisT_spec (AtInf (RatFunc T.K)) S' (span_inf T.M (RatFunc T.K) S hsp)
    have hoB' : oBInf T.O (k + 1) fs = oB := by rw [oBInf, hoB]; rfl
    have hOI : ∀ x, x ∈ BI ↔ x ∈ ordOf T.M (etaInf T.K θ (mC (k + 1) fs)) k oB :=
      fun x ↦ (mem_integralClosure_iff T.K[X] (AtInf L)).trans (hOB x).symm
    obtain ⟨m, hm, hmm, hmi, ψ, hψ, hψC, hker⟩ := exists_resPolysP S' GB hOI hfac hX v hXv
    have : Fact (Irreducible (tp m)) := ⟨hmi⟩
    have : Fact (tp m).Monic := ⟨hmm⟩
    refine resCl_of_surj _ _ h (algebraMap BI (AtInf L) : BI →+* L)
      ((algebraMap T.K[X] BI).comp C) (fun a ↦ ?_) ψ hψ hψC (fun b ↦ ?_)
      (fun b ↦ v.valuation_le_one (K := AtInf L) b) (fun x hx ↦ exists_int_congr (L := AtInf L) v hx)
      (hinf v ((atZ_iff v).1 hv) m ψ hψ hψC hker)
    · change algebraMap T.K[X] (AtInf L) (C a) = algebraMap T.K L a
      rw [algebraMap_atInf, zMap_C, IsScalarTower.algebraMap_apply T.K T.K[X] L]; rfl
    · rw [← RingHom.mem_ker, hker]
      exact (v.valuation_lt_one_iff_mem (K := AtInf L) b).symm

/-- **The residue polynomials of `resW` are monic and irreducible.** -/
theorem resW_irr (S : Setup T.M θ k fs)
    (hsp : ⊤ ≤ Submodule.span (RatFunc T.K) (Set.range fun i : Fin (k + 1) ↦ θ ^ (i : ℕ)))
    {oW : Ord T.α} (G : Good T.M k oW) (hO : ∀ x, x ∈ integralClosure T.K[X] L ↔ x ∈ ordOf T.M θ k oW)
    {fac : GPoly T.α → List (GPoly T.α)} (hfac : FacCl T.M fac) (e : GPoly T.α) :
    ∀ m ∈ resW T.O (k + 1) fac fs oW e, (tp m).Monic ∧ Irreducible (tp m) := by
  have : NzUnit T.K L := nzUnit_field
  intro m hm
  rcases List.mem_append.1 hm with hm | hm
  · obtain ⟨q, hq, hm⟩ := List.mem_flatMap.1 hm
    exact resPolysP_irr S G hO hfac (hfac.monic e q (ResF.dedupP_subset _ q hq)) m hm
  · have hX : (tp [T.O.zero, T.O.one]).Monic := by
      rw [show tp [T.O.zero, T.O.one] = X by simp [GPoly.toPoly_cons, T.M.sem_zero, T.M.sem_one]]
      exact monic_X
    set S' := setupInf T.M (RatFunc T.K) S
    obtain ⟨oB, hoB, GB, hOB⟩ := intBasisT_spec (AtInf (RatFunc T.K)) S' (span_inf T.M (RatFunc T.K) S hsp)
    have hoB' : oBInf T.O (k + 1) fs = oB := by rw [oBInf, hoB]; rfl
    have hOI : ∀ x, x ∈ BI ↔ x ∈ ordOf T.M (etaInf T.K θ (mC (k + 1) fs)) k oB :=
      fun x ↦ (mem_integralClosure_iff T.K[X] (AtInf L)).trans (hOB x).symm
    rw [hoB'] at hm
    exact resPolysP_irr S' GB hOI hfac hX m hm

end Res

end VerifiedRisch.R2
