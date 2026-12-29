import VerifiedRisch.FactorAlgNorm
import VerifiedRisch.FactorAlgMath
import VerifiedRisch.R2CurvePres
import VerifiedRisch.R2SqfPart

/-!
# Factors over `K[y]/(F)`, from factors over `K` (Trager)

`facAlg_spec`: the factorisation procedure `facAlg` (defined in `FactorAlgCode`) is a factoriser
(`FacCl`) over the algebraic level `K[y]/(F)`.
-/

open Polynomial

namespace VerifiedRisch

section Bridge

variable {β : Type*} {A : COps β} {L : Type*} [Field L] [Differential L] (N : CField β L A)

lemma monicC_spec (q : GPoly β) :
    GPoly.toPoly N (R2.monicC A q) = monicOf (GPoly.toPoly N q) := by
  rw [R2.toPoly_monicC N]
  by_cases hq : GPoly.toPoly N q = 0
  · simp [hq, monicOf]
  rw [monicOf, N.sem_inv, ← GPoly.leadingCoeff_toPoly N hq]

omit [Differential L] in
lemma associated_comp {a b : L[X]} (h : Associated a b) (t : L[X]) :
    Associated (a.comp t) (b.comp t) := by
  obtain ⟨u, rfl⟩ := h
  obtain ⟨c, hc, hu⟩ := Polynomial.isUnit_iff.1 u.isUnit
  refine ⟨(isUnit_C.2 hc).unit, ?_⟩
  rw [mul_comp, ← hu, C_comp]
  rfl

end Bridge

section Main

variable {α : Type*} {O : COps α} {K : Type*} [Field K] [Differential K] [CharZero K] (M : CField α K O)
  (Fc : GPoly α) [Fact (Irreducible (GPoly.toPoly M Fc))] [Fact (GPoly.toPoly M Fc).Monic]

local notation "tp" => GPoly.toPoly M
local notation "tpL" => GPoly.toPoly (algM M Fc)

lemma toPoly_mapConst (g : GPoly α) :
    tpL (g.map faConst) = (tp g).map (algebraMap K (AL M Fc)) :=
  toPoly_map_hom M (algM M Fc) _ (sem_singleton M Fc) g

section Qpart

variable {β : Type*} {A : COps β} {L : Type*} [Field L] [Differential L] [CharZero L] (N : CField β L A)
  (p : GPoly β)

/-- The squarefree part `p / gcd(p, p′)`. -/
lemma faQ_spec (hp : GPoly.toPoly N p ≠ 0) :
    GPoly.toPoly N (GPoly.div A p (GPoly.gcd A p (GPoly.derivX A p))) ≠ 0 ∧
    GPoly.toPoly N (GPoly.div A p (GPoly.gcd A p (GPoly.derivX A p))) ∣ GPoly.toPoly N p ∧
    Squarefree (GPoly.toPoly N (GPoly.div A p (GPoly.gcd A p (GPoly.derivX A p)))) ∧
    ∀ q : L[X], Irreducible q → q ∣ GPoly.toPoly N p →
      q ∣ GPoly.toPoly N (GPoly.div A p (GPoly.gcd A p (GPoly.derivX A p))) := by
  obtain ⟨hQ0, hsq, k, hk⟩ := R2.sqf_spec N p hp
  have hG : GPoly.toPoly N (GPoly.gcd A p (GPoly.derivX A p)) =
      GPoly.toPoly N (GPoly.egcd A p (GPoly.derivX A p)).1 := GPoly.toPoly_gcd N _ _
  have h1 := (GPoly.egcd_dvd N p (GPoly.derivX A p)).1
  have hG0 : GPoly.toPoly N (GPoly.gcd A p (GPoly.derivX A p)) ≠ 0 := by
    rw [hG]
    intro h0
    rw [h0, zero_dvd_iff] at h1
    exact hp h1
  have hmul := GPoly.div_mul_of_dvd N p _ hG0 (hG ▸ h1)
  refine ⟨hQ0, ⟨_, hmul⟩, hsq, fun q hq hqp ↦ ?_⟩
  exact hq.prime.dvd_of_dvd_pow (hqp.trans hk)

/-- The squarefree part made monic: the same four properties. -/
lemma faQm_spec (hp : GPoly.toPoly N p ≠ 0) :
    GPoly.toPoly N (R2.monicC A (GPoly.div A p (GPoly.gcd A p (GPoly.derivX A p)))) ≠ 0 ∧
    GPoly.toPoly N (R2.monicC A (GPoly.div A p (GPoly.gcd A p (GPoly.derivX A p)))) ∣ GPoly.toPoly N p ∧
    Squarefree (GPoly.toPoly N (R2.monicC A (GPoly.div A p (GPoly.gcd A p (GPoly.derivX A p))))) ∧
    ∀ q : L[X], Irreducible q → q ∣ GPoly.toPoly N p →
      q ∣ GPoly.toPoly N (R2.monicC A (GPoly.div A p (GPoly.gcd A p (GPoly.derivX A p)))) := by
  obtain ⟨hQ0, hQp, hQsq, hQirr⟩ := faQ_spec N p hp
  have hu : IsUnit (C (GPoly.toPoly N (GPoly.div A p (GPoly.gcd A p (GPoly.derivX A p)))).leadingCoeff⁻¹) :=
    isUnit_C.2 (inv_ne_zero (leadingCoeff_ne_zero.2 hQ0)).isUnit
  rw [monicC_spec, monicOf]
  exact ⟨mul_ne_zero hu.ne_zero hQ0, (hu.mul_left_dvd).2 hQp, ((associated_isUnit_mul_left_iff hu).2 (Associated.refl _)).squarefree_iff.2 hQsq,
    fun q hq hqp ↦ (hu.dvd_mul_left).2 (hQirr q hq hqp)⟩

end Qpart

/-- Factors of the squarefree part. -/
def facSqfree {β : Type*} (A : COps β) (fac : GPoly β → List (GPoly β)) (p : GPoly β) : List (GPoly β) :=
  if GPoly.trim A p = [] then [] else fac (GPoly.div A p (GPoly.gcd A p (GPoly.derivX A p)))

/-- A polynomial and its squarefree part have the same irreducible factors. -/
lemma facSqfree_spec {β L : Type*} [Field L] [Differential L] [CharZero L] {A : COps β} (N : CField β L A) {fac : GPoly β → List (GPoly β)}
    (h : FacCl N fac) : FacCl N (facSqfree A fac) := by
  have key : ∀ p q, q ∈ facSqfree A fac p → GPoly.toPoly N p ≠ 0 ∧ q ∈ fac (GPoly.div A p (GPoly.gcd A p (GPoly.derivX A p))) := fun p q hq ↦ by
    unfold facSqfree at hq
    split_ifs at hq with h0
    · simp at hq
    · exact ⟨fun h1 ↦ h0 ((GPoly.trim_eq_nil_iff N p).2 h1), hq⟩
  refine ⟨fun p q hq ↦ h.monic _ q (key p q hq).2, fun p q hq ↦ h.irr _ q (key p q hq).2, fun p q hq ↦ ?_, fun p hp g hg hi hgp ↦ ?_⟩
  · obtain ⟨hp, hq⟩ := key p q hq
    exact (h.dvd _ q hq).trans (faQ_spec N p hp).2.1
  · obtain ⟨hQ0, -, -, hQ⟩ := faQ_spec N p hp
    rw [facSqfree, ite_eq_right fun h0 ↦ hp ((GPoly.trim_eq_nil_iff N p).1 h0)]
    exact h.complete _ hQ0 g hg hi (hQ g hi hgp)

section GoodShift

variable {E : Type*} [Field E] [IsAlgClosed E] [Algebra K E] [Fintype (AL M Fc →ₐ[K] E)]

lemma finrank_eq_faDeg : Module.finrank K (AL M Fc) = (GPoly.trim O Fc).length - 1 := by
  have hF0 : tp Fc ≠ 0 := (Fact.out : (tp Fc).Monic).ne_zero
  rw [faDeg M Fc, (AdjoinRoot.powerBasis hF0).finrank, AdjoinRoot.powerBasis_dim]

lemma conjProd_ne_zero {P : (AL M Fc)[X]} (hP : P ≠ 0) : conjProd K E P ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun φ _ ↦ (Polynomial.map_ne_zero_iff (φ : AL M Fc →+* E).injective).2 hP

/-- The good shift is found, and the norm polynomial there is nonzero with separable conjugate product. -/
lemma faGoodShift_spec (Q : GPoly (GPoly α)) (hQ0 : tpL Q ≠ 0) (hQsq : Squarefree (tpL Q)) :
    tp (faNormPoly O Fc ((GPoly.trim O Fc).length - 1) Q
        (faGoodShift O Fc ((GPoly.trim O Fc).length - 1) Q)) ≠ 0 ∧
    (conjProd K E ((tpL Q).comp (X - C ((faGoodShift O Fc ((GPoly.trim O Fc).length - 1) Q : ℕ) *
        AdjoinRoot.root (tp Fc))))).Separable ∧
    (tp (faNormPoly O Fc ((GPoly.trim O Fc).length - 1) Q
        (faGoodShift O Fc ((GPoly.trim O Fc).length - 1) Q))).map (algebraMap K E) =
      conjProd K E ((tpL Q).comp (X - C ((faGoodShift O Fc ((GPoly.trim O Fc).length - 1) Q : ℕ) *
        AdjoinRoot.root (tp Fc)))) := by
  set n := (GPoly.trim O Fc).length - 1 with hn
  have hy : ∀ φ ψ : AL M Fc →ₐ[K] E, φ (AdjoinRoot.root (tp Fc)) = ψ (AdjoinRoot.root (tp Fc)) → φ = ψ :=
    fun φ ψ h ↦ AdjoinRoot.algHom_ext h
  -- a good shift exists in the search range
  obtain ⟨s₀, hs₀, hsep₀⟩ := exists_good_shift (K := K) (E := E) (AdjoinRoot.root (tp Fc)) hy (tpL Q) hQsq
  have hmap₀ := faNormPoly_map M Fc (E := E) Q s₀
  rw [← hn] at hmap₀
  have hsq₀ : Squarefree (tp (faNormPoly O Fc n Q s₀)) := by
    refine PerfectField.separable_iff_squarefree.1 ?_
    exact (Polynomial.separable_map (algebraMap K E)).1 (hmap₀ ▸ hsep₀)
  have hfind : ∃ s ∈ List.range ((n * (Q.length - 1)) ^ 2 + 1),
      R2.sqfreeP O (faNormPoly O Fc n Q s) = true := by
    refine ⟨s₀, List.mem_range.2 ?_, R2.sqfreeP_of_squarefree M _ hsq₀⟩
    have h1 : Module.finrank K (AL M Fc) = n := finrank_eq_faDeg M Fc
    have h2 := Tower.PrimN.natDegree_toPoly_le (algM M Fc) Q
    rw [h1] at hs₀
    have : (n * (tpL Q).natDegree) ^ 2 ≤ (n * (Q.length - 1)) ^ 2 :=
      Nat.pow_le_pow_left (Nat.mul_le_mul_left _ h2) 2
    exact lt_of_lt_of_le hs₀ (Nat.succ_le_succ this)
  have hsome := List.find?_isSome.2 hfind
  obtain ⟨s, hs⟩ := Option.isSome_iff_exists.1 hsome
  have hgs : faGoodShift O Fc n Q = s := by simp [faGoodShift, hs]
  have hsq := List.find?_some hs
  rw [hgs]
  have hmap := faNormPoly_map M Fc (E := E) Q s
  rw [← hn] at hmap
  have hne : (tpL Q).comp (X - C ((s : AL M Fc) * AdjoinRoot.root (tp Fc))) ≠ 0 := fun h ↦ by
    have := comp_sub_add (tpL Q) ((s : AL M Fc) * AdjoinRoot.root (tp Fc))
    rw [h, zero_comp] at this
    exact hQ0 this.symm
  have hN0 : tp (faNormPoly O Fc n Q s) ≠ 0 := fun h ↦ by
    have := conjProd_ne_zero M Fc (E := E) hne
    rw [← hmap, h, Polynomial.map_zero] at this
    exact this rfl
  have hsq' : Squarefree (tp (faNormPoly O Fc n Q s)) := R2.squarefree_of_sqfreeP M _ hN0 hsq
  refine ⟨hN0, ?_, hmap⟩
  rw [← hmap]
  exact (PerfectField.separable_iff_squarefree.2 hsq').map

end GoodShift

section Cand

variable (Q : GPoly (GPoly α)) (s : ℕ) (g : GPoly α)

lemma sem_faC : (algM M Fc).sem (faC O Fc s) = (s : AL M Fc) * AdjoinRoot.root (tp Fc) := by
  rw [faC, (algM M Fc).sem_mul, (algM M Fc).sem_natCast, sem_tPoly M Fc]

lemma tpL_faQs : tpL (faQs O Fc Q s) = (tpL Q).comp (X - C ((s : AL M Fc) * AdjoinRoot.root (tp Fc))) := by
  rw [faQs, shiftP_spec, (algM M Fc).sem_neg, sem_faC, C_neg, sub_eq_add_neg]

lemma tpL_faD : tpL (faD O Fc Q s g) = tpL (GPoly.egcd (O.algExt Fc) (faQs O Fc Q s) (g.map faConst)).1 :=
  GPoly.toPoly_gcd (algM M Fc) _ _

lemma faD_dvd_left : tpL (faD O Fc Q s g) ∣ (tpL Q).comp (X - C ((s : AL M Fc) * AdjoinRoot.root (tp Fc))) := by
  rw [tpL_faD, ← tpL_faQs]
  exact (GPoly.egcd_dvd (algM M Fc) _ _).1

lemma faD_dvd_right : tpL (faD O Fc Q s g) ∣ (tp g).map (algebraMap K (AL M Fc)) := by
  rw [tpL_faD, ← toPoly_mapConst]
  exact (GPoly.egcd_dvd (algM M Fc) _ _).2

lemma dvd_faD {r : (AL M Fc)[X]}
    (h1 : r ∣ (tpL Q).comp (X - C ((s : AL M Fc) * AdjoinRoot.root (tp Fc))))
    (h2 : r ∣ (tp g).map (algebraMap K (AL M Fc))) : r ∣ tpL (faD O Fc Q s g) := by
  rw [tpL_faD]
  exact GPoly.dvd_egcd (algM M Fc) _ _ (by rwa [tpL_faQs]) (by rwa [toPoly_mapConst])

lemma faD_ne_zero (hQ0 : tpL Q ≠ 0) : tpL (faD O Fc Q s g) ≠ 0 := fun h ↦ by
  have := faD_dvd_left M Fc Q s g
  rw [h, zero_dvd_iff] at this
  have h2 := comp_sub_add (tpL Q) ((s : AL M Fc) * AdjoinRoot.root (tp Fc))
  rw [this, zero_comp] at h2
  exact hQ0 h2.symm

lemma tpL_out (hQ0 : tpL Q ≠ 0) :
    tpL (R2.monicC (O.algExt Fc) (R2.shiftP (O.algExt Fc) (faC O Fc s) (faD O Fc Q s g))) =
      monicOf ((tpL (faD O Fc Q s g)).comp (X + C ((s : AL M Fc) * AdjoinRoot.root (tp Fc)))) := by
  rw [monicC_spec, shiftP_spec, sem_faC]

lemma faCand_some {o : GPoly (GPoly α)} (hQ0 : tpL Q ≠ 0) (h : faCand O Fc Q s g = some o) :
    0 < (tpL (faD O Fc Q s g)).natDegree ∧
      tpL o = monicOf ((tpL (faD O Fc Q s g)).comp (X + C ((s : AL M Fc) * AdjoinRoot.root (tp Fc)))) := by
  have hd0 := faD_ne_zero M Fc Q s g hQ0
  have hne : GPoly.trim (O.algExt Fc) (faD O Fc Q s g) ≠ [] := fun h0 ↦
    hd0 ((GPoly.trim_eq_nil_iff (algM M Fc) _).1 h0)
  have hlen := GPoly.length_trim (algM M Fc) hne
  unfold faCand at h
  split_ifs at h with hl
  cases h
  refine ⟨by omega, ?_⟩
  exact tpL_out M Fc Q s g hQ0

lemma faCand_isSome (hQ0 : tpL Q ≠ 0) (hpos : 0 < (tpL (faD O Fc Q s g)).natDegree) :
    ∃ o, faCand O Fc Q s g = some o := by
  have hd0 := faD_ne_zero M Fc Q s g hQ0
  have hne : GPoly.trim (O.algExt Fc) (faD O Fc Q s g) ≠ [] := fun h0 ↦
    hd0 ((GPoly.trim_eq_nil_iff (algM M Fc) _).1 h0)
  have hlen := GPoly.length_trim (algM M Fc) hne
  unfold faCand
  rw [if_neg (by omega)]
  exact ⟨_, rfl⟩

end Cand

section Core

variable {E : Type*} [Field E] [IsAlgClosed E] [Algebra K E] [Fintype (AL M Fc →ₐ[K] E)]
  {fac : GPoly α → List (GPoly α)} (hfac : FacCl M fac)

include hfac in
/-- Soundness of the candidates. -/
lemma core_sound (Q p : GPoly (GPoly α)) (s : ℕ) (hQ : tpL Q ≠ 0) (hQp : tpL Q ∣ tpL p)
    (hsep : (conjProd K E ((tpL Q).comp (X - C ((s : AL M Fc) * AdjoinRoot.root (tp Fc))))).Separable)
    (N0 : GPoly α) {q : GPoly (GPoly α)} (hq : q ∈ (fac N0).filterMap (faCand O Fc Q s)) :
    (tpL q).Monic ∧ Irreducible (tpL q) ∧ tpL q ∣ tpL p := by
  obtain ⟨g, hg, hc⟩ := List.mem_filterMap.1 hq
  obtain ⟨hpos, hout⟩ := faCand_some M Fc Q s g hQ hc
  rw [hout]
  exact trager_sound (E := E) (tpL Q) (tpL p) _ hsep hQp (hfac.irr _ g hg) (faD_dvd_left M Fc Q s g)
    (faD_dvd_right M Fc Q s g) hpos

include hfac in
/-- Completeness of the candidates. -/
lemma core_complete (Q p : GPoly (GPoly α)) (s : ℕ) (hQ : tpL Q ≠ 0)
    (hQirr : ∀ q : (AL M Fc)[X], Irreducible q → q ∣ tpL p → q ∣ tpL Q)
    (N0 : GPoly α) (hN0 : tp N0 ≠ 0)
    (hN : (tp N0).map (algebraMap K E) =
      conjProd K E ((tpL Q).comp (X - C ((s : AL M Fc) * AdjoinRoot.root (tp Fc)))))
    (hsep : (conjProd K E ((tpL Q).comp (X - C ((s : AL M Fc) * AdjoinRoot.root (tp Fc))))).Separable)
    {q : (AL M Fc)[X]} (hqm : q.Monic) (hqi : Irreducible q) (hqp : q ∣ tpL p) :
    ∃ o ∈ (fac N0).filterMap (faCand O Fc Q s), tpL o = q := by
  classical
  let Qs : (AL M Fc)[X] := (tpL Q).comp (X - C ((s : AL M Fc) * AdjoinRoot.root (tp Fc)))
  obtain ⟨g0, hg0m, hg0i, hg0N, hpos0, hq0⟩ := trager_complete (E := E) (tpL Q) (tpL p) _ (tp N0) hN hsep
    hqm hqi (hQirr q hqi hqp)
    (fun g' ↦ EuclideanDomain.gcd Qs (g'.map (algebraMap K (AL M Fc))))
    (fun g' ↦ EuclideanDomain.gcd_dvd_left _ _) (fun g' ↦ EuclideanDomain.gcd_dvd_right _ _)
    (fun g' r h1 h2 ↦ EuclideanDomain.dvd_gcd h1 h2)
  obtain ⟨g, hg, hgg⟩ := hfac.complete N0 hN0 g0 hg0m hg0i hg0N
  have hass : Associated (tpL (faD O Fc Q s g)) (EuclideanDomain.gcd Qs (g0.map (algebraMap K (AL M Fc)))) := by
    refine associated_of_dvd_dvd ?_ ?_
    · refine EuclideanDomain.dvd_gcd (faD_dvd_left M Fc Q s g) ?_
      rw [← hgg]; exact faD_dvd_right M Fc Q s g
    · rw [← hgg]
      exact dvd_faD M Fc Q s g (EuclideanDomain.gcd_dvd_left _ _) (hgg ▸ EuclideanDomain.gcd_dvd_right _ _)
  have hnd : (tpL (faD O Fc Q s g)).natDegree =
      (EuclideanDomain.gcd Qs (g0.map (algebraMap K (AL M Fc)))).natDegree :=
    natDegree_eq_of_degree_eq (degree_eq_degree_of_associated hass)
  obtain ⟨o, ho⟩ := faCand_isSome M Fc Q s g hQ (by rw [hnd]; exact hpos0)
  refine ⟨o, List.mem_filterMap.2 ⟨g, hg, ho⟩, ?_⟩
  rw [(faCand_some M Fc Q s g hQ ho).2, monicOf_of_associated (associated_comp hass _), hq0]

end Core

end Main

variable {α : Type*} {O : COps α} {K : Type*} [Field K] [Differential K] [CharZero K]

/-- **Factors over `K[y]/(F)`, from factors over `K`.** -/
theorem facAlg_spec (M : CField α K O) {fac : GPoly α → List (GPoly α)} (hfac : FacCl M fac) (Fc : GPoly α)
    [Fact (Irreducible (GPoly.toPoly M Fc))] [Fact (GPoly.toPoly M Fc).Monic] :
    FacCl (algM M Fc) (facAlg O fac Fc) := by
  classical
  let E := AlgebraicClosure K
  haveI : Finite (AL M Fc →ₐ[K] E) := inferInstance
  letI : Fintype (AL M Fc →ₐ[K] E) := Fintype.ofFinite _
  have hcase : ∀ p : GPoly (GPoly α), GPoly.trim (O.algExt Fc) p = [] ∨ GPoly.toPoly (algM M Fc) p ≠ 0 ∧
      facAlg O fac Fc p = (fac (faNormPoly O Fc ((GPoly.trim O Fc).length - 1)
        (R2.monicC (O.algExt Fc) (GPoly.div (O.algExt Fc) p (GPoly.gcd (O.algExt Fc) p (GPoly.derivX (O.algExt Fc) p))))
        (faGoodShift O Fc ((GPoly.trim O Fc).length - 1)
          (R2.monicC (O.algExt Fc) (GPoly.div (O.algExt Fc) p (GPoly.gcd (O.algExt Fc) p (GPoly.derivX (O.algExt Fc) p))))))).filterMap
        (faCand O Fc (R2.monicC (O.algExt Fc) (GPoly.div (O.algExt Fc) p (GPoly.gcd (O.algExt Fc) p (GPoly.derivX (O.algExt Fc) p))))
          (faGoodShift O Fc ((GPoly.trim O Fc).length - 1)
            (R2.monicC (O.algExt Fc) (GPoly.div (O.algExt Fc) p (GPoly.gcd (O.algExt Fc) p (GPoly.derivX (O.algExt Fc) p)))))) := by
    intro p
    by_cases h : GPoly.trim (O.algExt Fc) p = []
    · exact Or.inl h
    · refine Or.inr ⟨fun h0 ↦ h ((GPoly.trim_eq_nil_iff (algM M Fc) p).2 h0), ?_⟩
      unfold facAlg
      rw [if_neg h]
  -- common facts for a nonzero `p`
  have hfacts : ∀ p : GPoly (GPoly α), GPoly.toPoly (algM M Fc) p ≠ 0 →
      ∃ Q s, GPoly.toPoly (algM M Fc) Q ≠ 0 ∧ GPoly.toPoly (algM M Fc) Q ∣ GPoly.toPoly (algM M Fc) p ∧ (∀ q : (AL M Fc)[X], Irreducible q → q ∣ GPoly.toPoly (algM M Fc) p → q ∣ GPoly.toPoly (algM M Fc) Q) ∧
        GPoly.toPoly M (faNormPoly O Fc ((GPoly.trim O Fc).length - 1) Q s) ≠ 0 ∧
        (conjProd K E ((GPoly.toPoly (algM M Fc) Q).comp (X - C ((s : AL M Fc) * AdjoinRoot.root (GPoly.toPoly M Fc))))).Separable ∧
        (GPoly.toPoly M (faNormPoly O Fc ((GPoly.trim O Fc).length - 1) Q s)).map (algebraMap K E) =
          conjProd K E ((GPoly.toPoly (algM M Fc) Q).comp (X - C ((s : AL M Fc) * AdjoinRoot.root (GPoly.toPoly M Fc)))) ∧
        facAlg O fac Fc p = (fac (faNormPoly O Fc ((GPoly.trim O Fc).length - 1) Q s)).filterMap
          (faCand O Fc Q s) := by
    intro p hp
    obtain ⟨hQ0, hQp, hQsq, hQirr⟩ := faQm_spec (algM M Fc) p hp
    obtain ⟨hN0, hsep, hmap⟩ := faGoodShift_spec M Fc (E := E) _ hQ0 hQsq
    rcases hcase p with h | ⟨-, h⟩
    · exact absurd ((GPoly.trim_eq_nil_iff (algM M Fc) p).1 h) hp
    · exact ⟨_, _, hQ0, hQp, hQirr, hN0, hsep, hmap, h⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p q hq
    rcases hcase p with h | ⟨hp, h⟩
    · simp [facAlg, h] at hq
    · obtain ⟨Q, s, hQ0, hQp, -, -, hsep, -, h'⟩ := hfacts p hp
      rw [h'] at hq
      exact (core_sound M Fc (E := E) hfac Q p s hQ0 hQp hsep _ hq).1
  · intro p q hq
    rcases hcase p with h | ⟨hp, h⟩
    · simp [facAlg, h] at hq
    · obtain ⟨Q, s, hQ0, hQp, -, -, hsep, -, h'⟩ := hfacts p hp
      rw [h'] at hq
      exact (core_sound M Fc (E := E) hfac Q p s hQ0 hQp hsep _ hq).2.1
  · intro p q hq
    rcases hcase p with h | ⟨hp, h⟩
    · simp [facAlg, h] at hq
    · obtain ⟨Q, s, hQ0, hQp, -, -, hsep, -, h'⟩ := hfacts p hp
      rw [h'] at hq
      exact (core_sound M Fc (E := E) hfac Q p s hQ0 hQp hsep _ hq).2.2
  · intro p hp g hgm hgi hgp
    obtain ⟨Q, s, hQ0, hQp, hQirr, hN0, hsep, hmap, h'⟩ := hfacts p hp
    obtain ⟨o, ho, hoq⟩ := core_complete M Fc (E := E) hfac Q p s hQ0 hQirr _ hN0 hmap hsep hgm hgi hgp
    rw [h']
    exact ⟨o, ho, hoq⟩

end VerifiedRisch
