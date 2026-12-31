import VerifiedRisch.R2CoverQuotP

/-!
# The codes of the places over an irreducible `p(t)`, of any degree

For the integral closure `Ō` of `K[t]` in the curve, with the basis `w` of `ordOf`, and a monic irreducible
`p` of degree `δ`, `placeCodesP` lists one code for each place over `p`: the ideal code of the prime
(`hnf` of `primeRowsP`: the `p eᵢ` and the lifts of the kernel of `Ō / p Ō → K[Y]/(mⱼ)`) and the degree
`deg mⱼ` of its residue field.

**`placeCodesP_spec`**: the primes `Pⱼ` are distinct, contain `p`, are all the primes over `p`; the code of
`Pⱼ` is its fractional ideal (`IdlOk`, elements of `Ō` of valuation `< 1`), and `Ō / Pⱼ` has a basis of
`deg mⱼ` elements of `Ō` over `K` (`r`).
-/

open Polynomial IsDedekindDomain

set_option linter.unusedSectionVars false

namespace VerifiedRisch.R2

open GPoly Ech

section Code

variable {α : Type*} (O : COps α) (n : ℕ)

/-- **The places over `p`**: for each residue field of `Ō / p Ō`, the code of the prime and the degree. -/
def placeCodesP (fac : GPoly α → List (GPoly α)) (fs : Row α) (o : Ord α) (p : GPoly α) : List (Idl α × ℕ) :=
  (resFields O fac (n * degOf O p) (tabP O n (table O n fs o) p (degOf O p)) (oneP O n o p (degOf O p))).map fun r ↦
    (([O.one], hnf O n (primeRowsP O n p (degOf O p) r)), degOf O r.1)

end Code

variable {α K : Type*} [Field K] [Differential K] [CharZero K] {O : COps α} {M : CField α K O}
variable {L : Type*} [Field L] [Algebra K[X] L] [NoZeroSMulDivisors K[X] L] [FaithfulSMul K[X] L] {θ : L} {k : ℕ}
  {fs : Row α} (S : Setup M θ k fs) {o : Ord α} (G : Good M k o)
  (hO : ∀ x, x ∈ integralClosure K[X] L ↔ x ∈ ordOf M θ k o)

local notation "Bc" => integralClosure K[X] L
local notation "bw" => obasis S G (integralClosure K[X] L) hO
local notation "tp" => GPoly.toPoly M

variable [IsDedekindDomain (integralClosure K[X] L)] [IsFractionRing (integralClosure K[X] L) L]
  {fac : GPoly α → List (GPoly α)}

lemma eltW_eq_elt (r : Row α) : eltW M bw r = elt S G Bc hO (rsem M r) := rfl

lemma liftV_supp (δ : ℕ) (v : List α) : rsem M (liftV O (k + 1) δ v) ∈ supp (k + 1) := fun j hj ↦ by
  simp only [rsem, ent, liftV]
  rw [List.getD_eq_default _ _ (by simp; omega)]; simp

/-- **The codes of the places over `p`.** -/
theorem placeCodesP_spec (hfac : FacCl M fac) {p : GPoly α} (hp : (tp p).Monic) :
    ∃ P : Fin (placeCodesP O (k + 1) fac fs o p).length → HeightOneSpectrum Bc,
      (∀ j, algebraMap K[X] Bc (tp p) ∈ (P j).asIdeal) ∧ Function.Injective P ∧
      (∀ v : HeightOneSpectrum Bc, algebraMap K[X] Bc (tp p) ∈ v.asIdeal → ∃ j, P j = v) ∧
      (∀ j, IdlOk (M := M) (k := k) ((placeCodesP O (k + 1) fac fs o p).get j).1 ∧
        ∀ x, x ∈ fracI M S G Bc hO ((placeCodesP O (k + 1) fac fs o p).get j).1 ↔ x ∈ Bc ∧ (P j).valuation L x < 1) ∧
      ∀ j, ∃ r : Fin ((placeCodesP O (k + 1) fac fs o p).get j).2 → Bc,
        (∀ x : Bc, ∃ c : Fin _ → K, x - ∑ l, algebraMap K[X] Bc (C (c l)) * r l ∈ (P j).asIdeal) ∧
        ∀ c : Fin _ → K, ∑ l, algebraMap K[X] Bc (C (c l)) * r l ∈ (P j).asIdeal → c = 0 := by
  classical
  have hδ : degOf O p = (tp p).natDegree := (natDegree_eq_degOf M p hp.ne_zero).symm
  set R := resFields O fac ((k + 1) * (tp p).natDegree) (tabP O (k + 1) (table O (k + 1) fs o) p (tp p).natDegree)
    (oneP O (k + 1) o p (tp p).natDegree) with hR
  have hcodes : placeCodesP O (k + 1) fac fs o p = R.map fun r ↦
      (([O.one], hnf O (k + 1) (primeRowsP O (k + 1) p (tp p).natDegree r)), degOf O r.1) := by
    rw [placeCodesP, hδ]
  have hlen : (placeCodesP O (k + 1) fac fs o p).length = R.length := by rw [hcodes, List.length_map]
  have hget : ∀ j : Fin (placeCodesP O (k + 1) fac fs o p).length, (placeCodesP O (k + 1) fac fs o p).get j =
      (([O.one], hnf O (k + 1) (primeRowsP O (k + 1) p (tp p).natDegree (R.get (Fin.cast hlen j)))),
        degOf O (R.get (Fin.cast hlen j)).1) := by
    intro j; simp only [List.get_eq_getElem, Fin.val_cast]; simp only [hcodes, List.getElem_map]
  have hT : ∀ i j l : Fin (k + 1), tp (ent l (tab (table O (k + 1) fs o) i j)) = (bw).repr (bw i * bw j) l := by
    intro i j l; rw [← elt_tab S G Bc hO i j, repr_elt]; rfl
  have h1 : ∀ i : Fin (k + 1), tp (ent i (oneW O (k + 1) o)) = (bw).repr 1 i := by
    intro i; rw [← elt_oneW S G Bc hO, repr_elt]; rfl
  obtain ⟨φ, hmon, hsurj, hφp, hφC, hφsum, hinj, hall⟩ := primesP_of_resFields M bw hfac hp _ _
    (isTable_tabP M bw hp _ hT) (isOne_oneP M bw hp o h1)
  have hpne : algebraMap K[X] Bc (tp p) ≠ 0 := fun h ↦ hp.ne_zero (algebraMap_Bc_injective (by rw [h, map_zero]))
  have hmax : ∀ j, (RingHom.ker (φ j)).IsMaximal := fun j ↦ by
    haveI : Fact (Irreducible (tp (R.get j).1)) := ⟨(hmon j).2⟩
    exact RingHom.ker_isMaximal_of_surjective _ (hsurj j)
  let Q : Fin R.length → HeightOneSpectrum Bc := fun j ↦
    ⟨RingHom.ker (φ j), (hmax j).isPrime, fun h ↦ hpne (by rw [← Ideal.mem_bot, ← h]; exact hφp j)⟩
  refine ⟨fun j ↦ Q (Fin.cast hlen j), fun j ↦ hφp _, fun j j' h ↦ ?_, fun v hv ↦ ?_, fun j ↦ ?_, fun j ↦ ?_⟩
  · have := hinj (congrArg HeightOneSpectrum.asIdeal h)
    exact Fin.ext (by simpa using congrArg Fin.val this)
  · obtain ⟨j, hj⟩ := hall v.asIdeal v.isMaximal hv
    exact ⟨Fin.cast hlen.symm j, HeightOneSpectrum.ext (by simpa [Q] using hj)⟩
  · -- the code of the prime
    set j' := Fin.cast hlen j
    rw [hget j]
    set rows := primeRowsP O (k + 1) p (tp p).natDegree (R.get j') with hrows
    have hsupp : ∀ r ∈ rows, rsem M r ∈ supp (k + 1) := by
      intro r hr
      rcases List.mem_append.1 hr with h | h
      · obtain ⟨i, -, rfl⟩ := List.mem_map.1 h
        rw [rsem_rSmul]; exact Submodule.smul_mem _ _ (unitRow_supp i)
      · obtain ⟨v, -, rfl⟩ := List.mem_map.1 h
        exact liftV_supp _ v
    have himg : (fun r ↦ (elt S G Bc hO (rsem M r) : L)) '' {r | r ∈ rows} = (integralClosure K[X] L).val ''
        (Set.range (fun i : Fin (k + 1) ↦ tp p • bw i) ∪ (fun v ↦ eltW M bw (liftV O (k + 1) (tp p).natDegree v)) ''
          {v | v ∈ linNull O ((k + 1) * (tp p).natDegree) (kerRows O (R.get j').1 (R.get j').2.1 ((k + 1) * (tp p).natDegree))}) := by
      ext x
      simp only [Set.mem_image, Set.mem_ofPred_eq, hrows, primeRowsP, List.mem_append, List.mem_map, List.mem_range,
        Set.mem_union, Set.mem_range]
      constructor
      · rintro ⟨r, (⟨i, hi, rfl⟩ | ⟨v, hv, rfl⟩), rfl⟩
        · refine ⟨_, Or.inl ⟨⟨i, hi⟩, rfl⟩, ?_⟩
          have hu := elt_unitRow' S G hO ⟨i, hi⟩
          simp only [] at hu
          rw [rsem_rSmul, elt_smul, hu]; rfl
        · exact ⟨_, Or.inr ⟨v, hv, rfl⟩, rfl⟩
      · rintro ⟨_, (⟨i, rfl⟩ | ⟨v, hv, rfl⟩), rfl⟩
        · refine ⟨_, Or.inl ⟨i, i.2, rfl⟩, ?_⟩
          rw [rsem_rSmul, elt_smul, elt_unitRow' S G hO i]; rfl
        · exact ⟨_, Or.inr ⟨v, hv, rfl⟩, rfl⟩
    have hfrac : ∀ x, x ∈ fracI M S G Bc hO ([O.one], hnf O (k + 1) rows) ↔ x ∈ Bc ∧ (Q j').valuation L x < 1 := by
      intro x
      rw [fracI_one_hnf S G hO _ hsupp, himg,
        show ⇑(integralClosure K[X] L).val = ⇑((integralClosure K[X] L).val.toLinearMap) from rfl, Submodule.span_image,
        Submodule.mem_map]
      have hmem := mem_ker_iff_span M bw hp (hmon j').1 (R.get j').2.1 (φ j') (hφsum j')
      constructor
      · rintro ⟨b, hb, rfl⟩
        exact ⟨b.2, ((Q j').valuation_lt_one_iff_mem (K := L) b).2 ((hmem b).2 hb)⟩
      · rintro ⟨hx, hv⟩
        exact ⟨⟨x, hx⟩, (hmem _).1 (((Q j').valuation_lt_one_iff_mem (K := L) ⟨x, hx⟩).1 hv), rfl⟩
    refine ⟨?_, hfrac⟩
    have hle : mulOb Bc (algebraMap K[X] L (tp p)) ≤ fracI M S G Bc hO ([O.one], hnf O (k + 1) rows) := by
      intro x hx
      obtain ⟨y, hy, rfl⟩ := (mem_mulOb Bc).1 hx
      refine (hfrac _).2 ⟨Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _) hy, ?_⟩
      have hm : algebraMap K[X] L (tp p) * y = algebraMap Bc L (algebraMap K[X] Bc (tp p) * ⟨y, hy⟩) := by
        rw [map_mul, ← IsScalarTower.algebraMap_apply]; rfl
      rw [hm, (Q j').valuation_lt_one_iff_mem (K := L)]
      exact Ideal.mul_mem_right _ _ (hφp j')
    have hok := codeOK_of_mulOb_le S G Bc hO [O.one] _ hsupp (by rw [toPoly_one (M := M)]; exact one_ne_zero)
      hp.ne_zero hle
    exact ⟨hok.1, hok.2.1, by change toPoly M [O.one] ≠ 0; rw [toPoly_one (M := M)]; exact one_ne_zero, hok.2.2⟩
  · -- a residue basis
    set j' := Fin.cast hlen j
    set m := tp (R.get j').1 with hm
    haveI : Fact (Irreducible m) := ⟨(hmon j').2⟩
    have hdm : ((placeCodesP O (k + 1) fac fs o p).get j).2 = m.natDegree := by
      rw [hget j]; exact (natDegree_eq_degOf M _ (hmon j').1.ne_zero).symm
    set pb := AdjoinRoot.powerBasis (hmon j').1.ne_zero with hpb
    have hdim : pb.dim = m.natDegree := AdjoinRoot.powerBasis_dim _
    choose r hr using fun l : Fin ((placeCodesP O (k + 1) fac fs o p).get j).2 ↦
      hsurj j' (AdjoinRoot.root m ^ (l : ℕ))
    have hφr : ∀ c : Fin ((placeCodesP O (k + 1) fac fs o p).get j).2 → K,
        φ j' (∑ l, algebraMap K[X] Bc (C (c l)) * r l) = ∑ l, c l • pb.basis (Fin.cast (hdm.trans hdim.symm) l) := by
      intro c
      rw [map_sum]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [map_mul, hφC, hr, Algebra.smul_def, PowerBasis.coe_basis, AdjoinRoot.powerBasis_gen]
      rfl
    refine ⟨r, fun x ↦ ?_, fun c hc ↦ ?_⟩
    · set e := Fin.cast (hdm.trans hdim.symm)
      refine ⟨fun l ↦ pb.basis.repr (φ j' x) (e l), ?_⟩
      change _ ∈ RingHom.ker (φ j')
      rw [RingHom.mem_ker, map_sub, hφr, sub_eq_zero]
      conv_lhs => rw [← pb.basis.sum_repr (φ j' x)]
      exact (Fintype.sum_equiv (finCongr (hdm.trans hdim.symm)) _ _ fun l ↦ rfl).symm
    · have hc' : (∑ l, algebraMap K[X] Bc (C (c l)) * r l) ∈ RingHom.ker (φ j') := hc
      have h0 := RingHom.mem_ker.1 hc'
      rw [hφr] at h0
      have h2 : ∑ l' : Fin pb.dim, c (Fin.cast (hdm.trans hdim.symm).symm l') • pb.basis l' = 0 := by
        rw [← h0, ← (finCongr (hdm.trans hdim.symm)).sum_comp]
        simp only [finCongr_apply, Fin.cast_cast, Fin.cast_eq_self]
      have h3 := Fintype.linearIndependent_iff.1 pb.basis.linearIndependent _ h2
      funext l
      simpa using h3 (Fin.cast (hdm.trans hdim.symm) l)

end VerifiedRisch.R2
