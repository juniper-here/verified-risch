import VerifiedRisch.R2LogHaltLists
import VerifiedRisch.T3GlobalMap
import VerifiedRisch.T3LiftFam
import VerifiedRisch.T3Reflect

/-!
# Round 2's global certificate passes RTB's global check (N7b, step 5)

`globalOfR2_check`: in the setting of `logPartT_spec` (a Round 2 setup `S` over algebraically
closed constants `K`, codes read in a number field `F'` by `emb` with `ψ ∘ emb = M.sem`, the
curve problem `P` valid and read through `ψ` as `S`'s curve), `globalOfR2 emb o es P` passes
`globalCheck`.

The proof: the basis `(redD, redBs)` read through `ψ` is a representation of Round 2's basis;
RTB's checks hold over `K` (`ibCert_check_red`); the basis checks descend to `F'`
(`basisCheckAt_reflect`, `basisCheckInfS_reflect`); the rest (shape, certificates, cover) is
checked directly on `F'`.
-/

open Polynomial Curves Differential IntermediateField

namespace VerifiedRisch.R2

set_option linter.unusedSectionVars false

open GPoly Ech CPoly Sup

lemma idx0Of_spec {es : List ℤ} (hex : ∃ i, i < es.length ∧ es.getD i 0 = 0) :
    idx0Of es < es.length ∧ es.getD (idx0Of es) 0 = 0 := by
  obtain ⟨i, hi, h0⟩ := hex
  have hlt : idx0Of es < es.length := by
    unfold idx0Of
    refine List.findIdx_lt_length_of_exists ⟨es[i], List.getElem_mem hi, ?_⟩
    rw [List.getD_eq_getElem _ _ hi] at h0
    simp [h0]
  refine ⟨hlt, ?_⟩
  unfold idx0Of at hlt ⊢
  have := List.findIdx_getElem (p := fun e : ℤ ↦ decide (e = 0)) (xs := es) (w := hlt)
  rw [List.getD_eq_getElem _ _ hlt]
  simpa using this

section Abstract

variable {F : Type*} [Field F] [DecidableEq F]

/-- **`ibCheck` of a computed certificate** from its parts. -/
lemma ibCheck_ibCertOf {Fc : BPoly F} {n k : ℕ} {Bc : List (BPoly F)} {Dc : CPoly F}
    {δL : List ℕ} {pts : List (F × BranchCert F)} {infc : BranchCert F} {G : CPoly F}
    (hsh : shapeCheck Fc n k = true) (hD : isZero Dc = false)
    (hlen : ∀ j < n, (Bc.getD j []).length ≤ n)
    (hpts : ∀ p ∈ pts, certCheck Fc n p.1 p.2 = true ∧ ∃ Lm, basisCheckAt n Bc Dc p.1 p.2 Lm = true)
    (hcov : coverCheck G (pts.map Prod.fst) = true)
    (hinf : certCheck (invB Fc k (k * n)) n 0 infc = true)
    (hbi : ∃ Lm, basisCheckInfS n k Bc Dc δL infc Lm = true) :
    ibCheck Fc n k (ibCertOf n k Bc Dc δL pts infc) G = true := by
  simp only [ibCheck, ibCertOf, Bool.and_eq_true, Bool.not_eq_true',
    List.all_eq_true, List.mem_range, List.mem_map]
  refine ⟨⟨⟨⟨⟨⟨hsh, hD⟩, fun j hj ↦ decide_eq_true (hlen j hj)⟩, ?_⟩, ?_⟩, hinf⟩, ?_⟩
  · rintro _ ⟨p, hp, rfl⟩
    obtain ⟨hc, Lm, hLm⟩ := hpts p hp
    exact ⟨hc, basisCheckAt_lmAt hLm⟩
  · simpa [List.map_map, Function.comp_def] using hcov
  · obtain ⟨Lm, hLm⟩ := hbi
    exact basisCheckInfS_lmInf hLm

end Abstract

section IBProj

variable {F : Type*} [Field F] [DecidableEq F] {n k : ℕ} {Bc : List (BPoly F)} {Dc : CPoly F}
  {δL : List ℕ} {pts : List (F × BranchCert F)} {infc : BranchCert F}

@[simp] lemma ibCertOf_Bc : (ibCertOf n k Bc Dc δL pts infc).Bc = Bc := rfl
@[simp] lemma ibCertOf_Dc : (ibCertOf n k Bc Dc δL pts infc).Dc = Dc := rfl
@[simp] lemma ibCertOf_δL : (ibCertOf n k Bc Dc δL pts infc).δL = δL := rfl
@[simp] lemma ibCertOf_infc : (ibCertOf n k Bc Dc δL pts infc).infc = infc := rfl
@[simp] lemma ibCertOf_pts : (ibCertOf n k Bc Dc δL pts infc).pts =
    pts.map fun p ↦ (p.1, p.2, lmAt n Bc Dc p.1 p.2) := rfl
@[simp] lemma ibCertOf_Linf : (ibCertOf n k Bc Dc δL pts infc).Linf =
    lmInf n k Bc Dc δL infc := rfl

end IBProj

section Reflect

variable {F K : Type*} [Field F] [DecidableEq F] [Field K] [DecidableEq K] (ψ : F →+* K)

/-- **Reflection of `ibCheck` for a computed certificate**: the checks that are not about the
cover or the shape pass over `F` when the `ψ`-image passes over `K`. -/
lemma ibCheck_ibCertOf_reflect {Fc : BPoly F} {n k : ℕ} {Bc : List (BPoly F)} {Dc : CPoly F}
    {δL : List ℕ} {pts : List (F × BranchCert F)} {infc : BranchCert F} {G : CPoly K}
    (hDl : Dc.getLast? = some 1) (hN : 0 < infc.N)
    (h : ibCheck (Fc.map (·.map ψ)) n k (ibCertOf n k (Bc.map (·.map (·.map ψ))) (Dc.map ψ) δL
      (pts.map fun p ↦ (ψ p.1, p.2.mapR ψ)) (infc.mapR ψ)) G = true) :
    isZero Dc = false ∧ (∀ j < n, (Bc.getD j []).length ≤ n) ∧
      (∀ p ∈ pts, ∃ Lm, basisCheckAt n Bc Dc p.1 p.2 Lm = true) ∧
      ∃ Lm, basisCheckInfS n k Bc Dc δL infc Lm = true := by
  simp only [ibCheck, ibCertOf_Bc, ibCertOf_Dc, ibCertOf_δL, ibCertOf_infc, ibCertOf_pts,
    ibCertOf_Linf, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
    List.all_eq_true, List.mem_range, List.mem_map, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂] at h
  obtain ⟨⟨⟨⟨⟨⟨-, hz⟩, hl⟩, hp⟩, -⟩, -⟩, hinf⟩ := h
  refine ⟨?_, ?_, ?_, ?_⟩
  · by_contra hne
    have h1 : CPoly.isZero Dc = true := by simpa using hne
    have h2 := (CPoly.isZero_iff _).1 h1
    have h3 : CPoly.isZero (Dc.map ψ) = true := (CPoly.isZero_iff _).2 (by
      rw [Sup.toPoly_mapHom, h2, Polynomial.map_zero])
    rw [h3] at hz; exact Bool.noConfusion hz
  · intro j hj
    have := hl j hj
    simp only [getD_mapLL, List.length_map] at this
    exact of_decide_eq_true this
  · intro p hp'
    exact Curves.basisCheckAt_reflect ψ (Lmk := _) (hp p hp').2
  · exact Curves.basisCheckInfS_reflect ψ hDl hN hinf

/-- `normCheck` reflects. -/
lemma normCheck_ibCertOf_reflect {n k : ℕ} {Bc : List (BPoly F)} {Dc : CPoly F} {δL : List ℕ}
    {pts : List (F × BranchCert F)} {infc : BranchCert F} {pts' : List (K × BranchCert K)}
    {infc' : BranchCert K}
    (h : normCheck n (ibCertOf n k (Bc.map (·.map (·.map ψ))) (Dc.map ψ) δL pts' infc') = true) :
    normCheck n (ibCertOf n k Bc Dc δL pts infc) = true := by
  simp only [normCheck, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h ⊢
  simp only [ibCertOf_Bc, ibCertOf_Dc, ibCertOf_δL] at h ⊢
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine ⟨⟨?_, h2⟩, h3⟩
  rw [getD_mapLLL] at h1
  have hinj : Function.Injective (List.map (List.map ψ)) :=
    List.map_injective_iff.2 (List.map_injective_iff.2 ψ.injective)
  apply hinj
  rw [h1]; rfl

end Reflect

section Maps

variable {F F' : Type*} [Field F] [DecidableEq F] [Field F'] [DecidableEq F'] [CharZero F]
  [CharZero F'] (ι : F →+* F')

lemma invB_mapR (Fc : BPoly F) (k m : ℕ) :
    invB (Fc.map (·.map ι)) k m = (invB Fc k m).map (·.map ι) := by
  have := (invB_pext (S := ⊤) (g := ι.comp (⊤ : Subring F).subtype) Fc k m
    (fun _ _ _ _ ↦ Subring.mem_top _)).2
  rw [pext_top_fun] at this
  exact this.symm

lemma toPoly_detC_map (n : ℕ) (Bc : List (BPoly F)) :
    toPoly (detC n (Bc.map (·.map (·.map ι)))) = (toPoly (detC n Bc)).map ι := by
  rw [toPoly_detC, toPoly_detC, ← coe_mapRingHom, RingHom.map_det]
  congr 1
  refine Matrix.ext fun i j ↦ ?_
  have hg : (Bc.map (·.map (·.map ι))).getD j [] = (Bc.getD j []).map (·.map ι) := by
    simpa using getD_map_list (·.map (·.map ι)) Bc [] j
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, coe_mapRingHom]
  rw [hg, toB_mapL, coeff_map, coe_mapRingHom]

lemma le_foldr_max : ∀ (l : List ℕ) (x : ℕ), x ∈ l → x ≤ l.foldr max 0
  | [], x, h => by cases h
  | a :: l, x, h => by
    rcases List.mem_cons.1 h with rfl | h
    · exact le_max_left _ _
    · exact (le_foldr_max l x h).trans (le_max_right _ _)

end Maps

section Delta

variable {α K : Type*} [Field K] [CharZero K] [DecidableEq K] [Differential K]
  {O : COps α} {M : CField α K O}
variable {L : Type*} [Field L] [CharZero L] [Algebra K[X] L] [FaithfulSMul K[X] L]
  [NoZeroSMulDivisors K[X] L] [Algebra K L] [IsScalarTower K K[X] L] {θ : L} {k : ℕ}
  (fs : Row α) (S : Setup M θ k fs) (es : List ℤ)

lemma ofFn_normδ (i₀ : Fin (S.curve fs).F.natDegree) (hi₀ : (i₀ : ℕ) = idx0Of es) :
    List.ofFn (CurveData.normδ i₀ (S.rδ fs es)) = normδL (S.curve fs).F.natDegree es (idx0Of es) := by
  apply List.ext_getElem
  · rw [List.length_ofFn, normδL, List.length_map, List.length_range]
  · intro j h1 h2
    have hj : j < (S.curve fs).F.natDegree := by rwa [List.length_ofFn] at h1
    simp only [List.getElem_ofFn, normδL, List.getElem_map, List.getElem_range]
    have hsw : ((Equiv.swap (S.curve fs).idx0 i₀ ⟨j, hj⟩ : Fin (S.curve fs).F.natDegree) : ℕ) =
        swap0 (idx0Of es) j := by
      rw [← hi₀]
      exact swap_val (Nat.pos_of_ne_zero (S.curve fs).natDegree_F_ne_zero) i₀ _
    simp only [CurveData.normδ, Setup.rδ, hsw]

end Delta

section Main

variable {α K : Type*} [Field K] [CharZero K] [DecidableEq K] [Differential K] [IsAlgClosed K]
  {O : COps α} {M : CField α K O}
variable {L : Type*} [Field L] [CharZero L] [Algebra K[X] L] [FaithfulSMul K[X] L]
  [NoZeroSMulDivisors K[X] L] [Algebra K L] [IsScalarTower K K[X] L] {θ : L} {k : ℕ}
  (fs : Row α) (S : Setup M θ k fs)
variable (F : Type*) [Field F] [Algebra K[X] F] [IsFractionRing K[X] F] [Algebra F L]
  [IsScalarTower K[X] F L]
variable (o : Ord α) (es : List ℤ) (hO : ∀ x, x ∈ ordOf M θ k o ↔ IsIntegral K[X] x)
  (hnorm : ∀ y : Fin (k + 1) → F, IntInf K L (∑ i, algebraMap F L (y i) * wv M θ k o i) ↔
      ∀ i : Fin (k + 1), y i * tE K F ^ (-es.getD i 0) ∈ infRing K F)
  (hli : LinearIndependent K[X] (fun i : Fin (k + 1) ↦ wv M θ k o i))
variable {F' : Type*} [Field F'] [DecidableEq F'] [CharZero F'] (ψ : F' →+* K) (emb : α → F')
  (hemb : ∀ a, ψ (emb a) = M.sem a)

set_option maxHeartbeats 1000000 in
include hO hnorm hli hemb in
/-- **Round 2's global certificate passes RTB's global check.** -/
theorem globalOfR2_check (hD0 : GPoly.toPoly M o.1 ≠ 0) (hlen : es.length = k + 1)
    (hrows : ∀ r ∈ o.2, rsem M r ∈ supp (k + 1))
    (P : CurveProb F') (hV : P.valid = true)
    (hSF : (S.curve fs).F = (toB P.Fc).map (mapRingHom ψ)) :
    (globalOfR2 emb o es P).globalCheck = true := by
  have hVF := P.valid_spec hV
  have hF : (S.curve fs).F.natDegree = k + 1 := curveF_natDegree fs
  have hnP : (S.curve fs).F.natDegree = P.n := (S.curve fs).natDegree_F_eq P ψ hSF hVF
  have hn : P.n = k + 1 := hnP.symm.trans hF
  obtain ⟨i1, hi1⟩ := S.exists_es_zero fs F o es hO hnorm hli
  have hex : ∃ i, i < es.length ∧ es.getD i 0 = 0 := ⟨i1, by have := i1.2; omega, hi1⟩
  obtain ⟨hlt, hz⟩ := idx0Of_spec hex
  let i₀ : Fin (S.curve fs).F.natDegree := ⟨idx0Of es, by omega⟩
  have hi₀ : (i₀ : ℕ) = idx0Of es := rfl
  obtain ⟨w, hw, hs⟩ := (S.curve fs).certInfSys (K := K) P ψ hSF hVF
  let τ : (S.curve fs).InfSys := ⟨P.inf.N, hVF.infN,
    fun j ↦ HahnSeries.single (-((P.k * P.inf.N : ℕ) : ℤ)) (1 : K) *
      HahnSeries.ofPowerSeries ℤ K (w j), hs⟩
  obtain ⟨a, ha, hai⟩ := S.fnWQ_rowB_const fs F o es hO hnorm τ (finCongr hF i₀) hz
    (hli.ne_zero _)
  have hrow : ∀ j, rsem M (o.2.getD j []) ∈ supp (k + 1) := fun j ↦ by
    by_cases hj : j < o.2.length
    · rw [List.getD_eq_getElem _ _ hj]; exact hrows _ (List.getElem_mem hj)
    · rw [List.getD_eq_default _ _ (by omega)]
      simp [rsem_nil]
  have hDk := Dk_ne hemb hD0 (es := es) (n := P.n)
  have hfnk := fun j ↦ Setup.fnWQ_Bk fs S hemb hD0 hrow a i₀ j hi₀ hn hai
  have hdegk := fun j ↦ natDegree_Bk fs S hemb hD0 hrow a i₀ j hi₀ hn
  have hcop : ∀ z : K, (Dk ψ emb o es P.n).IsRoot z → ∃ l : Fin (S.curve fs).F.natDegree,
      l ≠ i₀ ∧ ∃ i, ((Bk ψ emb o es P.n a i₀ l).coeff i).eval z ≠ 0 := by
    intro z hz
    obtain ⟨l, hl, hl0, i, hne⟩ := exists_row_ne hemb hD0 hz
    have hli0 : l ≠ (i₀ : ℕ) := hi₀ ▸ hl0
    refine ⟨⟨l, by omega⟩, fun h ↦ hli0 (congrArg Fin.val h), i, ?_⟩
    have e : Bk ψ emb o es P.n a i₀ l =
        (toB ((redBs emb o es P.n).getD l [])).map (mapRingHom ψ) := by
      simp only [Bk, hli0, ↓reduceIte]
    rw [e]; exact hne
  obtain ⟨hcov1, hcov2⟩ := S.cover_red fs F o es hO hnorm hli (Dk ψ emb o es P.n)
    (fun j ↦ Bk ψ emb o es P.n a i₀ j) hfnk hDk hdegk τ i₀ hz hcop
  have hDne : toPoly (redD emb o es P.n) ≠ 0 := fun h ↦ hDk (by rw [Dk, h, Polynomial.map_zero])
  have hBcK : CurveData.bcOf (CurveData.normB (fun j : Fin (S.curve fs).F.natDegree ↦
      Bk ψ emb o es P.n a i₀ j) (Dk ψ emb o es P.n) i₀) =
      (normBc P.n (redBs emb o es P.n) (redD emb o es P.n) (idx0Of es)).map (·.map (·.map ψ)) :=
    bcOf_normB_eq fs S hemb hD0 a i₀ hi₀ hn
  have hDcK : CurveData.dcOf (CurveData.normD (Dk ψ emb o es P.n)) =
      (normDc (redD emb o es P.n)).map ψ := dcOf_normD hDne
  have hδK : List.ofFn (CurveData.normδ i₀ (S.rδ fs es)) = normδL P.n es (idx0Of es) := by
    rw [ofFn_normδ fs S es i₀ hi₀, hnP]
  have hdet := S.normB_det_red fs F o es hO hnorm hli (Dk ψ emb o es P.n)
    (fun j ↦ Bk ψ emb o es P.n a i₀ j) hfnk hDk hdegk τ i₀ hz
  set Dc := normDc (redD emb o es P.n) with hDc
  set Bc := normBc P.n (redBs emb o es P.n) (redD emb o es P.n) (idx0Of es) with hBc
  set δL := normδL P.n es (idx0Of es) with hδL
  clear_value Dc Bc δL
  have hdisc : (S.curve fs).discR = (CPoly.toPoly (discRC P.Fc P.n P.k)).map ψ :=
    (S.curve fs).discR_eq hSF hVF
  have hDcpoly : (CPoly.toPoly Dc).map ψ = CurveData.normD (Dk ψ emb o es P.n) := by
    refine (Sup.toPoly_mapHom ψ Dc).symm.trans ?_
    rw [← hDcK, CurveData.toPoly_dcOf]
  have hdetpoly : (CPoly.toPoly (detC P.n Bc)).map ψ =
      (CurveData.coeffMat (CurveData.normB (fun j : Fin (S.curve fs).F.natDegree ↦
        Bk ψ emb o es P.n a i₀ j) (Dk ψ emb o es P.n) i₀)).det := by
    have := CurveData.toPoly_detC_bcOf (S := S.curve fs) (CurveData.normB
      (fun j : Fin (S.curve fs).F.natDegree ↦ Bk ψ emb o es P.n a i₀ j) (Dk ψ emb o es P.n) i₀)
    rw [hBcK] at this
    conv_lhs at this => rw [hnP]
    rw [toPoly_detC_map] at this
    exact this
  have hcd : ∀ z : K, (S.curve fs).discR.IsRoot z → ∃ a ∈ P.pts.map Prod.fst, z = ψ a :=
    fun z h ↦ by
      refine coverCheck_spec _ _ hVF.cover ψ z ?_
      rw [CPoly.toPoly_mul, Polynomial.map_mul, eval_mul, ← hdisc, h.eq_zero, mul_zero]
  have hroots : ∀ z : K, ((CPoly.toPoly (mul (mul (discRC P.Fc P.n P.k) Dc)
      (detC P.n Bc))).map ψ).eval z = 0 → ∃ a ∈ P.pts.map Prod.fst, z = ψ a := by
    intro z hz
    rw [CPoly.toPoly_mul, CPoly.toPoly_mul, Polynomial.map_mul, Polynomial.map_mul, ← hdisc,
      hDcpoly, hdetpoly, eval_mul, eval_mul] at hz
    rcases mul_eq_zero.1 hz with h | h
    · rcases mul_eq_zero.1 h with h | h
      · exact hcd z h
      · exact hcd z (hcov1 z h)
    · exact hcd z (hcov1 z (hcov2 z h))
  have hGne : CPoly.toPoly (mul (mul (discRC P.Fc P.n P.k) Dc) (detC P.n Bc)) ≠ 0 := by
    have h1 : CPoly.toPoly (discRC P.Fc P.n P.k) ≠ 0 := by
      intro h0
      have := hVF.R0l
      rw [(trim_eq_nil_iff P.R0).mpr (by rw [CurveProb.R0, CPoly.toPoly_trim, CPoly.toPoly_mul, h0,
        zero_mul])] at this
      simp at this
    have h2 : CPoly.toPoly Dc ≠ 0 := fun h0 ↦ (CurveData.normD_ne_zero _ hDk)
      (by rw [← hDcpoly, h0, Polynomial.map_zero])
    have h3 : CPoly.toPoly (detC P.n Bc) ≠ 0 := fun h0 ↦ hdet (by
      rw [← hdetpoly, h0, Polynomial.map_zero])
    rw [CPoly.toPoly_mul, CPoly.toPoly_mul]
    exact mul_ne_zero (mul_ne_zero h1 h2) h3
  have hpfst : (ptsR2 Dc P).map Prod.fst = P.pts.map Prod.fst := by
    simp [ptsR2, List.map_map, Function.comp_def]
  have hcovF : coverCheck (mul (mul (discRC P.Fc P.n P.k) Dc) (detC P.n Bc))
      ((ptsR2 Dc P).map Prod.fst) = true := by
    rw [hpfst]; exact coverCheck_complete _ _ hGne ψ hroots
  have hcertF : ∀ p ∈ ptsR2 Dc P, certCheck P.Fc P.n p.1 p.2 = true := by
    intro p hp
    obtain ⟨ac, hac, rfl⟩ := List.mem_map.1 hp
    exact certCheck_lift hVF.mon hVF.deg (hVF.certs ac hac) (le_max_left _ _)
  have hinfF : certCheck (invB P.Fc P.k (P.k * P.n)) P.n 0 (infR2 Dc Bc P) = true :=
    certCheck_lift hVF.mon' hVF.deg' hVF.certInf (le_max_left _ _)
  have hFK : (S.curve fs).F = toB (P.Fc.map (·.map ψ)) := by rw [hSF, toB_mapL]
  have hshP := (shapeCheck_of_valid hV).1
  have hshK : shapeCheck (P.Fc.map (·.map ψ)) (S.curve fs).F.natDegree P.k = true := by
    rw [hnP]; exact shapeCheck_mapR ψ hshP
  set ptsK : List (K × BranchCert K) :=
    (ptsR2 Dc P).map fun p ↦ (ψ p.1, p.2.mapR ψ) with hptsK
  set infK : BranchCert K := (infR2 Dc Bc P).mapR ψ with hinfK
  have hptsC : ∀ p ∈ ptsK, certCheck (P.Fc.map (·.map ψ)) (S.curve fs).F.natDegree p.1 p.2 = true := by
    intro p hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
    rw [hnP]; exact certCheck_mapR ψ (hcertF q hq)
  have hprecK : ∀ p ∈ ptsK, muD (CurveData.dcOf (CurveData.normD (Dk ψ emb o es P.n))) p.1 p.2.N +
      p.2.N ≤ p.2.prec := by
    intro p hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
    obtain ⟨ac, hac, rfl⟩ := List.mem_map.1 hq
    simp only [BranchCert.mapR, ptsR2, liftCert_N, liftCert_prec]
    rw [hDcK, (muD_map ψ Dc ac.1 ac.2.N).1]
    exact le_max_right _ _
  have hinfK' : certCheck (invB (P.Fc.map (·.map ψ)) P.k (P.k * (S.curve fs).F.natDegree))
      (S.curve fs).F.natDegree 0 infK = true := by
    rw [hnP, invB_mapR]
    have := certCheck_mapR ψ hinfF
    rwa [map_zero] at this
  have hprecIK : ∀ j : Fin (S.curve fs).F.natDegree, infK.N * synDelta P.k
      (CurveData.dcOf (CurveData.normD (Dk ψ emb o es P.n)))
      (ofB (CurveData.normB (fun j ↦ Bk ψ emb o es P.n a i₀ j) (Dk ψ emb o es P.n) i₀ j)) +
      infK.N ≤ infK.prec := by
    intro j
    have hj : j.1 < P.n := hnP ▸ j.2
    have e1 : ofB (CurveData.normB (fun j ↦ Bk ψ emb o es P.n a i₀ j) (Dk ψ emb o es P.n) i₀ j) =
        (Bc.getD j []).map (·.map ψ) := by
      have h2 : (CurveData.bcOf (CurveData.normB (fun j ↦ Bk ψ emb o es P.n a i₀ j)
          (Dk ψ emb o es P.n) i₀)).getD j [] =
          ofB (CurveData.normB (fun j ↦ Bk ψ emb o es P.n a i₀ j) (Dk ψ emb o es P.n) i₀ j) := by
        rw [List.getD_eq_getElem _ _ (by simpa [CurveData.bcOf] using j.2)]
        simp [CurveData.bcOf]
        rfl
      rw [← h2, hBcK, getD_mapLLL]
    rw [e1, hDcK, synDelta_map]
    have hb := le_foldr_max ((List.range P.n).map fun j ↦ synDelta P.k Dc (Bc.getD j []))
      (synDelta P.k Dc (Bc.getD j [])) (List.mem_map.2 ⟨j, List.mem_range.2 hj, rfl⟩)
    change (infR2 Dc Bc P).N * _ + (infR2 Dc Bc P).N ≤ (infR2 Dc Bc P).prec
    simp only [infR2, liftCert_N, liftCert_prec]
    refine le_trans ?_ (le_max_right _ _)
    exact Nat.add_le_add_right (Nat.mul_le_mul_left _ hb) _
  have hcovK : coverCheck ((mul (mul (discRC P.Fc P.n P.k) Dc) (detC P.n Bc)).map ψ)
      (ptsK.map Prod.fst) = true := by
    have hG0 : CPoly.toPoly ((mul (mul (discRC P.Fc P.n P.k) Dc) (detC P.n Bc)).map ψ) ≠ 0 := by
      rw [Sup.toPoly_mapHom]
      exact fun h ↦ hGne (Polynomial.map_injective _ ψ.injective (by rwa [Polynomial.map_zero]))
    refine coverCheck_complete _ _ hG0 (RingHom.id K) fun z hz ↦ ?_
    rw [Sup.toPoly_mapHom, Polynomial.map_id] at hz
    obtain ⟨a', ha', rfl⟩ := hroots z hz
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ha'
    exact ⟨ψ b.1, List.mem_map.2 ⟨_, List.mem_map.2 ⟨_, List.mem_map.2 ⟨b, hb, rfl⟩, rfl⟩, rfl⟩,
      rfl⟩
  obtain ⟨hib, hnc, hDl', -⟩ := S.ibCert_check_red fs F o es hO hnorm hli (Dk ψ emb o es P.n)
    (fun j ↦ Bk ψ emb o es P.n a i₀ j) hfnk hDk hdegk τ i₀ hz (P.Fc.map (·.map ψ)) hFK P.k
    hshK ptsK hptsC hprecK infK hinfK' hprecIK _ hcovK
  rw [hBcK, hDcK, hδK, hnP] at hib hnc hDl'
  simp only [ibCertOf_Dc] at hDl'
  have hDl : Dc.getLast? = some 1 := by
    rw [List.getLast?_map] at hDl'
    cases hx : Dc.getLast? with
    | none => rw [hx] at hDl'; exact absurd hDl' (by simp)
    | some x =>
      rw [hx] at hDl'
      have : ψ x = ψ 1 := by simpa using hDl'
      rw [ψ.injective this]
  have hN : 0 < (infR2 Dc Bc P).N := by
    simp only [infR2, liftCert_N]; exact hVF.infN
  obtain ⟨hz0, hlenB, hbp, hbi⟩ := ibCheck_ibCertOf_reflect ψ (infc := infR2 Dc Bc P)
    (pts := ptsR2 Dc P) hDl hN hib
  have hnc' := normCheck_ibCertOf_reflect ψ (pts := ptsR2 Dc P) (infc := infR2 Dc Bc P) hnc
  have hibF := ibCheck_ibCertOf hshP hz0 hlenB
    (fun p hp ↦ ⟨hcertF p hp, hbp p hp⟩) hcovF hinfF hbi
  have hgl : globalOfR2 emb o es P = ⟨P.Fc, P.n, P.k, P.k,
      ibCertOf P.n P.k Bc Dc δL (ptsR2 Dc P) (infR2 Dc Bc P), 0, [], [], [], [], 0⟩ := by
    rw [hDc, hBc, hδL]; rfl
  rw [hgl]
  simp only [GlobalCert.globalCheck, GlobalCert.G, ibCertOf_Dc, ibCertOf_Bc]
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range]
  exact ⟨⟨⟨⟨⟨⟨hibF, hnc'⟩, decide_eq_true hDl⟩, fun j hj ↦ (shapeCheck_of_valid hV).2 j hj⟩,
    by simp [GlobalCert.ptCheck]⟩, rfl⟩, by simp⟩

end Main

end VerifiedRisch.R2
