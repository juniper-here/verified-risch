import VerifiedRisch.R2LogPartT
import VerifiedRisch.R2ResRootDet
import VerifiedRisch.R2AnsCols
import VerifiedRisch.R2AnsHs
import VerifiedRisch.R2IdealLat
import VerifiedRisch.R2LogHaltG0

/-!
# The log part with the torsion order: the specification (N7b, step 5)

**`logPartT_spec`**: for every coordinate answer `(b, λ s, Z, mm, t)` of `logPartT`, over any
Round 2 setup with algebraically closed constants `K` into which the codes are read compatibly
(`ψ' ∘ cv = M.sem`), there is a `DivData` for `Z` (the inverse of `λ` times the place certificate's
divisor) such that `t = torsOrd Z mm` is the torsion order of the divisor: `some m` is the least
`m > 0` with `m (Γ − c ∞ₓ)` principal (and `princGen` finds a generator of `(Ō : Zᵐ)`), `none`
means that no positive multiple is principal.

Pieces: `denL_dvd`, `expOf_eq` (the exponents are exact), `resL_ne`/`resL_pairwise` (the residues
are nonzero and distinct), `codeOK_idProdZ` (the code facts of `Z`), `ord_le_N` (a squarefree `D`),
the curve and the integrand of the problem (`curveF_probR2'`, `fE_probR2'`).
-/

open Polynomial HahnSeries Curves Differential IntermediateField

namespace VerifiedRisch.R2

set_option linter.unusedSectionVars false

open GPoly Ech Round2 CPoly Sup EllQuad.QCoords

section Pure

lemma dvd_foldl_lcm_den : ∀ (qs : List ℚ) (a : ℕ),
    a ∣ qs.foldl (fun a q ↦ Nat.lcm a q.den) a ∧
      ∀ q ∈ qs, q.den ∣ qs.foldl (fun a q ↦ Nat.lcm a q.den) a := by
  intro qs
  induction qs with
  | nil => intro a; exact ⟨dvd_rfl, by simp⟩
  | cons b l ih =>
    intro a
    obtain ⟨h1, h2⟩ := ih (Nat.lcm a b.den)
    refine ⟨(Nat.dvd_lcm_left _ _).trans h1, fun q hq ↦ ?_⟩
    rcases List.mem_cons.mp hq with rfl | hq
    · exact (Nat.dvd_lcm_right _ _).trans h1
    · exact h2 q hq

/-- Every denominator divides `denL`. -/
lemma denL_dvd {qs : List ℚ} {q : ℚ} (hq : q ∈ qs) : q.den ∣ denL qs :=
  (dvd_foldl_lcm_den qs 1).2 q hq

lemma denL_pos (qs : List ℚ) : 0 < denL qs := by
  have key : ∀ (qs : List ℚ) (a : ℕ), 0 < a → 0 < qs.foldl (fun a q ↦ Nat.lcm a q.den) a := by
    intro qs
    induction qs with
    | nil => intro a ha; exact ha
    | cons b l ih => intro a ha; exact ih _ (Nat.lcm_pos ha b.den_pos)
  exact key qs 1 one_pos

/-- **The exponent is exact** when the denominator divides the scale. -/
lemma expOf_eq {lam : ℕ} {q : ℚ} (h : q.den ∣ lam) : (expOf lam q : ℚ) = -(lam * q) := by
  obtain ⟨m, hm⟩ := h
  have e : (lam : ℚ) * q = (m * q.num : ℤ) := by
    rw [hm]; push_cast
    rw [mul_comm (q.den : ℚ), mul_assoc, Rat.den_mul_eq_num]
  rw [expOf, e, Rat.num_intCast]
  push_cast; ring

variable {α : Type*} {K : Type*} [Field K] [Differential K] {O : COps α} (M : CField α K O)

lemma dedupO_mem_aux : ∀ (rs acc : List α) (r : α),
    r ∈ rs.foldl (fun acc r ↦ if acc.any fun s ↦ O.isZero (O.add s (O.neg r)) then acc
      else acc ++ [r]) acc → r ∈ acc ∨ r ∈ rs := by
  intro rs
  induction rs with
  | nil => intro acc r hr; exact Or.inl hr
  | cons x rs ih =>
    intro acc r hr
    rw [List.foldl_cons] at hr
    split_ifs at hr with hx
    · exact (ih acc r hr).imp id (List.mem_cons_of_mem _)
    · rcases ih _ r hr with h | h
      · rcases List.mem_append.1 h with h | h
        · exact Or.inl h
        · rw [List.mem_singleton] at h; subst h; exact Or.inr List.mem_cons_self
      · exact Or.inr (List.mem_cons_of_mem _ h)

lemma dedupO_pw_aux : ∀ (rs acc : List α), acc.Pairwise (fun r r' ↦ M.sem r ≠ M.sem r') →
    (rs.foldl (fun acc r ↦ if acc.any fun s ↦ O.isZero (O.add s (O.neg r)) then acc
      else acc ++ [r]) acc).Pairwise (fun r r' ↦ M.sem r ≠ M.sem r') := by
  intro rs
  induction rs with
  | nil => intro acc hp; exact hp
  | cons x rs ih =>
    intro acc hp
    rw [List.foldl_cons]
    split_ifs with hx
    · exact ih acc hp
    · refine ih _ ?_
      rw [List.pairwise_append]
      refine ⟨hp, List.pairwise_singleton _ _, fun a ha b hb ↦ ?_⟩
      rw [List.mem_singleton] at hb
      subst hb
      intro he
      apply hx
      rw [List.any_eq_true]
      refine ⟨a, ha, ?_⟩
      rw [M.isZero_iff, M.sem_add, M.sem_neg, he, add_neg_cancel]

/-- `dedupO` keeps elements of the list. -/
lemma dedupO_mem {rs : List α} {r : α} (h : r ∈ dedupO O rs) : r ∈ rs := by
  have := dedupO_mem_aux rs [] r h
  simpa using this

/-- `dedupO` keeps values pairwise distinct. -/
lemma dedupO_pairwise (rs : List α) :
    (dedupO O rs).Pairwise (fun r r' ↦ M.sem r ≠ M.sem r') :=
  dedupO_pw_aux M rs [] List.Pairwise.nil

variable (n : ℕ)

lemma resL_ne (cr : List α → List α) (T : List (List (Row α))) (D : GPoly α) (G : Row α)
    {r : α} (hr : r ∈ resL O n cr T D G) : M.sem r ≠ 0 := by
  have h := dedupO_mem hr
  rw [List.mem_filter, Bool.not_eq_true', Bool.eq_false_iff, Ne, M.isZero_iff] at h
  exact h.2

lemma resL_pairwise (cr : List α → List α) (T : List (List (Row α))) (D : GPoly α) (G : Row α) :
    (resL O n cr T D G).Pairwise (fun r r' ↦ M.sem r ≠ M.sem r') :=
  dedupO_pairwise M _

end Pure

end VerifiedRisch.R2

namespace VerifiedRisch.R2

set_option linter.unusedSectionVars false

open GPoly Ech Round2 Sup EllQuad.QCoords

variable {α K : Type*} [Field K] [CharZero K] [Differential K] {O : COps α} {M : CField α K O}
variable {L : Type*} [Field L] [CharZero L] [Algebra K[X] L] [FaithfulSMul K[X] L]
  [NoZeroSMulDivisors K[X] L] [Algebra K L] [IsScalarTower K K[X] L] {θ : L} {k : ℕ}
  {fs : Row α}

section Codes

variable (S : Setup M θ k fs) {oW : Ord α} (G : Good M k oW) (Ob : Subalgebra K[X] L)
  (hO : ∀ x, x ∈ Ob ↔ x ∈ ordOf M θ k oW)

/-- The code facts `torsOrd_spec_divGE` takes. -/
def ZOK (Z : Idl α) : Prop :=
  toPoly M Z.1 ≠ 0 ∧ ∃ d : K[X], d ≠ 0 ∧ mulOb Ob (algebraMap K[X] L d) ≤ fracI M S G Ob hO Z

include S G hO in
lemma zOK_idMul {I J : Idl α} (hI : ZOK S G Ob hO I) (hJ : ZOK S G Ob hO J) :
    ZOK S G Ob hO (idMul O (k + 1) (table O (k + 1) fs oW) I J) := by
  obtain ⟨hI1, d, hd, hId⟩ := hI
  obtain ⟨hJ1, e, he, hJe⟩ := hJ
  refine ⟨?_, d * e, mul_ne_zero hd he, ?_⟩
  · change toPoly M (GPoly.mul O I.1 J.1) ≠ 0
    rw [toPoly_mul]; exact mul_ne_zero hI1 hJ1
  · rw [fracI_idMul M S G Ob hO]
    exact mulOb_le_mul Ob hO hId hJe

include S G hO in
lemma zOK_idOne : ZOK S G Ob hO (idOne O (k + 1)) := by
  refine ⟨by simp [idOne, toPoly, M.sem_one], 1, one_ne_zero, ?_⟩
  rw [fracI_idOne S G Ob hO, map_one]
  intro z hz
  obtain ⟨y, hy, rfl⟩ := (mem_mulOb Ob).1 hz
  rwa [one_mul]

include S G hO in
lemma zOK_idPow {I : Idl α} (hI : ZOK S G Ob hO I) (m : ℕ) :
    ZOK S G Ob hO (idPow O (k + 1) (table O (k + 1) fs oW) I m) := by
  induction m with
  | zero => exact zOK_idOne S G Ob hO
  | succ m ih => exact zOK_idMul S G Ob hO ih hI

include S G hO in
lemma zOK_idZPow {I : Idl α} (hI : ZOK S G Ob hO I)
    (hI' : ZOK S G Ob hO (idInv O (k + 1) (table O (k + 1) fs oW) I)) (m : ℤ) :
    ZOK S G Ob hO (idZPow O (k + 1) (table O (k + 1) fs oW) I m) := by
  unfold idZPow
  split_ifs
  · exact zOK_idPow S G Ob hO hI _
  · exact zOK_idPow S G Ob hO hI' _

include S G hO in
/-- **The code facts of a product of integer powers.** -/
lemma zOK_idProdZ (Is : List (Idl α)) (ms : List ℤ)
    (h : ∀ I ∈ Is, ZOK S G Ob hO I ∧ ZOK S G Ob hO (idInv O (k + 1) (table O (k + 1) fs oW) I)) :
    ZOK S G Ob hO (idProdZ O (k + 1) (table O (k + 1) fs oW) Is ms) := by
  have key : ∀ (l : List (Idl α × ℤ)) (acc : Idl α), (∀ p ∈ l, p.1 ∈ Is) → ZOK S G Ob hO acc →
      ZOK S G Ob hO (l.foldl (fun acc p ↦ idMul O (k + 1) (table O (k + 1) fs oW) acc
        (idZPow O (k + 1) (table O (k + 1) fs oW) p.1 p.2)) acc) := by
    intro l
    induction l with
    | nil => intro acc _ h; exact h
    | cons p l ih =>
      intro acc hl hacc
      rw [List.foldl_cons]
      refine ih _ (fun q hq ↦ hl q (List.mem_cons_of_mem _ hq)) (zOK_idMul S G Ob hO hacc ?_)
      have := h p.1 (hl p List.mem_cons_self)
      exact zOK_idZPow S G Ob hO this.1 this.2 p.2
  exact key (Is.zip ms) _ (fun p hp ↦ (List.of_mem_zip hp).1) (zOK_idOne S G Ob hO)

variable (hOF : ∀ x ∈ Ob, x ∈ K⟮(S.curve fs).x⟯⟮(S.curve fs).y⟯)

include hOF in
/-- **The code facts of a residue ideal and its inverse.** -/
lemma zOK_resIdeal {one : Row α} (hone : (elt S G Ob hO (rsem M one) : L) = 1) {D : GPoly α}
    (hD : toPoly M D ≠ 0) (Gr : Row α) (r : α) :
    ZOK S G Ob hO (resIdeal O (k + 1) (table O (k + 1) fs oW) D Gr r (k + 1) one) ∧
      ZOK S G Ob hO (idInv O (k + 1) (table O (k + 1) fs oW)
        (resIdeal O (k + 1) (table O (k + 1) fs oW) D Gr r (k + 1) one)) := by
  obtain ⟨hJ, hl, hJd, hq⟩ := resIdeal_ok M (k := k) (table O (k + 1) fs oW) hD Gr r (k + 1) one
  have hfr := fracI_resIdeal S G Ob hO hone D Gr r k
  have hsub : fracI M S G Ob hO (resIdeal O (k + 1) (table O (k + 1) fs oW) D Gr r (k + 1) one) ≤
      Subalgebra.toSubmodule Ob := by
    rw [hfr]
    refine sup_le ?_ ?_ <;> intro z hz <;> obtain ⟨y, hy, rfl⟩ := (mem_mulOb Ob).1 hz
    · exact Ob.mul_mem (Ob.pow_mem (Ob.sub_mem (elt S G Ob hO (rsem M Gr)).2
        (algebraMap K[X] Ob (C (M.sem r) * derivative (toPoly M D))).2) _) hy
    · exact Ob.mul_mem (algebraMap K[X] Ob (toPoly M D)).2 hy
  refine ⟨⟨hJd, toPoly M D, hD, ?_⟩, ?_⟩
  · rw [hfr]; exact le_sup_right
  · obtain ⟨-, -, hId, -⟩ := codeOK_idInv S G Ob hO hJ hl hJd hq
    refine ⟨hId, 1, one_ne_zero, fun x hx ↦ ?_⟩
    obtain ⟨y, hy, rfl⟩ := (mem_mulOb Ob).1 hx
    refine (mem_fracI_idInv S G Ob hO hJ hl hJd hq _).2 fun z hz ↦ ?_
    rw [map_one, one_mul]
    exact Ob.mul_mem hy (hsub hz)

end Codes

section Prob

variable {F₀ : Type*} [Field F₀] [DecidableEq F₀] (cv : α → F₀) (ψ' : F₀ →+* K)
  (hcv : ∀ a, ψ' (cv a) = M.sem a)
include hcv

/-- **The setup's curve is the problem's curve read through `ψ'`.** -/
theorem Setup.curve_F_probR2' (S : Setup M θ k fs) (kd : ℕ) (e : El α) :
    (S.curve fs).F = (toB (probR2 cv (k + 1) kd fs e).Fc).map (mapRingHom ψ') := by
  rw [Setup.curve_F]
  have h := toB_fcOf_map M cv ψ' (RingHom.id K) (fun a ↦ by rw [hcv]; rfl) (k + 1) fs
  simp only [Polynomial.map_id] at h
  change curveF M k fs = (toB (fcOf cv (k + 1) fs)).map (mapRingHom ψ')
  rw [h, curveF]

/-- **The problem's integrand is the value of the element** (whose coordinates stop at `k + 1`). -/
theorem Setup.fE_probR2' (S : Setup M θ k fs) (kd : ℕ) (e : El α)
    (hsupp : rsem M e.2 ∈ supp (k + 1)) :
    ((S.curve fs).fE (probR2 cv (k + 1) kd fs e) ψ' : L) = esem M θ k e := by
  have hcv' : ∀ a, ψ' (cv a) = RingHom.id K (M.sem a) := fun a ↦ by rw [hcv]; rfl
  rw [esem_eq_div]
  simp only [CurveData.fE, probR2]
  rw [toB_map_trim]
  congr 1
  · have h := evXY_cvB M cv ψ' (RingHom.id K) hcv' (S.curve fs) (RingHom.id K) e.2
    simp only [RingHom.id_comp, Polynomial.map_id] at h
    rw [h, R2.ev]
    set N := max e.2.length (k + 1)
    have hz : ∀ i, k + 1 ≤ i →
        aeval (S.curve fs).x (GPoly.toPoly M (ent i e.2)) * (S.curve fs).y ^ i = 0 := by
      intro i hi
      have : rsem M e.2 i = 0 := hsupp i hi
      rw [show GPoly.toPoly M (ent i e.2) = rsem M e.2 i from rfl, this, map_zero, zero_mul]
    have hz' : ∀ i, e.2.length ≤ i →
        aeval (S.curve fs).x (GPoly.toPoly M (ent i e.2)) * (S.curve fs).y ^ i = 0 := by
      intro i hi
      rw [ent, List.getD_eq_default _ _ hi]
      simp
    have e1 : ∑ i ∈ Finset.range e.2.length,
        aeval (S.curve fs).x (GPoly.toPoly M (ent i e.2)) * (S.curve fs).y ^ i =
        ∑ i ∈ Finset.range N,
        aeval (S.curve fs).x (GPoly.toPoly M (ent i e.2)) * (S.curve fs).y ^ i := by
      rw [← Finset.sum_range_add_sum_Ico _ (le_max_left e.2.length (k + 1)),
        Finset.sum_eq_zero (s := Finset.Ico _ N) fun i hi ↦ hz' i (Finset.mem_Ico.1 hi).1, add_zero]
    have e2 : ∑ i ∈ Finset.range (k + 1),
        aeval (S.curve fs).x (GPoly.toPoly M (ent i e.2)) * (S.curve fs).y ^ i =
        ∑ i ∈ Finset.range N,
        aeval (S.curve fs).x (GPoly.toPoly M (ent i e.2)) * (S.curve fs).y ^ i := by
      rw [← Finset.sum_range_add_sum_Ico _ (le_max_right e.2.length (k + 1)),
        Finset.sum_eq_zero (s := Finset.Ico _ N) fun i hi ↦ hz i (Finset.mem_Ico.1 hi).1, add_zero]
    rw [e1, ← e2]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Setup.curve_x, Setup.curve_y, aeval_t]
    rfl
  · rw [Setup.curve_x, aeval_t]
    have := toPoly_cvP_map M cv ψ' (RingHom.id K) hcv' e.1
    simp only [Polynomial.map_id] at this
    rw [this]

/-- **The problem's integrand is `G / D(x)`** for the element `ofW oW (D, G)`. -/
theorem Setup.fE_probR2_ofW (S : Setup M θ k fs) {oW : Ord α} (G : Good M k oW)
    (Ob : Subalgebra K[X] L) (hO : ∀ x, x ∈ Ob ↔ x ∈ ordOf M θ k oW)
    (hOF : ∀ x ∈ Ob, x ∈ K⟮(S.curve fs).x⟯⟮(S.curve fs).y⟯) (kd : ℕ) (D : GPoly α)
    (hD : toPoly M D ≠ 0) (Gr : Row α) :
    (S.curve fs).fE (probR2 cv (k + 1) kd fs (ofW O oW (D, Gr))) ψ' =
      toFF S Ob hOF (elt S G Ob hO (rsem M Gr)) *
        (⟨aeval (S.curve fs).x (toPoly M D), (S.curve fs).aeval_mem _⟩ :
          K⟮(S.curve fs).x⟯⟮(S.curve fs).y⟯)⁻¹ := by
  have hok := ofW_ok M k oW G.supp G.d0 D Gr hD
  apply Subtype.ext
  rw [Setup.fE_probR2' cv ψ' hcv S kd _ hok.2]
  have hl : oW.2.length = k + 1 := by
    have := length_of_tri G.tri G.supp (Nat.zero_le _); omega
  have h1 := esem_ofW M oW hl D Gr hD G.d0 (θ := θ)
  rw [← coe_eltSum S G Ob hO] at h1
  have hD' : algebraMap K[X] L (toPoly M D) ≠ 0 :=
    (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective K[X] L)).2 hD
  change esem M θ k (ofW O oW (D, Gr)) = (elt S G Ob hO (rsem M Gr) : L) *
    (aeval (S.curve fs).x (toPoly M D))⁻¹
  rw [Setup.curve_x, aeval_t, ← h1, mul_assoc, mul_inv_cancel₀ hD', mul_one]

end Prob

end VerifiedRisch.R2

namespace VerifiedRisch.R2

set_option linter.unusedSectionVars false

open GPoly Ech Round2 Sup EllQuad.QCoords

variable {α K : Type*} [Field K] [CharZero K] [Differential K] {O : COps α} {M : CField α K O}
variable {L : Type*} [Field L] [CharZero L] [Algebra K[X] L] [FaithfulSMul K[X] L]
  [NoZeroSMulDivisors K[X] L] [Algebra K L] [IsScalarTower K K[X] L] {θ : L} {k : ℕ}
  {fs : Row α}

local notation "QK" => AlgebraicClosure K

section Coord

variable (S : Setup M θ k fs) {oW : Ord α} (G : Good M k oW) (Ob : Subalgebra K[X] L)
  (hO : ∀ x, x ∈ Ob ↔ x ∈ ordOf M θ k oW)
  (hOF : ∀ x ∈ Ob, x ∈ K⟮(S.curve fs).x⟯⟮(S.curve fs).y⟯)

/-- `D` has at most simple roots: its order along a branch is at most `N`. -/
lemma ord_dRes_le (D : GPoly α) (hD : toPoly M D ≠ 0)
    (hc : IsCoprime (toPoly M D) (derivative (toPoly M D))) (β : Br (S.curve fs) QK) :
    β.ord (dRes S Ob hOF D) ≤ β.N := by
  rw [ord_dRes S Ob hOF D hD β]
  have hD0 : (toPoly M D).map (algebraMap K QK) ≠ 0 :=
    (Polynomial.map_ne_zero_iff (algebraMap K QK).injective).2 hD
  have hle : ((toPoly M D).map (algebraMap K QK)).rootMultiplicity β.a ≤ 1 := by
    by_contra hlt
    push Not at hlt
    rw [one_lt_rootMultiplicity_iff_isRoot hD0] at hlt
    obtain ⟨h1, h2⟩ := hlt
    rw [IsRoot, derivative_map] at h2
    exact deriv_ne_of_coprime hc (algebraMap K QK) β.a h1 h2
  have := Nat.mul_le_mul_left β.N hle
  rw [mul_one] at this
  exact_mod_cast this

variable (F : Type*) [Field F] [Algebra K[X] F] [IsFractionRing K[X] F] [Algebra F L]
  [IsScalarTower K[X] F L] [Algebra.IsSeparable F L]

set_option maxHeartbeats 1600000 in
include hOF in
/-- **One coordinate of `logPartT`, specified**: its `Z` has a `DivData` (the place certificate's
divisor times `λ`, inverted) for which `torsOrd Z mm` is the torsion order. -/
theorem coordT_spec (hsp : ⊤ ≤ Submodule.span F (Set.range fun i : Fin (k + 1) ↦ θ ^ (i : ℕ)))
    (hreg : ∀ v : K⟮(S.curve fs).x⟯⟮(S.curve fs).y⟯, (v : L) ∈ Ob ↔ RegAll QK v)
    {oI : Ord α} (hI : infBasis O (k + 1) fs = some oI)
    {one : Row α} (hone : (elt S G Ob hO (rsem M one) : L) = 1) (D : GPoly α)
    (hD : toPoly M D ≠ 0) (hdeg : (toPoly M D).natDegree = D.length - 1)
    (hc : IsCoprime (toPoly M D) (derivative (toPoly M D))) (Gr : Row α)
    (hR : toPoly M (resPoly O (k + 1) (table O (k + 1) fs oW) D Gr) ≠ 0)
    {M' : CPoly ℚ} [Fact (Irreducible (CPoly.toPoly M'))] (ψ : NFC.NF M' →+* K) (emb : α → NFC.NF M')
    (hemb : ∀ a, ψ (emb a) = M.sem a) (P : CurveProb (NFC.NF M'))
    (hSF : (S.curve fs).F = (toB P.Fc).map (mapRingHom ψ))
    (hfE : (S.curve fs).fE P ψ = toFF S Ob hOF (elt S G Ob hO (rsem M Gr)) *
      (⟨aeval (S.curve fs).x (toPoly M D), (S.curve fs).aeval_mem _⟩ :
        K⟮(S.curve fs).x⟯⟮(S.curve fs).y⟯)⁻¹)
    (Tg : GlobalCert (NFC.NF M')) (hTg : Tg.globalCheck = true)
    (ζf : NFC.NF M' × BranchCert (NFC.NF M') → NFC.NF M') (Bmax : ℕ)
    (j₀ : Fin (dim (NFC.NF M'))) (rs : List α) (hrs0 : ∀ r ∈ rs, M.sem r ≠ 0)
    (hrsd : rs.Pairwise fun r r' ↦ M.sem r ≠ M.sem r') {a : CoordAns α (NFC.NF M')}
    (h : coordT O (k + 1) fs oW oI (table O (k + 1) fs oW) D
      (rs.map fun r ↦ resIdeal O (k + 1) (table O (k + 1) fs oW) D Gr r (k + 1) one) rs emb P Tg
      ζf Bmax j₀ = some a) :
    ∃ Dd : DivData S G Ob hO a.2.2.1, 0 < a.2.2.2.1 ∧
      a.2.2.2.2 = torsOrd O (k + 1) fs oW oI (table O (k + 1) fs oW) a.2.2.1 a.2.2.2.1 ∧
      (∀ m g, a.2.2.2.2 = some (m, g) → 0 < m ∧ m ∣ a.2.2.2.1 ∧
        princGen O (k + 1) fs oW oI (idInv O (k + 1) (table O (k + 1) fs oW)
          (idPow O (k + 1) (table O (k + 1) fs oW) a.2.2.1 m)) = some (some g) ∧
        ∀ m', 0 < m' → Dd.Princ S G Ob hO m' → m ≤ m') ∧
      (a.2.2.2.2 = none → ∀ m, 0 < m → ¬ Dd.Princ S G Ob hO m) := by
  classical
  unfold coordT at h
  split at h
  · cases h
  rename_i B mm hB
  have hmm : mmSearch Tg P ζf j₀ B = some mm := by
    obtain ⟨l1, b, l2, -, hb, -⟩ := List.findSome?_eq_some_iff.1 hB
    obtain ⟨mm', hmm', he⟩ := Option.map_eq_some_iff.1 hb
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    exact hmm'
  simp only at h
  split_ifs at h with hok
  obtain rfl := (Option.some.inj h).symm
  set t := tOf Tg (PlCert.Ds P ζf j₀ 0) P.pts.length B with ht
  set P' := liftP P t with hP'
  set Pc := PlCert.cert P' ζf j₀ with hPcdef
  set s := PlCert.sP P' ζf j₀ with hs
  set eL := P'.pts.map (PlCert.eLP P' ζf j₀) with heL
  set lam := denL (rs.map fun r ↦ (s : ℚ) * coord j₀ (emb r)) with hlam
  set Js := rs.map fun r ↦ resIdeal O (k + 1) (table O (k + 1) fs oW) D Gr r (k + 1) one
    with hJs
  set ms := rs.map fun r ↦ expOf lam ((s : ℚ) * coord j₀ (emb r)) with hms
  unfold certOK at hok
  obtain ⟨hok, hcovc⟩ := Bool.and_eq_true_iff.1 hok
  obtain ⟨hok, hresc⟩ := Bool.and_eq_true_iff.1 hok
  obtain ⟨hok, hcΓ⟩ := Bool.and_eq_true_iff.1 hok
  obtain ⟨hok, hTRc⟩ := Bool.and_eq_true_iff.1 hok
  obtain ⟨hval, hPcc⟩ := Bool.and_eq_true_iff.1 hok
  rw [decide_eq_true_eq] at hcΓ
  simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, decide_eq_true_eq,
    List.any_eq_true] at hresc
  have hV : P'.ValidFacts := CurveProb.valid_spec P' hval
  have hTR := torsResCheckP_spec hTRc
  have hPc : Pc.Facts Tg.Fc Tg.n := PlaceCert.check_spec Pc hPcc
  have hemb' : ∀ a, ψ (emb a) = RingHom.id K (M.sem a) := fun a ↦ by rw [hemb]; rfl
  -- the residue facts
  have hroot : ∀ β : Br (S.curve fs) QK, evA β.a (toPoly M D) = 0 →
      evA (bev S Ob hOF hreg β (elt S G Ob hO (rsem M Gr)) /
        evA β.a (derivative (toPoly M D)))
        (toPoly M (resPoly O (k + 1) (table O (k + 1) fs oW) D Gr)) = 0 := fun β hDa ↦
    resPoly_root S Ob hOF hreg β G hO D hD hdeg hDa
      (deriv_ne_of_coprime hc (algebraMap K QK) β.a hDa) Gr
  have hres : ∀ j < Pc.fib.length, ∀ kk < Tg.n,
      P'.resFin (Pc.fα j) (Pc.fc j) (Pc.apx j kk) / Pc.fN j = 0 ∨
        ∃ r ∈ rs, P'.resFin (Pc.fα j) (Pc.fc j) (Pc.apx j kk) / Pc.fN j = emb r := by
    intro j hj kk hkk
    rcases hresc j hj kk hkk with h0 | ⟨r, hr, he⟩
    · exact Or.inl h0
    · exact Or.inr ⟨r, hr, he⟩
  have hcov : ∀ z : QK, ((toPoly M D).map (algebraMap K QK)).IsRoot z →
      ∃ j < Pc.fib.length, z = algebraMap K QK (ψ (Pc.fα j)) := by
    intro z hz
    have hmap := toPoly_cvP_map M emb ψ (RingHom.id K) hemb' D
    simp only [Polynomial.map_id] at hmap
    obtain ⟨b, hb, hzb⟩ := coverCheck_spec (cvP emb D) Pc.αs hcovc ((algebraMap K QK).comp ψ) z
      (by rw [← Polynomial.map_map, hmap]; exact hz)
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hb
    simp only [PlaceCert.αs, List.length_map] at hj
    refine ⟨j, hj, ?_⟩
    rw [hzb]
    simp [PlaceCert.fα, PlaceCert.αs, List.getElem?_eq_getElem hj]
  have hm : ∀ r ∈ rs, (expOf lam ((s : ℚ) * coord j₀ (emb r)) : ℚ) =
      -(lam * s * coord j₀ (emb r)) := by
    intro r hr
    rw [expOf_eq (denL_dvd (List.mem_map.2 ⟨r, hr, rfl⟩)), mul_assoc]
  obtain ⟨hN, hsC, Dd, hPr⟩ := exists_certDivData S G Ob hO hOF hreg hone D hD Gr
    (toPoly M (resPoly O (k + 1) (table O (k + 1) fs oW) D Gr)) hR hc hroot
    (fun β ↦ ord_dRes_le S Ob hOF D hD hc β) P' ψ hSF hV hfE hPc hTR hcΓ rs emb hemb hrs0 hrsd
    hres hcov lam (fun r ↦ expOf lam ((s : ℚ) * coord j₀ (emb r))) hm
  refine ⟨Dd, ?_⟩
  -- the multiplier
  have hlam0 : 0 < lam := denL_pos _
  have hSF' : (S.curve fs).F = (toB Tg.Fc).map (mapRingHom ψ) := by rw [hTR.Fc]; exact hSF
  have hmon : (toB Tg.Fc).Monic := by rw [hTR.Fc]; exact hV.mon
  have hdegT : (toB Tg.Fc).natDegree = Tg.n := by rw [hTR.Fc, hV.deg, hTR.n]
  have hPc' : Pc.Facts Tg.Fc (toB Tg.Fc).natDegree := by rw [hdegT]; exact hPc
  have hΓK : ∀ (j : Fin Pc.fib.length) (kk : Fin (S.curve fs).F.natDegree),
      certΓ (K := QK) (S.curve fs) ψ Tg.Fc Pc j (lmap (algebraMap K QK) (rCC ψ Tg.Fc Pc j kk)) =
        Pc.rs j kk * Pc.Γp.getD (Pc.rπ j kk) 0 := fun j kk ↦
    certΓ_rCC (S.curve fs) ψ Tg.Fc Pc j
      (split_places_map (S.curve fs) ψ Tg.Fc hmon hSF' Pc hPc' j j.2).2 kk
  have hmmBoth : 0 < mm ∧ ((∃ m, 0 < m ∧ Dd.Princ S G Ob hO m) → Dd.Princ S G Ob hO mm) := by
    by_cases hg : genusZero Tg = true
    · have h1 : mm = 1 := by
        simp only [mmSearch, hg, ↓reduceIte] at hmm; exact (Option.some.inj hmm).symm
      refine ⟨by omega, fun _ ↦ ?_⟩
      have hg0 : (∑ j ∈ Finset.range Tg.n, Tg.I.δL.getD j 0) + 1 = Tg.n := of_decide_eq_true hg
      exact (hPr mm).2 (certPrinc_g0 (Kb := QK) (S.curve fs) ψ Tg hSF'
        (globalCheckR_of_globalCheck hTg) Pc hPcc hg0 hN hsC hΓK (mm * lam))
    · simp only [mmSearch, hg] at hmm
      obtain ⟨p, q, _, _, _, sp, _, sq, _, Pp, Qp, Pq, Qq, _, h2, _, h4, hmmeq⟩ := mmAt_spec hmm
      refine ⟨?_, ?_⟩
      · rw [hmmeq]
        exact Nat.mul_pos (PlaceCert.primeCheck_spec _ h2).mp (PlaceCert.primeCheck_spec _ h4).mp
      · rintro ⟨m, hm0, hPm⟩
        have h1 := (hPr m).1 hPm
        have e2 : CertPrinc (Kb := QK) (S.curve fs) ψ Tg Pc hN hsC mm :=
          mmAt_dich (Kb := QK) (S.curve fs) ψ hSF' (globalCheckR_of_globalCheck hTg)
            hPcc hmm hN hsC (fun j r ↦ certΓ (K := QK) (S.curve fs) ψ Tg.Fc Pc j r) hΓK
            ⟨m * lam, Nat.mul_pos hm0 hlam0, h1⟩
        have h3 := CertPrinc.mul (Kb := QK) e2 lam
        rw [mul_comm] at h3
        exact (hPr mm).2 h3
  obtain ⟨hmm0, hdich⟩ := hmmBoth
  have hZ := zOK_idProdZ S G Ob hO Js ms fun I hI ↦ by
    obtain ⟨r, -, rfl⟩ := List.mem_map.1 hI
    exact zOK_resIdeal S G Ob hO hOF hone hD Gr r
  obtain ⟨hZd, d, hd0, hZle⟩ := hZ
  obtain ⟨hsome, hnone⟩ := torsOrd_spec_divGE F S hsp G Ob hO hI hZd hd0 hZle hreg Dd hmm0 hdich
  exact ⟨hmm0, rfl, fun m g hmg ↦ hsome m g hmg, hnone⟩

end Coord

section Main

lemma mem_of_mapM_some {β γ : Type*} {f : β → Option γ} :
    ∀ {xs : List β} {ys : List γ}, xs.mapM f = some ys → ∀ y ∈ ys, ∃ x ∈ xs, f x = some y := by
  intro xs
  induction xs with
  | nil => intro ys h y hy; simp at h; subst h; simp at hy
  | cons x xs ih =>
    intro ys h y hy
    rw [List.mapM_cons] at h
    simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
    obtain ⟨y0, hy0, ys0, hys0, rfl⟩ := h
    rcases List.mem_cons.1 hy with rfl | hy
    · exact ⟨x, List.mem_cons_self, hy0⟩
    · obtain ⟨x', hx', hfx⟩ := ih hys0 y hy
      exact ⟨x', List.mem_cons_of_mem _ hx', hfx⟩

variable [IsAlgClosed K] (S : Setup M θ k fs) {oW : Ord α} (G : Good M k oW)
  (Ob : Subalgebra K[X] L) (hO : ∀ x, x ∈ Ob ↔ x ∈ ordOf M θ k oW)
  (hOF : ∀ x ∈ Ob, x ∈ K⟮(S.curve fs).x⟯⟮(S.curve fs).y⟯)
variable (F : Type*) [Field F] [Algebra K[X] F] [IsFractionRing K[X] F] [Algebra F L]
  [IsScalarTower K[X] F L] [Algebra.IsSeparable F L]

set_option maxHeartbeats 1600000 in
include hOF in
/-- **The specification of `logPartT`.** Over a Round 2 setup with algebraically closed constants
`K`, where the codes are read in `ℚ[θ]/(f)` by `cv` compatibly with `M` (`ψ' ∘ cv = M.sem`):
every coordinate answer `(b, λ s, Z, mm, t)` has `t = torsOrd Z mm`, `mm > 0`, and a `DivData`
for `Z` (the place certificate's divisor times `λ`, inverted) for which `t` is the torsion order:
`some m` means `princGen` finds a generator of `(Ō : Zᵐ)` and `m ≤ m'` for every positive `m'`
with `m' (Γ − c ∞ₓ)` principal; `none` means that no positive multiple is principal. -/
theorem logPartT_spec (hsp : ⊤ ≤ Submodule.span F (Set.range fun i : Fin (k + 1) ↦ θ ^ (i : ℕ)))
    (hreg : ∀ v : K⟮(S.curve fs).x⟯⟮(S.curve fs).y⟯, (v : L) ∈ Ob ↔ RegAll QK v)
    {oI : Ord α} (hI : infBasis O (k + 1) fs = some oI)
    {one : Row α} (hone : (elt S G Ob hO (rsem M one) : L) = 1) (D : GPoly α)
    (hc : IsCoprime (toPoly M D) (derivative (toPoly M D))) (Gr : Row α)
    (f : CPoly ℚ) [Fact (Irreducible (CPoly.toPoly f))] (cv : α → NFC.NF f)
    (ψ' : NFC.NF f →+* K) (hcv : ∀ a, ψ' (cv a) = M.sem a) (cr : List α → List α)
    (kd fuel Bmax : ℕ) {ans : LogAnsT α}
    (h : logPartT O (k + 1) f cv cr fs oW oI (table O (k + 1) fs oW) D Gr one kd fuel Bmax =
      some ans) :
    ∀ c ∈ ans.2.2, ∃ Dd : DivData S G Ob hO c.2.2.1, 0 < c.2.2.2.1 ∧
      c.2.2.2.2 = torsOrd O (k + 1) fs oW oI (table O (k + 1) fs oW) c.2.2.1 c.2.2.2.1 ∧
      (∀ m g, c.2.2.2.2 = some (m, g) → 0 < m ∧ m ∣ c.2.2.2.1 ∧
        princGen O (k + 1) fs oW oI (idInv O (k + 1) (table O (k + 1) fs oW)
          (idPow O (k + 1) (table O (k + 1) fs oW) c.2.2.1 m)) = some (some g) ∧
        ∀ m', 0 < m' → Dd.Princ S G Ob hO m' → m ≤ m') ∧
      (c.2.2.2.2 = none → ∀ m, 0 < m → ¬ Dd.Princ S G Ob hO m) := by
  classical
  unfold logPartT at h
  split at h
  · cases h
  rename_i o es hNB
  split_ifs at h with hchk
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hchk
  obtain ⟨⟨hD0, hlen⟩, hR0⟩ := hchk
  have hD : toPoly M D ≠ 0 := by
    intro h0; rw [← GPoly.isZero_iff M] at h0; rw [h0] at hD0; cases hD0
  have hR : toPoly M (resPoly O (k + 1) (table O (k + 1) fs oW) D Gr) ≠ 0 := by
    intro h0; rw [← GPoly.isZero_iff M] at h0; rw [h0] at hR0; cases hR0
  dsimp only at h
  split_ifs at h with hS
  have hdeg : (toPoly M D).natDegree = D.length - 1 := by
    have htr : GPoly.trim O D ≠ [] := by
      intro h0
      apply hD
      rw [← GPoly.toPoly_trim M D, h0]
      rfl
    rw [(natDegree_toPoly_of_trim_ne_nil (M := M) htr).1, hlen]
  split at h
  · cases h
  rename_i a M' hM' r pts inf ζ hrun
  have : Fact (Irreducible (CPoly.toPoly M')) := ⟨by open CPoly Sup NFC in exact Kron.irredQ_sound M' hM'⟩
  split_ifs at h with hr hTg
  obtain ⟨l, hl, rfl⟩ := Option.map_eq_some_iff.1 h
  intro c hc'
  obtain ⟨j₀, -, hj₀⟩ := mem_of_mapM_some hl c hc'
  set φ := CurveNF.embC f M' (r := r) (by rwa [EllQuad.evalQK_eq] at hr) with hφ
  obtain ⟨ψ, hψ⟩ := Puis.exists_ext (K := K) φ ψ'
  have hemb : ∀ a, ψ (φ (cv a)) = M.sem a := fun a ↦ by
    rw [← RingHom.comp_apply, hψ, hcv]
  set P0 := probR2 cv (k + 1) kd fs (ofW O oW (D, Gr)) with hP0
  have hSF : (S.curve fs).F =
      (toB (liftMargin (P0.baseChange φ P0.k pts inf)).Fc).map (mapRingHom ψ) := by
    rw [liftMargin_Fc, Setup.curve_F_probR2' cv ψ' hcv S kd (ofW O oW (D, Gr))]
    simp only [CurveProb.baseChange]
    rw [toB_mapL, Polynomial.map_map, Polynomial.mapRingHom_comp, hψ]
  have hfE : (S.curve fs).fE (liftMargin (P0.baseChange φ P0.k pts inf)) ψ =
      toFF S Ob hOF (elt S G Ob hO (rsem M Gr)) *
        (⟨aeval (S.curve fs).x (toPoly M D), (S.curve fs).aeval_mem _⟩ :
          K⟮(S.curve fs).x⟯⟮(S.curve fs).y⟯)⁻¹ := by
    rw [fE_liftMargin, CurveData.fE_baseChange, hψ]
    exact Setup.fE_probR2_ofW cv ψ' hcv S G Ob hO hOF kd D hD Gr
  exact coordT_spec S G Ob hO hOF F hsp hreg hI hone D hD hdeg hc Gr hR ψ (fun a ↦ φ (cv a)) hemb
    _ hSF hfE _ hTg _ Bmax j₀ _ (fun r hr ↦ resL_ne M (k + 1) cr _ D Gr hr)
    (resL_pairwise M (k + 1) cr _ D Gr) hj₀

end Main

end VerifiedRisch.R2
