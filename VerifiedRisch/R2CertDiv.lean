import VerifiedRisch.T3CertRes
import VerifiedRisch.R2DivDataRes
import VerifiedRisch.R2ResInvOrd

/-!
# The divisor of `logPart`'s product of residue ideals is the place certificate's (N7b, step 4)

For the field coordinate `j₀` of the residues (in the certificate field `F`), `logPart`'s residue
ideals `J_r = gⁿ Ō + D Ō` (`g = G − r D′`) and integers `m_r = −λ s coord_{j₀}(r)` (`s` the place
certificate's common denominator, `λ` clearing what is left), the ideal `Z = Πᵣ J_r^{m_r}` has the
orders of `λ` times the inverse of the place certificate's divisor `Γ − cΓ ∞ₓ`:

* `ordV`: the order of an ideal code along a branch (unique when it exists, `OrdIs.unique`);
* `resV`, `ordIs_resIdeal'`: the orders of `J_r` and `(Ō : J_r)` (`ordIs_resIdeal`,
  `ordIs_idInv_resIdeal`); `resV_sys`: along a certified root above a simple root of `D` the order
  is `N` exactly when the computed residue `resFin / N` is `r` (`coeff_rCC`), `0` where `D` does
  not vanish;
* **`exists_certDivData`**: a `DivData` for `Z` whose principal multiples are those of
  `λ (Γ − cΓ ∞ₓ)`, given RTB's residue check `torsResCheckP` (`TorsResFactsP`), the check that
  every computed residue is `0` or one of the `r` (`hres`), and that the certificate's fibres
  cover the roots of `D` (`hcov`).

The residue check replaces the matching of the certificate's roots with the computed fibres: the
certificate's divisor is tested along its own roots `rCC` (RTB's `lam_res_ΓP` argument).
-/

open Polynomial HahnSeries Curves Differential IntermediateField

namespace Curves

open CPoly Sup EllQuad.QCoords

variable {F : Type*} [Field F] [DecidableEq F]
variable {C L Kb : Type*} [Field C] [Field L] [Algebra C L] [Field Kb] [Algebra C Kb]

/-- **`m (Γ − cΓ ∞ₓ)` is principal**, for the place certificate's divisor read in a curve `S` over
`C` (the divisor of `torsion_dich_divGE`, `mmAt_dich`). -/
def CertPrinc (S : CurveData C L) (ψ : F →+* C) (T : GlobalCert F) (Pc : PlaceCert F)
    (hN : ∀ j : Fin Pc.fib.length, 0 < Pc.fN j)
    (hsC : ∀ j : Fin Pc.fib.length, S.F.map (branchSub (C := C) (K := C) (Pc.fN j)
      (ψ (Pc.fα j))) = ∏ k : Fin S.F.natDegree, (X - Polynomial.C (rCC ψ T.Fc Pc j k)))
    (m : ℕ) : Prop :=
  ∃ γ : C⟮S.x⟯⟮S.y⟯, γ ≠ 0 ∧ S.DivGE (fun j : Fin Pc.fib.length ↦ ψ (Pc.fα j))
    (fun j ↦ Pc.fN j) hN
    (fun j ↦ List.ofFn fun k ↦ lmap (algebraMap C Kb) (rCC ψ T.Fc Pc j k))
    (fun j ↦ S.split_lmap (Pc.fN j) (ψ (Pc.fα j)) (fun k ↦ rCC ψ T.Fc Pc j k) (hsC j))
    (fun j r ↦ m * certΓ (K := Kb) S ψ T.Fc Pc j r) (m * Pc.cΓ) γ

/-- A principal multiple stays principal when multiplied (`DivGE.pow`). -/
lemma CertPrinc.mul {S : CurveData C L} {ψ : F →+* C} {T : GlobalCert F} {Pc : PlaceCert F}
    {hN : ∀ j : Fin Pc.fib.length, 0 < Pc.fN j}
    {hsC : ∀ j : Fin Pc.fib.length, S.F.map (branchSub (C := C) (K := C) (Pc.fN j)
      (ψ (Pc.fα j))) = ∏ k : Fin S.F.natDegree, (X - Polynomial.C (rCC ψ T.Fc Pc j k))}
    {m : ℕ} (h : CertPrinc (Kb := Kb) S ψ T Pc hN hsC m) (l : ℕ) :
    CertPrinc (Kb := Kb) S ψ T Pc hN hsC (l * m) := by
  obtain ⟨γ, hγ0, hγ⟩ := h
  refine ⟨γ ^ l, ?_, ?_⟩
  · rcases Nat.eq_zero_or_pos l with rfl | hl
    · simp
    · exact pow_ne_zero _ hγ0
  · have := CurveData.DivGE.pow hγ0 hγ l
    simpa [mul_assoc] using this

end Curves

namespace VerifiedRisch.R2

set_option linter.unusedSectionVars false

open GPoly Ech Round2 CPoly Sup EllQuad.QCoords

variable {α K : Type*} [Field K] [CharZero K] [Differential K] {O : COps α} {M : CField α K O}
variable {L : Type*} [Field L] [CharZero L] [Algebra K[X] L] [FaithfulSMul K[X] L]
  [NoZeroSMulDivisors K[X] L] [Algebra K L] [IsScalarTower K K[X] L] {θ : L} {k : ℕ}
  {fs : Row α}

local notation "QK" => AlgebraicClosure K

variable (S : Setup M θ k fs)

/-- **Orders are unique.** -/
lemma OrdIs.unique {K' : Type*} [Field K'] [Algebra K K'] {β : Br (S.curve fs) K'}
    {I : Submodule K[X] L} {c c' : ℤ} (h : OrdIs S β I c) (h' : OrdIs S β I c') : c = c' := by
  obtain ⟨h1, y, hy, hy0, hyc⟩ := h
  obtain ⟨h1', y', hy', hy0', hyc'⟩ := h'
  have e1 := h1 y' hy' hy0'
  have e2 := h1' y hy hy0
  omega

variable {oW : Ord α} (G : Good M k oW) (Ob : Subalgebra K[X] L)
  (hO : ∀ x, x ∈ Ob ↔ x ∈ ordOf M θ k oW)

/-- The order of an ideal code along a branch (`0` when it has none). -/
noncomputable def ordV (I : Idl α) (β : Br (S.curve fs) QK) : ℤ :=
  open Classical in
  if h : ∃ c, OrdIs S β (fracI M S G Ob hO I) c then h.choose else 0

lemma ordV_eq {I : Idl α} {β : Br (S.curve fs) QK} {c : ℤ}
    (h : OrdIs S β (fracI M S G Ob hO I) c) : ordV S G Ob hO I β = c := by
  have he : ∃ c, OrdIs S β (fracI M S G Ob hO I) c := ⟨c, h⟩
  rw [ordV, dite_eq_left_of_eq_true (eq_true he)]
  exact OrdIs.unique S he.choose_spec h

variable (hOF : ∀ x ∈ Ob, x ∈ K⟮(S.curve fs).x⟯⟮(S.curve fs).y⟯)
  (hreg : ∀ v : K⟮(S.curve fs).x⟯⟮(S.curve fs).y⟯, (v : L) ∈ Ob ↔ RegAll (AlgebraicClosure K) v)

/-- `g = G − r D′`. -/
noncomputable abbrev gRes (D : GPoly α) (Gr : Row α) (r : α) : K⟮(S.curve fs).x⟯⟮(S.curve fs).y⟯ :=
  toFF S Ob hOF (elt S G Ob hO (rsem M Gr) -
    algebraMap K[X] Ob (C (M.sem r) * derivative (toPoly M D)))

/-- `D` in the function field. -/
noncomputable abbrev dRes (D : GPoly α) : K⟮(S.curve fs).x⟯⟮(S.curve fs).y⟯ :=
  toFF S Ob hOF (algebraMap K[X] Ob (toPoly M D))

/-- The order of the residue ideal `J_r` along `β`. -/
noncomputable def resV (D : GPoly α) (Gr : Row α) (r : α) (β : Br (S.curve fs) QK) : ℤ :=
  open Classical in
  if gRes S G Ob hO hOF D Gr r = 0 ∨ 0 < β.ord (gRes S G Ob hO hOF D Gr r) then
    β.ord (dRes S Ob hOF D) else 0

include hreg in
/-- **The orders of `J_r` and of `(Ō : J_r)`.** -/
theorem ordIs_resIdeal' {one : Row α} (hone : (elt S G Ob hO (rsem M one) : L) = 1)
    (D : GPoly α) (hD : toPoly M D ≠ 0) (Gr : Row α) (r : α) (R : K[X]) (hR : R ≠ 0)
    (hc : IsCoprime (toPoly M D) (derivative (toPoly M D)))
    (hroot : ∀ β : Br (S.curve fs) QK, evA β.a (toPoly M D) = 0 →
      evA (bev S Ob hOF hreg β (elt S G Ob hO (rsem M Gr)) /
        evA β.a (derivative (toPoly M D))) R = 0)
    (hdN : ∀ β : Br (S.curve fs) QK, β.ord (dRes S Ob hOF D) ≤ β.N)
    (β : Br (S.curve fs) QK) :
    OrdIs S β (fracI M S G Ob hO (resIdeal O (k + 1) (table O (k + 1) fs oW) D Gr r (k + 1) one))
        (resV S G Ob hO hOF D Gr r β) ∧
      OrdIs S β (fracI M S G Ob hO (idInv O (k + 1) (table O (k + 1) fs oW)
        (resIdeal O (k + 1) (table O (k + 1) fs oW) D Gr r (k + 1) one)))
        (-resV S G Ob hO hOF D Gr r β) := by
  classical
  have hd0 : dRes S Ob hOF D ≠ 0 := by
    intro h
    have h1 : algebraMap K[X] L (toPoly M D) = 0 := congrArg Subtype.val h
    exact hD ((FaithfulSMul.algebraMap_injective K[X] L) (h1.trans (map_zero _).symm))
  refine ⟨?_, ordIs_idInv_resIdeal S Ob hOF hreg G hO hone D hD Gr r R hR hc hroot
    (gRes S G Ob hO hOF D Gr r) (dRes S Ob hOF D) rfl rfl hdN β⟩
  rw [fracI_resIdeal S G Ob hO hone D Gr r k]
  have := ordIs_resIdeal S Ob G hO hOF hreg β (g := gRes S G Ob hO hOF D Gr r)
    (d := dRes S Ob hOF D) (elt S G Ob hO (rsem M Gr) -
      algebraMap K[X] Ob (C (M.sem r) * derivative (toPoly M D))).2
    (algebraMap K[X] Ob (toPoly M D)).2 hd0 (hdN β)
  exact this

/-- `D` as `pE`. -/
lemma dRes_eq (D : GPoly α) : dRes S Ob hOF D = pE (S.curve fs) (toPoly M D) :=
  Subtype.ext (by simp [aeval_t])

/-- **The order of `D` along a branch**: `N` times the multiplicity of `β.a`. -/
lemma ord_dRes (D : GPoly α) (hD : toPoly M D ≠ 0) (β : Br (S.curve fs) QK) :
    β.ord (dRes S Ob hOF D) =
      ((β.N * ((toPoly M D).map (algebraMap K QK)).rootMultiplicity β.a : ℕ) : ℤ) := by
  rw [dRes_eq, Br.ord, emb_pE, order_branchSub _ (Nat.pos_of_ne_zero β.hN) _ _ hD]

/-- `J_r` has order `0` where `D` does not vanish. -/
lemma resV_of_ne (D : GPoly α) (hD : toPoly M D ≠ 0) (Gr : Row α) (r : α)
    (β : Br (S.curve fs) QK) (hDa : ((toPoly M D).map (algebraMap K QK)).eval β.a ≠ 0) :
    resV S G Ob hO hOF D Gr r β = 0 := by
  have h0 : β.ord (dRes S Ob hOF D) = 0 := by
    rw [ord_dRes S Ob hOF D hD, rootMultiplicity_eq_zero hDa, mul_zero, Nat.cast_zero]
  unfold resV
  split_ifs <;> simp [h0]

include hreg in
/-- **The order of `J_r` above a simple root of `D`**: `N` if `G(β) = r D′(a)`, else `0`. -/
lemma resV_of_root (D : GPoly α) (hD : toPoly M D ≠ 0) (Gr : Row α) (r : α)
    (β : Br (S.curve fs) QK) (hDa : ((toPoly M D).map (algebraMap K QK)).eval β.a = 0)
    (hD' : ((derivative (toPoly M D)).map (algebraMap K QK)).eval β.a ≠ 0) :
    resV S G Ob hO hOF D Gr r β =
      open Classical in
      if bev S Ob hOF hreg β (elt S G Ob hO (rsem M Gr)) =
        algebraMap K QK (M.sem r) * ((derivative (toPoly M D)).map (algebraMap K QK)).eval β.a
      then (β.N : ℤ) else 0 := by
  classical
  have hD0 : (toPoly M D).map (algebraMap K QK) ≠ 0 :=
    (Polynomial.map_ne_zero_iff (algebraMap K QK).injective).2 hD
  have hmult : ((toPoly M D).map (algebraMap K QK)).rootMultiplicity β.a = 1 := by
    have hpos : 0 < ((toPoly M D).map (algebraMap K QK)).rootMultiplicity β.a :=
      (rootMultiplicity_pos hD0).2 hDa
    have hle : ¬ 1 < ((toPoly M D).map (algebraMap K QK)).rootMultiplicity β.a := by
      rw [one_lt_rootMultiplicity_iff_isRoot hD0]
      rintro ⟨-, h⟩
      rw [IsRoot, derivative_map] at h
      exact hD' h
    omega
  have hd : β.ord (dRes S Ob hOF D) = β.N := by
    rw [ord_dRes S Ob hOF D hD, hmult, mul_one]
  have key := zero_or_pos_iff_bev S Ob hOF hreg β (elt S G Ob hO (rsem M Gr) -
    algebraMap K[X] Ob (C (M.sem r) * derivative (toPoly M D)))
  rw [map_sub, bev_alg, sub_eq_zero, Polynomial.map_mul, eval_mul, Polynomial.map_C, eval_C] at key
  unfold resV
  by_cases h : bev S Ob hOF hreg β (elt S G Ob hO (rsem M Gr)) =
      algebraMap K QK (M.sem r) * ((derivative (toPoly M D)).map (algebraMap K QK)).eval β.a
  · rw [if_pos (key.2 h), if_pos h, hd]
  · rw [if_neg (fun h' ↦ h (key.1 h')), if_neg h]

section Poly

variable {E : Type*} [Field E]

/-- The multiplicity of `z` in `∏ⱼ (X − cⱼ)^{eⱼ}`. -/
lemma rootMultiplicity_prod_pow {J : Type*} (t : Finset J) (c : J → E) (e : J → ℕ) (z : E) :
    (∏ j ∈ t, (X - Polynomial.C (c j)) ^ e j).rootMultiplicity z =
      ∑ j ∈ t, (open Classical in if c j = z then e j else 0) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert j t hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj, rootMultiplicity_mul
      (mul_ne_zero (pow_ne_zero _ (X_sub_C_ne_zero _))
        (Finset.prod_ne_zero_iff.2 fun i _ ↦ pow_ne_zero _ (X_sub_C_ne_zero _))), ih]
    congr 1
    split_ifs with h
    · rw [h, rootMultiplicity_X_sub_C_pow]
    · refine rootMultiplicity_eq_zero fun hz ↦ h ?_
      rw [IsRoot, eval_pow, eval_sub, eval_X, eval_C] at hz
      exact (sub_eq_zero.1 (pow_eq_zero_iff'.1 hz).1).symm

lemma rootMultiplicity_prod_pow_inj {J : Type*} [Fintype J] (c : J → E) (hc : Function.Injective c)
    (e : J → ℕ) (j : J) :
    (∏ j', (X - Polynomial.C (c j')) ^ e j').rootMultiplicity (c j) = e j := by
  classical
  rw [rootMultiplicity_prod_pow, Finset.sum_eq_single j (fun i _ hij ↦ by
    rw [if_neg (fun h ↦ hij (hc h))]) (fun h ↦ absurd (Finset.mem_univ j) h), if_pos rfl]

lemma root_prod_pow {J : Type*} [Fintype J] (c : J → E) (e : J → ℕ) (z : E)
    (hz : (∏ j, (X - Polynomial.C (c j)) ^ e j).IsRoot z) : ∃ j, c j = z := by
  rw [IsRoot, eval_prod, Finset.prod_eq_zero_iff] at hz
  obtain ⟨j, -, hj⟩ := hz
  rw [eval_pow, eval_sub, eval_X, eval_C] at hj
  exact ⟨j, (sub_eq_zero.1 (pow_eq_zero_iff'.1 hj).1).symm⟩

lemma natDegree_prod_pow {J : Type*} [Fintype J] (c : J → E) (e : J → ℕ) :
    (∏ j, (X - Polynomial.C (c j)) ^ e j).natDegree = ∑ j, e j := by
  rw [natDegree_prod _ _ fun j _ ↦ pow_ne_zero _ (X_sub_C_ne_zero _)]
  simp [natDegree_pow]

/-- `p′(a) ≠ 0` at a root of `p` coprime to `p′`. -/
lemma deriv_ne_of_coprime {K' : Type*} [Field K'] {p : E[X]} (hc : IsCoprime p (derivative p))
    (f : E →+* K') (a : K') (ha : (p.map f).eval a = 0) : ((derivative p).map f).eval a ≠ 0 := by
  obtain ⟨u, v, huv⟩ := hc
  intro h
  have := congrArg (fun q : E[X] ↦ (q.map f).eval a) huv
  simp only [Polynomial.map_add, Polynomial.map_mul, eval_add, eval_mul, ha, h, mul_zero,
    add_zero, Polynomial.map_one, eval_one] at this
  exact zero_ne_one this

end Poly

lemma sum_zero_of {β' : Type*} {rs : List β'} {f : β' → ℤ} (h : ∀ r ∈ rs, f r = 0) : (rs.map f).sum = 0 := by
  rw [List.sum_eq_zero]
  intro x hx
  obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hx
  exact h r hr

lemma sum_ite_single {β' : Type*} [DecidableEq β'] {rs : List β'} (hnd : rs.Nodup) (m : β' → ℤ)
    (N : ℤ) {r₀ : β'} (h : r₀ ∈ rs) :
    (rs.map fun r ↦ m r * if r = r₀ then N else 0).sum = m r₀ * N := by
  induction rs with
  | nil => simp at h
  | cons r1 rs ih =>
    rw [List.nodup_cons] at hnd
    rw [List.map_cons, List.sum_cons]
    rcases List.mem_cons.1 h with rfl | h'
    · rw [if_pos rfl, sum_zero_of fun r' hr' ↦ by
        rw [if_neg (show r' ≠ r₀ from fun e ↦ hnd.1 (by rw [← e]; exact hr')), mul_zero], add_zero]
    · rw [if_neg (show r1 ≠ r₀ from fun e ↦ hnd.1 (by rw [e]; exact h')), mul_zero, zero_add]
      exact ih hnd.2 h'

section Cert

variable {F : Type*} [Field F] [DecidableEq F] [CharZero F] [EllQuad.QCoords F]
variable {one : Row α} (hone : (elt S G Ob hO (rsem M one) : L) = 1)
  (D : GPoly α) (hD : toPoly M D ≠ 0) (Gr : Row α) (R : K[X]) (hR : R ≠ 0)
  (hc : IsCoprime (toPoly M D) (derivative (toPoly M D)))
  (hroot : ∀ β : Br (S.curve fs) (AlgebraicClosure K), evA β.a (toPoly M D) = 0 →
    evA (bev S Ob hOF hreg β (elt S G Ob hO (rsem M Gr)) /
      evA β.a (derivative (toPoly M D))) R = 0)
  (hdN : ∀ β : Br (S.curve fs) (AlgebraicClosure K), β.ord (dRes S Ob hOF D) ≤ β.N)

include hone hD hR hc hroot hdN in
lemma ordV_resIdeal (r : α) (β : Br (S.curve fs) QK) :
    ordV S G Ob hO (resIdeal O (k + 1) (table O (k + 1) fs oW) D Gr r (k + 1) one) β =
      resV S G Ob hO hOF D Gr r β :=
  ordV_eq S G Ob hO (ordIs_resIdeal' S G Ob hO hOF hreg hone D hD Gr r R hR hc hroot hdN β).1

include hone hD hR hc hroot hdN in
lemma prodOrd_res (rs : List α) (m : α → ℤ) (β : Br (S.curve fs) QK) :
    prodOrd S (rs.map fun r ↦ resIdeal O (k + 1) (table O (k + 1) fs oW) D Gr r (k + 1) one)
      (rs.map m) (ordV S G Ob hO) β = (rs.map fun r ↦ m r * resV S G Ob hO hOF D Gr r β).sum := by
  rw [prodOrd_map]
  congr 1
  refine List.map_congr_left fun r _ ↦ ?_
  rw [ordV_resIdeal S G Ob hO hOF hreg hone D hD Gr R hR hc hroot hdN]


include hone hD hR hc hroot hdN in
/-- **The orders of `Z` along a certified root.** -/
theorem prodOrd_cert (P : CurveProb F) (ψ : F →+* K)
    (hSF : (S.curve fs).F = (toB P.Fc).map (mapRingHom ψ)) (hV : P.ValidFacts)
    (hfE : (S.curve fs).fE P ψ = toFF S Ob hOF (elt S G Ob hO (rsem M Gr)) *
      (⟨aeval (S.curve fs).x (toPoly M D), (S.curve fs).aeval_mem _⟩ :
        K⟮(S.curve fs).x⟯⟮(S.curve fs).y⟯)⁻¹)
    {T : GlobalCert F} {Pc : PlaceCert F} (hPc : Pc.Facts T.Fc T.n) {eL : List ℕ} {s : ℕ}
    {j₀ : Fin (dim F)} (hTR : TorsResFactsP P T Pc (eL.map (↑)) s j₀)
    (rs : List α) (emb : α → F) (hemb : ∀ r, ψ (emb r) = M.sem r)
    (hrs0 : ∀ r ∈ rs, M.sem r ≠ 0) (hrsd : rs.Pairwise fun r r' ↦ M.sem r ≠ M.sem r')
    (hres : ∀ j < Pc.fib.length, ∀ k < T.n,
      P.resFin (Pc.fα j) (Pc.fc j) (Pc.apx j k) / Pc.fN j = 0 ∨
        ∃ r ∈ rs, P.resFin (Pc.fα j) (Pc.fc j) (Pc.apx j k) / Pc.fN j = emb r)
    (lam : ℕ) (m : α → ℤ) (hm : ∀ r ∈ rs, (m r : ℚ) = -(lam * s * coord j₀ (emb r)))
    (j : ℕ) (hj : j < Pc.fib.length) (kk : Fin (S.curve fs).F.natDegree)
    (β : Br (S.curve fs) QK) (hβa : β.a = algebraMap K QK (ψ (Pc.fα j))) (hβN : β.N = Pc.fN j)
    (hβr : β.r = lmap (algebraMap K QK) (rCC ψ T.Fc Pc j kk)) :
    prodOrd S (rs.map fun r ↦ resIdeal O (k + 1) (table O (k + 1) fs oW) D Gr r (k + 1) one)
        (rs.map m) (ordV S G Ob hO) β =
      (Pc.fN j : ℤ) * (lam * eL.getD j 0) - lam * (Pc.rs j kk * Pc.Γp.getD (Pc.rπ j kk) 0) := by
  classical
  rw [prodOrd_res S G Ob hO hOF hreg hone D hD Gr R hR hc hroot hdN]
  have hnS : (S.curve fs).F.natDegree = T.n := by
    rw [(S.curve fs).natDegree_F_eq P ψ hSF hV, hTR.n]
  have hkk : (kk : ℕ) < T.n := by rw [← hnS]; exact kk.2
  obtain ⟨hμf, hQfl, hck⟩ := hTR.Γpt j hj
  have hck' := hck kk hkk
  have heL : (eL.map (fun x : ℕ ↦ (x : ℤ))).getD j 0 = (eL.getD j 0 : ℤ) := by
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
    cases eL[j]? <;> simp
  rw [heL] at hck'
  have hN0 : 0 < Pc.fN j := by rw [← hβN]; exact Nat.pos_of_ne_zero β.hN
  set ρf := P.resFin (Pc.fα j) (Pc.fc j) (Pc.apx j kk) with hρf
  -- the target in terms of the computed residue
  have hgoal : ∀ v : ℤ, ((v : ℚ) = -(lam * s * coord j₀ ρf)) →
      v = (Pc.fN j : ℤ) * (lam * eL.getD j 0) - lam * (Pc.rs j kk * Pc.Γp.getD (Pc.rπ j kk) 0) := by
    intro v hv
    have : (v : ℚ) = (Pc.fN j : ℚ) * (lam * eL.getD j 0) -
        lam * (Pc.rs j kk * Pc.Γp.getD (Pc.rπ j kk) 0) := by
      rw [hv]
      have e2 : (s : ℚ) * coord j₀ ρf = ((Pc.rs j kk * Pc.Γp.getD (Pc.rπ j kk) 0 : ℕ) : ℚ) -
          (eL.getD j 0 : ℚ) * Pc.fN j := by
        rw [hck']; push_cast; ring
      have e3 : (lam : ℚ) * s * coord j₀ ρf = lam * ((s : ℚ) * coord j₀ ρf) := by ring
      rw [e3, e2]; push_cast; ring
    exact_mod_cast this
  -- destructure the branch
  obtain ⟨a, N, hN, r, hr⟩ := β
  simp only at hβa hβN hβr
  subst hβa hβN hβr
  set β : Br (S.curve fs) QK := ⟨_, _, hN, _, hr⟩ with hβ
  have hG : 0 ≤ ((S.curve fs).embG (branchSub (Pc.fN j) (algebraMap K QK (ψ (Pc.fα j))))
      (branchSub_injective _ hN0 _) (lmap (algebraMap K QK) (rCC ψ T.Fc Pc j kk)) hr
      (toFF S Ob hOF (elt S G Ob hO (rsem M Gr)))).order :=
    (hreg _).1 (elt S G Ob hO (rsem M Gr)).2 β
  by_cases hDa : ((toPoly M D).map (algebraMap K QK)).eval (algebraMap K QK (ψ (Pc.fα j))) = 0
  · have hD' := deriv_ne_of_coprime hc (algebraMap K QK) _ hDa
    have hval := (S.curve fs).coeff_rCC P ψ hSF hV hTR.n hPc j hj kk hμf hQfl _ rfl hr hN0
      (toFF S Ob hOF (elt S G Ob hO (rsem M Gr))) (toPoly M D) hfE hG hDa hD'
    have hbev : bev S Ob hOF hreg β (elt S G Ob hO (rsem M Gr)) =
        algebraMap K QK (ψ ρf) / (Pc.fN j : QK) *
          ((derivative (toPoly M D)).map (algebraMap K QK)).eval
            (algebraMap K QK (ψ (Pc.fα j))) := hval
    have hNF : (Pc.fN j : F) ≠ 0 := by exact_mod_cast hN0.ne'
    have hNQ : (Pc.fN j : QK) ≠ 0 := by exact_mod_cast hN0.ne'
    -- `J_r` meets this branch exactly when `ρ = r`
    have hV' : ∀ r' : α, resV S G Ob hO hOF D Gr r' β =
        if ρf / Pc.fN j = emb r' then (Pc.fN j : ℤ) else 0 := by
      intro r'
      rw [resV_of_root S G Ob hO hOF hreg D hD Gr r' β hDa hD', hbev]
      have e : (algebraMap K QK (ψ ρf) / (Pc.fN j : QK) *
          ((derivative (toPoly M D)).map (algebraMap K QK)).eval (algebraMap K QK (ψ (Pc.fα j))) =
          algebraMap K QK (M.sem r') *
          ((derivative (toPoly M D)).map (algebraMap K QK)).eval (algebraMap K QK (ψ (Pc.fα j)))) ↔
          ρf / Pc.fN j = emb r' := by
        rw [mul_left_inj' hD', ← hemb, ← map_natCast (algebraMap K QK), ← map_div₀,
          (algebraMap K QK).injective.eq_iff, ← map_natCast ψ, ← map_div₀, ψ.injective.eq_iff]
      by_cases h : ρf / Pc.fN j = emb r'
      · rw [if_pos (e.2 h), if_pos h]
      · rw [if_neg (fun h' ↦ h (e.1 h')), if_neg h]
    rcases hres j hj kk hkk with h0 | ⟨r₀, hr₀, he₀⟩
    · -- no residue here
      have hρ0 : ρf = 0 := by
        have := h0; rw [div_eq_zero_iff] at this
        exact this.resolve_right hNF
      rw [sum_zero_of fun r' hr' ↦ by
        rw [hV' r', if_neg (fun h ↦ hrs0 r' hr' (by rw [← hemb, ← h, h0, map_zero])), mul_zero]]
      exact hgoal 0 (by rw [hρ0, map_zero]; simp)
    · -- the residue `r₀`
      have hsum : (rs.map fun r' ↦ m r' * resV S G Ob hO hOF D Gr r' β).sum =
          m r₀ * Pc.fN j := by
        have hnd : rs.Nodup := hrsd.imp fun h e ↦ h (congrArg M.sem e)
        have hc' : ∀ r' ∈ rs, (if ρf / Pc.fN j = emb r' then (Pc.fN j : ℤ) else 0) =
            if r' = r₀ then (Pc.fN j : ℤ) else 0 := by
          intro r' hr'
          by_cases h : r' = r₀
          · rw [if_pos h, if_pos (by rw [h, he₀])]
          · rw [if_neg h, if_neg]
            intro h'
            rw [he₀] at h'
            have hsem : M.sem r₀ = M.sem r' := by rw [← hemb, ← hemb, h']
            obtain ⟨i₁, hi₁, rfl⟩ := List.getElem_of_mem hr₀
            obtain ⟨i₂, hi₂, rfl⟩ := List.getElem_of_mem hr'
            rcases lt_trichotomy i₁ i₂ with hlt | heq | hgt
            · exact List.pairwise_iff_getElem.1 hrsd i₁ i₂ hi₁ hi₂ hlt hsem
            · subst heq; exact h rfl
            · exact List.pairwise_iff_getElem.1 hrsd i₂ i₁ hi₂ hi₁ hgt hsem.symm
        rw [show (rs.map fun r' ↦ m r' * resV S G Ob hO hOF D Gr r' β) =
            rs.map (fun r' ↦ m r' * if r' = r₀ then (Pc.fN j : ℤ) else 0) from
          List.map_congr_left fun r' hr' ↦ by rw [hV' r', hc' r' hr']]
        exact sum_ite_single hnd m _ hr₀
      rw [hsum]
      refine hgoal _ ?_
      have hρ : ρf = Pc.fN j * emb r₀ := by
        rw [← he₀, mul_div_cancel₀ _ hNF]
      have hcoord : coord j₀ ((Pc.fN j : F) * emb r₀) = (Pc.fN j : ℚ) * coord j₀ (emb r₀) := by
        rw [← nsmul_eq_mul, map_nsmul, nsmul_eq_mul]
      rw [Int.cast_mul, Int.cast_natCast, hm r₀ hr₀, hρ, hcoord]
      ring
  · -- `D` does not vanish: no residue, no order
    have hρ0 : ρf = 0 := (S.curve fs).resFin_eq_zero P ψ hSF hV hTR.n hPc j hj kk hμf hQfl _ rfl hr
      hN0 (toFF S Ob hOF (elt S G Ob hO (rsem M Gr))) (toPoly M D) hfE hG hDa
    rw [sum_zero_of fun r' _ ↦ by rw [resV_of_ne S G Ob hO hOF D hD Gr r' β hDa, mul_zero]]
    exact hgoal 0 (by rw [hρ0, map_zero]; simp)

include hone hD hR hc hroot hdN in
/-- **The divisor data of `Z` from the place certificate**: `Z = Πᵣ J_r^{m_r}` with
`m_r = −λ s coord_{j₀}(r)` has the orders of `λ` times the inverse of the place certificate's
divisor, so its positive multiples `mm` are principal exactly when `(mm λ) (Γ − cΓ ∞ₓ)` is. -/
theorem exists_certDivData (P : CurveProb F) (ψ : F →+* K)
    (hSF : (S.curve fs).F = (toB P.Fc).map (mapRingHom ψ)) (hV : P.ValidFacts)
    (hfE : (S.curve fs).fE P ψ = toFF S Ob hOF (elt S G Ob hO (rsem M Gr)) *
      (⟨aeval (S.curve fs).x (toPoly M D), (S.curve fs).aeval_mem _⟩ :
        K⟮(S.curve fs).x⟯⟮(S.curve fs).y⟯)⁻¹)
    {T : GlobalCert F} {Pc : PlaceCert F} (hPc : Pc.Facts T.Fc T.n) {eL : List ℕ} {s : ℕ}
    {j₀ : Fin (dim F)} (hTR : TorsResFactsP P T Pc (eL.map (↑)) s j₀)
    (hcΓ : ∑ j ∈ Finset.range Pc.fib.length, eL.getD j 0 = Pc.cΓ)
    (rs : List α) (emb : α → F) (hemb : ∀ r, ψ (emb r) = M.sem r)
    (hrs0 : ∀ r ∈ rs, M.sem r ≠ 0) (hrsd : rs.Pairwise fun r r' ↦ M.sem r ≠ M.sem r')
    (hres : ∀ j < Pc.fib.length, ∀ k < T.n,
      P.resFin (Pc.fα j) (Pc.fc j) (Pc.apx j k) / Pc.fN j = 0 ∨
        ∃ r ∈ rs, P.resFin (Pc.fα j) (Pc.fc j) (Pc.apx j k) / Pc.fN j = emb r)
    (hcov : ∀ z : QK, ((toPoly M D).map (algebraMap K QK)).IsRoot z →
      ∃ j < Pc.fib.length, z = algebraMap K QK (ψ (Pc.fα j)))
    (lam : ℕ) (m : α → ℤ) (hm : ∀ r ∈ rs, (m r : ℚ) = -(lam * s * coord j₀ (emb r))) :
    ∃ (hN : ∀ j : Fin Pc.fib.length, 0 < Pc.fN j)
      (hsC : ∀ j : Fin Pc.fib.length, (S.curve fs).F.map (branchSub (C := K) (K := K) (Pc.fN j)
        (ψ (Pc.fα j))) = ∏ kk : Fin (S.curve fs).F.natDegree,
          (X - Polynomial.C (rCC ψ T.Fc Pc j kk)))
      (Dd : DivData S G Ob hO (idProdZ O (k + 1) (table O (k + 1) fs oW)
        (rs.map fun r ↦ resIdeal O (k + 1) (table O (k + 1) fs oW) D Gr r (k + 1) one)
        (rs.map m))),
      ∀ mm, Dd.Princ S G Ob hO mm ↔
        CertPrinc (Kb := QK) (S.curve fs) ψ T Pc hN hsC (mm * lam) := by
  classical
  have hnS : (S.curve fs).F.natDegree = T.n := by
    rw [(S.curve fs).natDegree_F_eq P ψ hSF hV, hTR.n]
  have hmon : (toB T.Fc).Monic := by rw [hTR.Fc]; exact hV.mon
  have hSF' : (S.curve fs).F = (toB T.Fc).map (mapRingHom ψ) := by rw [hTR.Fc]; exact hSF
  have hdegT : (toB T.Fc).natDegree = T.n := by rw [hTR.Fc, hV.deg, hTR.n]
  have hPc' : Pc.Facts T.Fc (toB T.Fc).natDegree := by rw [hdegT]; exact hPc
  have hsplit := fun j (hj : j < Pc.fib.length) ↦
    split_places_map (S.curve fs) ψ T.Fc hmon hSF' Pc hPc' j hj
  have hn0 : 0 < T.n := by
    have : (S.curve fs).F.natDegree = k + 1 := curveF_natDegree fs
    omega
  have hN : ∀ j : Fin Pc.fib.length, 0 < Pc.fN j := fun j ↦ by
    obtain ⟨-, hrt⟩ := hPc.rt j j.2
    obtain ⟨hπ, -, hs, hNe, -⟩ := hrt 0 hn0
    rw [hNe]; exact Nat.mul_pos hs (hPc.pl _ hπ).2.1
  have hsC : ∀ j : Fin Pc.fib.length, (S.curve fs).F.map (branchSub (C := K) (K := K) (Pc.fN j)
      (ψ (Pc.fα j))) = ∏ kk : Fin (S.curve fs).F.natDegree,
        (X - Polynomial.C (rCC ψ T.Fc Pc j kk)) := fun j ↦ (hsplit j j.2).1
  have hfα : Function.Injective fun j : Fin Pc.fib.length ↦ Pc.fα j := by
    intro i j hij
    have hnd := hPc.nd
    simp only [PlaceCert.αs] at hnd
    have hi := i.2
    have hj := j.2
    simp only [PlaceCert.fα, List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj] at hij
    have : (Pc.fib.map Prod.fst)[(i : ℕ)]'(by simp [hi]) =
        (Pc.fib.map Prod.fst)[(j : ℕ)]'(by simp [hj]) := by simpa using hij
    exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).1 this)
  have ha : Function.Injective fun j : Fin Pc.fib.length ↦ ψ (Pc.fα j) :=
    fun i j h ↦ hfα (ψ.injective h)
  set lf : Fin Pc.fib.length → List (LaurentSeries QK) :=
    fun j ↦ List.ofFn fun kk ↦ lmap (algebraMap K QK) (rCC ψ T.Fc Pc j kk) with hlfdef
  have hlf : ∀ j : Fin Pc.fib.length, (S.curve fs).F.map (branchSub (Pc.fN j)
      (algebraMap K QK (ψ (Pc.fα j)))) = ((lf j).map fun r ↦ X - Polynomial.C r).prod :=
    fun j ↦ (S.curve fs).split_lmap (Pc.fN j) (ψ (Pc.fα j)) (fun kk ↦ rCC ψ T.Fc Pc j kk) (hsC j)
  set q : K[X] := (∏ j : Fin Pc.fib.length,
    (X - Polynomial.C (ψ (Pc.fα j))) ^ eL.getD j 0) ^ lam with hqdef
  have hq0 : q ≠ 0 := pow_ne_zero _ (Finset.prod_ne_zero_iff.2 fun j _ ↦
    pow_ne_zero _ (X_sub_C_ne_zero _))
  have hqdeg : q.natDegree = lam * Pc.cΓ := by
    rw [hqdef, natDegree_pow, natDegree_prod_pow, ← hcΓ,
      Fin.sum_univ_eq_sum_range (fun j ↦ eL.getD j 0)]
  have hqmap : q.map (algebraMap K QK) = (∏ j : Fin Pc.fib.length,
      (X - Polynomial.C (algebraMap K QK (ψ (Pc.fα j)))) ^ eL.getD j 0) ^ lam := by
    simp [hqdef, Polynomial.map_pow, Polynomial.map_prod]
  have hΓ : ∀ (j : Fin Pc.fib.length) (kk : Fin (S.curve fs).F.natDegree),
      certΓ (K := QK) (S.curve fs) ψ T.Fc Pc j (lmap (algebraMap K QK) (rCC ψ T.Fc Pc j kk)) =
        Pc.rs j kk * Pc.Γp.getD (Pc.rπ j kk) 0 :=
    fun j kk ↦ certΓ_rCC (S.curve fs) ψ T.Fc Pc j (hsplit j j.2).2 kk
  refine ⟨hN, hsC, divDataOfProd S G Ob hO hreg
    (rs.map fun r ↦ resIdeal O (k + 1) (table O (k + 1) fs oW) D Gr r (k + 1) one) (rs.map m)
    (ordV S G Ob hO) ?_ ?_ (J := Fin Pc.fib.length) (fun j ↦ ψ (Pc.fα j)) ha (fun j ↦ Pc.fN j) hN
    lf hlf (fun j r ↦ lam * certΓ (K := QK) (S.curve fs) ψ T.Fc Pc j r)
    (fun j ↦ lam * Pc.dΓ.getD j 0) ?_ q hq0 ?_ ?_ ?_ ?_, fun mm ↦ ?_⟩
  · intro I hI β
    obtain ⟨r, -, rfl⟩ := List.mem_map.1 hI
    rw [ordV_resIdeal S G Ob hO hOF hreg hone D hD Gr R hR hc hroot hdN]
    exact (ordIs_resIdeal' S G Ob hO hOF hreg hone D hD Gr r R hR hc hroot hdN β).1
  · intro I hI β
    obtain ⟨r, -, rfl⟩ := List.mem_map.1 hI
    rw [ordV_resIdeal S G Ob hO hOF hreg hone D hD Gr R hR hc hroot hdN]
    exact (ordIs_resIdeal' S G Ob hO hOF hreg hone D hD Gr r R hR hc hroot hdN β).2
  · intro j
    rw [hlfdef]
    simp only [List.map_ofFn, List.sum_ofFn, Function.comp_def, hΓ]
    rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range
      (fun kk ↦ Pc.rs j kk * Pc.Γp.getD (Pc.rπ j kk) 0), hnS, ((hPc.dΓ j j.2).1)]
    ring
  · rw [hqdeg, ← Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun j ↦ Pc.dΓ.getD j 0), hPc.sum,
      hnS]
    ring
  · intro z hz
    rw [hqmap, IsRoot, eval_pow, pow_eq_zero_iff'] at hz
    obtain ⟨j, hj⟩ := root_prod_pow _ _ z hz.1
    exact ⟨j, hj⟩
  · intro j r hr
    obtain ⟨kk, rfl⟩ := List.mem_ofFn.1 hr
    rw [prodOrd_cert S G Ob hO hOF hreg hone D hD Gr R hR hc hroot hdN P ψ hSF hV hfE hPc hTR
      rs emb hemb hrs0 hrsd hres lam m hm j j.2 kk _ rfl rfl rfl, hqmap,
      rootMultiplicity_pow' _ (Finset.prod_ne_zero_iff.2 fun i _ ↦ pow_ne_zero _ (X_sub_C_ne_zero _)),
      rootMultiplicity_prod_pow_inj (fun j : Fin Pc.fib.length ↦ algebraMap K QK (ψ (Pc.fα j)))
        ((algebraMap K QK).injective.comp ha) (fun j ↦ eL.getD j 0) j, hΓ]
    push_cast; ring
  · intro β hβ
    rw [prodOrd_res S G Ob hO hOF hreg hone D hD Gr R hR hc hroot hdN]
    refine sum_zero_of fun r _ ↦ ?_
    rw [resV_of_ne S G Ob hO hOF D hD Gr r β, mul_zero]
    intro h0
    obtain ⟨j, hj, hz⟩ := hcov β.a h0
    exact hβ ⟨⟨j, hj⟩, hz.symm⟩
  · show (∃ γ, γ ≠ 0 ∧ _) ↔ (∃ γ, γ ≠ 0 ∧ _)
    simp only [divDataOfProd, hqdeg]
    simp only [mul_assoc]
    exact Iff.rfl

end Cert

end VerifiedRisch.R2
