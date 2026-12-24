import VerifiedRisch.R2LogHaltBasis

/-!
# The code lists are the canonical lists of the reduced basis (N7b, step 5)

`bcOf_normB_eq`: the lists of RTB's normalized basis (`bcOf (normB Bk Dk i₀)`) for the reduced
`(Dk, Bk)` are the code lists of `globalOfR2` read through `ψ`; `dcOf_normD`: the same for the
denominator.
-/

open Polynomial Curves Differential IntermediateField

namespace VerifiedRisch.R2

set_option linter.unusedSectionVars false

open GPoly Ech CPoly Sup

section Scale

variable {F : Type*} [Field F] [DecidableEq F]

lemma toPoly_scale (p : CPoly F) (c : F) : toPoly (p.map (· * c)) = toPoly p * Polynomial.C c := by
  induction p with
  | nil => simp
  | cons a p ih =>
    simp only [List.map_cons, CPoly.toPoly_cons, ih, map_mul]
    ring

lemma toB_scale (W : BPoly F) (c : F) :
    toB (W.map fun p ↦ p.map (· * c)) = toB W * Polynomial.C (Polynomial.C c) := by
  induction W with
  | nil => simp
  | cons a W ih =>
    simp only [List.map_cons, toB_cons, ih, toPoly_scale, map_mul]
    ring

variable [CharZero F]

lemma leadingCoeff_eq_getLastD {D : CPoly F} (h : toPoly D ≠ 0) :
    (toPoly D).leadingCoeff = (trim D).getLastD 1 := by
  rw [CPoly.leadingCoeff_toPoly h]
  have hne : trim D ≠ [] := fun h' ↦ h ((trim_eq_nil_iff D).mp h')
  simp [CPoly.lead, List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast hne]

end Scale

section Lists

variable {α K : Type*} [Field K] [CharZero K] [Differential K] {O : COps α} {M : CField α K O}
variable {F' : Type*} [Field F'] [DecidableEq F'] [CharZero F'] {ψ : F' →+* K}

/-- The normalized denominator is the canonical list. -/
lemma dcOf_normD {D : CPoly F'} (hD : toPoly D ≠ 0) :
    CurveData.dcOf (CurveData.normD ((toPoly D).map ψ)) = (normDc D).map ψ := by
  have hlc : ((toPoly D).map ψ).leadingCoeff = ψ (toPoly D).leadingCoeff :=
    Polynomial.leadingCoeff_map_of_injective ψ.injective _
  have e1 : CurveData.normD ((toPoly D).map ψ) = (toPoly D * Polynomial.C (lcInv D)).map ψ := by
    rw [CurveData.normD, hlc, Polynomial.map_mul, Polynomial.map_C, lcInv,
      ← leadingCoeff_eq_getLastD hD]
    simp
  have e2 : normDc D = CurveData.dcOf (toPoly D * Polynomial.C (lcInv D)) := by
    rw [normDc, canonP_eq, toPoly_scale, CPoly.toPoly_trim]
  rw [e1, dcOf_map ψ ψ.injective, e2]

end Lists

lemma swap_val {N : ℕ} (h : 0 < N) (i₀ j : Fin N) :
    ((Equiv.swap (⟨0, h⟩ : Fin N) i₀ j : Fin N) : ℕ) = swap0 i₀ j := by
  rw [Equiv.swap_apply_def]
  by_cases h1 : j = ⟨0, h⟩
  · subst h1; simp [swap0]
  · have h1' : (j : ℕ) ≠ 0 := fun e ↦ h1 (Fin.ext e)
    by_cases h2 : j = i₀
    · subst h2; simp [h1, swap0, h1']
    · have h2' : (j : ℕ) ≠ i₀ := fun e ↦ h2 (Fin.ext e)
      simp [h1, h2, swap0, h1', h2']

lemma swap0_ne {i₀ j : ℕ} (hj : j ≠ 0) : swap0 i₀ j ≠ i₀ := by
  unfold swap0
  by_cases h : j = i₀
  · subst h; simp [hj]; omega
  · simp [hj, h]

section SetupLists

variable {α K : Type*} [Field K] [CharZero K] [DecidableEq K] [Differential K]
  {O : COps α} {M : CField α K O}
variable {L : Type*} [Field L] [CharZero L] [Algebra K[X] L] [FaithfulSMul K[X] L]
  [NoZeroSMulDivisors K[X] L] [Algebra K L] [IsScalarTower K K[X] L] {θ : L} {k : ℕ}
  (fs : Row α) (S : Setup M θ k fs)
variable {F' : Type*} [Field F'] [DecidableEq F'] [CharZero F'] {ψ : F' →+* K} {emb : α → F'}
  {o : Ord α} {es : List ℤ} {n : ℕ}
  (hemb : ∀ a, ψ (emb a) = M.sem a) (hD0 : GPoly.toPoly M o.1 ≠ 0)

include hemb hD0 in
/-- **The lists of the normalized reduced basis** are the code lists of `globalOfR2`, read in `K`. -/
theorem bcOf_normB_eq (a : K) (i₀ : Fin (S.curve fs).F.natDegree) (hi₀ : (i₀ : ℕ) = idx0Of es)
    (hn : n = k + 1) :
    CurveData.bcOf (CurveData.normB (fun j : Fin (S.curve fs).F.natDegree ↦
        Bk ψ emb o es n a i₀ j) (Dk ψ emb o es n) i₀) =
      (normBc n (redBs emb o es n) (redD emb o es n) (idx0Of es)).map
        (·.map (·.map ψ)) := by
  have hF : (S.curve fs).F.natDegree = k + 1 := curveF_natDegree fs
  have hDne : toPoly (redD emb o es n) ≠ 0 := fun h ↦
    Dk_ne hemb hD0 (es := es) (n := n) (by rw [Dk, h, Polynomial.map_zero])
  apply List.ext_getElem
  · rw [CurveData.bcOf, List.length_ofFn, List.length_map, normBc, List.length_map,
      List.length_range, hF, hn]
  · intro j h1 h2
    have hjn : j < n := by
      have := h1; simp only [CurveData.bcOf, List.length_ofFn] at this; omega
    simp only [CurveData.bcOf, List.getElem_ofFn]
    simp only [normBc, List.getElem_map, List.getElem_range]
    by_cases hj : j = 0
    · subst hj
      have e0 : (⟨0, h1.trans_le (by simp [CurveData.bcOf])⟩ : Fin (S.curve fs).F.natDegree) =
          (S.curve fs).idx0 := rfl
      simp only [ite_true]
      rw [e0, CurveData.normB_idx0, CurveData.ofB_C, Dk, dcOf_normD hDne]
      rfl
    · simp only [hj, ite_false]
      have hne : (⟨j, h1.trans_le (by simp [CurveData.bcOf])⟩ :
          Fin (S.curve fs).F.natDegree) ≠ (S.curve fs).idx0 := fun h ↦ hj (congrArg Fin.val h)
      have hsw : ((Equiv.swap (S.curve fs).idx0 i₀ ⟨j, h1.trans_le (by simp [CurveData.bcOf])⟩ :
          Fin (S.curve fs).F.natDegree) : ℕ) = swap0 (idx0Of es) j := by
        rw [← hi₀]
        exact swap_val (Nat.pos_of_ne_zero (S.curve fs).natDegree_F_ne_zero) i₀ _
      unfold CurveData.normB
      have hne2 : swap0 (idx0Of es) j ≠ (i₀ : ℕ) := hi₀ ▸ swap0_ne hj
      simp only [hne, ite_false, hsw, Bk, hne2]
      have hlc : (Dk ψ emb o es n).leadingCoeff⁻¹ = ψ (lcInv (redD emb o es n)) := by
        rw [Dk, Polynomial.leadingCoeff_map_of_injective ψ.injective, lcInv,
          ← leadingCoeff_eq_getLastD hDne, map_inv₀]
      rw [hlc, canonB_eq, toB_scale, ← ofB_map ψ ψ.injective, Polynomial.map_mul]
      simp only [Polynomial.map_C, coe_mapRingHom]

end SetupLists

end VerifiedRisch.R2
