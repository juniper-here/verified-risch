import VerifiedRisch.R2PrincComplete
import VerifiedRisch.R2ResIdealSpec

/-!
# The constant field from the Riemann–Roch space of the unit ideal (W3)

`constDim` reads off `dim_K L(0)` from `rrLat` of `idOne`, namely `Σ (eᵢ + 1)` over the
`eᵢ ≥ 0`. `constDim_one`: if it is `1`, every function integral over `K` is a constant of `K`.
(`L(0)` is `Ō` intersected with the functions integral at infinity.)
-/

open Polynomial Differential

namespace VerifiedRisch.R2

set_option linter.unusedSectionVars false

open GPoly Ech Round2

variable {α : Type*} (O : COps α)

/-- `dim_K` of the Riemann–Roch space of the unit ideal. -/
def constDim (n : ℕ) (fs : Row α) (oW oI : Ord α) : Option ℕ :=
  (rrLat O n fs oW oI (idOne O n)).map fun r ↦
    ((List.range n).map fun i ↦ if 0 ≤ r.2.getD i 0 then (r.2.getD i 0).toNat + 1 else 0).sum

section CommL

variable {K : Type*} [Field K] {L : Type*} [CommRing L] [Algebra K[X] L] [FaithfulSMul K[X] L]
  [NzUnit K L] [Algebra K L] [IsScalarTower K K[X] L]

omit [FaithfulSMul K[X] L] [NzUnit K L] in
lemma algebraMap_C (a : K) : algebraMap K[X] L (C a) = algebraMap K L a := by
  rw [IsScalarTower.algebraMap_apply K K[X] L]; rfl

/-- Elements integral over `K` are integral at infinity. -/
lemma intInf_of_isIntegral_K {x : L} (h : IsIntegral K x) : IntInf K L x := by
  obtain ⟨p, hm, hp⟩ := h
  refine intInf_of_isIntegral ⟨p.map C, hm.map _, ?_⟩
  rw [eval₂_map]
  have : (eval₂ ((algebraMap K[X] (AtInf L)).comp C) (toInf x) p : AtInf L) =
      eval₂ (algebraMap K L) x p := by
    congr 1
    ext a
    simp only [RingHom.comp_apply, algebraMap_atInf]
    rw [zMap_C, algebraMap_C]; rfl
  exact this.trans hp

end CommL

variable {K : Type*} [Field K] [CharZero K] [Differential K] {M : CField α K O}
variable {L : Type*} [Field L] [CharZero L] [Algebra K[X] L] [FaithfulSMul K[X] L]
  [NoZeroSMulDivisors K[X] L] [Algebra K L] [IsScalarTower K K[X] L] {θ : L} {k : ℕ}
  {fs : Row α}

variable (F : Type*) [Field F] [Algebra K[X] F] [IsFractionRing K[X] F] [Algebra F L]
  [IsScalarTower K[X] F L] [Algebra.IsSeparable F L]
variable (S : Setup M θ k fs)
  (hsp : ⊤ ≤ Submodule.span F (Set.range fun i : Fin (k + 1) ↦ θ ^ (i : ℕ)))
  {oW : Ord α} (G : Good M k oW) (Ob : Subalgebra K[X] L) (hO : ∀ x, x ∈ Ob ↔ x ∈ ordOf M θ k oW)

lemma idOne_ok : RowsOK M (k + 1) (idOne O (k + 1)) ∧ (idOne O (k + 1)).2.length = k + 1 ∧
    toPoly M (idOne O (k + 1)).1 ≠ 0 ∧ (matOf M (k + 1) (idOne O (k + 1)).2).det ≠ 0 := by
  refine ⟨fun r hr ↦ ?_, by simp [idOne], by simp [idOne, toPoly_one (M := M)], ?_⟩
  · simp only [idOne, List.mem_map, List.mem_range] at hr
    obtain ⟨i, -, rfl⟩ := hr
    exact unitRow_supp i
  · have : matOf M (k + 1) (idOne O (k + 1)).2 = 1 := by
      refine Matrix.ext fun i j ↦ ?_
      simp only [matOf, Matrix.of_apply, idOne, Matrix.one_apply]
      rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_map, List.getElem_range]
      show rsem M (unitRow (O := O) (k + 1) i) j = _
      rw [rsem_unitRow (M := M) _ _ i.2]
      simp [eq_comm, Fin.ext_iff]
    rw [this]; simp

include S G hsp hO in
/-- **One-dimensional `L(0)` means no new constants.** -/
theorem constDim_one {oI : Ord α} (hI : infBasis O (k + 1) fs = some oI)
    (hint : ∀ x, x ∈ ordOf M θ k oW ↔ IsIntegral K[X] x)
    (h : constDim O (k + 1) fs oW oI = some 1) :
    ∀ x : L, IsIntegral K x → x ∈ Set.range (algebraMap K L) := by
  obtain ⟨hIr, hl, hd, hq⟩ := idOne_ok (M := M) (k := k) O
  obtain ⟨o, es, hr, hlen, -, hsp', hli, hrr⟩ := rrLat_spec F S hsp G Ob hO hI hIr hl hd hq
  simp only [constDim, hr, Option.map_some, Option.some.injEq] at h
  have hfi := fracI_idOne (O := O) S G Ob hO
  set f : ℕ → ℕ := fun i ↦ if 0 ≤ es.getD i 0 then (es.getD i 0).toNat + 1 else 0 with hf
  have hsum : ∑ i ∈ Finset.range (k + 1), f i = 1 := h
  obtain ⟨i0, hi0, hne⟩ : ∃ i ∈ Finset.range (k + 1), f i ≠ 0 := by
    by_contra hc; push Not at hc
    rw [Finset.sum_eq_zero hc] at hsum; exact zero_ne_one hsum
  have hle : f i0 ≤ 1 := hsum ▸ Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hi0
  have he0 : es.getD i0 0 = 0 := by
    simp only [hf] at hne hle; split_ifs at hne hle <;> omega
  have hrest : ∀ j ∈ Finset.range (k + 1), j ≠ i0 → es.getD j 0 < 0 := by
    intro j hj hji
    have h1 : f j = 0 := by
      have := Finset.sum_erase_add _ f hi0
      have h2 : f i0 = 1 := by omega
      have h3 : ∑ i ∈ (Finset.range (k + 1)).erase i0, f i = 0 := by omega
      exact (Finset.sum_eq_zero_iff.1 h3) j (Finset.mem_erase.2 ⟨hji, hj⟩)
    simp only [hf] at h1; split_ifs at h1; omega
  have hmem : ∀ x : L, IsIntegral K x → x ∈ fracI M S G Ob hO (idOne O (k + 1)) := by
    intro x hx
    rw [hfi]
    exact (hO x).2 ((hint x).2 (hx.tower_top))
  set i0' : Fin (k + 1) := ⟨i0, by simpa using hi0⟩ with hi0'
  have hform : ∀ x : L, IsIntegral K x → ∃ a : K, x = algebraMap K L a * wv M θ k o i0 := by
    intro x hx
    obtain ⟨p, hp, hx'⟩ := (hrr x).1 ⟨hmem x hx, intInf_of_isIntegral_K hx⟩
    have hz : ∀ j : Fin (k + 1), j ≠ i0' → p j = 0 := fun j hj ↦ by
      rcases hp j with h | h
      · exact h
      · have := hrest j (Finset.mem_range.2 j.2) (fun e ↦ hj (Fin.ext e))
        have h0 := Int.natCast_nonneg (p j).natDegree
        omega
    obtain ⟨c, hc⟩ : ∃ c : K, p i0' = C c := by
      rcases hp i0' with h | h
      · exact ⟨0, by rw [h]; simp⟩
      · rw [show es.getD (i0' : ℕ) 0 = 0 from he0] at h
        exact ⟨_, eq_C_of_natDegree_le_zero (by exact_mod_cast h)⟩
    refine ⟨c, ?_⟩
    rw [hx', Finset.sum_eq_single i0'
      (fun j _ hj ↦ by rw [hz j hj, map_zero, zero_mul]) (fun h ↦ absurd (Finset.mem_univ _) h),
      hc, algebraMap_C]
  obtain ⟨a1, h1⟩ := hform 1 isIntegral_one
  intro x hx
  obtain ⟨a, ha⟩ := hform x hx
  have ha1 : algebraMap K L a1 ≠ 0 := fun h0 ↦ by rw [h0, zero_mul] at h1; exact one_ne_zero h1
  refine ⟨a / a1, ?_⟩
  rw [map_div₀, ha]
  field_simp
  rw [mul_assoc, ← h1, mul_one]

end VerifiedRisch.R2
