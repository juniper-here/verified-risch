import VerifiedRisch.PlaceInfRes

/-!
# A uniformizer at one place over infinity

`w₀, w₁, …` generate, together with `z = 1/t`, the functions of `O_∞` that vanish at the place `P`, and `u` is `1` at `P` and `0` at the
other places. The least `s` with `wˢ uⁿ ∈ z O_∞` measures the order of `w` at `P`: it is largest for a uniformizer. If it is at most `1` for
all `wₗ`, then `z` is a uniformizer (`uni_z`); otherwise a `wₗ` with the largest `s` is one (`uni_max`).
-/

open Polynomial Differential IsDedekindDomain WithZero

set_option linter.unusedSectionVars false

namespace VerifiedRisch.R2

variable {K : Type*} [Field K] [Differential K] [CharZero K] {L : Type*} [Field L] [Differential L] [Algebra K[X] L] [FaithfulSMul K[X] L]
  [NzUnit K L] [Algebra K L] [IsScalarTower K K[X] L] [IsDedekindDomain (integralClosure K[X] (AtInf L))]
  [IsFractionRing (integralClosure K[X] (AtInf L)) (AtInf L)] [Module.Finite K[X] (integralClosure K[X] (AtInf L))]
  [Module.Finite K (RBar K L)] {k : Type*} [Field k] [Algebra K k] {ρ : oInf K L →ₐ[K] k} (hz : ρ (zO K L) = 0)

local notation "BI" => integralClosure K[X] (AtInf L)
local notation "aX" => algebraMap K[X] (integralClosure K[X] (AtInf L)) X
local notation "ν" => valOfRes hz

/-- `wˢ uⁿ` is a multiple of `z` in `O_∞` exactly when it is one at the place. -/
lemma pow_mul_pow_mem_iff {u : oInf K L} (hu1 : ρ u = 1)
    (hu0 : ∀ v : HeightOneSpectrum BI, aX ∈ v.asIdeal → v ≠ placeOfRes ρ hz → v.valuation (AtInf L) (toInf (u : L)) < 1)
    {n : ℕ} (hn : Module.finrank K (RBar K L) ≤ n) (w : oInf K L) (s : ℕ) :
    w ^ s * u ^ n ∈ Ideal.span {zO K L} ↔ ν (w : L) ^ s ≤ ν (zO K L : L) := by
  have huν : ν (u : L) = 1 := by
    refine le_antisymm (val_oInf hz u) (not_lt.1 fun h ↦ ?_)
    rw [val_oInf_lt_one_iff hz, hu1] at h
    exact one_ne_zero h
  have hz0 : (zO K L : L) ≠ 0 := by
    intro h
    have : zMap K L X = 0 := h
    exact X_ne_zero (zMap_injective (E := L) (this.trans (map_zero _).symm))
  constructor
  · intro h
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 h
    have h1 := congrArg (fun x : oInf K L ↦ ν (x : L)) hc
    simp only [Subalgebra.coe_mul, Subalgebra.coe_pow, Valuation.map_mul, map_pow, huν, one_pow, mul_one] at h1
    rw [← h1]; exact mul_le_of_le_one_left' (val_oInf hz c)
  · intro h
    have hmem : (w : L) ^ s * (u : L) ^ n / (zO K L : L) ∈ oInf K L := by
      refine intInf_of_val fun v hv ↦ ?_
      have hvX : aX ∈ v.asIdeal := (hv X).2 dvd_rfl
      show v.valuation (AtInf L) (toInf (w : L) ^ s * toInf (u : L) ^ n / toInf (zO K L : L)) ≤ 1
      rw [map_div₀, Valuation.map_mul, map_pow, map_pow]
      refine (div_le_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hz0))).2 ?_
      by_cases hvP : v = placeOfRes ρ hz
      · subst hvP
        exact (mul_le_of_le_one_right' (pow_le_one' huν.le _)).trans h
      · exact (mul_le_of_le_one_left' (pow_le_one' (val_le_one_of_intInf w.2 v hv) _)).trans (val_pow_le hvX (hu0 v hvX hvP) hn)
    refine Ideal.mem_span_singleton'.2 ⟨⟨_, hmem⟩, ?_⟩
    ext
    push_cast
    rw [div_mul_cancel₀ _ hz0]

/-- `z` has positive order at the place. -/
lemma exists_val_zO : ∃ e : ℕ, 1 ≤ e ∧ ν (zO K L : L) = exp (-(e : ℤ)) := by
  obtain ⟨e, he⟩ := exists_val_X (K := K) (F := AtInf L) (placeOfRes ρ hz)
  refine ⟨e, ?_, he⟩
  by_contra h
  have h1 : ν (zO K L : L) < 1 := (val_oInf_lt_one_iff hz _).2 hz
  rw [show ν (zO K L : L) = _ from he, show e = 0 by omega] at h1
  simp at h1

/-- An element with residue `0` that is not of order `1` has order `≥ 2`. -/
lemma val_le_two {w : oInf K L} (hw : ρ w = 0) (h : ν (w : L) ≠ exp (-1)) : ν (w : L) ≤ exp (-2) := by
  have h1 := Seid.le_exp_neg_one ((val_oInf_lt_one_iff hz w).2 hw)
  rcases eq_or_ne (ν (w : L)) 0 with h0 | h0
  · rw [h0]; exact zero_le
  rw [← exp_log h0] at h1 h ⊢
  rw [exp_le_exp] at h1 ⊢
  have : log (ν (w : L)) ≠ -1 := fun h' ↦ h (by rw [h'])
  omega

/-- If `z` has order `≥ 2`, some generator has order `1`. -/
lemma exists_uni {m : ℕ} {w : ℕ → oInf K L} (hw : ∀ l < m, ρ (w l) = 0)
    (hgen : ∀ x : oInf K L, ρ x = 0 → ∃ (c : ℕ → K) (r : oInf K L), x = ∑ l ∈ Finset.range m, c l • w l + zO K L * r)
    (h2 : ν (zO K L : L) ≤ exp (-2)) : ∃ l < m, ν (w l : L) = exp (-1) := by
  by_contra hno
  push Not at hno
  obtain ⟨π, hπ⟩ := (placeOfRes ρ hz).intValuation_exists_uniformizer
  have hπ' : ν (biO π : L) = exp (-1) := ((placeOfRes ρ hz).valuation_of_algebraMap (K := AtInf L) π).trans hπ
  have hπ0 : ρ (biO π) = 0 := (val_oInf_lt_one_iff hz _).1 (by rw [hπ', ← exp_zero, exp_lt_exp]; omega)
  obtain ⟨c, r, h⟩ := hgen _ hπ0
  have hle : ν (biO π : L) ≤ exp (-2) := by
    rw [h]
    push_cast
    refine (Valuation.map_add _ _ _).trans (max_le (Valuation.map_sum_le _ fun l hl ↦ ?_) ?_)
    · rw [Algebra.smul_def, Valuation.map_mul]
      exact (mul_le_of_le_one_left' (val_oInf hz (algebraMap K (oInf K L) (c l)))).trans
        (val_le_two hz (hw l (Finset.mem_range.1 hl)) (hno l (Finset.mem_range.1 hl)))
    · rw [Valuation.map_mul]; exact (mul_le_of_le_one_right' (val_oInf hz r)).trans h2
  rw [hπ', exp_le_exp] at hle
  omega

variable (ρ) in
/-- `u` is `1` at the place and `0` at the others, the `wₗ` generate the functions vanishing at the place, and `idx l` is the least `s` with
`wₗˢ uⁿ ∈ z O_∞`. -/
structure UniData (u : oInf K L) (n m : ℕ) (w : ℕ → oInf K L) (idx : ℕ → ℕ) : Prop where
  one : ρ u = 1
  zero : ∀ v : HeightOneSpectrum BI, aX ∈ v.asIdeal → v ≠ placeOfRes ρ hz → v.valuation (AtInf L) (toInf (u : L)) < 1
  card : Module.finrank K (RBar K L) ≤ n
  mem : ∀ l < m, ρ (w l) = 0
  gen : ∀ x : oInf K L, ρ x = 0 → ∃ (c : ℕ → K) (r : oInf K L), x = ∑ l ∈ Finset.range m, c l • w l + zO K L * r
  idx_spec : ∀ l < m, ∀ s : ℕ, w l ^ s * u ^ n ∈ Ideal.span {zO K L} ↔ idx l ≤ s

variable {hz} {u : oInf K L} {n m : ℕ} {w : ℕ → oInf K L} {idx : ℕ → ℕ} (D : UniData ρ hz u n m w idx)

include D

/-- `z` is a uniformizer when no generator needs more than one factor. -/
theorem uni_z (h : ∀ l < m, idx l ≤ 1) : ν (zO K L : L) = exp (-1) := by
  by_contra hne
  have h2 := val_le_two hz hz hne
  obtain ⟨l, hl, h1⟩ := exists_uni hz D.mem D.gen h2
  have := (pow_mul_pow_mem_iff hz D.one D.zero D.card (w l) 1).1 ((D.idx_spec l hl 1).2 (h l hl))
  rw [pow_one, h1] at this
  have := this.trans h2
  rw [exp_le_exp] at this
  omega

/-- A generator that needs the most factors, at least two, is a uniformizer. -/
theorem uni_max {l₀ : ℕ} (hl₀ : l₀ < m) (h2 : 2 ≤ idx l₀) (hmax : ∀ l < m, idx l ≤ idx l₀) : ν (w l₀ : L) = exp (-1) := by
  obtain ⟨e, he1, he⟩ := exists_val_zO hz
  have hiff := fun l s ↦ pow_mul_pow_mem_iff hz D.one D.zero D.card (w l) s
  have hw1 : ∀ l < m, ν (w l : L) ≤ exp (-1) := fun l hl ↦ Seid.le_exp_neg_one ((val_oInf_lt_one_iff hz _).2 (D.mem l hl))
  have hnot : ∀ l < m, ∀ s < idx l, ν (zO K L : L) < ν (w l : L) ^ s := fun l hl s hs ↦
    not_le.1 fun h ↦ absurd ((D.idx_spec l hl s).1 ((hiff l s).2 h)) (not_le.2 hs)
  have he2 : 2 ≤ e := by
    have := (hnot l₀ hl₀ 1 (by omega)).trans_le ((pow_one _).le.trans (hw1 l₀ hl₀))
    rw [he, exp_lt_exp] at this
    omega
  obtain ⟨l₁, hl₁, h1⟩ := exists_uni hz D.mem D.gen (by rw [he, exp_le_exp]; omega)
  have hidx1 : e ≤ idx l₁ := by
    by_contra hlt
    have := (hiff l₁ (idx l₁)).1 ((D.idx_spec l₁ hl₁ _).2 le_rfl)
    rw [h1, he, ← exp_nsmul, exp_le_exp] at this
    simp at this
    omega
  by_contra hne
  have h3 := hnot l₀ hl₀ (e - 1) (by have := hmax l₁ hl₁; omega)
  have h4 : ν (w l₀ : L) ^ (e - 1) ≤ exp (-2) ^ (e - 1) := pow_le_pow_left' (val_le_two hz (D.mem l₀ hl₀) hne) _
  have h5 := h3.trans_le h4
  rw [he, ← exp_nsmul, exp_lt_exp] at h5
  simp at h5
  omega

end VerifiedRisch.R2
