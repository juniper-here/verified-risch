import VerifiedRisch.LdrKtStepOk
import VerifiedRisch.LdrPreSpan

/-!
# The pre-step over `K(t)` (DESIGN D7)

`ldrKt_pre`: when every rational combination of the inputs is `G′ + Σ cⱼ vⱼ′ / vⱼ` (constant
`cⱼ`), the pre-step on the solutions of the pole conditions answers; its vectors solve the
conditions and have rational residues, and every solution with rational residues is one of their
combinations.
-/

open Polynomial Differential

namespace VerifiedRisch

variable {α : Type*} {K : Type*} [Field K] [Differential K] [CharZero K]

local notation "φ" => algebraMap K[X] (RatFunc K)

omit [Differential K] in
lemma ratApp_sum (N : ℕ) (ρ : List K) (k : ℕ) (z : ℕ → ℚ) (u : ℕ → ℕ → ℚ) :
    ratApp N ρ (fun j ↦ ∑ l ∈ Finset.range k, z l * u l j) =
      ∑ l ∈ Finset.range k, (z l : K) * ratApp N ρ (u l) := by
  unfold ratApp
  simp only [Rat.cast_sum, Rat.cast_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

lemma cutN_getD (N : ℕ) (v : List ℚ) {j : ℕ} (hj : j < N) : (cutN N v).getD j 0 = v.getD j 0 := by
  rw [cutN, List.getD_eq_getElem _ _ (by simpa using hj)]; simp

lemma cutN_length (N : ℕ) (v : List ℚ) : (cutN N v).length = N := by simp [cutN]

variable {P : RischOps α}

/-- **The pre-step over `K(t)`.** -/
theorem ldrKt_pre (RF : RischField K P) (exp : Bool) (η : α)
    (hconst : letI := ratFuncOfDeriv (GPoly.toPoly RF.M (ktW P.O exp η))
      ∀ a : RatFunc K, a′ = 0 → a ∈ Set.range (algebraMap K (RatFunc K)))
    (xs : List (GFrac α))
    (hSE : letI := ratFuncOfDeriv (GPoly.toPoly RF.M (ktW P.O exp η))
      ∀ y : ℕ → ℚ, IsEC (RatFunc K) (∑ j ∈ Finset.range xs.length,
        (y j : RatFunc K) * (xs.map (GFrac.sem RF.M)).getD j 0)) :
    ∃ vs, ldrPre P P.cRoots (ktW P.O exp η) xs.length (ldrDecomp P.O exp xs).2.1
        (ldrQ P.O (ldrDecomp P.O exp xs).1) (ldrR P.O (ldrDecomp P.O exp xs).1)
        (P.ratNull xs.length (ldrRows P.O xs.length (ldrQ P.O (ldrDecomp P.O exp xs).1)
          (ldrDecomp P.O exp xs).2.1 (ldrDecomp P.O exp xs).2.2.1 (ldrDecomp P.O exp xs).2.2.2)) =
        some vs ∧
      (∀ v ∈ vs, v.length = xs.length ∧
        ∀ ρ ∈ (ldrRows P.O xs.length (ldrQ P.O (ldrDecomp P.O exp xs).1)
          (ldrDecomp P.O exp xs).2.1 (ldrDecomp P.O exp xs).2.2.1
          (ldrDecomp P.O exp xs).2.2.2).map (List.map RF.M.sem),
        ratApp xs.length ρ (fun j ↦ v.getD j 0) = 0) ∧
      (∀ v ∈ vs, RatRes (GPoly.toPoly RF.M (ktW P.O exp η))
        (GPoly.toPoly RF.M (ldrR P.O (ldrDecomp P.O exp xs).1))
        (∑ j ∈ Finset.range xs.length,
          (v.getD j 0 : RatFunc K) * (xs.map (GFrac.sem RF.M)).getD j 0)) ∧
      ∀ x : ℕ → ℚ, (∀ ρ ∈ (ldrRows P.O xs.length (ldrQ P.O (ldrDecomp P.O exp xs).1)
          (ldrDecomp P.O exp xs).2.1 (ldrDecomp P.O exp xs).2.2.1
          (ldrDecomp P.O exp xs).2.2.2).map (List.map RF.M.sem), ratApp xs.length ρ x = 0) →
        RatRes (GPoly.toPoly RF.M (ktW P.O exp η))
          (GPoly.toPoly RF.M (ldrR P.O (ldrDecomp P.O exp xs).1))
          (∑ j ∈ Finset.range xs.length, (x j : RatFunc K) * (xs.map (GFrac.sem RF.M)).getD j 0) →
        ∃ z : ℕ → ℚ, ∀ j < xs.length,
          x j = ∑ m ∈ Finset.range vs.length, z m * (vs.getD m []).getD j 0 := by
  let _ := ratFuncOfDeriv (GPoly.toPoly RF.M (ktW P.O exp η))
  set N := xs.length with hN
  set d := ldrDecomp P.O exp xs with hd
  set rows := ldrRows P.O N (ldrQ P.O d.1) d.2.1 d.2.2.1 d.2.2.2 with hrows
  set vs0 := P.ratNull N rows with hvs0
  obtain ⟨hrowsV0, hcomp0⟩ := RF.ratNull_spec N rows
  have hcutrows : ∀ v : List ℚ, (∀ ρ ∈ rows.map (List.map RF.M.sem),
      ratApp N ρ (fun j ↦ v.getD j 0) = 0) →
      ∀ ρ ∈ rows.map (List.map RF.M.sem), ratApp N ρ (fun j ↦ (cutN N v).getD j 0) = 0 :=
    fun v hv ρ hρ ↦ (ratApp_congr N ρ fun j hj ↦ cutN_getD N v hj).trans (hv ρ hρ)
  have hrows0 := hcutrows [] fun ρ _ ↦ by simp [ratApp]
  obtain ⟨hR0, hsq, hnorm, -, -⟩ :=
    combo_facts RF exp η hconst xs (cutN N []) (cutN_length N []) hrows0
  have hPH : PreHyp RF P.cRoots (ktW P.O exp η) N d.2.1 (ldrQ P.O d.1) (ldrR P.O d.1) vs0
      (fun j ↦ (xs.map (GFrac.sem RF.M)).getD j 0) := by
    refine ⟨hR0, hsq, hnorm, fun v hv ↦ ?_, fun v hv ↦ ?_, fun k hk0 hkc c hc hev ↦
      (RF.cRoots_spec k hkc hk0).2 c hc hev⟩
    · obtain ⟨-, -, -, -, c, hc⟩ := combo_facts RF exp η hconst xs (cutN N v) (cutN_length N v)
        (hcutrows v (hrowsV0 v hv))
      refine ⟨c, ?_⟩
      rw [← hc, ← sum_eq_fcombo RF exp η xs (cutN N v) (cutN_length N v)]
      exact Finset.sum_congr rfl fun j hj ↦ by rw [cutN_getD N v (Finset.mem_range.mp hj)]
    · unfold preRes
      have h1 := hcutrows v (hrowsV0 v hv)
      have h2 := hSE fun j ↦ (cutN N v).getD j 0
      have h3 := cst_of_isEC_combo RF exp η hconst xs (cutN N v) (cutN_length N v) h1 h2
      intro p hp hpR
      obtain ⟨c, hc, hpc⟩ := h3 p hp hpR
      refine ⟨c, hc, ?_⟩
      rw [hd]
      exact hpc
  obtain ⟨vs, hpre⟩ := ldrPre_some RF P.cRoots (ktW P.O exp η) N d.2.1 (ldrQ P.O d.1)
    (ldrR P.O d.1) vs0 hPH.hR0 hPH.hcst
  refine ⟨vs, hpre, fun v hv ↦ ?_, fun v hv ↦ ldrPre_ratRes RF hPH hpre v hv,
    fun x hx hres ↦ ?_⟩
  · obtain ⟨hlen, z, hz⟩ := ldrPre_out P.cRoots (ktW P.O exp η) N d.2.1 (ldrQ P.O d.1) (ldrR P.O d.1) vs0 vs hpre v hv
    refine ⟨hlen, fun ρ hρ ↦ ?_⟩
    rw [ratApp_congr N ρ hz, ratApp_sum]
    exact Finset.sum_eq_zero fun l hl ↦ by
      rw [hrowsV0 _ (getD_mem_of_lt _ _ (Finset.mem_range.mp hl)) ρ hρ, mul_zero]
  · obtain ⟨ζ, hζ⟩ := hcomp0 x hx
    exact ldrPre_span RF hPH hpre x ζ hζ hres

end VerifiedRisch
