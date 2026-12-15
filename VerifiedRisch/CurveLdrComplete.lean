import VerifiedRisch.CurveLdrSem

/-!
# The log-derivative test on the curve: completeness of the coefficients

`ldrData_complete`: if `ldrData` finds nothing, no relation `n f = v′/v + Σ cᵢ wᵢ` exists (for
elementary-constant `wᵢ`). A relation makes `f` elementary-constant, so every witness exists; and
`h = f − Σ (cᵢ/n) wᵢ` is `1/n` times a log derivative, so it equals its rational part
(`ratRep_eq` over `K̄`), which puts `(1, c₁/n, …)` in the rational null space.
-/

open Polynomial CPoly Differential

set_option linter.unusedSectionVars false

namespace VerifiedRisch

namespace CurveBar

open Nf

variable {f : CPoly ℚ} [Fact (Irreducible (toPoly f))] {C0 : Curves.CurveProb (NFC.NF f)}
  [Fact (Irreducible (FX f C0))] [Fact (FX f C0).Monic]

attribute [local instance] ψAlg

lemma getD_map_ratCast {L : Type*} [Field L] [CharZero L] (cs : List ℚ) (i : ℕ) :
    (cs.map fun c : ℚ ↦ (c : L)).getD i 0 = (cs.getD i 0 : L) := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getD_eq_getElem?_getD]
  cases cs[i]? <;> simp

/-- The relation, written with sums. -/
lemma combo_ws (cs : List ℚ) (ws : List (GPoly (GFrac (NFK.NF f)))) :
    combo (cs.map fun c : ℚ ↦ (c : LC f C0)) (ws.map (ML f C0).sem) =
      ∑ i ∈ Finset.range ws.length, (cs.getD i 0 : LC f C0) * (ML f C0).sem (ws.getD i (OL f C0).zero) := by
  rw [combo_eq_sum, List.length_map]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [getD_map_ratCast, getD_map_sem (ML f C0)]

/-- **If `ldrData` finds nothing, there is no relation.** -/
theorem ldrData_complete (hS : C0.shapeOK = true) (habs : AbsIrr f C0)
    (fc : GPoly (GFrac (NFK.NF f))) (ws : List (GPoly (GFrac (NFK.NF f))))
    (hd : ldrData hS habs fc ws = none) (hW : ∀ w ∈ ws, IsEC (LC f C0) ((ML f C0).sem w))
    (n : ℤ) (cs : List ℚ) (y : LC f C0) :
    ¬ IsLogDerivRel ((ML f C0).sem fc) (ws.map (ML f C0).sem) n cs y := by
  intro hr
  have : Fact (Irreducible (FbarX f C0)) := ⟨fbarX_irreducible hS habs⟩
  have : Fact (FbarX f C0).Monic := ⟨fbarX_monic hS⟩
  have hW' : ∀ w ∈ ws.map (ML f C0).sem, IsEC (LC f C0) w := by simpa using hW
  obtain ⟨Vf, hwf⟩ := witOf_isSome hS habs fc (isEC_of_rel hW' hr)
  obtain ⟨Vws, hws⟩ := seqOpt_isSome (l := ws.map (witOf hS habs)) fun x hx ↦ by
    obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hx
    exact witOf_isSome hS habs w (hW w hw)
  simp only [ldrData, hwf, hws] at hd
  set row := ldrRow C0 fc (ratPartCode f C0 Vf) ws (Vws.map (ratPartCode f C0))
  rcases hfind : (curveRatNull C0 (ws.length + 1) [row]).find? (fun v ↦ decide (v.getD 0 0 ≠ 0))
    with _ | v
  swap
  · rw [hfind] at hd; simp at hd
  obtain ⟨hl, -⟩ := seqOpt_wit _ ws Vws hws
  obtain ⟨hn, -, hy0, hrel⟩ := hr
  rw [combo_ws] at hrel
  set k := ws.length
  set F := (ML f C0).sem fc
  set PF := (ML f C0).sem (ratPartCode f C0 Vf)
  set W : ℕ → LC f C0 := fun i ↦ (ML f C0).sem (ws.getD i (OL f C0).zero)
  set P : ℕ → LC f C0 := fun i ↦ (ML f C0).sem ((Vws.map (ratPartCode f C0)).getD i (OL f C0).zero)
  set c : ℕ → ℚ := fun i ↦ cs.getD i 0 / n
  have hn' : (n : LC f C0) ≠ 0 := by exact_mod_cast hn
  have e := ratRep_combo F PF W P k c (witOf_ratRep hS habs fc hwf)
    (fun i hi ↦ wit_entry hS habs ws Vws hws i hi)
  set h := F - ∑ i ∈ Finset.range k, (c i : LC f C0) * W i
  have hrel' : (n : LC f C0) * F =
      logDeriv y + ∑ i ∈ Finset.range k, (cs.getD i 0 : LC f C0) * W i := hrel
  have hnh : (n : LC f C0) * h = logDeriv y := by
    have : (n : LC f C0) * h = (n : LC f C0) * F - ∑ i ∈ Finset.range k, (cs.getD i 0 : LC f C0) * W i := by
      rw [mul_sub, Finset.mul_sum, sub_right_inj]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← mul_assoc, Rat.cast_div, Rat.cast_intCast, mul_div_cancel₀ _ hn']
    rw [this, hrel', add_sub_cancel_right]
  -- the image in `Ebar` is `1/|n|` times a log derivative
  obtain ⟨V, hV0, hm⟩ : ∃ V : Ebar f C0, V ≠ 0 ∧
      ((n.natAbs : ℕ) : Ebar f C0) * algebraMap (LC f C0) (Ebar f C0) h = logDeriv V := by
    have hψ : (n : Ebar f C0) * algebraMap (LC f C0) (Ebar f C0) h =
        logDeriv (algebraMap (LC f C0) (Ebar f C0) y) := by
      rw [logDeriv_algebraMap, ← hnh, map_mul, map_intCast]
    have hy' : algebraMap (LC f C0) (Ebar f C0) y ≠ 0 := (_root_.map_ne_zero _).2 hy0
    rcases Int.natAbs_eq n with hn1 | hn1
    · have h1 : ((n.natAbs : ℕ) : ℤ) = n := by omega
      refine ⟨_, hy', ?_⟩
      rw [← Int.cast_natCast, h1, hψ]
    · have h1 : ((n.natAbs : ℕ) : ℤ) = -n := by omega
      refine ⟨_, inv_ne_zero hy', ?_⟩
      rw [logDeriv_inv', ← hψ, ← Int.cast_natCast, h1, Int.cast_neg, neg_mul]
  have heq := ratRep_eq (curveBar hS habs) (kbar_deriv f) (xb_deriv f C0) (ebar_hconst f C0)
    (fun z ↦ ebar_gen z) e n.natAbs (Int.natAbs_ne_zero.2 hn) V hV0 hm
  have hEq : h = PF - ∑ i ∈ Finset.range k, (c i : LC f C0) * P i :=
    (algebraMap (LC f C0) (Ebar f C0)).injective heq
  -- so `(1, c₁, …)` is in the rational null space
  set x : ℕ → ℚ := fun j ↦ if j = 0 then 1 else c (j - 1)
  have hx : ratApp (k + 1) (row.map (ML f C0).sem) x = 0 := by
    rw [ratApp_ldrRow _ _ _ _ (by simp [hl, k])]
    simp only [x, ite_true, Rat.cast_one, one_mul, Nat.add_one_ne_zero, ite_false,
      Nat.add_sub_cancel]
    have : ∑ i ∈ Finset.range k, (c i : LC f C0) * (W i - P i) = F - PF := by
      simp only [mul_sub, Finset.sum_sub_distrib]
      linear_combination -hEq
    rw [this, sub_self]
  obtain ⟨z, hz⟩ := (curveRatNull_spec (C0 := C0) (k + 1) [row]).2 x (by simpa using hx)
  have h0 := hz 0 (Nat.succ_pos _)
  simp only [x, ite_true] at h0
  have hzero : ∀ l ∈ Finset.range (curveRatNull C0 (k + 1) [row]).length,
      z l * (((curveRatNull C0 (k + 1) [row]).getD l []).getD 0 0) = 0 := fun l hl ↦ by
    have hm : (curveRatNull C0 (k + 1) [row]).getD l [] ∈ curveRatNull C0 (k + 1) [row] := by
      rw [List.getD_eq_getElem _ _ (Finset.mem_range.1 hl)]; exact List.getElem_mem _
    have := List.find?_eq_none.1 hfind _ hm
    simp only [decide_eq_true_eq, not_not] at this
    rw [this, mul_zero]
  rw [Finset.sum_eq_zero hzero] at h0
  exact one_ne_zero h0

end CurveBar

end VerifiedRisch
