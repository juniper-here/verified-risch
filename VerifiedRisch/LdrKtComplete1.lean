import VerifiedRisch.NormMono
import VerifiedRisch.LdrKtStepOk
import VerifiedRisch.LdrKtExists

/-!
# The log-derivative test over `K(t)`: pieces of completeness (DESIGN D7)

* `step_sound'`: an answer of the residue step on `Σ yⱼ xⱼ`, with the sum over all inputs;
* `split_sum`: a solution `y*` of the conditions, written in the basis the test uses
  (`y₀` and the `bₗ`), gives `Σ y*ⱼ xⱼ = Σ y₀ⱼ xⱼ + Σₗ zₗ Σ bₗⱼ xⱼ`;
* `tpl_ne_zero`: the factors of a residue step's answer are nonzero.
-/

open Polynomial Differential

namespace VerifiedRisch

variable {α : Type*} {K : Type*} [Field K] [Differential K] [CharZero K]

local notation "φ" => algebraMap K[X] (RatFunc K)
local notation "ι" => algebraMap K (RatFunc K)

omit [Differential K] [CharZero K] in
/-- **The test's basis.** A solution `y*` with `y*₀ = 1` and `y* = Σ zₗ vₗ` splits along
`y₀ = v* / v*₀` and `bₗ = vₗ - (vₗ₀ / v*₀) v*`. -/
lemma split_sum {L : Type*} [Field L] [CharZero L] (N : ℕ) (hN : 0 < N) (xx : ℕ → L)
    (ystar z : ℕ → ℚ) (vstar : List ℚ) (vs : List (List ℚ)) (h0 : ystar 0 = 1)
    (hz : ∀ j < N, ystar j = ∑ l ∈ Finset.range vs.length, z l * (vs.getD l []).getD j 0) :
    ∑ j ∈ Finset.range N, (ystar j : L) * xx j =
      ∑ j ∈ Finset.range N,
        ((((List.range N).map fun j ↦ vstar.getD j 0 / vstar.getD 0 0).getD j 0 : ℚ) : L) * xx j +
      ∑ l ∈ Finset.range vs.length, (z l : L) * ∑ j ∈ Finset.range N,
        ((((vs.map fun v ↦ (List.range N).map fun j ↦
          v.getD j 0 - v.getD 0 0 / vstar.getD 0 0 * vstar.getD j 0).getD l []).getD j 0 : ℚ) : L) *
          xx j := by
  have hq : ∀ j < N, ystar j = ((List.range N).map fun j ↦ vstar.getD j 0 / vstar.getD 0 0).getD j 0 +
      ∑ l ∈ Finset.range vs.length, z l * ((vs.map fun v ↦ (List.range N).map fun j ↦
        v.getD j 0 - v.getD 0 0 / vstar.getD 0 0 * vstar.getD j 0).getD l []).getD j 0 := by
    intro j hj
    rw [getD_range_map' N j _ 0 hj]
    have hb : ∀ l ∈ Finset.range vs.length, z l * ((vs.map fun v ↦ (List.range N).map fun j ↦
        v.getD j 0 - v.getD 0 0 / vstar.getD 0 0 * vstar.getD j 0).getD l []).getD j 0 =
        z l * (vs.getD l []).getD j 0 -
          z l * (vs.getD l []).getD 0 0 * (vstar.getD j 0 / vstar.getD 0 0) := by
      intro l hl
      have hl' := Finset.mem_range.mp hl
      rw [List.getD_eq_getElem (vs.map _) [] (by simpa using hl'), List.getElem_map,
        getD_range_map' N j _ 0 hj, List.getD_eq_getElem vs [] hl']
      ring
    rw [Finset.sum_congr rfl hb, Finset.sum_sub_distrib, ← Finset.sum_mul, ← hz j hj, ← hz 0 hN, h0]
    ring
  rw [Finset.sum_congr rfl fun j hj ↦ by rw [hq j (Finset.mem_range.mp hj)]]
  push_cast
  simp only [add_mul, Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]

variable {P : RischOps α}

omit [CharZero K] in
lemma tpl_ne_zero {O : COps α} (M : CField α K O) (l : List (GPoly α × ℤ))
    (h : ∀ x ∈ l, GPoly.toPoly M x.1 ≠ 0) : ∀ x ∈ tpl M l, x.1 ≠ 0 := fun x hx ↦ by
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
  exact h y hy

/-- **An answer of the residue step**, with the sum over all inputs. -/
theorem step_sound' (RF : RischField K P) (exp : Bool) (η : α) (xs : List (GFrac α))
    (y : List ℚ) (hy : y.length = xs.length) {r : α × ℕ × List (GPoly α × ℤ)}
    (hr : ldrResStep P (ktW P.O exp η)
      (GPoly.divMod P.O (gcombo P.O y (ldrDecomp P.O exp xs).2.1)
        (ldrQ P.O (ldrDecomp P.O exp xs).1)).1 (ldrR P.O (ldrDecomp P.O exp xs).1)
      (fcombo (P.O.nmonomial (ktW P.O exp η)) y xs) = some r) :
    letI := ratFuncOfDeriv (GPoly.toPoly RF.M (ktW P.O exp η))
    r.2.1 ≠ 0 ∧ (∀ x ∈ r.2.2, GPoly.toPoly RF.M x.1 ≠ 0) ∧
      ι (RF.M.sem r.1) = (r.2.1 : RatFunc K) * ∑ j ∈ Finset.range xs.length,
        (y.getD j 0 : RatFunc K) * (xs.map (GFrac.sem RF.M)).getD j 0 -
        logDeriv (zprodPhi (tpl RF.M r.2.2)) := by
  let _ := ratFuncOfDeriv (GPoly.toPoly RF.M (ktW P.O exp η))
  obtain ⟨X, m, ge⟩ := r
  have hD0 := (ldrDecomp_spec RF.M exp xs).1
  have hR0 := (ldrQR_spec RF.M _ hD0).2.1
  obtain ⟨hm, hge, hX⟩ := ldrResStep_sound RF.M (ktW P.O exp η) _ _ _ hr
  refine ⟨hm, hge hR0, ?_⟩
  have hfy : GFrac.sem RF.M (fcombo (P.O.nmonomial (ktW P.O exp η)) y xs) =
      ∑ j ∈ Finset.range xs.length, (y.getD j 0 : RatFunc K) * (xs.map (GFrac.sem RF.M)).getD j 0 :=
    (sem_fcombo (CField.nmonomial RF.M (ktW P.O exp η)) y xs hy.ge).trans
      (Finset.sum_congr rfl fun j _ ↦ by
        rw [← getD_map_sem (CField.nmonomial RF.M (ktW P.O exp η))]; rfl)
  rw [hX, hfy]
  rfl

end VerifiedRisch
