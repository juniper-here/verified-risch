import VerifiedRisch.ElemGerm
import VerifiedRisch.ParamSeries
import Mathlib.Analysis.Complex.Polynomial.Basic
import VerifiedRisch.TowerSupply

/-!
# The field of elementary germs

The elementary germs at `b` are a differential field `EGerm b`, with `ℂ` as its constants. So the series in a parameter over them are a case of
`Ser.liouvilleForm_coeff`: a series over a germ with no elementary antiderivative has none either (`not_hasElementaryIntegral_series`).
-/

open Polynomial Differential RTB.Germ
open scoped PowerSeries LaurentSeries
open Curves (LiouvilleFormE liouvilleFormE_deriv)

namespace VerifiedRisch

variable {b : ℂ}

/-- The field of the elementary germs at `b`. -/
def elemField (b : ℂ) : IntermediateField ℂ (Mer b) where
  carrier := {g | ElemGerm b g}
  mul_mem' := .mul
  add_mem' := .add
  algebraMap_mem' := .cst
  inv_mem' _ h := .inv h

lemma mem_elemField {g : Mer b} : g ∈ elemField b ↔ ElemGerm b g := Iff.rfl

/-- **The derivative of an elementary germ is elementary.** -/
theorem ElemGerm.deriv {g : Mer b} (h : ElemGerm b g) : ElemGerm b g′ := by
  have zero : (0 : Mer b) ∈ elemField b := zero_mem _
  induction h with
  | cst c => rw [Mer.deriv_algebraMap]; exact zero
  | x => rw [show Mer.mk id analyticAt_id.meromorphicAt = germX b from rfl, germX_deriv]; exact one_mem (elemField b)
  | add _ _ iha ihb => rw [map_add]; exact iha.add ihb
  | mul ha hb iha ihb => rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]; exact (ha.mul ihb).add (hb.mul iha)
  | @inv a ha iha =>
    rw [Derivation.leibniz_inv, smul_eq_mul]
    exact mul_mem (neg_mem (pow_mem (mem_elemField.2 ha.inv) 2)) (mem_elemField.2 iha)
  | exp hu h0 hd ih => rw [hd]; exact ih.mul (hu.exp h0 hd)
  | log hu _ hd ih => rw [hd, Differential.logDeriv, div_eq_mul_inv]; exact ih.mul hu.inv
  | @alg p g h0 hp hr ih =>
    have hg := ElemGerm.alg h0 hp hr
    -- the elementary germs with an elementary derivative
    let S : Subfield (Mer b) :=
      { carrier := {g | ElemGerm b g ∧ ElemGerm b g′}
        mul_mem' := fun ⟨h1, h2⟩ ⟨h3, h4⟩ ↦ ⟨h1.mul h3, by rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]; exact (h1.mul h4).add (h3.mul h2)⟩
        one_mem' := ⟨one_mem (elemField b), by rw [Derivation.map_one_eq_zero]; exact zero⟩
        add_mem' := fun ⟨h1, h2⟩ ⟨h3, h4⟩ ↦ ⟨h1.add h3, by rw [map_add]; exact h2.add h4⟩
        zero_mem' := ⟨zero, by rw [map_zero]; exact zero⟩
        neg_mem' := fun ⟨h1, h2⟩ ↦ ⟨neg_mem (mem_elemField.2 h1), by rw [map_neg]; exact neg_mem (mem_elemField.2 h2)⟩
        inv_mem' := fun _ ⟨h1, h2⟩ ↦ ⟨h1.inv, by
          rw [Derivation.leibniz_inv, smul_eq_mul]
          exact mul_mem (neg_mem (pow_mem (mem_elemField.2 h1.inv) 2)) (mem_elemField.2 h2)⟩ }
    obtain ⟨q, rfl⟩ := (mem_lifts _).1 ((lifts_iff_coeff_lifts (f := algebraMap S (Mer b)) p).2 fun i ↦ ⟨⟨_, hp i, ih i⟩, rfl⟩)
    have hi : IsIntegral S g := IsAlgebraic.isIntegral ⟨q, fun h ↦ h0 (by rw [h, Polynomial.map_zero]), by rwa [aeval_def, ← eval_map]⟩
    set m := minpoly S g with hm
    have h1 := deriv_aeval_eq g (m.map (algebraMap S (Mer b)))
    have h2 : aeval g (derivative m) ≠ 0 := (minpoly.irreducible hi).separable.aeval_derivative_ne_zero (minpoly.aeval S g)
    rw [aeval_map_algebraMap, hm, minpoly.aeval, map_zero, ← hm, derivative_map, aeval_map_algebraMap] at h1
    have ev (r : (Mer b)[X]) (hr : ∀ i, r.coeff i ∈ elemField b) : aeval g r ∈ elemField b := by
      rw [aeval_eq_sum_range]
      exact sum_mem fun i _ ↦ mul_mem (hr i) (pow_mem (mem_elemField.2 hg) i)
    have h3 : g′ = -(aeval g (mapCoeffs (m.map (algebraMap S (Mer b))))) * (aeval g (derivative m))⁻¹ := by
      rw [eq_mul_inv_iff_mul_eq₀ h2]; linear_combination -h1
    rw [h3]
    refine mul_mem (neg_mem (ev _ fun i ↦ ?_)) (inv_mem ?_)
    · rw [coeff_mapCoeffs, coeff_map]; exact (m.coeff i).2.2
    · rw [← aeval_map_algebraMap (Mer b)]
      exact ev _ fun i ↦ by rw [coeff_map]; exact ((derivative m).coeff i).2.1

/-- The elementary germs at `b`, as a differential field. -/
abbrev EGerm (b : ℂ) : Type := elemField b

noncomputable instance : Differential (EGerm b) := 
  differentialOfDerivClosed (M := elemField b) fun _ h ↦ ElemGerm.deriv h

theorem EGerm.coe_deriv (g : EGerm b) : ((g′ : EGerm b) : Mer b) = (g : Mer b)′ := rfl

/-- The constants of the elementary germs. -/
noncomputable def EGerm.cst (b : ℂ) : ℂ →+* EGerm b := (algebraMap ℂ (Mer b)).codRestrict (elemField b) .cst

theorem EGerm.deriv_eq_zero {a : EGerm b} : a′ = 0 ↔ a ∈ (EGerm.cst b).range := by
  constructor
  · intro h
    obtain ⟨c, hc⟩ := Mer.const_of_deriv_eq_zero (a : Mer b) (by rw [← EGerm.coe_deriv, h]; rfl)
    exact ⟨c, Subtype.ext hc⟩
  · rintro ⟨c, rfl⟩
    exact Subtype.ext (Mer.deriv_algebraMap c)

/-- A Liouville form over the elementary germs is one of germs. -/
theorem EGerm.logForm {g : EGerm b} : LiouvilleFormE g → LogForm b (g : Mer b)
  | ⟨v, L, hL, e⟩ => by
    subst e
    induction L with
    | nil => rw [List.map_nil, List.sum_nil, add_zero]; exact ElemGerm.logForm v.2
    | cons p L ih =>
      obtain ⟨w, M, hw, hM, e⟩ := ih fun q hq ↦ hL q (List.mem_cons_of_mem _ hq)
      obtain ⟨c, hc⟩ := EGerm.deriv_eq_zero.1 (hL p List.mem_cons_self).1
      refine ⟨w, (c, (p.2 : Mer b)) :: M, hw, fun q hq ↦ ?_, ?_⟩
      · rcases List.mem_cons.1 hq with rfl | hq
        exacts [⟨p.2.2, fun h ↦ (hL p List.mem_cons_self).2 (Subtype.ext h)⟩, hM q hq]
      · rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, add_left_comm, add_left_comm w′, ← e, ← hc]; rfl

/-- **Not elementary at the sample, not elementary with symbolic parameters**: a series in a parameter over the elementary germs at `b` has no elementary
integral, over any extension and with any constants, when its constant coefficient has no elementary antiderivative near `b`. -/
theorem not_hasElementaryIntegral_series {F : (EGerm b)⟦X⟧} (h : ¬ LogForm b (PowerSeries.constantCoeff F : EGerm b)) :
    ¬ HasElementaryIntegral (HahnSeries.ofPowerSeries ℤ (EGerm b) F) := fun hF ↦ h (by
  have := EGerm.logForm (Ser.liouvilleForm_coeff (EGerm.cst b) (fun _ ↦ EGerm.deriv_eq_zero) hF)
  rwa [LaurentSeries.coeff_ofPS, ite_eq_left le_rfl, Int.toNat_zero, PowerSeries.coeff_zero_eq_constantCoeff_apply] at this)

end VerifiedRisch
