import VerifiedRisch.CurveClosure
import VerifiedRisch.R2Away
import VerifiedRisch.R2BoundInf
import VerifiedRisch.R2RedInf

/-!
# The units away from `e` are finitely generated

`exists_unit_gens`: on a curve over `K(t)`, modulo the elements algebraic over `K`. Such a unit is given by its valuations at the places over `e` and at
infinity, finitely many integers: with all of them zero it is integral over `K[t]` and at infinity.
-/

open Polynomial Differential IsDedekindDomain WithZero

set_option linter.unusedSectionVars false

namespace VerifiedRisch.R2

/-- A subgroup with a map to a finite power of `ℤ` is finitely generated modulo the kernel. -/
lemma exists_gens_mod_ker {G ι : Type*} [CommGroup G] [Finite ι] (φ : Additive G →+ (ι → ℤ)) (U : Subgroup G) :
    ∃ (r : ℕ) (g : ℕ → G), (∀ i, g i ∈ U) ∧ ∀ u ∈ U, ∃ m : ℕ → ℤ, φ (Additive.ofMul (u / ∏ i ∈ Finset.range r, g i ^ m i)) = 0 := by
  classical
  obtain ⟨s, hs⟩ : (AddSubgroup.toIntSubmodule ((Subgroup.toAddSubgroup U).map φ)).FG := IsNoetherian.noetherian _
  have hlift : ∀ x ∈ s, ∃ g ∈ U, φ (Additive.ofMul g) = x := fun x hx ↦ by
    have : x ∈ AddSubgroup.toIntSubmodule ((Subgroup.toAddSubgroup U).map φ) := hs ▸ Submodule.subset_span hx
    obtain ⟨g, hg, rfl⟩ := this
    exact ⟨g.toMul, hg, rfl⟩
  choose! g hg hφ using hlift
  let l := s.toList
  refine ⟨l.length, fun i ↦ if h : i < l.length then g l[i] else 1, fun i ↦ ?_, fun u hu ↦ ?_⟩
  · dsimp only
    split_ifs with h
    · exact hg _ (Finset.mem_toList.1 (List.getElem_mem h))
    · exact U.one_mem
  · have h1 : φ (Additive.ofMul u) ∈ Submodule.span ℤ (s : Set (ι → ℤ)) := by
      rw [hs]; exact ⟨Additive.ofMul u, hu, rfl⟩
    have h2 : (s : Set (ι → ℤ)) = Set.range fun i : Fin l.length ↦ l[i] := by
      ext x
      rw [Finset.mem_coe, ← Finset.mem_toList, List.mem_iff_getElem]
      exact ⟨fun ⟨i, hi, h⟩ ↦ ⟨⟨i, hi⟩, h⟩, fun ⟨i, h⟩ ↦ ⟨i, i.2, h⟩⟩
    rw [h2, Submodule.mem_span_range_iff_exists_fun] at h1
    obtain ⟨c, hc⟩ := h1
    refine ⟨fun i ↦ if h : i < l.length then c ⟨i, h⟩ else 0, ?_⟩
    rw [ofMul_div, map_sub, ofMul_prod, map_sum, ← hc, Finset.sum_range, sub_eq_zero]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [ofMul_zpow, map_zsmul]
    simp only [i.2, dite_eq_left]
    rw [hφ _ (Finset.mem_toList.1 (List.getElem_mem i.2))]
    rfl

section Val

variable {R E : Type*} [CommRing R] [IsDedekindDomain R] [Field E] [Algebra R E] [IsFractionRing R E]

/-- The valuation at `v` as a map to `ℤ`. -/
noncomputable def logVal (v : HeightOneSpectrum R) : Additive Eˣ →+ ℤ where
  toFun u := log (v.valuation E (u.toMul : E))
  map_zero' := by simp
  map_add' a b := by
    rw [toMul_add, Units.val_mul, Valuation.map_mul, log_mul ((Valuation.ne_zero_iff _).2 (Units.ne_zero _)) ((Valuation.ne_zero_iff _).2 (Units.ne_zero _))]

lemma val_eq_one_of_logVal {v : HeightOneSpectrum R} {u : Eˣ} (h : logVal v (Additive.ofMul u) = 0) : v.valuation E (u : E) = 1 := by
  have h : log (v.valuation E (u : E)) = 0 := h
  have h0 : v.valuation E (u : E) ≠ 0 := (Valuation.ne_zero_iff _).2 u.ne_zero
  rw [← exp_log h0, h, exp_zero]

end Val

lemma finite_places {R : Type*} [CommRing R] [IsDedekindDomain R] {x : R} (hx : x ≠ 0) : {v : HeightOneSpectrum R | x ∈ v.asIdeal}.Finite :=
  (Ideal.finite_factors (I := Ideal.span {x}) (by simpa using hx)).subset fun v hv ↦ by simpa [Ideal.dvd_span_singleton] using hv

/-- **The units away from `e`** in a group `S` are finitely generated modulo the elements algebraic over `K`. -/
theorem exists_unit_gens {K : Type*} [Field K] [CharZero K] {L : Type*} [Field L] [Algebra K[X] L] [FaithfulSMul K[X] L] [Algebra K L]
    [IsScalarTower K K[X] L] (F : Type*) [Field F] [Algebra K[X] F] [IsFractionRing K[X] F] [Algebra F L] [IsScalarTower K[X] F L] [FiniteDimensional F L]
    {e : K[X]} (he : e ≠ 0) (S : Subgroup Lˣ) : ∃ (r : ℕ) (g : ℕ → Lˣ), (∀ i, g i ∈ S) ∧
    ∀ u ∈ S, AwayUnit (algebraMap K[X] L) e (u : L) → ∃ m : ℕ → ℤ, IsIntegral K ((u : L) / ∏ i ∈ Finset.range r, (g i : L) ^ m i) := by
  classical
  let _ : Differential K := ⟨0⟩
  let _ : Differential L := ⟨0⟩
  have : CharZero F := charZero_of_injective_algebraMap (R := K[X]) (IsFractionRing.injective _ _)
  have : NzUnit K L := nzUnit_field
  obtain ⟨iD, iF, iFr⟩ := intClosure_insts (K := K) (L := L) F
  obtain ⟨jD, jFr, jF⟩ := atInf_inst (K := K) (F := F) (E := L)
  have hinj : Function.Injective (algebraMap K[X] (integralClosure K[X] L)) := fun p q h ↦
    FaithfulSMul.algebraMap_injective K[X] L (congrArg (algebraMap (integralClosure K[X] L) L) h)
  have hinj' : Function.Injective (algebraMap K[X] (integralClosure K[X] (AtInf L))) := fun p q h ↦
    zMap_injective (E := L) (congrArg (algebraMap (integralClosure K[X] (AtInf L)) (AtInf L)) h)
  let S₁ := {v : HeightOneSpectrum (integralClosure K[X] L) | algebraMap K[X] _ e ∈ v.asIdeal}
  let S₂ := {v : HeightOneSpectrum (integralClosure K[X] (AtInf L)) | algebraMap K[X] _ X ∈ v.asIdeal}
  have h1 : Finite S₁ := (finite_places ((map_ne_zero_iff _ hinj).2 he)).to_subtype
  have h2 : Finite S₂ := (finite_places ((map_ne_zero_iff _ hinj').2 X_ne_zero)).to_subtype
  let φ : Additive Lˣ →+ (S₁ ⊕ S₂ → ℤ) := AddMonoidHom.pi (Sum.elim (fun v ↦ logVal (E := L) v.1) fun v ↦ logVal (E := AtInf L) v.1)
  let U : Subgroup Lˣ :=
    { carrier := {u | AwayUnit (algebraMap K[X] L) e (u : L)}
      one_mem' := by
        have h : AwayInt (algebraMap K[X] L) e (1 : L) := by simpa using awayInt_base (algebraMap K[X] L) e 1
        exact ⟨by simp, by simpa using h, by simpa using h⟩
      mul_mem' := fun {a b} ha hb ↦ ⟨(a * b).ne_zero, by simpa using awayInt_mul _ _ ha.2.1 hb.2.1, by
        rw [Units.val_mul, mul_inv]; exact awayInt_mul _ _ ha.2.2 hb.2.2⟩
      inv_mem' := fun {a} ha ↦ ⟨(a⁻¹).ne_zero, by simpa using ha.2.2, by simpa using ha.2.1⟩ }
  have hker : ∀ u ∈ U, φ (Additive.ofMul u) = 0 → IsIntegral K (u : L) := fun u hu h0 ↦ by
    refine isIntegral_of_intInf F ?_ (intInf_of_val fun v hv ↦ ?_)
    · obtain ⟨N, hN⟩ := awayInt_of_val (x := (u : L)) (one_ne_zero (α := K[X])) fun v _ ↦ by
        by_cases hv : algebraMap K[X] _ e ∈ v.asIdeal
        · exact (val_eq_one_of_logVal (congrFun h0 (Sum.inl ⟨v, hv⟩))).le
        · exact hu.2.1.val_le_one v hv
      show (algebraMap K[X] L).IsIntegralElem _
      simpa using hN
    · exact (val_eq_one_of_logVal (E := AtInf L) (congrFun h0 (Sum.inr ⟨v, (hv X).2 dvd_rfl⟩))).le
  obtain ⟨r, g, hg, h⟩ := exists_gens_mod_ker φ (S ⊓ U)
  refine ⟨r, g, fun i ↦ (hg i).1, fun u hS hu ↦ ?_⟩
  obtain ⟨m, hm⟩ := h u ⟨hS, hu⟩
  exact ⟨m, by simpa using hker _ (U.div_mem hu (U.prod_mem fun i _ ↦ U.zpow_mem (hg i).2 (m i))) hm⟩

end VerifiedRisch.R2
