import VerifiedRisch.R2AlgConst
import RischTragerBronstein.Mixed.CurveLiouvilleForm

/-!
# Liouville forms, and maps that split the constants

`LiouvilleFormE f` (from RischTragerBronstein): `f = v′ + Σ cᵢ uᵢ′/uᵢ` in the field of `f` itself. An elementary integral only gives such
a form over an extension by algebraic constants. `exists_liouvilleForm_map`: a homomorphism `σ` into another differential field under which the polynomials of these constants split carries the
form over.
-/

open Polynomial Differential IntermediateField
open Curves (LiouvilleFormE liouvilleFormE_deriv)

namespace VerifiedRisch

universe u

section

variable {F : Type u} [Field F] [Differential F] {K : Type*} [Field K] [Differential K]

lemma _root_.Curves.LiouvilleFormE.log {c u : F} (hc : c′ = 0) (hu : u ≠ 0) : LiouvilleFormE (c * logDeriv u) :=
  ⟨0, [(c, u)], by simp [hc, hu], by simp⟩

lemma _root_.Curves.LiouvilleFormE.add {f g : F} : LiouvilleFormE f → LiouvilleFormE g → LiouvilleFormE (f + g)
  | ⟨v, L, h, e⟩, ⟨w, M, h', e'⟩ => ⟨v + w, L ++ M, fun p hp ↦ (List.mem_append.1 hp).elim (h p) (h' p), by
      rw [e, e', List.map_append, List.sum_append, map_add]; ring⟩

lemma _root_.Curves.LiouvilleFormE.zero : LiouvilleFormE (0 : F) := by simpa using liouvilleFormE_deriv (0 : F)

lemma _root_.Curves.LiouvilleFormE.sum {f : F × F → F} : ∀ L : List (F × F), (∀ p ∈ L, LiouvilleFormE (f p)) → LiouvilleFormE (L.map f).sum
  | [], _ => .zero
  | p :: L, h => by
    rw [List.map_cons, List.sum_cons]
    exact (h p List.mem_cons_self).add (sum L fun q hq ↦ h q (List.mem_cons_of_mem _ hq))

/-- A form whose terms come from a smaller field is one there. -/
lemma _root_.Curves.LiouvilleFormE.of_range (j : F →+* K) (hj : ∀ a, (j a)′ = j a′) {f : F} {v : K} {L : List (K × K)} (hv : v ∈ j.range)
    (hL : ∀ p ∈ L, p.1′ = 0 ∧ p.2 ≠ 0 ∧ p.1 ∈ j.range ∧ p.2 ∈ j.range) (h : j f = v′ + (L.map fun p ↦ p.1 * logDeriv p.2).sum) : LiouvilleFormE f := by
  induction L generalizing f with
  | nil =>
    obtain ⟨w, rfl⟩ := hv
    rw [List.map_nil, List.sum_nil, add_zero, hj] at h
    exact j.injective h ▸ liouvilleFormE_deriv w
  | cons p L ih =>
    obtain ⟨hc, hu, ⟨c, hc'⟩, u, hu'⟩ := hL p List.mem_cons_self
    rw [List.map_cons, List.sum_cons, ← hc', ← hu', logDeriv, hj] at h
    rw [← hc', hj] at hc
    have hu0 : u ≠ 0 := by rintro rfl; exact hu (by rw [← hu', map_zero])
    have := ih (f := f - c * logDeriv u) (fun q hq ↦ hL q (List.mem_cons_of_mem _ hq)) (by
      rw [map_sub, h, logDeriv, map_mul, map_div₀]; ring)
    have h2 := this.add (.log (j.injective (hc.trans (map_zero j).symm)) hu0)
    rwa [sub_add_cancel] at h2

end

variable {F : Type u} [Field F] [Differential F] [CharZero F] {K : Type u} [Field K] [Differential K] [CharZero K]

omit [CharZero F] in
/-- The minimal polynomial of an algebraic constant has constant coefficients. -/
lemma mapCoeffs_minpoly {E : Type*} [Field E] [Differential E] [Algebra F E] [DifferentialAlgebra F E] {z : E} (hz : IsIntegral F z) (h : z′ = 0) :
    mapCoeffs (minpoly F z) = 0 := by
  have h1 := deriv_aeval_eq z (minpoly F z)
  rw [minpoly.aeval, map_zero, h, mul_zero, add_zero] at h1
  by_contra h0
  have h2 := minpoly.degree_le_of_ne_zero F z h0 h1.symm
  rw [degree_eq_natDegree (minpoly.ne_zero hz)] at h2
  refine absurd h2 (not_le.2 ((degree_lt_iff_coeff_zero _ _).2 fun m hm ↦ ?_))
  rw [coeff_mapCoeffs]
  rcases hm.lt_or_eq with hm | rfl
  · rw [coeff_eq_zero_of_natDegree_lt hm, map_zero]
  · rw [(minpoly.monic hz).coeff_natDegree, Derivation.map_one_eq_zero]

/-- **An elementary integral as a Liouville form over the field itself, after a homomorphism that splits the constants.** -/
theorem exists_liouvilleForm_map {f : F} (h : HasElementaryIntegral f) (Q : (F →+* K) → Prop)
    (hs : ∀ p : F[X], p.Monic → mapCoeffs p = 0 → ∃ σ : F →+* K, Q σ ∧ (∀ a, (σ a)′ = σ a′) ∧ (p.map σ).Splits) :
    ∃ σ : F →+* K, Q σ ∧ LiouvilleFormE (σ f) := by
  classical
  obtain ⟨v, L, hv, hL, e⟩ := R2.exists_liouville_algConst h
  obtain ⟨T, hT, hvT, hLT⟩ : ∃ T : Finset (AlgebraicClosure F), (∀ s ∈ T, s′ = 0) ∧ v ∈ adjoin F (T : Set (AlgebraicClosure F)) ∧
      ∀ p ∈ L, p.1 ∈ adjoin F (T : Set (AlgebraicClosure F)) ∧ p.2 ∈ adjoin F (T : Set (AlgebraicClosure F)) := by
    clear e
    induction L with
    | nil =>
      obtain ⟨T, hT, hvT⟩ := exists_finset_of_mem_adjoin hv
      exact ⟨T, fun s hs ↦ hT hs, hvT, by simp⟩
    | cons p L ih =>
      obtain ⟨T, hT, hvT, hLT⟩ := ih fun q hq ↦ hL q (List.mem_cons_of_mem _ hq)
      obtain ⟨h1, _, h2⟩ := hL p List.mem_cons_self
      obtain ⟨T', hT', hT2⟩ := exists_finset_of_mem_adjoin h2
      have l1 : adjoin F (T : Set (AlgebraicClosure F)) ≤ adjoin F ((insert p.1 (T ∪ T') : Finset _) : Set (AlgebraicClosure F)) :=
        adjoin.mono _ _ _ (by intro x hx; simp at hx ⊢; tauto)
      have l2 : adjoin F (T' : Set (AlgebraicClosure F)) ≤ adjoin F ((insert p.1 (T ∪ T') : Finset _) : Set (AlgebraicClosure F)) :=
        adjoin.mono _ _ _ (by intro x hx; simp at hx ⊢; tauto)
      refine ⟨insert p.1 (T ∪ T'), fun s hs ↦ ?_, l1 hvT, fun q hq ↦ ?_⟩
      · rcases Finset.mem_insert.1 hs with rfl | hs
        · exact h1
        · exact (Finset.mem_union.1 hs).elim (hT s) fun h ↦ hT' h
      · rcases List.mem_cons.1 hq with rfl | hq
        · exact ⟨subset_adjoin _ _ (by simp), l2 hT2⟩
        · exact ⟨l1 (hLT q hq).1, l1 (hLT q hq).2⟩
  have hint : ∀ z : AlgebraicClosure F, IsIntegral F z := fun z ↦ (Algebra.IsAlgebraic.isAlgebraic z).isIntegral
  obtain ⟨σ, hQ, hσ, hsp⟩ := hs (∏ s ∈ T, minpoly F s) (monic_prod_of_monic _ _ fun s _ ↦ minpoly.monic (hint s)) (by
    refine Finset.prod_induction _ (fun p ↦ mapCoeffs p = 0) (fun p q hp hq ↦ ?_) (Derivation.map_one_eq_zero _) fun s hs ↦
      mapCoeffs_minpoly (hint s) (hT s hs)
    rw [Derivation.leibniz, hp, hq, smul_zero, smul_zero, add_zero])
  refine ⟨σ, hQ, ?_⟩
  let j := algebraMap K (AlgebraicClosure K)
  let := (j.comp σ).toAlgebra
  have : DifferentialAlgebra F (AlgebraicClosure K) := ⟨fun a ↦ by
    change (j (σ a))′ = j (σ a′)
    rw [deriv_algebraMap, hσ]⟩
  let ψ : AlgebraicClosure F →ₐ[F] AlgebraicClosure K := IsAlgClosed.lift
  have hψ : ∀ z, ψ z′ = (ψ z)′ := algHom_deriv' ψ ψ.toRingHom.injective
  have hr : ∀ z ∈ adjoin F (T : Set (AlgebraicClosure F)), ψ z ∈ j.range := by
    intro z hz
    induction hz using adjoin_induction with
    | mem s hs =>
      have h1 : ((minpoly F s).map σ).Splits := hsp.of_dvd (by
        exact (Polynomial.map_ne_zero (monic_prod_of_monic _ _ fun s _ ↦ minpoly.monic (hint s)).ne_zero)) (Polynomial.map_dvd σ (Finset.dvd_prod_of_mem _ hs))
      have h2 : (((minpoly F s).map σ).map j).eval (ψ s) = 0 := by
        rw [Polynomial.map_map, eval_map]
        change eval₂ (algebraMap F (AlgebraicClosure K)) (ψ s) (minpoly F s) = 0
        rw [← aeval_def, aeval_algHom_apply, minpoly.aeval, map_zero]
      exact h1.mem_range_of_isRoot (Polynomial.map_ne_zero (minpoly.ne_zero (hint s))) h2
    | algebraMap a => exact ⟨σ a, (ψ.commutes a).symm⟩
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | inv x _ hx => rw [map_inv₀]; exact Subfield.inv_mem j.fieldRange hx
    | mul x y _ _ hx hy => rw [map_mul]; exact mul_mem hx hy
  refine LiouvilleFormE.of_range j (fun a ↦ deriv_algebraMap a) (v := ψ v) (L := L.map (Prod.map ψ ψ)) (hr v hvT) (fun p hp ↦ ?_) ?_
  · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
    obtain ⟨h1, h2, -⟩ := hL q hq
    exact ⟨by rw [Prod.map_fst, ← hψ, h1, map_zero], by simpa using h2, hr _ (hLT q hq).1, hr _ (hLT q hq).2⟩
  · have h1 := congrArg ψ e
    rw [ψ.commutes, map_add, hψ, map_list_sum, List.map_map] at h1
    rw [List.map_map]
    refine h1.trans (congrArg _ (congrArg _ (List.map_congr_left fun q _ ↦ ?_)))
    simp only [Function.comp, map_mul, logDeriv, map_div₀, hψ, Prod.map]

end VerifiedRisch
