import VerifiedRisch.R2Decide
import VerifiedRisch.HoldsElem

/-!
# An answer over larger constants, written over the field

`holds_of_constExt`: if `f = Z(γ)′ + Σ cᵢ(γ) uᵢ(γ)′/uᵢ(γ)` over `L(γ)`, with `γ` a constant with minimal polynomial `R`, then
`∫ f` has an answer over `L`: the normalized trace of `Z(γ)`, and for each `i` one sum over the roots of `R`. The proof adds up the
images of the equation under the embeddings `γ ↦ γᵢ` of `L(γ)` into a field where `R` splits, and divides by the degree.
-/

open Polynomial Differential IntermediateField

namespace VerifiedRisch

universe u

/-- The trace is the sum of the images under the embeddings into any field that has all of them. -/
private lemma algebraMap_trace_eq_sum {L E E' : Type*} [Field L] [Field E] [Field E'] [Algebra L E] [Algebra L E']
    [FiniteDimensional L E] [Algebra.IsSeparable L E] [Fintype (E →ₐ[L] E')]
    (hcard : Fintype.card (E →ₐ[L] E') = Module.finrank L E) (x : E) :
    algebraMap L E' (Algebra.trace L E x) = ∑ σ : E →ₐ[L] E', σ x := by
  classical
  let ι : E' →ₐ[L] AlgebraicClosure E' := IsScalarTower.toAlgHom L E' (AlgebraicClosure E')
  have hinj : Function.Injective fun σ : E →ₐ[L] E' ↦ ι.comp σ := fun σ τ h ↦
    AlgHom.ext fun y ↦ ι.toRingHom.injective (DFunLike.congr_fun h y)
  have hbij : Function.Bijective fun σ : E →ₐ[L] E' ↦ ι.comp σ :=
    (Fintype.bijective_iff_injective_and_card _).2 ⟨hinj, by rw [hcard, AlgHom.card]⟩
  refine ι.toRingHom.injective ?_
  change ι (algebraMap L E' (Algebra.trace L E x)) = ι (∑ σ : E →ₐ[L] E', σ x)
  rw [ι.commutes, map_sum, trace_eq_sum_embeddings (AlgebraicClosure E')]
  exact (Fintype.sum_bijective _ hbij _ _ fun _ ↦ rfl).symm

/-- `f = Z(γ)′ + Σ cᵢ(γ) uᵢ(γ)′/uᵢ(γ)` over `L(γ)`, `γ` a constant with minimal polynomial `R`, gives `∫ f` over `L`: the normalized trace
of `Z(γ)`, and for each `i` one sum over the roots of `R`. -/
theorem holds_of_constExt {L E : Type u} [Field L] [Differential L] [CharZero L] [Field E] [Differential E] [Algebra L E]
    [DifferentialAlgebra L E] (γ : E) (hγ : γ′ = 0) (R : L[X]) (hm : R.Monic) (hi : Irreducible R) (hR : aeval γ R = 0)
    (htop : L⟮γ⟯ = ⊤) (f : L) (Z : L[X]) (l : List (L[X] × L[X])) (hl : ∀ p ∈ l, (aeval γ p.1)′ = 0 ∧ aeval γ p.2 ≠ 0)
    (h : algebraMap L E f = (aeval γ Z)′ + (l.map fun p ↦ aeval γ p.1 * logDeriv (aeval γ p.2)).sum) :
    Holds f (R2.ntr L (aeval γ Z)) (l.map fun p ↦ ⟨R, C (R.natDegree : L)⁻¹ * p.1, p.2⟩) := by
  classical
  have hint : IsIntegral L γ := ⟨R, hm, hR⟩
  have hmin : minpoly L γ = R := (minpoly.eq_of_irreducible_of_monic hi hR hm).symm
  let pb : PowerBasis L E := (adjoin.powerBasis hint).map ((equivOfEq htop).trans topEquiv)
  have hgen : pb.gen = γ := rfl
  have : FiniteDimensional L E := pb.finite
  have hd : Module.finrank L E = R.natDegree := by
    rw [pb.finrank, ← pb.natDegree_minpoly, hgen, hmin]
  have hd0 : (R.natDegree : L) ≠ 0 := Nat.cast_ne_zero.2 hi.natDegree_pos.ne'
  intro E' _ _ _ _ hsplit
  have : CharZero E' := charZero_of_injective_algebraMap (algebraMap L E').injective
  cases l with
  | nil =>
    refine ⟨by simp, ?_⟩
    have htr : (R.natDegree : L) * f = (Algebra.trace L E (aeval γ Z))′ := by
      have h0 : algebraMap L E f = (aeval γ Z)′ := by simpa using h
      rw [← trace_deriv, ← h0, Algebra.trace_algebraMap, hd, nsmul_eq_mul]
    have hf : f = (R2.ntr L (aeval γ Z))′ := by
      rw [R2.ntr, hd, Derivation.leibniz, Derivation.leibniz_inv, Derivation.map_natCast, smul_zero, smul_zero,
        add_zero, smul_eq_mul, ← htr, inv_mul_cancel_left₀ hd0]
    conv_lhs => rw [hf]
    simp [deriv_algebraMap]
  | cons p₀ ps =>
    generalize hl' : p₀ :: ps = l at *
    -- `R` has all its roots in `E'`
    have hroots : Multiset.card (R.map (algebraMap L E')).roots = R.natDegree :=
      hsplit ⟨R, C (R.natDegree : L)⁻¹ * p₀.1, p₀.2⟩ (by simp [← hl'])
    have hnd : (R.map (algebraMap L E')).roots.Nodup := nodup_roots hi.separable.map
    have hmem : ∀ y, y ∈ (minpoly L pb.gen).aroots E' ↔ y ∈ (R.map (algebraMap L E')).roots := fun y ↦ by
      rw [hgen, hmin]
    let e := pb.liftEquiv' (B := E')
    have : Fintype {y : E' // y ∈ (minpoly L pb.gen).aroots E'} :=
      Fintype.subtype (R.map (algebraMap L E')).roots.toFinset fun y ↦ by rw [Multiset.mem_toFinset, hmem]
    let _ : Fintype (E →ₐ[L] E') := Fintype.ofEquiv _ e.symm
    have hsum : ∀ g : E' → E', ∑ σ : E →ₐ[L] E', g (σ γ) = ((R.map (algebraMap L E')).roots.map g).sum := fun g ↦ by
      have h1 : ∑ σ : E →ₐ[L] E', g (σ γ) = ∑ y : {y : E' // y ∈ (minpoly L pb.gen).aroots E'}, g y :=
        Fintype.sum_equiv e _ _ fun σ ↦ rfl
      rw [h1, ← Finset.sum_subtype (R.map (algebraMap L E')).roots.toFinset
        (fun y ↦ by rw [Multiset.mem_toFinset, hmem]) g, Finset.sum_eq_multiset_sum, Multiset.toFinset_val,
        hnd.dedup]
    have hcard : Fintype.card (E →ₐ[L] E') = Module.finrank L E := by
      rw [hd, ← hroots, Fintype.card_eq_sum_ones]
      have h2 : ∑ σ : E →ₐ[L] E', (1 : ℕ) = Multiset.card (R.map (algebraMap L E')).roots := by
        have h3 : ∑ σ : E →ₐ[L] E', (1 : ℕ) = ∑ y : {y : E' // y ∈ (minpoly L pb.gen).aroots E'}, 1 :=
          Fintype.sum_equiv e _ _ fun _ ↦ rfl
        rw [h3, ← Finset.sum_subtype (R.map (algebraMap L E')).roots.toFinset
          (fun y ↦ by rw [Multiset.mem_toFinset, hmem]) (fun _ ↦ 1), ← Finset.card_eq_sum_ones,
          Multiset.toFinset_card_of_nodup hnd]
      exact h2
    have hσD : ∀ (σ : E →ₐ[L] E') (x : E), σ x′ = (σ x)′ := fun σ x ↦ algHom_deriv' σ σ.toRingHom.injective x
    have hσ : ∀ (σ : E →ₐ[L] E') (q : L[X]), σ (aeval γ q) = (q.map (algebraMap L E')).eval (σ γ) := fun σ q ↦ by
      rw [← aeval_algHom_apply, eval_map_algebraMap]
    have hdc : ((R.natDegree : E')⁻¹)′ = 0 := by
      rw [Derivation.leibniz_inv, Derivation.map_natCast, smul_zero]
    have hC : ∀ q : L[X], ((C (R.natDegree : L)⁻¹ * q).map (algebraMap L E')) =
        C (R.natDegree : E')⁻¹ * q.map (algebraMap L E') := fun q ↦ by
      rw [Polynomial.map_mul, map_C, map_inv₀, map_natCast]
    refine ⟨fun t ht y hy ↦ ?_, ?_⟩
    · -- the coefficients are constants
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 ht
      have hy' : y ∈ (minpoly L pb.gen).aroots E' := (hmem y).2 hy
      have hyσ : e.symm ⟨y, hy'⟩ γ = y := by
        have := congrArg Subtype.val (e.apply_symm_apply ⟨y, hy'⟩)
        exact this
      have h0 : ((p.1.map (algebraMap L E')).eval y)′ = 0 := by
        rw [← hyσ, ← hσ, ← hσD, (hl p hp).1, map_zero]
      simp only [hC, eval_mul, eval_C, Derivation.leibniz, hdc, h0, smul_zero, add_zero]
    · -- the sum of the images of the equation
      have himg : ∀ σ : E →ₐ[L] E', algebraMap L E' f = (σ (aeval γ Z))′ +
          (l.map fun p : L[X] × L[X] ↦ (p.1.map (algebraMap L E')).eval (σ γ) *
            Differential.logDeriv ((p.2.map (algebraMap L E')).eval (σ γ))).sum := fun σ ↦ by
        have := congrArg σ h
        rw [σ.commutes, map_add, hσD, map_list_sum, List.map_map] at this
        rw [this]
        congr 2
        refine List.map_congr_left fun p _ ↦ ?_
        simp only [Function.comp_apply, map_mul, Differential.logDeriv, map_div₀, hσD, hσ]
      have hswap : ∀ t : List (L[X] × L[X]), ∑ σ : E →ₐ[L] E', (t.map fun p : L[X] × L[X] ↦ (p.1.map (algebraMap L E')).eval (σ γ) *
            Differential.logDeriv ((p.2.map (algebraMap L E')).eval (σ γ))).sum =
          (t.map fun p : L[X] × L[X] ↦ ∑ σ : E →ₐ[L] E', (p.1.map (algebraMap L E')).eval (σ γ) *
            Differential.logDeriv ((p.2.map (algebraMap L E')).eval (σ γ))).sum := fun t ↦ by
        induction t with
        | nil => simp
        | cons a t ih => simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, ih]
      have htot : (R.natDegree : E') * algebraMap L E' f = (algebraMap L E' (Algebra.trace L E (aeval γ Z)))′ +
          (l.map fun p : L[X] × L[X] ↦ ∑ σ : E →ₐ[L] E', (p.1.map (algebraMap L E')).eval (σ γ) *
            Differential.logDeriv ((p.2.map (algebraMap L E')).eval (σ γ))).sum := by
        have := Finset.sum_congr rfl fun σ (_ : σ ∈ (Finset.univ : Finset (E →ₐ[L] E'))) ↦ himg σ
        rw [Finset.sum_const, Finset.card_univ, hcard, hd, nsmul_eq_mul, Finset.sum_add_distrib, hswap] at this
        rw [this, algebraMap_trace_eq_sum hcard, map_sum]
      have hval : ((l.map fun p : L[X] × L[X] ↦ (⟨R, C (R.natDegree : L)⁻¹ * p.1, p.2⟩ : LogPoly L)).map fun t ↦ t.value E').sum =
          (R.natDegree : E')⁻¹ * (l.map fun p : L[X] × L[X] ↦ ∑ σ : E →ₐ[L] E', (p.1.map (algebraMap L E')).eval (σ γ) *
            Differential.logDeriv ((p.2.map (algebraMap L E')).eval (σ γ))).sum := by
        rw [← List.sum_map_mul_left, List.map_map]
        congr 1
        refine List.map_congr_left fun p _ ↦ ?_
        simp only [Function.comp_apply, LogPoly.value, LogPoly.roots, hC, eval_mul, eval_C]
        rw [hsum fun y ↦ (p.1.map (algebraMap L E')).eval y * Differential.logDeriv ((p.2.map (algebraMap L E')).eval y),
          ← Multiset.sum_map_mul_left]
        simp only [mul_assoc]
      have hdE : (R.natDegree : E') ≠ 0 := Nat.cast_ne_zero.2 hi.natDegree_pos.ne'
      have hg : (algebraMap L E' (R2.ntr L (aeval γ Z)))′ =
          (R.natDegree : E')⁻¹ * (algebraMap L E' (Algebra.trace L E (aeval γ Z)))′ := by
        rw [R2.ntr, hd, map_mul, map_inv₀, map_natCast, Derivation.leibniz, hdc, smul_zero, add_zero, smul_eq_mul]
      rw [hval, hg, ← mul_add, ← htot, inv_mul_cancel_left₀ hdE]

end VerifiedRisch
