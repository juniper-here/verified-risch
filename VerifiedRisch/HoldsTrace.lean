import VerifiedRisch.HoldsElem
import VerifiedRisch.RootSum
import RischTragerBronstein.Elementary.TraceDeriv

/-!
# Sums of logarithms over conjugate constants

`E = L(γ)`, `γ` with minimal polynomial `R` over `L`. The trace of `x ∈ E` is the sum over the roots of `R`, in any field where `R` splits
(`trace_eq_sum_roots`). So for a constant `p(γ)` the trace of `p(γ) q(γ)′/q(γ)` is the derivative of one log term in residue form (`holds_trace`).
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

section Roots

variable {L E E' : Type*} [Field L] [CharZero L] [Field E] [Field E'] [Algebra L E] [Algebra L E'] {γ : E} {R : L[X]} (hm : R.Monic)
  (hi : Irreducible R) (hR : aeval γ R = 0) (htop : L⟮γ⟯ = ⊤) (hsplit : Multiset.card (R.map (algebraMap L E')).roots = R.natDegree)

include hm hi hR htop hsplit in
/-- **The trace as a sum over the roots**, for `x` whose conjugates are `G` of those of `γ`. -/
theorem trace_eq_sum_roots (x : E) (G : E' → E') (hG : ∀ σ : E →ₐ[L] E', σ x = G (σ γ)) :
    algebraMap L E' (Algebra.trace L E x) = ((R.map (algebraMap L E')).roots.map G).sum := by
  classical
  have hint : IsIntegral L γ := ⟨R, hm, hR⟩
  have hmin : minpoly L γ = R := (minpoly.eq_of_irreducible_of_monic hi hR hm).symm
  let pb : PowerBasis L E := (adjoin.powerBasis hint).map ((equivOfEq htop).trans topEquiv)
  have hgen : pb.gen = γ := rfl
  have : FiniteDimensional L E := pb.finite
  have hd : Module.finrank L E = R.natDegree := by rw [pb.finrank, ← pb.natDegree_minpoly, hgen, hmin]
  have hnd : (R.map (algebraMap L E')).roots.Nodup := nodup_roots hi.separable.map
  have hmem : ∀ y, y ∈ (minpoly L pb.gen).aroots E' ↔ y ∈ (R.map (algebraMap L E')).roots := fun y ↦ by rw [hgen, hmin]
  let e := pb.liftEquiv' (B := E')
  have : Fintype {y : E' // y ∈ (minpoly L pb.gen).aroots E'} :=
    Fintype.subtype (R.map (algebraMap L E')).roots.toFinset fun y ↦ by rw [Multiset.mem_toFinset, hmem]
  let _ : Fintype (E →ₐ[L] E') := Fintype.ofEquiv _ e.symm
  have hsum : ∑ σ : E →ₐ[L] E', G (σ γ) = ((R.map (algebraMap L E')).roots.map G).sum := by
    have h1 : ∑ σ : E →ₐ[L] E', G (σ γ) = ∑ y : {y : E' // y ∈ (minpoly L pb.gen).aroots E'}, G y :=
      Fintype.sum_equiv e _ _ fun σ ↦ rfl
    rw [h1, ← Finset.sum_subtype (R.map (algebraMap L E')).roots.toFinset (fun y ↦ by rw [Multiset.mem_toFinset, hmem]) G,
      Finset.sum_eq_multiset_sum, Multiset.toFinset_val, hnd.dedup]
  have hcard : Fintype.card (E →ₐ[L] E') = Module.finrank L E := by
    rw [hd, ← hsplit, Fintype.card_congr e, Fintype.card_of_subtype (R.map (algebraMap L E')).roots.toFinset
      (fun y ↦ by rw [Multiset.mem_toFinset, hmem]), Multiset.toFinset_card_of_nodup hnd]
  rw [algebraMap_trace_eq_sum hcard, ← hsum, Finset.sum_congr rfl fun σ _ ↦ hG σ]

include hm hi hR htop in
/-- The trace of `h(γ)`, read off `h`. -/
theorem trace_aeval (h : L[X]) : Algebra.trace L E (aeval γ h) = ((h * derivative R) %ₘ R).coeff (R.natDegree - 1) := by
  have hs : Multiset.card (R.map (algebraMap L (AlgebraicClosure L))).roots = R.natDegree := by
    rw [splits_iff_card_roots.1 (IsAlgClosed.splits _), hm.natDegree_map]
  refine (algebraMap L (AlgebraicClosure L)).injective ?_
  rw [trace_eq_sum_roots hm hi hR htop hs _ (h.map (algebraMap L (AlgebraicClosure L))).eval fun σ ↦ by
    rw [← aeval_algHom_apply, eval_map_algebraMap], sum_roots_eval_map _ R h hm hs]

end Roots

/-- **A sum over conjugate constants is one log term.** -/
theorem holds_trace {L E : Type u} [Field L] [Differential L] [CharZero L] [Field E] [Differential E] [Algebra L E] [DifferentialAlgebra L E]
    {γ : E} {R : L[X]} (hm : R.Monic) (hi : Irreducible R) (hR : aeval γ R = 0) (htop : L⟮γ⟯ = ⊤) (p q : L[X]) (hp : (aeval γ p)′ = 0) :
    Holds (Algebra.trace L E (aeval γ p * logDeriv (aeval γ q))) 0 [⟨R, p, q⟩] := by
  intro E' _ _ _ _ hsplit
  have hs : Multiset.card (R.map (algebraMap L E')).roots = R.natDegree := hsplit ⟨R, p, q⟩ (by simp)
  have hint : IsIntegral L γ := ⟨R, hm, hR⟩
  have hmin : minpoly L γ = R := (minpoly.eq_of_irreducible_of_monic hi hR hm).symm
  have : FiniteDimensional L E := ((adjoin.powerBasis hint).map ((equivOfEq htop).trans topEquiv)).finite
  have hσD : ∀ (σ : E →ₐ[L] E') (x : E), σ x′ = (σ x)′ := fun σ x ↦ algHom_deriv' σ σ.toRingHom.injective x
  have hσ : ∀ (σ : E →ₐ[L] E') (r : L[X]), σ (aeval γ r) = (r.map (algebraMap L E')).eval (σ γ) := fun σ r ↦ by
    rw [← aeval_algHom_apply, eval_map_algebraMap]
  refine ⟨fun l hl y hy ↦ ?_, ?_⟩
  · simp only [List.mem_singleton] at hl
    subst hl
    have hy' : aeval y (minpoly L γ) = 0 := by
      rw [hmin, ← eval_map_algebraMap]; exact (mem_roots'.1 hy).2
    have hy2 : aeval y (minpoly L (adjoin.powerBasis hint).gen) = 0 := by rw [adjoin.powerBasis_gen, minpoly_gen]; exact hy'
    let σ : E →ₐ[L] E' := ((adjoin.powerBasis hint).lift y hy2).comp
      ((equivOfEq htop).trans topEquiv).symm.toAlgHom
    have hy1 : σ γ = y := by
      have : ((equivOfEq htop).trans topEquiv).symm γ = (adjoin.powerBasis hint).gen := by
        rw [AlgEquiv.symm_apply_eq]; rfl
      change (adjoin.powerBasis hint).lift y hy2 (((equivOfEq htop).trans topEquiv).symm γ) = y
      rw [this, PowerBasis.lift_gen]
    rw [← hy1, ← hσ, ← hσD, hp, map_zero]
  · rw [trace_eq_sum_roots hm hi hR htop hs _ (fun y ↦ (p.map (algebraMap L E')).eval y * logDeriv ((q.map (algebraMap L E')).eval y)) fun σ ↦ by
      simp only [map_mul, Differential.logDeriv, map_div₀, hσD, hσ]]
    simp [LogPoly.value, LogPoly.roots]

end VerifiedRisch
