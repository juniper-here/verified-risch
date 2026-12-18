import VerifiedRisch.R2SModel
import VerifiedRisch.R2Sem
import Mathlib.LinearAlgebra.Dimension.OrzechProperty

/-!
# The embedding `L → B` of the curve into the `s`-curve (milestone S5)

If `L` is spanned over `F = K(t)` by `1, θ, …, θᵏ` (a basis of `k+1` elements), then `t ↦ sᴱ`,
`θ ↦ Y` is a ring embedding `ι : L → SB` (`exists_emb`).
-/

open Polynomial

set_option linter.unusedSectionVars false

namespace VerifiedRisch.R2

variable {K : Type*} [Field K] {F : Type*} [Field F] [Algebra K[X] F] [IsFractionRing K[X] F]
  {L : Type*} [CommRing L] [Algebra K[X] L] [Algebra F L] [IsScalarTower K[X] F L]

/-- The equation of `θ` over `F`. -/
noncomputable def fPoly (k : ℕ) (p : ℕ → K[X]) : F[X] :=
  X ^ (k + 1) + ∑ j ∈ Finset.range (k + 1), C (algebraMap K[X] F (p j)) * X ^ j

lemma fPoly_monic (k : ℕ) (p : ℕ → K[X]) : (fPoly (F := F) k p).Monic := by
  refine Polynomial.monic_X_pow_add ?_
  refine lt_of_le_of_lt (Polynomial.degree_sum_le _ _) ?_
  rw [Finset.sup_lt_iff (WithBot.bot_lt_coe _)]
  intro j hj
  refine lt_of_le_of_lt (Polynomial.degree_C_mul_X_pow_le _ _) ?_
  exact_mod_cast Finset.mem_range.1 hj

lemma fPoly_natDegree (k : ℕ) (p : ℕ → K[X]) : (fPoly (F := F) k p).natDegree = k + 1 := by
  unfold fPoly
  rw [Polynomial.natDegree_add_eq_left_of_degree_lt, Polynomial.natDegree_X_pow]
  rw [Polynomial.degree_X_pow]
  refine lt_of_le_of_lt (Polynomial.degree_sum_le _ _) ?_
  rw [Finset.sup_lt_iff (WithBot.bot_lt_coe _)]
  intro j hj
  refine lt_of_le_of_lt (Polynomial.degree_C_mul_X_pow_le _ _) ?_
  exact_mod_cast Finset.mem_range.1 hj

/-- `AdjoinRoot (fPoly)` is `L` when the powers of `θ` span. -/
lemma fPoly_bijective {k : ℕ} {p : ℕ → K[X]} {θ : L}
    (hθ : θ ^ (k + 1) = -∑ j ∈ Finset.range (k + 1), algebraMap K[X] L (p j) * θ ^ j)
    (b : Module.Basis (Fin (k + 1)) F L)
    (hspan : ⊤ ≤ Submodule.span F (Set.range fun i : Fin (k + 1) ↦ θ ^ (i : ℕ))) :
    ∃ e : AdjoinRoot (fPoly (F := F) k p) →ₐ[F] L,
      Function.Bijective e ∧ e (AdjoinRoot.root _) = θ := by
  have hP : aeval θ (fPoly (F := F) k p) = 0 := by
    simp only [fPoly, map_add, map_pow, aeval_X, map_sum, map_mul, aeval_C]
    rw [hθ]
    simp only [← IsScalarTower.algebraMap_apply K[X] F L]
    exact neg_add_cancel _
  set e := AdjoinRoot.liftAlgHom _ (Algebra.ofId F L) θ hP with he
  have hroot : e (AdjoinRoot.root _) = θ := AdjoinRoot.liftAlgHom_root _ _ _ _
  refine ⟨e, ⟨?_, ?_⟩, hroot⟩
  · have hli : LinearIndependent F fun i : Fin (k + 1) ↦ θ ^ (i : ℕ) :=
      linearIndependent_of_top_le_span_of_card_eq_finrank hspan
        (by rw [Module.finrank_eq_card_basis b])
    have hm := fPoly_monic (F := F) (K := K) k p
    rw [injective_iff_map_eq_zero]
    intro z hz
    obtain ⟨g, rfl⟩ := AdjoinRoot.mk_surjective z
    have hne : fPoly (F := F) (K := K) k p ≠ 1 := fun h ↦ by
      have := fPoly_natDegree (F := F) (K := K) k p
      rw [h] at this; simp at this
    have hdeg : (g %ₘ fPoly (F := F) k p).natDegree < k + 1 := by
      have := Polynomial.natDegree_modByMonic_lt g hm hne
      rwa [fPoly_natDegree] at this
    set r := g %ₘ fPoly (F := F) k p with hr
    have hmk : AdjoinRoot.mk (fPoly (F := F) k p) g = AdjoinRoot.mk _ r := by
      conv_lhs => rw [← Polynomial.modByMonic_add_div g (fPoly (F := F) (K := K) k p)]
      rw [map_add, map_mul, AdjoinRoot.mk_self, zero_mul, add_zero]
    rw [hmk] at hz ⊢
    have he' : e (AdjoinRoot.mk _ r) = aeval θ r := by
      rw [← AdjoinRoot.aeval_eq, ← hroot, ← Polynomial.aeval_algHom_apply]
    rw [he', Polynomial.aeval_eq_sum_range' hdeg] at hz
    have h0 := Fintype.linearIndependent_iff.1 hli (fun i ↦ r.coeff i) (by
      rw [← hz, Finset.sum_range (fun i ↦ r.coeff i • θ ^ i)]) 
    have : r = 0 := by
      ext m
      by_cases hm' : m < k + 1
      · simpa using h0 ⟨m, hm'⟩
      · simp [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le hdeg (not_lt.1 hm'))]
    rw [this, map_zero]
  · intro x
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun F).1
      (hspan (Submodule.mem_top (x := x)))
    refine ⟨∑ i, c i • AdjoinRoot.root (fPoly (F := F) k p) ^ (i : ℕ), ?_⟩
    rw [map_sum]
    refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans hc
    rw [map_smul, map_pow, hroot]

lemma phiInj (E : ℕ) (hE : 0 < E) : Function.Injective
    ((algebraMap K[X] (RatFunc K)).comp (expand K E).toRingHom) :=
  (IsFractionRing.injective K[X] (RatFunc K)).comp (Polynomial.expand_injective hE)

/-- `t ↦ sᴱ`. -/
noncomputable def phiF (E : ℕ) (hE : 0 < E) : F →+* RatFunc K :=
  IsFractionRing.lift (A := K[X]) (K := F) (phiInj E hE)

lemma phiF_algebraMap (E : ℕ) (hE : 0 < E) (q : K[X]) :
    phiF (F := F) E hE (algebraMap K[X] F q) = algebraMap K[X] (RatFunc K) (expand K E q) :=
  IsFractionRing.lift_algebraMap (phiInj E hE) q

lemma phiF_injective (E : ℕ) (hE : 0 < E) : Function.Injective (phiF (F := F) (K := K) E hE) :=
  (phiF (F := F) (K := K) E hE).injective

/-- **The embedding `L → SB`**: `t ↦ sᴱ`, `θ ↦ Y`. -/
theorem exists_emb (E : ℕ) (hE : 0 < E) {k : ℕ} {p : ℕ → K[X]} {θ : L}
    (hθ : θ ^ (k + 1) = -∑ j ∈ Finset.range (k + 1), algebraMap K[X] L (p j) * θ ^ j)
    (b : Module.Basis (Fin (k + 1)) F L)
    (hspan : ⊤ ≤ Submodule.span F (Set.range fun i : Fin (k + 1) ↦ θ ^ (i : ℕ))) :
    ∃ ι : L →+* SB K k E p, Function.Injective ι ∧
      (∀ q : K[X], ι (algebraMap K[X] L q) = algebraMap K[X] (SB K k E p) (q.comp (X ^ E))) ∧
      ι θ = SB.Y := by
  obtain ⟨e, hbij, hroot⟩ := fPoly_bijective (K := K) (F := F) hθ b hspan
  set φB : F →+* SB K k E p := (algebraMap (RatFunc K) (SB K k E p)).comp (phiF E hE) with hφB
  have hφq : ∀ q : K[X], φB (algebraMap K[X] F q) = algebraMap K[X] (SB K k E p) (expand K E q) :=
    fun q ↦ by
      rw [hφB, RingHom.comp_apply, phiF_algebraMap, ← IsScalarTower.algebraMap_apply]
  have hP : eval₂ φB SB.Y (fPoly (F := F) k p) = 0 := by
    simp only [fPoly, eval₂_add, eval₂_finsetSum, eval₂_mul, eval₂_C, eval₂_X_pow, hφq]
    rw [SB.Y_pow]
    exact neg_add_cancel _
  set liftB := AdjoinRoot.lift φB SB.Y hP with hlift
  set eq := RingEquiv.ofBijective (e : AdjoinRoot (fPoly (F := F) k p) →+* L) hbij with heq
  have hsymm : eq.symm θ = AdjoinRoot.root _ := by
    rw [RingEquiv.symm_apply_eq]; exact hroot.symm
  refine ⟨liftB.comp eq.symm.toRingHom, ?_, ?_, ?_⟩
  · have hm := fPoly_monic (F := F) (K := K) k p
    have hli : LinearIndependent (RatFunc K)
        fun i : Fin (k + 1) ↦ (SB.Y : SB K k E p) ^ (i : ℕ) := by
      have : (fun i : Fin (k + 1) ↦ (SB.Y : SB K k E p) ^ (i : ℕ)) = SB.powBasis := by
        funext i; rw [SB.powBasis_apply]
      rw [this]; exact SB.powBasis.linearIndependent
    have hinj : Function.Injective liftB := by
      rw [injective_iff_map_eq_zero]
      intro z hz
      obtain ⟨g, rfl⟩ := AdjoinRoot.mk_surjective z
      have hne : fPoly (F := F) (K := K) k p ≠ 1 := fun h ↦ by
        have := fPoly_natDegree (F := F) (K := K) k p
        rw [h] at this; simp at this
      have hdeg : (g %ₘ fPoly (F := F) k p).natDegree < k + 1 := by
        have := Polynomial.natDegree_modByMonic_lt g hm hne
        rwa [fPoly_natDegree] at this
      set r := g %ₘ fPoly (F := F) k p with hr
      have hmk : AdjoinRoot.mk (fPoly (F := F) k p) g = AdjoinRoot.mk _ r := by
        conv_lhs => rw [← Polynomial.modByMonic_add_div g (fPoly (F := F) (K := K) k p)]
        rw [map_add, map_mul, AdjoinRoot.mk_self, zero_mul, add_zero]
      rw [hmk] at hz ⊢
      rw [hlift, AdjoinRoot.lift_mk, Polynomial.eval₂_eq_sum_range' φB hdeg] at hz
      have h0 := Fintype.linearIndependent_iff.1 hli (fun i ↦ phiF E hE (r.coeff i)) (by
        rw [← hz, Finset.sum_range (fun i ↦ φB (r.coeff i) * SB.Y ^ i)]
        simp only [hφB, RingHom.comp_apply, Algebra.smul_def])
      have : r = 0 := by
        ext m
        by_cases hm' : m < k + 1
        · simpa using h0 ⟨m, hm'⟩
        · simp [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le hdeg (not_lt.1 hm'))]
      rw [this, map_zero]
    exact hinj.comp eq.symm.injective
  · intro q
    have h1 : eq.symm (algebraMap K[X] L q) =
        algebraMap F (AdjoinRoot (fPoly (F := F) k p)) (algebraMap K[X] F q) := by
      rw [RingEquiv.symm_apply_eq, IsScalarTower.algebraMap_apply K[X] F L q]
      exact (e.commutes _).symm
    have h2 : eq.symm.toRingHom (algebraMap K[X] L q) = _ := h1
    simp only [RingHom.comp_apply]
    rw [h2, AdjoinRoot.algebraMap_eq, hlift, AdjoinRoot.lift_of, hφq, expand_eq_comp_X_pow]
  · simp [hsymm, hlift]

end VerifiedRisch.R2
