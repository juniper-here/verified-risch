import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Polynomial.IsIntegral
import Mathlib.Tactic.Linarith

/-!
# Absolute irreducibility from the constant field (milestone 2, T2f2)

Stichtenoth (Algebraic Function Fields and Codes, Lemma 3.6.2 and Cor. 3.6.8): when `K` is
algebraically closed in the function field `L = F[X]/(p)`, `F = K(t)`, the curve `p` stays
irreducible over `K'(t)` for every algebraic extension `K'` of `K`.

* `irreducible_map_of_algClosedIn` (Lemma 3.6.2): if every element of `L` integral over `K` comes
  from `K`, a monic irreducible polynomial over `K` stays irreducible over `L`.
* `irreducible_map_of_adjoin`, the degree argument of Cor. 3.6.8 in the abstract: if every finite
  subset of `E` lies in some `F⟮α⟯` whose minimal polynomial stays irreducible over `F[X]/(p)`,
  then `p` stays irreducible over `E`. A proper factor over `F⟮α⟯` would give
  `[F⟮α⟯(θ) : F] < deg p · deg α`, while `F[X]/(p)` adjoined `α` has degree `deg p · deg α`.
-/

open Polynomial IntermediateField Module

namespace VerifiedRisch

/-- **Stichtenoth, Lemma 3.6.2.** If every element of `L` integral over `K` comes from `K`, a monic
irreducible polynomial over `K` stays irreducible over `L`. -/
theorem irreducible_map_of_algClosedIn {K L : Type*} [Field K] [Field L] [Algebra K L]
    (hc : ∀ x : L, IsIntegral K x → x ∈ Set.range (algebraMap K L))
    {p : K[X]} (hm : p.Monic) (hp : Irreducible p) : Irreducible (p.map (algebraMap K L)) := by
  have lift : ∀ q : L[X], q.Monic → q ∣ p.map (algebraMap K L) →
      ∃ q0 : K[X], q0.map (algebraMap K L) = q ∧ q0.natDegree = q.natDegree ∧ q0.Monic := by
    intro q hq hd
    have hl : q ∈ lifts (algebraMap K L) := (lifts_iff_coeff_lifts q).2 fun n ↦
      hc _ (isIntegral_coeff_of_dvd p q hm hq hd n)
    exact lifts_and_natDegree_eq_and_monic hl hq
  rw [(hm.map _).irreducible_iff_natDegree]
  refine ⟨fun h ↦ hp.not_isUnit ?_, fun f g hf hg hfg ↦ ?_⟩
  · rw [show p = 1 from map_injective _ (algebraMap K L).injective (by rw [h, Polynomial.map_one])]
    exact isUnit_one
  obtain ⟨f0, rfl, hf0, hfm⟩ := lift f hf ⟨g, hfg.symm⟩
  obtain ⟨g0, rfl, hg0, hgm⟩ := lift g hg ⟨_, (hfg.symm.trans (mul_comm _ _))⟩
  rw [← Polynomial.map_mul] at hfg
  have h := map_injective _ (algebraMap K L).injective hfg
  rw [natDegree_map, natDegree_map]
  exact (hm.irreducible_iff_natDegree.1 hp).2 f0 g0 hfm hgm h

variable {F E : Type*} [Field F] [Field E] [Algebra F E]

lemma exists_lift_of_coeff_mem (K1 : IntermediateField F E) {f : E[X]}
    (hf : ∀ i, f.coeff i ∈ K1) : ∃ f1 : K1[X], f1.map (algebraMap K1 E) = f :=
  (mem_lifts _).1 ((lifts_iff_coeff_lifts f).2 fun n ↦ ⟨⟨_, hf n⟩, rfl⟩)

/-- The degree argument of Stichtenoth's Cor. 3.6.8, abstractly. If every finite subset of `E`
lies in some `F⟮α⟯` whose minimal polynomial stays irreducible over `F[θ] = F[X]/(p)`, then `p`
stays irreducible over `E`. -/
theorem irreducible_map_of_adjoin {p : F[X]} (hm : p.Monic) (hp : Irreducible p)
    (H : ∀ s : Finset E, ∃ α : E, IsIntegral F α ∧
      Irreducible ((minpoly F α).map (algebraMap F (AdjoinRoot p))) ∧
        ∀ x ∈ s, x ∈ F⟮α⟯) :
    Irreducible (p.map (algebraMap F E)) := by
  classical
  have : Fact (Irreducible p) := ⟨hp⟩
  have hpos : 0 < p.natDegree := natDegree_pos_iff_degree_pos.2 (degree_pos_of_irreducible hp)
  rw [(hm.map _).irreducible_iff_natDegree]
  refine ⟨fun h ↦ ?_, fun f g hf hg hfg ↦ ?_⟩
  · have := congrArg natDegree h
    rw [natDegree_map, natDegree_one] at this
    omega
  by_contra hne
  rw [not_or] at hne
  obtain ⟨hf0, hg0⟩ := hne
  let s : Finset E := (Finset.range (f.natDegree + 1)).image f.coeff ∪
    (Finset.range (g.natDegree + 1)).image g.coeff
  obtain ⟨α, hα, hirr, hs⟩ := H s
  set K1 := F⟮α⟯ with hK1
  have hc : ∀ q : E[X], (∀ i ≤ q.natDegree, q.coeff i ∈ s) →
      ∀ i, q.coeff i ∈ F⟮α⟯ := by
    intro q hq i
    by_cases hi : i ≤ q.natDegree
    · exact hs _ (hq i hi)
    · rw [coeff_eq_zero_of_natDegree_lt (by omega)]; exact zero_mem _
  obtain ⟨f1, rfl⟩ := exists_lift_of_coeff_mem K1 (hc f fun i hi ↦
    Finset.mem_union_left _
      (Finset.mem_image.2 ⟨i, Finset.mem_range.2 (Nat.lt_succ_of_le hi), rfl⟩))
  obtain ⟨g1, rfl⟩ := exists_lift_of_coeff_mem K1 (hc _ fun i hi ↦
    Finset.mem_union_right _
      (Finset.mem_image.2 ⟨i, Finset.mem_range.2 (Nat.lt_succ_of_le hi), rfl⟩))
  have hinj : Function.Injective (algebraMap K1 E) := (algebraMap K1 E).injective
  rw [natDegree_map_eq_of_injective hinj] at hf0 hg0
  have hfg1 : p.map (algebraMap F K1) = f1 * g1 := by
    apply map_injective _ hinj
    rw [Polynomial.map_map, ← IsScalarTower.algebraMap_eq, ← hfg, Polynomial.map_mul]
  -- the field `L' = F[θ][X]/(m)`
  let Lp := AdjoinRoot p
  let m := minpoly F α
  let m' := m.map (algebraMap F Lp)
  have : Fact (Irreducible m') := ⟨hirr⟩
  let L' := AdjoinRoot m'
  have hm' : m' ≠ 0 := hirr.ne_zero
  have hfinLp : FiniteDimensional F Lp := (AdjoinRoot.powerBasis hp.ne_zero).finite
  have hfinL' : FiniteDimensional Lp L' := (AdjoinRoot.powerBasis hm').finite
  have hdimLp : finrank F Lp = p.natDegree := by
    rw [(AdjoinRoot.powerBasis hp.ne_zero).finrank, AdjoinRoot.powerBasis_dim]
  have hdimL' : finrank Lp L' = m.natDegree := by
    rw [(AdjoinRoot.powerBasis hm').finrank, AdjoinRoot.powerBasis_dim, natDegree_map]
  have hdim : finrank F L' = p.natDegree * m.natDegree := by
    rw [← Module.finrank_mul_finrank F Lp L', hdimLp, hdimL']
  -- `α' = root m'` and `θ' = root p` in `L'`
  let α' : L' := AdjoinRoot.root m'
  have htow : algebraMap F L' = (algebraMap Lp L').comp (algebraMap F Lp) :=
    IsScalarTower.algebraMap_eq F Lp L'
  have hα' : m.eval₂ (Algebra.ofId F L') α' = 0 := by
    rw [Algebra.toRingHom_ofId, htow, ← eval₂_map]
    exact AdjoinRoot.eval₂_root m'
  let φ : K1 →ₐ[F] L' := (AdjoinRoot.liftAlgHom m (Algebra.ofId F L') α' hα').comp
    (adjoinRootEquivAdjoin F hα).symm.toAlgHom
  let θ' : L' := algebraMap Lp L' (AdjoinRoot.root p)
  have hθ' : aeval θ' p = 0 := by
    rw [show θ' = IsScalarTower.toAlgHom F Lp L' (AdjoinRoot.root p) from rfl, aeval_algHom_apply,
      AdjoinRoot.aeval_eq, AdjoinRoot.mk_self, map_zero]
  let _ : Algebra K1 L' := φ.toRingHom.toAlgebra
  have : IsScalarTower F K1 L' := IsScalarTower.of_algebraMap_eq fun x ↦ (φ.commutes x).symm
  have hroot : aeval θ' f1 = 0 ∨ aeval θ' g1 = 0 := by
    have : aeval θ' (p.map (algebraMap F K1)) = 0 := by rwa [aeval_map_algebraMap]
    rwa [hfg1, map_mul, mul_eq_zero] at this
  -- every element of `L'` lies in `K1⟮θ'⟯`
  have htop : K1⟮θ'⟯ = ⊤ := by
    have hq : ∀ q : F[X], aeval θ' q ∈ K1⟮θ'⟯ := fun q ↦ by
      rw [← aeval_map_algebraMap K1]
      exact algebra_adjoin_le_adjoin K1 {θ'} (aeval_mem_adjoin_singleton K1 θ')
    have hLp : ∀ z : Lp, algebraMap Lp L' z ∈ K1⟮θ'⟯ := fun z ↦ by
      induction z using AdjoinRoot.induction_on with
      | ih q =>
        rw [← AdjoinRoot.aeval_eq, show algebraMap Lp L' (aeval (AdjoinRoot.root p) q) =
          IsScalarTower.toAlgHom F Lp L' (aeval (AdjoinRoot.root p) q) from rfl,
          ← aeval_algHom_apply]
        exact hq q
    have hα'm : α' ∈ K1⟮θ'⟯ := by
      have : algebraMap K1 L' (AdjoinSimple.gen F α) = α' := by
        change φ (AdjoinSimple.gen F α) = α'
        simp only [φ, AlgHom.comp_apply]
        erw [adjoinRootEquivAdjoin_symm_apply_gen, AdjoinRoot.liftAlgHom_root]
      rw [← this]; exact IntermediateField.algebraMap_mem _ _
    refine eq_top_iff.2 fun y _ ↦ ?_
    induction y using AdjoinRoot.induction_on with
    | ih r =>
      rw [← AdjoinRoot.aeval_eq, aeval_eq_sum_range]
      exact sum_mem fun i _ ↦ by
        rw [Algebra.smul_def]
        exact mul_mem (hLp _) (pow_mem hα'm _)
  have key : ∀ h1 : K1[X], h1 ≠ 0 → aeval θ' h1 = 0 → p.natDegree * m.natDegree ≤
      m.natDegree * h1.natDegree := by
    intro h1 h0 hr
    have hint : IsIntegral K1 θ' := (isAlgebraic_iff_isIntegral).1 ⟨h1, h0, hr⟩
    have hle : finrank K1 L' ≤ h1.natDegree := by
      rw [← finrank_top', ← htop, adjoin.finrank hint]
      exact natDegree_le_natDegree (minpoly.degree_le_of_ne_zero K1 θ' h0 hr)
    have h2 : finrank F L' = m.natDegree * finrank K1 L' := by
      rw [← Module.finrank_mul_finrank F K1 L', adjoin.finrank hα]
    rw [← hdim, h2]
    exact Nat.mul_le_mul_left _ hle
  have hmpos : 0 < m.natDegree := minpoly.natDegree_pos hα
  have hdeg : p.natDegree = f1.natDegree + g1.natDegree := by
    have h := congrArg natDegree hfg1
    rwa [natDegree_map, natDegree_mul (fun h ↦ by simp [h] at hf0)
      (fun h ↦ by simp [h] at hg0)] at h
  have hf1 := Nat.pos_of_ne_zero hf0
  have hg1 := Nat.pos_of_ne_zero hg0
  rcases hroot with h | h
  · have := key f1 (fun h' ↦ by simp [h'] at hf0) h
    rw [hdeg] at this
    nlinarith
  · have := key g1 (fun h' ↦ by simp [h'] at hg0) h
    rw [hdeg] at this
    nlinarith

end VerifiedRisch
