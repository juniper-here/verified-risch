import RischTragerBronstein.Elementary.ConstDescent

/-!
# An elementary integral as a Liouville form over algebraic constants

If `f ∈ F` has an elementary integral, then `f = v′ + Σ cᵢ uᵢ′/uᵢ` in the algebraic closure `Ω` of
`F`, with constants `cᵢ` and with `v` and the `uᵢ` in the field that the constants of `Ω` generate
over `F` (`exists_liouville_algConst`). So a decision procedure over `F` only has to look at finite
extensions of `F` by constants.

The strong Liouville theorem gives such a form over the constants of some extension of `F`, which
may be transcendental. RTB's descent of constants specializes them to algebraic values, but its
theorem only keeps that the integral is elementary; here the form itself is kept. The steps are
those of RTB's `hasElementaryIntegral_of_liouville_constGen`, with its lemmas.
-/

open Polynomial Differential IntermediateField TensorProduct

namespace VerifiedRisch.R2

universe u

variable {F : Type u} [Field F] [Differential F] [CharZero F]

set_option maxHeartbeats 1600000 in
/-- **A Liouville form over algebraic constants.** -/
theorem exists_liouville_algConst {f : F} (h : HasElementaryIntegral f) :
    ∃ (v : AlgebraicClosure F) (L : List (AlgebraicClosure F × AlgebraicClosure F)),
      v ∈ adjoin F {c : AlgebraicClosure F | c′ = 0} ∧
      (∀ p ∈ L, p.1′ = 0 ∧ p.2 ≠ 0 ∧ p.2 ∈ adjoin F {c : AlgebraicClosure F | c′ = 0}) ∧
      algebraMap F (AlgebraicClosure F) f = v′ + (L.map fun p ↦ p.1 * logDeriv p.2).sum := by
  classical
  obtain ⟨E, _, _, _, _, hE, g, hg⟩ := h
  obtain ⟨M, _, _, _, _, l, hl, hgen, ι, s, c, u, v, hdata, heq⟩ :=
    exists_const_gen_liouville f (liouville_strong hE f g hg)
  have : CharZero (constants F) := ⟨fun a b hab ↦ by
    have := congrArg (fun z : constants F ↦ (z : F)) hab
    simpa using this⟩
  have hk : ∀ c : constants F, (algebraMap (constants F) F c)′ = 0 := fun c ↦ c.2
  have hkall : ∀ a : F, a′ = 0 → a ∈ Set.range (algebraMap (constants F) F) :=
    fun a ha ↦ ⟨⟨a, ha⟩, rfl⟩
  have hkM : ∀ c : constants F, (algebraMap (constants F) M c)′ = 0 := fun c ↦ by
    rw [IsScalarTower.algebraMap_apply (constants F) F M, deriv_algebraMap, hk, map_zero]
  -- the algebra of constants
  set S : Finset M := l.toFinset ∪ s.image c with hS
  have hSc : ∀ x ∈ S, x′ = 0 := by
    intro x hx
    rcases Finset.mem_union.1 hx with hx | hx
    · exact hl x (List.mem_toFinset.1 hx)
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hx
      exact (hdata i hi).1
  have hSgen : ∀ z : M, z ∈ adjoin F (S : Set M) := fun z ↦
    adjoin.mono F {x : M | x ∈ l} (S : Set M)
      (fun x hx ↦ Finset.mem_union_left _ (List.mem_toFinset.2 hx)) (hgen ▸ mem_top)
  set B := Algebra.adjoin (constants F) (S : Set M) with hB
  have hA : ∀ a : B, (B.val a)′ = 0 := by
    rintro ⟨a, ha⟩
    change a′ = 0
    induction ha using Algebra.adjoin_induction with
    | mem x hx => exact hSc x hx
    | algebraMap c => exact hkM c
    | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
    | mul x y _ _ hx hy => rw [Derivation.leibniz, hx, hy, smul_zero, smul_zero, add_zero]
  have : Algebra.FiniteType (constants F) B :=
    (Subalgebra.fg_iff_finiteType _).mp (Subalgebra.fg_adjoin_finset S)
  have hμ := pm_injective (K := F) (g := B.val) hk hkall hA Subtype.val_injective
  set μ := pm (K := F) B.val with hμdef
  have hμd : ∀ t, μ (dT hk _ t) = (μ t)′ := pm_dT _ hk hA
  have hrep : ∀ z : M, ∃ a b, μ b ≠ 0 ∧ z = μ a / μ b := by
    intro z
    obtain ⟨r, hr, t, ht, rfl⟩ := mem_adjoin_iff_div.mp (hSgen z)
    obtain ⟨a, rfl⟩ := exists_pm_eq (k := constants F) (K := F) (S : Set M) r hr
    obtain ⟨b, rfl⟩ := exists_pm_eq (k := constants F) (K := F) (S : Set M) t ht
    by_cases hb : μ b = 0
    · exact ⟨0, 1, by rw [map_one]; exact one_ne_zero, by
        rw [map_zero, zero_div]; exact (congrArg _ hb).trans (div_zero _)⟩
    · exact ⟨a, b, hb, rfl⟩
  choose nu de hde hrep using hrep
  let cA : ι → B := fun i ↦
    if hi : i ∈ s then ⟨c i, Algebra.subset_adjoin (Finset.mem_union_right _
      (Finset.mem_image_of_mem c hi))⟩ else 0
  have hcA : ∀ i ∈ s, μ (1 ⊗ₜ cA i) = c i := fun i hi ↦ by
    rw [hμdef, pm_tmul]; simp [cA, hi]
  -- the form, over `F ⊗ B`
  set LT : List ((F ⊗[constants F] B) × (F ⊗[constants F] B)) :=
    (s.toList.map fun i ↦ (1 ⊗ₜ cA i, nu (u i))) ++
      s.toList.map fun i ↦ (1 ⊗ₜ (-cA i), de (u i)) with hLT
  have hLT1 : ∀ p ∈ LT, μ p.2 ≠ 0 ∧ ∃ c : B, p.1 = 1 ⊗ₜ c := by
    intro p hp
    rcases List.mem_append.1 hp with hp | hp
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hp
      refine ⟨fun h0 ↦ (hdata i (Finset.mem_toList.1 hi)).2 ?_, _, rfl⟩
      rw [hrep (u i), h0, zero_div]
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hp
      exact ⟨hde _, _, rfl⟩
  have hLT2 : ((LT.map (Prod.map μ μ)).map fun p ↦ p.1 * logDeriv p.2).sum =
      ∑ i ∈ s, c i * logDeriv (u i) := by
    rw [hLT, List.map_append, List.map_append, List.sum_append, List.map_map, List.map_map,
      List.map_map, List.map_map, Finset.sum_map_toList, Finset.sum_map_toList,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have h1 : μ (nu (u i)) ≠ 0 := fun h0 ↦ (hdata i hi).2 (by rw [hrep (u i), h0, zero_div])
    simp only [Function.comp_apply, Prod.map_apply, TensorProduct.tmul_neg, map_neg, hcA i hi]
    conv_rhs => rw [hrep (u i), logDeriv_div _ _ h1 (hde _)]
    ring
  -- the cleared identity
  have hid : algebraMap F M f = (μ (nu v) / μ (de v))′ +
      ((LT.map (Prod.map μ μ)).map fun p ↦ p.1 * logDeriv p.2).sum := by
    rw [heq, hLT2, ← hrep v, add_comm]
  have hwM : ∀ p ∈ LT.map (Prod.map μ μ), p.2 ≠ 0 := by
    intro p hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    exact (hLT1 q hq).1
  have hpμ : μ (pL LT) = pL (LT.map (Prod.map μ μ)) := map_pL (μ : _ →+* M) LT
  have hclr := (liouville_clear (algebraMap F M f) (μ (nu v)) (μ (de v)) _ (hde v) hwM).mp hid
  have hET : (f ⊗ₜ[constants F] (1 : B)) * de v ^ 2 * pL LT =
      (dT hk _ (nu v) * de v - nu v * dT hk _ (de v)) * pL LT +
        de v ^ 2 * sL (dT hk _) LT := by
    apply hμ
    have hf : μ (f ⊗ₜ[constants F] (1 : B)) = algebraMap F M f := by
      rw [hμdef, pm_tmul]; simp
    have hs : μ (sL (dT hk _) LT) = sL (fun z : M ↦ z′) (LT.map (Prod.map μ μ)) :=
      map_sL (μ : _ →+* M) (dT hk _) (fun z : M ↦ z′) hμd LT
    rw [map_add, map_mul, map_mul, map_mul, map_sub, map_mul, map_mul, map_mul, map_pow,
      hf, hμd, hμd, hpμ, hs]
    exact hclr
  -- the specialization
  have ht0 : de v * pL LT ≠ 0 := by
    intro h0
    have := congrArg μ h0
    rw [map_mul, map_zero, hpμ] at this
    exact (mul_ne_zero (hde v) (pL_ne_zero _ hwM)) this
  obtain ⟨σ, hσc, hσne⟩ := exists_pm_ne_zero (K := F) (Ω := AlgebraicClosure F) hk hkall
    (de v * pL LT) ht0
  set ν := pm (K := F) σ with hνdef
  have hνd : ∀ t, ν (dT hk _ t) = (ν t)′ := pm_dT _ hk hσc
  have hpν : ν (pL LT) = pL (LT.map (Prod.map ν ν)) :=
    map_pL (ν : _ →+* AlgebraicClosure F) LT
  have hsν : ν (sL (dT hk _) LT) =
      sL (fun z : AlgebraicClosure F ↦ z′) (LT.map (Prod.map ν ν)) :=
    map_sL (ν : _ →+* AlgebraicClosure F) (dT hk _) (fun z ↦ z′) hνd LT
  rw [map_mul, hpν] at hσne
  have hνD : ν (de v) ≠ 0 := left_ne_zero_of_mul hσne
  have hνw : ∀ p ∈ LT.map (Prod.map ν ν), p.2 ≠ 0 :=
    pL_ne_zero_imp _ (right_ne_zero_of_mul hσne)
  have hνf : ν (f ⊗ₜ[constants F] (1 : B)) = algebraMap F (AlgebraicClosure F) f := by
    rw [hνdef, pm_tmul]; simp
  have hEΩ := congrArg ν hET
  rw [map_add, map_mul, map_mul, map_mul, map_sub, map_mul, map_mul, map_mul, map_pow,
    hνf, hνd, hνd, hpν, hsν] at hEΩ
  -- the values of `ν` lie over the constants
  have hνmem : ∀ t, ν t ∈ adjoin F {c : AlgebraicClosure F | c′ = 0} := fun t ↦ by
    induction t using TensorProduct.inductionOn with
    | tmul a b =>
      rw [hνdef, pm_tmul]
      exact mul_mem (IntermediateField.algebraMap_mem _ _) (subset_adjoin F _ (hσc b))
    | add x y hx hy => rw [map_add]; exact add_mem hx hy
  refine ⟨ν (nu v) / ν (de v), LT.map (Prod.map ν ν), div_mem (hνmem _) (hνmem _),
    fun p hp ↦ ⟨?_, hνw p hp, ?_⟩,
    (liouville_clear (algebraMap F (AlgebraicClosure F) f) (ν (nu v)) (ν (de v)) _ hνD hνw).mpr
      hEΩ⟩
  · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    obtain ⟨c, hc⟩ := (hLT1 q hq).2
    change (ν q.1)′ = 0
    rw [hc, hνdef, pm_tmul, map_one, one_mul]
    exact hσc c
  · obtain ⟨q, -, rfl⟩ := List.mem_map.mp hp
    exact hνmem _

end VerifiedRisch.R2
