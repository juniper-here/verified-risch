import VerifiedRisch.RdeBarFacts

/-!
# The right side of the Risch equation on the curve, over `K̄`

For `w = Σ cⱼ bⱼ` with constants `cⱼ ∈ K`, the image of `w` over `K̄` is `W(x, y)/Q_b(x)` with
`Q_b = qbCode bs` the product of the denominators of the `bⱼ`, and the degrees of `W` bounded by
`dwOf bs` (`rhs_bar`).
-/

open Polynomial CPoly Differential IntermediateField Curves

set_option linter.unusedSectionVars false

namespace VerifiedRisch

/-- A ring hom carries a combination to the combination of the images. -/
lemma map_combo {R T : Type*} [CommSemiring R] [CommSemiring T] (g : R →+* T) :
    ∀ cs bs : List R, g (combo cs bs) = combo (cs.map g) (bs.map g)
  | [], _ => by simp
  | _ :: _, [] => by simp [combo]
  | c :: cs, b :: bs => by simp [combo_cons, map_combo g cs bs]

lemma comDen_length {α : Type*} (O : COps α) :
    ∀ bs : List (GFrac α), (comDen O bs).2.length = bs.length
  | [] => rfl
  | b :: bs => by simp [comDen, comDen_length O bs]

namespace CurveBar

open Nf

variable {f : CPoly ℚ} [Fact (Irreducible (toPoly f))] {C0 : Curves.CurveProb (NFC.NF f)}

lemma le_maxLen {β : Type*} {l : List (List β)} {x : List β} (hx : x ∈ l) : x.length ≤ maxLen l :=
  le_foldr_max _ _ (List.mem_map_of_mem hx)

lemma tp_qbCode (bs : List (GPoly (GFrac (NFK.NF f)))) :
    CPoly.toPoly (qbCode f bs) = (bs.map fun b ↦ CPoly.toPoly (bDen f b)).prod := by
  induction bs with
  | nil =>
    rw [qbCode, List.map_nil, List.foldr_nil, ← toPoly_nfM]
    simp [(nfRischField f).M.sem_one]
  | cons b bs ih =>
    rw [List.map_cons, List.prod_cons, ← ih, ← toPoly_nfM, ← toPoly_nfM, ← toPoly_nfM, qbCode,
      List.map_cons, List.foldr_cons, GPoly.toPoly_mul]
    rfl

lemma toPoly_D_bar (b : GPoly (GFrac (NFK.NF f))) :
    (CPoly.toPoly (probOf f C0 b).D).map (ιb f) =
      (CPoly.toPoly (bDen f b)).map (algebraMap (NFK.NF f) (Kbar f)) := by
  change (CPoly.toPoly (List.map (nfConv f).toRingHom (bDen f b))).map (ιb f) = _
  rw [CPoly.DegCert.toPoly_mapL, Polynomial.map_map]
  congr 1
  ext c
  exact ιb_nfConv c

lemma toPoly_D_ne (b : GPoly (GFrac (NFK.NF f))) :
    (CPoly.toPoly (probOf f C0 b).D).map (ιb f) ≠ 0 := by
  rw [toPoly_D_bar, Ne, Polynomial.map_eq_zero_iff (algebraMap (NFK.NF f) (Kbar f)).injective]
  exact (comDen_probOf_ne f b).1

lemma coeff_A_bar (bs : List (GPoly (GFrac (NFK.NF f)))) (b : GPoly (GFrac (NFK.NF f)))
    (hb : b ∈ bs) (i : ℕ)
    (h : ((Sup.toB (probOf f C0 b).A).map (mapRingHom (ιb f))).coeff i ≠ 0) :
    (((Sup.toB (probOf f C0 b).A).map (mapRingHom (ιb f))).coeff i).natDegree + C0.k * i ≤
      (bs.map fun b ↦ maxLen (bNums f b)).foldr max 0 + C0.k * maxLen bs := by
  rw [coeff_map, coe_mapRingHom] at h ⊢
  rw [natDegree_map_eq_of_injective (ιb f).injective]
  have hA : (probOf f C0 b).A = ((bNums f b).map (·.map (nfkToNfc f))).map CPoly.trim := rfl
  rw [Sup.coeff_toB, hA] at h ⊢
  have hi : i < (bNums f b).length := by
    by_contra hc
    rw [List.getD_eq_default _ _ (by simpa using hc)] at h
    exact h (by simp [CPoly.toPoly])
  have hlen : (bNums f b).length = b.length := by
    rw [bNums, comDen_length, List.length_map]
  rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map, List.getElem_map,
    toPoly_trim]
  have h1 := Curves.natDegree_toPoly_le_length (((bNums f b)[i]).map (nfkToNfc f))
  rw [List.length_map] at h1
  have h2 := le_maxLen (List.getElem_mem hi)
  have h3 := le_foldr_max _ _ (List.mem_map_of_mem (f := fun b ↦ maxLen (bNums f b)) hb)
  have h4 : i ≤ maxLen bs := by have := le_maxLen hb; omega
  have h5 := Nat.mul_le_mul_left C0.k h4
  omega

variable (hS : C0.shapeOK = true) (habs : AbsIrr f C0)
  [Fact (Irreducible (FbarX f C0))] [Fact (FbarX f C0).Monic]
  [Fact (Irreducible (FX f C0))] [Fact (FX f C0).Monic]

attribute [local instance] ρAlg

/-- **The right side over `K̄`**: `Σ cⱼ bⱼ` times `Q_b(x)` is `W(x, y)`, with
`deg Wᵢ + k i ≤ dwOf bs`. -/
theorem rhs_bar (bs : List (GPoly (GFrac (NFK.NF f)))) (cs : List (NFK.NF f)) :
    ∃ W : (Kbar f)[X][X], ψbar f C0 (combo (cs.map (algebraMap (NFK.NF f) (LC f C0)))
        (bs.map (ML f C0).sem)) * aeval (curveBar hS habs).x
          ((CPoly.toPoly (qbCode f bs)).map (algebraMap (NFK.NF f) (Kbar f))) =
        (curveBar hS habs).evXY W ∧
      ∀ i, W.coeff i ≠ 0 → (W.coeff i).natDegree + C0.k * i ≤ dwOf f C0 bs := by
  set S := curveBar hS habs
  set l : List (Ebar f C0 × (Kbar f)[X][X] × (Kbar f)[X]) := bs.map fun b ↦
    (ψbar f C0 ((ML f C0).sem b), (Sup.toB (probOf f C0 b).A).map (mapRingHom (ιb f)),
      (CPoly.toPoly (probOf f C0 b).D).map (ιb f)) with hl
  obtain ⟨W, hW, hbd⟩ := combo_frac_curve S C0.k
    ((bs.map fun b ↦ maxLen (bNums f b)).foldr max 0 + C0.k * maxLen bs) l
    (cs.map (algebraMap (NFK.NF f) (Kbar f)))
    (fun t ht ↦ by
      obtain ⟨b, -, rfl⟩ := List.mem_map.1 ht
      dsimp only
      rw [ψbar_sem hS habs b]
      exact div_mul_cancel₀ _ (S.aeval_x_ne_zero _ (toPoly_D_ne b)))
    (fun t ht i hi ↦ by
      obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ht
      exact coeff_A_bar bs b hb i hi)
  have hQ : (CPoly.toPoly (qbCode f bs)).map (algebraMap (NFK.NF f) (Kbar f)) =
      (l.map (·.2.2)).prod := by
    rw [tp_qbCode, Polynomial.map_list_prod, hl, List.map_map, List.map_map]
    congr 1
    refine List.map_congr_left fun b _ ↦ ?_
    exact (toPoly_D_bar b).symm
  have hψ : ψbar f C0 (combo (cs.map (algebraMap (NFK.NF f) (LC f C0))) (bs.map (ML f C0).sem)) =
      combo ((cs.map (algebraMap (NFK.NF f) (Kbar f))).map (algebraMap (Kbar f) (Ebar f C0)))
        (l.map (·.1)) := by
    change (ψbar f C0).toRingHom _ = _
    rw [map_combo, hl, List.map_map, List.map_map, List.map_map, List.map_map]
    congr 1
    refine List.map_congr_left fun c _ ↦ ?_
    exact ψbar_const c
  refine ⟨W, by rw [hψ, hQ]; exact hW, fun i hi ↦ (hbd i hi).trans ?_⟩
  have hs : (l.map fun t ↦ t.2.2.natDegree).sum ≤ (bs.map fun b ↦ (bDen f b).length).sum := by
    rw [hl, List.map_map]
    refine List.sum_le_sum fun b _ ↦ ?_
    dsimp only [Function.comp_apply]
    rw [toPoly_D_bar, natDegree_map_eq_of_injective (algebraMap (NFK.NF f) (Kbar f)).injective]
    exact (Curves.natDegree_toPoly_le_length _).trans (Nat.sub_le _ _)
  unfold dwOf
  omega

end CurveBar

end VerifiedRisch
