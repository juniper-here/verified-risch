import VerifiedRisch.EllRelCS
import VerifiedRisch.KerBasis
import RischTragerBronstein.Mixed.IndepLift

/-!
# One level of the relation recursion, for any number of points

Setting (as RTB's `FFHeight.lvlI`): a field `K` embedded in `K'(X)` (`Algebra K (RatFunc K')`), with
executable codes `fr : K → Fr K'` of the embedding. A curve `y² = x³ + a x + b` over `K` and point
codes `p₁, …, pᵣ` are lifted to a polynomial model over `K'(X)` (RTB's `liftM`, `liftPt`, by the
injective hom `ΛL`). Then:

* the lifted curve is **not constant up to scaling** (`csData = none`): the relations are the kernel
  of the exact Gram matrix on its minimal model (`EllRelGen`), as a spanning list (`kerBasis`);
* it **is** (`csData = some (v, a′, b′)`): the points descend to `E_{a′,b′}(K′)` (`descPt`) and the
  relations are those of the descended points, computed by the next level `rec`.

The answer is the space of relations **modulo a subgroup `H`**: `HStep` is `0` in the first case and
the pull-back of the next level's subgroup in the second. With `relBase`/`HBase` (everything) at the
constants, the recursion gives the relations modulo the points that descend to the constants.

**`relStep_spec`**: if `rec` is correct for `H′` (`RelSpec rec H′`), then `relStep fr rec` is
correct for `HStep fr hfr H′`. **`relBase_spec`**: the base case.
-/

open Polynomial WeierstrassCurve WeierstrassCurve.Affine

namespace VerifiedRisch.EllRelStep

set_option linter.unusedSectionVars false

open FFHeight ExH EllGoodRed EllHeightC EllMinModel EllRelGen EllRelCS KerBasis

/-- All entries are `some`. -/
def allSome {α : Type*} {r : ℕ} (f : Fin r → Option α) : Option (Fin r → α) :=
  if h : ∀ i, (f i).isSome then some (fun i ↦ (f i).get (h i)) else none

lemma allSome_some {α : Type*} {r : ℕ} {f : Fin r → Option α} {g : Fin r → α}
    (h : allSome f = some g) (i : Fin r) : f i = some (g i) := by
  unfold allSome at h
  split_ifs at h with hs
  cases h
  simp

lemma allSome_isSome {α : Type*} {r : ℕ} {f : Fin r → Option α} (h : ∀ i, (f i).isSome) :
    (allSome f).isSome := by
  unfold allSome; simp [h]

/-- The standard basis of `ℚʳ`. -/
def stdBasis (r : ℕ) : List (Fin r → ℚ) := (List.finRange r).map fun i ↦ Pi.single i 1

lemma span_stdBasis (r : ℕ) : Submodule.span ℚ {v | v ∈ stdBasis r} = ⊤ := by
  rw [eq_top_iff, ← (Pi.basisFun ℚ (Fin r)).span_eq]
  apply Submodule.span_mono
  rintro _ ⟨i, rfl⟩
  simp [stdBasis]

/-- The base: everything is a relation (modulo everything). -/
def relBase {L : Type*} (_a _b : L) (r : ℕ) (_p : Fin r → Option (L × L)) : List (Fin r → ℚ) :=
  stdBasis r

section Spec

open scoped Classical

/-- Subgroups of `E_{a,b}(L)`, for the group law with classical decidable equality (fixed here, so
that a field with its own decidable equality does not change the group). -/
abbrev SubG {L : Type*} [Field L] (a b : L) : Type _ := AddSubgroup (shortF a b).toAffine.Point

/-- **Correctness of a relation procedure modulo a subgroup `H`**: for every curve and point codes, an
integer vector lies in the `ℚ`-span of the output iff some positive multiple of the combination of
the points lies in `H`. -/
def RelSpec {L : Type*} [Field L] (rel : L → L → (r : ℕ) → (Fin r → Option (L × L)) →
    List (Fin r → ℚ)) (H : (a b : L) → SubG a b) : Prop :=
  ∀ (a b : L), 4 * a ^ 3 + 27 * b ^ 2 ≠ 0 → ∀ (r : ℕ) (p : Fin r → Option (L × L))
    (P : Fin r → (shortF a b).toAffine.Point), (∀ i, RelC a b (p i) (P i)) → ∀ m : Fin r → ℤ,
    ((fun j ↦ (m j : ℚ)) ∈ Submodule.span ℚ {v | v ∈ rel a b r p} ↔
      ∃ k : ℕ, 0 < k ∧ k • GramKernel.comb P m ∈ H a b)

/-- The base subgroup: everything. -/
noncomputable def HBase {L : Type*} [Field L] (a b : L) : SubG a b := ⊤

theorem relBase_spec {L : Type*} [Field L] : RelSpec (relBase (L := L)) HBase := by
  intro a b _ r p P _ m
  simp only [relBase, span_stdBasis, Submodule.mem_top, HBase, AddSubgroup.mem_top, and_true,
    true_iff]
  exact ⟨1, one_pos⟩

variable {K K' : Type*} [Field K] [CharZero K] [Field K'] [CharZero K'] [Algebra K (RatFunc K')]

local notation "ι" => algebraMap K'[X] (RatFunc K')

variable (fr : K → Fr K') (hfr : ∀ z : K, Fr.ok (fr z) ∧ Fr.val (fr z) = algebraMap K (RatFunc K') z)

/-- **The subgroup at a level**: `0` when the lifted curve is not constant up to scaling; otherwise
the points whose lift comes from the next level's subgroup. -/
noncomputable def HStep (H' : (a b : K') → SubG a b) (a b : K) : SubG a b :=
  match h : csData (liftM fr a b).1 (liftM fr a b).2.1 with
  | some (_, a', b') =>
    ((H' a' b').map (ΦCS (Fr.ι_ne (cs_eqs h).1) (cs_eqs h).2.1 (cs_eqs h).2.2)).comap
      (ΛL fr hfr a b)
  | none => ⊥

end Spec

section Step

variable {K K' : Type*} [Field K] [CharZero K] [Field K'] [DecidableEq K'] [CharZero K']
  [Algebra K (RatFunc K')]

/-- **One level of the relation procedure.** -/
def relStep (fr : K → Fr K')
    (rec : K' → K' → (r : ℕ) → (Fin r → Option (K' × K')) → List (Fin r → ℚ)) (a b : K) (r : ℕ)
    (p : Fin r → Option (K × K)) : List (Fin r → ℚ) :=
  let M := liftM fr a b
  let o : Fin r → PtC K' := fun i ↦ liftPt fr M.2.2 (p i)
  match csData M.1 M.2.1 with
  | some (v, a', b') =>
    match allSome (fun i ↦ descPt v (o i)) with
    | some p' => rec a' b' r p'
    | none => []
  | none =>
    let mm := minC (cdeg M.1 + cdeg M.2.1 + 1) M.1 M.2.1
    kerBasis (gramC mm.1 mm.2.1 (fun i ↦ scalePtC mm.2.2 (o i)))

end Step

section Proof

open scoped Classical

variable {K K' : Type*} [Field K] [CharZero K] [Field K'] [CharZero K'] [Algebra K (RatFunc K')]

variable (fr : K → Fr K') (hfr : ∀ z : K, Fr.ok (fr z) ∧ Fr.val (fr z) = algebraMap K (RatFunc K') z)

local notation "ι" => algebraMap K'[X] (RatFunc K')

lemma HStep_none (H' : (a b : K') → SubG a b) {a b : K}
    (h : csData (liftM fr a b).1 (liftM fr a b).2.1 = none) : HStep fr hfr H' a b = ⊥ := by
  unfold HStep
  split
  · next h₀ => rw [h] at h₀; cases h₀
  · rfl

lemma HStep_some (H' : (a b : K') → SubG a b) {a b : K}
    {v : CPoly K'} {a' b' : K'} (h : csData (liftM fr a b).1 (liftM fr a b).2.1 = some (v, a', b')) :
    HStep fr hfr H' a b =
      ((H' a' b').map (ΦCS (Fr.ι_ne (cs_eqs h).1) (cs_eqs h).2.1 (cs_eqs h).2.2)).comap
        (ΛL fr hfr a b) := by
  unfold HStep
  split
  · next v₀ a₀ b₀ h₀ =>
    rw [h] at h₀
    obtain ⟨rfl, rfl, rfl⟩ : v = v₀ ∧ a' = a₀ ∧ b' = b₀ := by
      simpa only [Option.some.injEq, Prod.mk.injEq] using h₀
    rfl
  · next h₀ => rw [h] at h₀; cases h₀

/-- **One level is correct**, given a correct next level. -/
theorem relStep_spec (rec : K' → K' → (r : ℕ) → (Fin r → Option (K' × K')) → List (Fin r → ℚ))
    (H' : (a b : K') → SubG a b) (hrec : RelSpec rec H')
    [DecidableEq K'] :
    RelSpec (relStep fr rec) (HStep fr hfr H') := by
  intro a b hΔ r p P hRC m
  obtain rfl : ‹DecidableEq K'› = fun a b ↦ Classical.propDecidable (a = b) := Subsingleton.elim _ _
  have hΔM := liftM_disc fr hfr a b hΔ
  obtain ⟨φ, hφ⟩ : ∃ φ : (shortF a b).toAffine.Point →+
      (shortW (CPoly.toPoly (liftM fr a b).1) (CPoly.toPoly (liftM fr a b).2.1)).toAffine.Point,
      φ = ΛL fr hfr a b := ⟨_, rfl⟩
  have hinj : Function.Injective φ := by rw [hφ]; exact ΛL_injective fr hfr a b
  have hR : ∀ i, FFHeight.Rel _ _ (liftPt fr (liftM fr a b).2.2 (p i)) (φ (P i)) := fun i ↦ by
    rw [hφ]; exact rel_ΛL fr hfr a b (p i) (P i) (hRC i)
  rcases hcs : csData (liftM fr a b).1 (liftM fr a b).2.1 with _ | ⟨v, a', b'⟩
  · -- not constant up to scaling: the Gram kernel
    rw [HStep_none fr hfr H' hcs]
    have hncs : ¬ConstScale (CPoly.toPoly (liftM fr a b).1) (CPoly.toPoly (liftM fr a b).2.1) := by
      rw [← csData_isSome_iff _ _ hΔM, hcs]; simp
    have hrel : relStep fr rec a b r p = kerBasis (gramC
        (minC (cdeg (liftM fr a b).1 + cdeg (liftM fr a b).2.1 + 1) (liftM fr a b).1
          (liftM fr a b).2.1).1
        (minC (cdeg (liftM fr a b).1 + cdeg (liftM fr a b).2.1 + 1) (liftM fr a b).1
          (liftM fr a b).2.1).2.1
        (fun i ↦ scalePtC (minC (cdeg (liftM fr a b).1 + cdeg (liftM fr a b).2.1 + 1)
          (liftM fr a b).1 (liftM fr a b).2.1).2.2 (liftPt fr (liftM fr a b).2.2 (p i)))) := by
      unfold relStep; simp only [hcs]
    rw [hrel]
    erw [span_kerBasis, mem_kerG]
    have key := torsion_comb_iff_gramC_gen _ _ hΔM hncs (liftM fr a b).1 (liftM fr a b).2.1 rfl rfl
      (cdeg (liftM fr a b).1 + cdeg (liftM fr a b).2.1 + 1)
      (by rw [cdeg_spec, cdeg_spec]; omega) _ (fun i ↦ φ (P i)) hR m
    rw [GramKernel.torsion_comb_map φ hinj P (fun i ↦ φ (P i)) (fun _ ↦ rfl) m] at key
    simp only [AddSubgroup.mem_bot]
    rw [key]
    simp only [funext_iff, Matrix.mulVec, dotProduct, Pi.zero_apply]
  · -- constant up to scaling: descend and recurse
    rw [HStep_some fr hfr H' hcs]
    obtain ⟨hv, hA, hB⟩ := cs_eqs hcs
    have hΔ' := disc_cs hcs hΔM
    have hu := Fr.ι_ne hv
    have hsome : ∀ i, (descPt v (liftPt fr (liftM fr a b).2.2 (p i))).isSome := fun i ↦
      descPt_complete v hv hA hB hΔ' hu _ _ (hR i)
    obtain ⟨p', hp'⟩ := Option.isSome_iff_exists.mp (allSome_isSome hsome)
    have hrel : relStep fr rec a b r p = rec a' b' r p' := by
      unfold relStep; simp only [hcs, hp']
    rw [hrel]
    have hd : ∀ i, ∃ Q, RelC a' b' (p' i) Q ∧ ΦCS hu hA hB Q = φ (P i) := fun i ↦
      descPt_sound v hv hA hB hΔ' hu _ (p' i) (allSome_some hp' i) _ (hR i)
    choose P' hP'R hP'Φ using hd
    rw [hrec a' b' hΔ' r p' P' hP'R m]
    obtain ⟨ψ, hψ⟩ : ∃ ψ : (shortF a' b').toAffine.Point →+
        (shortW (CPoly.toPoly (liftM fr a b).1) (CPoly.toPoly (liftM fr a b).2.1)).toAffine.Point,
        ψ = ΦCS hu hA hB := ⟨_, rfl⟩
    have hψinj : Function.Injective ψ := by rw [hψ]; exact ΦCS_injective hu hA hB
    have hψP : ∀ i, ψ (P' i) = φ (P i) := fun i ↦ by rw [hψ]; exact hP'Φ i
    have hc : φ (GramKernel.comb P m) = ψ (GramKernel.comb P' m) := by
      simp only [GramKernel.comb, map_sum, map_zsmul, hψP]
    refine exists_congr fun k ↦ and_congr_right fun _ ↦ ?_
    rw [AddSubgroup.mem_comap, ← hφ, ← hψ, AddSubgroup.mem_map, map_nsmul, hc, ← map_nsmul]
    exact ⟨fun h ↦ ⟨_, h, rfl⟩, fun ⟨y, hy, hye⟩ ↦ hψinj hye ▸ hy⟩

end Proof

end VerifiedRisch.EllRelStep
