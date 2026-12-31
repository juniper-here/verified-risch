import VerifiedRisch.PlaceInfCurve
import VerifiedRisch.R2InfDeg
import VerifiedRisch.PlaceSolve

/-!
# The space of the candidates for a solution

On a curve over `K(t)` with the basis `(o, es)` of the integral closure of `K[t]`, normal at infinity, `solSpace` lists a spanning set over `K` of the `y` with
`D y` integral over `K[t]` and `t⁻ᴺ y` without a pole over infinity: the `tʲ wᵢ / D` with `j ≤ N + deg D + eᵢ` (`solSpace_spec`).
-/

open Polynomial Differential

set_option linter.unusedSectionVars false

namespace VerifiedRisch.R2

open GPoly Ech

variable {α β : Type*}

/-- The `tʲ wᵢ / D` with `j ≤ N + deg D + eᵢ`. -/
def solSpace (O : COps α) (n : ℕ) (o : Ord α) (es : List ℤ) (T : ElCode α β) (D : GPoly α) (N : ℕ) : List β :=
  (List.range n).flatMap fun i ↦ (List.range (N + degZ O D + es.getD i 0 + 1).toNat).map fun j ↦
    T.ofEl (GPoly.mul O D o.1, rSmul O (GPoly.monomial O j O.one) (o.2.getD i []))

variable {K : Type*} [Field K] [Differential K] {O : COps α} (M : CField α K O)
  {L : Type*} [Field L] [Differential L] [Algebra K[X] L] [FaithfulSMul K[X] L] [NzUnit K L] [Algebra K L] [IsScalarTower K K[X] L]
  {F : Type*} [Field F] [Algebra K[X] F] [FaithfulSMul K[X] F] [Algebra F L] [IsScalarTower K[X] F L]

/-- `(o, es)` is a basis of the integral closure of `K[t]`, normal at infinity; `B` is the same basis over `F = K(t)`. -/
structure NBasis (θ : L) (k : ℕ) (o : Ord α) (es : List ℤ) (B : ND K F L (k + 1)) : Prop where
  len : o.2.length = k + 1
  supp : ∀ r ∈ o.2, rsem M r ∈ supp (k + 1)
  d0 : toPoly M o.1 ≠ 0
  det : (matOf M (k + 1) o.2).det ≠ 0
  int : ∀ x, x ∈ ordOf M θ k o ↔ IsIntegral K[X] x
  b : ∀ i : Fin (k + 1), B.b i = wv M θ k o i
  e : ∀ i : Fin (k + 1), B.e i = es.getD i 0

variable (K L) in
/-- The `y` with `D y` integral over `K[t]` and `t⁻ᴺ y` without a pole over infinity. -/
def solSub (D : K[X]) (N : ℕ) : Submodule K L where
  carrier := {y | IsIntegral K[X] (algebraMap K[X] L D * y) ∧ (zO K L : L) ^ N * y ∈ oInf K L}
  zero_mem' := by simp only [Set.mem_ofPred_eq, mul_zero]; exact ⟨isIntegral_zero, zero_mem _⟩
  add_mem' {x y} hx hy := by simp only [Set.mem_ofPred_eq, mul_add]; exact ⟨hx.1.add hy.1, add_mem hx.2 hy.2⟩
  smul_mem' c x hx := by
    simp only [Set.mem_ofPred_eq, mul_smul_comm]
    refine ⟨?_, (oInf K L).smul_mem hx.2 c⟩
    rw [Algebra.smul_def, IsScalarTower.algebraMap_apply K K[X] L]
    exact isIntegral_algebraMap.mul hx.1

omit [Differential K] [Differential L] in
/-- `D / t^(deg D)` is a unit at infinity. -/
lemma unit_infRing {D : K[X]} (hD : D ≠ 0) : ∃ u : F, u ≠ 0 ∧ u ∈ infRing K F ∧ u⁻¹ ∈ infRing K F ∧
    algebraMap K[X] F D = u * tE K F ^ D.natDegree := by
  have hc : (reflect D.natDegree D).coeff 0 ≠ 0 := by
    rw [coeff_reflect, revAt_le (Nat.zero_le _), Nat.sub_zero]
    exact leadingCoeff_ne_zero.2 hD
  exact ⟨_, zMap_ne_zero (ne_zero_of_coeff hc), zMap_mem_infRing _, inv_zMap_mem_infRing hc, (zMap_reflect _ _ le_rfl).symm⟩

variable {M} {N : ℕ} {Q : COps β} {Nm : CField β L Q} {θ : L} {k : ℕ} {T : ElCode α β} (hT : ElModel M Nm θ k T) {o : Ord α} {es : List ℤ}
  {B : ND K F L (k + 1)} (hB : NBasis M θ k o es B) {D : GPoly α} (hD : toPoly M D ≠ 0)

include hB hD in
/-- The condition at infinity for `Σ pᵢ wᵢ / D`. -/
lemma mem_oInf_sum_iff (p : Fin (k + 1) → K[X]) :
    (zO K L : L) ^ N * ((algebraMap K[X] L (toPoly M D))⁻¹ * ∑ i : Fin (k + 1), algebraMap K[X] L (p i) * wv M θ k o i) ∈ oInf K L ↔
      ∀ i, p i = 0 ∨ ((p i).natDegree : ℤ) ≤ N + (toPoly M D).natDegree + es.getD i 0 := by
  obtain ⟨u, hu0, hu, hu', hDu⟩ := unit_infRing (F := F) hD
  set d := (toPoly M D).natDegree
  have hz : (zO K L : L) = algebraMap F L (tE K F)⁻¹ := by
    rw [tE_inv_tower]; exact zMap_X
  have e1 : (zO K L : L) ^ N * ((algebraMap K[X] L (toPoly M D))⁻¹ * ∑ i : Fin (k + 1), algebraMap K[X] L (p i) * wv M θ k o i) =
      ∑ i, algebraMap F L ((tE K F)⁻¹ ^ N * (algebraMap K[X] F (toPoly M D))⁻¹ * algebraMap K[X] F (p i)) * B.b i := by
    rw [hz, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hB.b, map_mul, map_mul, map_pow, map_inv₀ _ (algebraMap K[X] F (toPoly M D)), ← IsScalarTower.algebraMap_apply,
      ← IsScalarTower.algebraMap_apply]
    ring
  rw [e1]
  refine (B.norm _).trans (forall_congr' fun i ↦ ?_)
  rw [hB.e, ← poly_mul_mem_infRing_iff (E := F) (p i) (N + d + es.getD i 0), hDu]
  have ht : tE K F ≠ 0 := tE_ne_zero
  have e2 : (tE K F)⁻¹ ^ N * (u * tE K F ^ d)⁻¹ * algebraMap K[X] F (p i) * tE K F ^ (-es.getD i 0) =
      algebraMap K[X] F (p i) * tE K F ^ (-(N + d + es.getD i 0)) * u⁻¹ := by
    rw [neg_add, neg_add, zpow_add₀ ht, zpow_add₀ ht, zpow_neg _ (d : ℤ), zpow_neg _ (N : ℤ), zpow_natCast, zpow_natCast, mul_inv, inv_pow]; ring
  rw [e2]
  exact mul_unit_mem_iff (inv_ne_zero hu0) hu' (by rwa [inv_inv])

include hT hB hD in
/-- The codes. -/
lemma sem_solSpace_elt (i j : ℕ) (hi : i < k + 1) :
    Nm.sem (T.ofEl (GPoly.mul O D o.1, rSmul O (GPoly.monomial O j O.one) (o.2.getD i []))) =
      (algebraMap K[X] L (toPoly M D))⁻¹ * (algebraMap K[X] L (X ^ j) * wv M θ k o i) := by
  have hm : toPoly M (GPoly.monomial O j O.one) = X ^ j := by simp [M.sem_one]
  have hr : rsem M (o.2.getD i []) ∈ supp (k + 1) := by
    have hi' : i < o.2.length := by rw [hB.len]; exact hi
    rw [List.getD_eq_getElem _ _ hi']; exact hB.supp _ (List.getElem_mem hi')
  rw [hT.of_sem, esem_eq_div, toPoly_mul, ev_rSmul, hm, wv_eq_inv, map_mul]
  · field_simp
  · refine ⟨by rw [toPoly_mul]; exact mul_ne_zero hD hB.d0, ?_⟩
    rw [rsem_rSmul]
    exact fun j hj ↦ by rw [Pi.smul_apply, hr j hj, smul_zero]

/-- A combination over `K` as a combination of codes. -/
lemma exists_ysum_of_mem_span (Nm : CField β L Q) (l : List β) {y : L} (hy : y ∈ Submodule.span K {x | ∃ b ∈ l, Nm.sem b = x}) :
    ∃ x : ℕ → K, y = ysum Nm x l := by
  have : {x | ∃ b ∈ l, Nm.sem b = x} = Set.range fun i : Fin l.length ↦ Nm.sem (l.getD i Q.zero) := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_range]
    constructor
    · rintro ⟨b, hb, rfl⟩
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hb
      exact ⟨⟨i, hi⟩, by rw [List.getD_eq_getElem _ _ hi]⟩
    · rintro ⟨i, rfl⟩
      exact ⟨_, by rw [List.getD_eq_getElem _ _ i.2]; exact List.getElem_mem _, rfl⟩
  rw [this, Submodule.mem_span_range_iff_exists_fun] at hy
  obtain ⟨c, rfl⟩ := hy
  refine ⟨fun i ↦ if h : i < l.length then c ⟨i, h⟩ else 0, ?_⟩
  rw [ysum, Finset.sum_range]
  exact Finset.sum_congr rfl fun i _ ↦ by simp

include hT hB hD in
/-- **`solSpace` spans the space of candidates.** -/
theorem solSpace_spec : (∀ b ∈ solSpace O (k + 1) o es T D N, Nm.sem b ∈ solSub K L (toPoly M D) N) ∧
    ∀ y ∈ solSub K L (toPoly M D) N, ∃ x : ℕ → K, y = ysum Nm x (solSpace O (k + 1) o es T D N) := by
  have hD0 : algebraMap K[X] L (toPoly M D) ≠ 0 := (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective K[X] L)).2 hD
  have hdZ : degZ O D = (toPoly M D).natDegree := degZ_of_ne M D hD
  constructor
  · intro b hb
    simp only [solSpace, List.mem_flatMap, List.mem_map, List.mem_range] at hb
    obtain ⟨i, hi, j, hj, rfl⟩ := hb
    rw [sem_solSpace_elt hT hB hD i j hi]
    constructor
    · rw [mul_inv_cancel_left₀ hD0, ← hB.int, ← Algebra.smul_def]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩)
    · have h := (mem_oInf_sum_iff (N := N) hB hD (Pi.single ⟨i, hi⟩ (X ^ j))).2 fun l ↦ by
        by_cases hl : l = ⟨i, hi⟩
        · subst hl
          rw [Pi.single_eq_same, natDegree_X_pow]
          right; rw [← hdZ]; dsimp only; omega
        · left; exact Pi.single_eq_of_ne hl _
      rwa [Finset.sum_eq_single ⟨i, hi⟩ (fun l _ hl ↦ by rw [Pi.single_eq_of_ne hl, map_zero, zero_mul]) (by simp), Pi.single_eq_same] at h
  · rintro y ⟨h1, h2⟩
    obtain ⟨c, hc⟩ := (mem_ordOf_iff o _).1 ((hB.int _).2 h1)
    have hy : y = (algebraMap K[X] L (toPoly M D))⁻¹ * ∑ i : Fin (k + 1), algebraMap K[X] L (c i) * wv M θ k o i := by
      rw [eq_inv_mul_iff_mul_eq₀ hD0, hc, Finset.sum_range]
      exact Finset.sum_congr rfl fun i _ ↦ Algebra.smul_def _ _
    have h3 := (mem_oInf_sum_iff (N := N) hB hD fun i ↦ c i).1 (by rw [← hy]; exact h2)
    refine exists_ysum_of_mem_span Nm _ ?_
    rw [hy, Finset.mul_sum]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    rcases h3 i with h0 | hdeg
    · rw [h0, map_zero, zero_mul, mul_zero]; exact Submodule.zero_mem _
    · nth_rewrite 1 [(c i).as_sum_range_C_mul_X_pow]
      rw [map_sum, Finset.sum_mul, Finset.mul_sum]
      refine Submodule.sum_mem _ fun j hj ↦ ?_
      have e : (algebraMap K[X] L (toPoly M D))⁻¹ * (algebraMap K[X] L (C ((c i).coeff j) * X ^ j) * wv M θ k o i) =
          (c i).coeff j • ((algebraMap K[X] L (toPoly M D))⁻¹ * (algebraMap K[X] L (X ^ j) * wv M θ k o i)) := by
        rw [Algebra.smul_def, IsScalarTower.algebraMap_apply K K[X] L, map_mul]
        change _ = algebraMap K[X] L (C _) * _
        ring
      rw [e]
      refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, ?_, sem_solSpace_elt hT hB hD i j i.2⟩)
      simp only [solSpace, List.mem_flatMap, List.mem_map, List.mem_range]
      refine ⟨i, i.2, j, ?_, rfl⟩
      rw [hdZ]; have := Finset.mem_range.1 hj; omega

end VerifiedRisch.R2
