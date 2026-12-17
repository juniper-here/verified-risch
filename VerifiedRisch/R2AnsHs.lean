import VerifiedRisch.R2AnsCode
import VerifiedRisch.R2IdealLat
import VerifiedRisch.RdeSpan
import VerifiedRisch.R2ElSpec
import VerifiedRisch.R2RdeAnsRows
import VerifiedRisch.R2AnsFin

/-!
# Step 7 proofs: what `ansHs` and `ansQ` denote

* `esem_ansH`: the ansatz basis element for `(i, j)` is `xʲ wᵢ / Q`;
* `combo_ansHs`: a combination of the basis, with coefficients listed by `ansDs`, is the double
  sum `Σᵢ Σⱼ cᵢⱼ xʲ wᵢ / Q`;
* `ansQ_spec`: `Q = g · fqᴮⁱ`, `g` a nonzero combination of `H` and `H′` (what `ans_fin` needs),
  `H` a nonzero common multiple of the denominators of the `gₘ`.
-/

open Polynomial

namespace VerifiedRisch.R2

set_option linter.unusedSectionVars false

open GPoly Ech

variable {α K : Type*} [Field K] [Differential K] {O : COps α} (M : CField α K O)
variable {L : Type*} [Field L] [Algebra K[X] L] [FaithfulSMul K[X] L] {θ : L} {k : ℕ}

local notation "tp" => GPoly.toPoly M

/-- `ofW o (q, c)` denotes `Σ cₘ wₘ / q`. -/
lemma esem_ofW (o : Ord α) (hl : o.2.length = k + 1) (q : GPoly α) (c : Row α)
    (hq : tp q ≠ 0) (ho : tp o.1 ≠ 0) :
    esem M θ k (ofW O o (q, c)) * algebraMap K[X] L (tp q) =
      ∑ m ∈ Finset.range (k + 1), algebraMap K[X] L (rsem M c m) * wv M θ k o m := by
  have inj := FaithfulSMul.algebraMap_injective K[X] L
  have hq' : algebraMap K[X] L (tp q) ≠ 0 := (map_ne_zero_iff _ inj).2 hq
  have ho' : algebraMap K[X] L (tp o.1) ≠ 0 := (map_ne_zero_iff _ inj).2 ho
  have hR : ∑ m ∈ Finset.range (k + 1), algebraMap K[X] L (rsem M c m) * wv M θ k o m =
      (algebraMap K[X] L (tp o.1))⁻¹ * ∑ m ∈ Finset.range (k + 1),
        algebraMap K[X] L (rsem M c m) * ev M θ (k + 1) (o.2.getD m []) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by rw [wv_eq_inv]; ring
  rw [hR, esem_eq_div, ofW, GPoly.toPoly_mul, map_mul, ev_lcomb, hl]
  field_simp

/-- The coordinates of the unit row `xʲ eᵢ`. -/
lemma rsem_unit (n i j m : ℕ) :
    rsem M ((List.range n).map fun l ↦ if l = i then GPoly.monomial O j O.one else []) m =
      if m = i ∧ i < n then X ^ j else 0 := by
  unfold rsem ent
  by_cases hm : m < n
  · rw [List.getD_eq_getElem _ _ (by simpa using hm), List.getElem_map, List.getElem_range]
    by_cases hmi : m = i
    · subst hmi; simp [hm, M.sem_one]
    · simp [hmi]
  · rw [List.getD_eq_default _ _ (by simpa using hm)]
    have : ¬ (m = i ∧ i < n) := fun h ↦ hm (h.1 ▸ h.2)
    simp [this]

/-- **An element of the ansatz basis**: `xʲ wᵢ / Q`. -/
lemma esem_ansH (o : Ord α) (hl : o.2.length = k + 1) (Q : GPoly α) (hQ : tp Q ≠ 0)
    (ho : tp o.1 ≠ 0) (i j : ℕ) (hi : i < k + 1) :
    esem M θ k (ofW O o (Q, (List.range (k + 1)).map fun l ↦
        if l = i then GPoly.monomial O j O.one else [])) * algebraMap K[X] L (tp Q) =
      algebraMap K[X] L (X ^ j) * wv M θ k o i := by
  rw [esem_ofW M o hl _ _ hQ ho, Finset.sum_eq_single i]
  · rw [rsem_unit]; simp [hi]
  · intro m _ hm; rw [rsem_unit]; simp [hm]
  · intro h; exact absurd (Finset.mem_range.2 hi) h


/-- The coefficient list for `ansHs`, in its order. -/
def ansDs {β : Type*} (n : ℕ) (J : ℕ → ℕ) (c : ℕ → ℕ → β) : List β :=
  (List.range n).flatMap fun i ↦ (List.range (J i)).map (c i)

/-- **A combination of the ansatz basis** is the double sum `Σᵢ Σⱼ cᵢⱼ (xʲ wᵢ / Q)`. -/
lemma combo_ansHs (o : Ord α) (e : List ℤ) (Q : GPoly α) (N : ℤ) (c : ℕ → ℕ → L) :
    combo (ansDs (k + 1) (fun i ↦ (N + degZ O Q + e.getD i 0 + 1).toNat) c)
        ((ansHs O (k + 1) o e Q N).map (esem M θ k)) =
      ∑ i ∈ Finset.range (k + 1), ∑ j ∈ Finset.range (N + degZ O Q + e.getD i 0 + 1).toNat,
        c i j * esem M θ k (ofW O o (Q, (List.range (k + 1)).map fun l ↦
          if l = i then GPoly.monomial O j O.one else [])) := by
  rw [ansDs, ansHs, List.map_flatMap, combo_flatMap _ _ (fun i ↦ by simp), ← sum_range_list]
  congr 1
  refine List.map_congr_left fun i _ ↦ ?_
  rw [List.map_map, combo_map_map, sum_range_list]
  rfl

lemma length_ansDs {β : Type*} (o : Ord α) (e : List ℤ) (Q : GPoly α) (N : ℤ) (c : ℕ → ℕ → β) :
    (ansDs (k + 1) (fun i ↦ (N + degZ O Q + e.getD i 0 + 1).toNat) c).length =
      (ansHs O (k + 1) o e Q N).length := by
  simp [ansDs, ansHs, List.length_flatMap]

/-- **What `ansQ` denotes**: `g · fqᴮⁱ` with `g` a nonzero combination of `H` and `H′`, `H` a
nonzero common multiple of the denominators `toW` gives the `gₘ`. -/
lemma ansQ_spec (o : Ord α) (fr : GPoly α × GPoly α) (gs : List (El α)) (Bi : ℕ)
    (hg : ∀ g ∈ gs, tp (toW O (k + 1) o g).1 ≠ 0) :
    let H := (gs.map (toW O (k + 1) o)).foldl (fun h q ↦ lcmP O h q.1) [O.one]
    tp H ≠ 0 ∧ (∀ g ∈ gs, tp (toW O (k + 1) o g).1 ∣ tp H) ∧
      ∃ s t : K[X], tp (GPoly.gcd O H (GPoly.derivX O H)) = s * tp H + t * derivative (tp H) ∧
        tp (GPoly.gcd O H (GPoly.derivX O H)) ≠ 0 ∧
        tp (ansQ O (k + 1) o fr gs Bi) =
          tp (GPoly.gcd O H (GPoly.derivX O H)) * tp (normFrac O fr).2 ^ Bi := by
  intro H
  have h1 : tp [O.one] ≠ 0 := by simp [M.sem_one]
  obtain ⟨hH, -, hdv⟩ := foldl_lcmP M (gs.map (toW O (k + 1) o)) [O.one] h1 (by
    intro c hc
    obtain ⟨g, hg', rfl⟩ := List.mem_map.1 hc
    exact hg g hg')
  obtain ⟨s, t, hst⟩ := gcd_bezout M H (GPoly.derivX O H)
  have hgd := (GPoly.egcd_dvd M H (GPoly.derivX O H)).1
  rw [← GPoly.toPoly_gcd] at hgd
  refine ⟨hH, fun g hg' ↦ hdv _ (List.mem_map.2 ⟨g, hg', rfl⟩), s, t, ?_,
    fun h0 ↦ hH (zero_dvd_iff.1 (h0 ▸ hgd)), ?_⟩
  · rw [hst, GPoly.toPoly_derivX]
  · rw [ansQ, GPoly.toPoly_mul, toPoly_gpow]

end VerifiedRisch.R2
