import VerifiedRisch.R2RdeAns
import VerifiedRisch.R2ElSpec
import VerifiedRisch.Forms

/-!
# The rows of the ansatz, proved (milestone 2, step 7)

`elRows_iff`: for elements `colⱼ` of the curve (`ElOk`) and any `κⱼ ∈ K`,
`Σ κⱼ colⱼ = 0` exactly when every row of `elRows` vanishes on `κ`. Over the common denominator
`Dn` (`lcmP_spec`, `foldl_lcmP`), `Σ κⱼ colⱼ = (Σᵢ Pᵢ θⁱ) / Dn` with `Pᵢ = Σ κⱼ (Dn/dⱼ) cⱼᵢ`; the
`θⁱ` are independent over `K[t]`, so this is `Pᵢ = 0` for every `i`, i.e. every coefficient of
every `Pᵢ` vanishes: the rows.
-/

open Polynomial

set_option linter.unusedSectionVars false

namespace VerifiedRisch.R2

open GPoly Ech

variable {α K : Type*} [Field K] [Differential K] {O : COps α} (M : CField α K O)
variable {L : Type*} [CommRing L] [Algebra K[X] L] [FaithfulSMul K[X] L] [NzUnit K L]
  {θ : L} {k : ℕ}

local notation "tp" => GPoly.toPoly M

/-- `lcmP a b` is a nonzero common multiple. -/
lemma lcmP_spec (a b : GPoly α) (ha : tp a ≠ 0) (hb : tp b ≠ 0) :
    tp (lcmP O a b) ≠ 0 ∧ tp a ∣ tp (lcmP O a b) ∧ tp b ∣ tp (lcmP O a b) := by
  have hg := GPoly.egcd_dvd M a b
  rw [← GPoly.toPoly_gcd] at hg
  set g := GPoly.gcd O a b
  have hg0 : tp g ≠ 0 := fun h ↦ ha (zero_dvd_iff.1 (h ▸ hg.1))
  have hdiv : tp g ∣ tp (GPoly.mul O a b) := by rw [GPoly.toPoly_mul]; exact hg.1.mul_right _
  have e := GPoly.div_mul_of_dvd M (GPoly.mul O a b) g hg0 hdiv
  rw [GPoly.toPoly_mul] at e
  have hl : tp (lcmP O a b) = tp (GPoly.divMod O (GPoly.mul O a b) g).1 := rfl
  obtain ⟨u, hu⟩ := hg.2
  obtain ⟨v, hv⟩ := hg.1
  have e1 : tp (lcmP O a b) = tp a * u := by
    apply mul_right_cancel₀ hg0
    rw [hl, ← e]
    rw [hu]
    ring
  have e2 : tp (lcmP O a b) = tp b * v := by
    apply mul_right_cancel₀ hg0
    rw [hl, ← e]
    rw [hv]
    ring
  refine ⟨?_, ⟨u, e1⟩, ⟨v, e2⟩⟩
  rw [e1]
  refine mul_ne_zero ha fun hu0 ↦ hb ?_
  rw [hu, hu0, mul_zero]

/-- The folded `lcmP` is a nonzero common multiple of the start and of every denominator. -/
lemma foldl_lcmP (cols : List (El α)) (d : GPoly α) (hd : tp d ≠ 0)
    (hc : ∀ c ∈ cols, tp c.1 ≠ 0) :
    tp (cols.foldl (fun d c ↦ lcmP O d c.1) d) ≠ 0 ∧
      tp d ∣ tp (cols.foldl (fun d c ↦ lcmP O d c.1) d) ∧
      ∀ c ∈ cols, tp c.1 ∣ tp (cols.foldl (fun d c ↦ lcmP O d c.1) d) := by
  induction cols generalizing d with
  | nil => simp [hd]
  | cons c cs ih =>
    simp only [List.foldl_cons]
    have h1 := lcmP_spec M d c.1 hd (hc c (by simp))
    obtain ⟨h0, hdv, hall⟩ := ih (lcmP O d c.1) h1.1 fun c' hc' ↦ hc c' (by simp [hc'])
    refine ⟨h0, h1.2.1.trans hdv, fun c' hc' ↦ ?_⟩
    rcases List.mem_cons.mp hc' with rfl | hc'
    · exact h1.2.2.trans hdv
    · exact hall c' hc'

lemma le_foldr_max {l : List ℕ} {x : ℕ} (h : x ∈ l) : x ≤ l.foldr max 0 := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    rcases List.mem_cons.mp h with rfl | h
    · exact le_max_left _ _
    · exact (ih h).trans (le_max_right _ _)

lemma coeff_tp (p : GPoly α) (i : ℕ) : (tp p).coeff i = M.sem (p.getD i O.zero) := by
  rw [GPoly.coeff_toPoly, getD_map_sem]

variable {fs : Row α}

/-- **The rows of `elRows`** are exactly the condition `Σ κⱼ colⱼ = 0`. -/
theorem elRows_iff (S : Setup M θ k fs) (cols : List (El α)) (hc : ∀ c ∈ cols, ElOk M k c)
    (κ : ℕ → K) :
    (∀ ρ ∈ elRows O (k + 1) cols,
        ∑ j ∈ Finset.range cols.length, M.sem (ρ.getD j O.zero) * κ j = 0) ↔
      ∑ j ∈ Finset.range cols.length,
        algebraMap K[X] L (C (κ j)) * esem M θ k (cols.getD j ([], [])) = 0 := by
  set Dn := cols.foldl (fun d c ↦ lcmP O d c.1) [O.one] with hDn
  have hone : tp [O.one] ≠ 0 := by simp [M.sem_one]
  obtain ⟨hD0, -, hdv⟩ := foldl_lcmP M cols [O.one] hone fun c hc' ↦ (hc c hc').1
  set cj : ℕ → El α := fun j ↦ cols.getD j ([], []) with hcj
  have hmem : ∀ j < cols.length, cj j ∈ cols := fun j hj ↦ by
    simp only [hcj, List.getD_eq_getElem _ _ hj]; exact List.getElem_mem hj
  set q : ℕ → GPoly α := fun j ↦ GPoly.div O Dn (cj j).1 with hqdef
  have hq : ∀ j < cols.length, tp Dn = tp (q j) * tp (cj j).1 := fun j hj ↦
    GPoly.div_mul_of_dvd M Dn _ (hc _ (hmem j hj)).1 (hdv _ (hmem j hj))
  set P : ℕ → K[X] := fun i ↦
    ∑ j ∈ Finset.range cols.length, C (κ j) * (rsem M (cj j).2 i * tp (q j)) with hP
  have hDnU := NzUnit.isUnit_algebraMap (K := K) (L := L) hD0
  have hsum' : (∑ j ∈ Finset.range cols.length, algebraMap K[X] L (C (κ j)) * esem M θ k (cj j)) *
      algebraMap K[X] L (tp Dn) = evF θ k P := by
    rw [Finset.sum_mul]
    have e : ∀ j ∈ Finset.range cols.length,
        algebraMap K[X] L (C (κ j)) * esem M θ k (cj j) * algebraMap K[X] L (tp Dn) =
          algebraMap K[X] L (C (κ j)) * algebraMap K[X] L (tp (q j)) * ev M θ (k + 1) (cj j).2 := by
      intro j hj
      have hj' := Finset.mem_range.1 hj
      have hu := Ring.mul_inverse_cancel _
        (NzUnit.isUnit_algebraMap (K := K) (L := L) (hc _ (hmem j hj')).1)
      rw [esem, hq j hj', map_mul]
      linear_combination (algebraMap K[X] L (C (κ j)) * algebraMap K[X] L (tp (q j)) *
        ev M θ (k + 1) (cj j).2) * hu
    rw [Finset.sum_congr rfl e]
    simp only [evF, hP, ev, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
  have hsum : ∑ j ∈ Finset.range cols.length, algebraMap K[X] L (C (κ j)) * esem M θ k (cj j) =
      evF θ k P * Ring.inverse (algebraMap K[X] L (tp Dn)) := by
    rw [← hsum', mul_assoc, Ring.mul_inverse_cancel _ hDnU, mul_one]
  have hPs : P ∈ supp (k + 1) := fun i hi ↦ Finset.sum_eq_zero fun j hj ↦ by
    rw [(hc _ (hmem j (Finset.mem_range.1 hj))).2 i hi]; simp
  have key : (∑ j ∈ Finset.range cols.length,
      algebraMap K[X] L (C (κ j)) * esem M θ k (cj j) = 0) ↔ P = 0 := by
    rw [hsum, hDnU.ringInverse.mul_left_eq_zero]
    exact ⟨S.evF_eq_zero hPs, fun h ↦ by simp [h, evF]⟩
  rw [key]
  set nums := cols.map fun c ↦ (List.range (k + 1)).map fun i ↦
    GPoly.mul O (ent i c.2) (GPoly.div O Dn c.1) with hnums
  set Lm := (nums.map fun r ↦ (r.map List.length).foldr max 0).foldr max 0 with hLm
  have hnj : ∀ j < cols.length, nums.getD j [] =
      (List.range (k + 1)).map fun i ↦ GPoly.mul O (ent i (cj j).2) (q j) := by
    intro j hj
    rw [hnums, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hj]
    simp [hcj, hqdef, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
  have hnji : ∀ i < k + 1, ∀ j < cols.length,
      (nums.getD j []).getD i [] = GPoly.mul O (ent i (cj j).2) (q j) := by
    intro i hi j hj
    rw [hnj j hj, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi]
    rfl
  have hent : ∀ i < k + 1, ∀ j < cols.length, ∀ p,
      ((nums.getD j []).getD i []).getD p O.zero =
        (GPoly.mul O (ent i (cj j).2) (q j)).getD p O.zero := fun i hi j hj p ↦ by
    rw [hnji i hi j hj]
  have hcoef : ∀ i < k + 1, ∀ p, (P i).coeff p = ∑ j ∈ Finset.range cols.length,
      M.sem (((nums.getD j []).getD i []).getD p O.zero) * κ j := by
    intro i hi p
    simp only [hP, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [hent i hi j (Finset.mem_range.1 hj), ← coeff_tp, GPoly.toPoly_mul, mul_comm]
    rfl
  have hlen : ∀ i < k + 1, ∀ j < cols.length,
      (GPoly.mul O (ent i (cj j).2) (q j)).length ≤ Lm := by
    intro i hi j hj
    have hjn : j < nums.length := by simpa [hnums] using hj
    have hin : i < (nums.getD j []).length := by rw [hnj j hj]; simpa using hi
    have m1 : ((nums.getD j []).getD i []).length ∈ (nums.getD j []).map List.length :=
      List.mem_map.2 ⟨_, by rw [List.getD_eq_getElem _ _ hin]; exact List.getElem_mem hin, rfl⟩
    have m2 : ((nums.getD j []).map List.length).foldr max 0 ∈
        nums.map (fun r ↦ (r.map List.length).foldr max 0) :=
      List.mem_map.2 ⟨_, by rw [List.getD_eq_getElem _ _ hjn]; exact List.getElem_mem hjn, rfl⟩
    rw [← hnji i hi j hj]
    exact (le_foldr_max m1).trans (le_foldr_max m2)
  have hrow : ∀ ρ, ρ ∈ elRows O (k + 1) cols ↔ ∃ i < k + 1, ∃ p < Lm,
      ρ = nums.map fun r ↦ (r.getD i []).getD p O.zero := by
    intro ρ
    simp only [elRows, List.mem_flatMap, List.mem_range, List.mem_map]
    constructor
    · rintro ⟨i, hi, p, hp, rfl⟩; exact ⟨i, hi, p, hp, rfl⟩
    · rintro ⟨i, hi, p, hp, rfl⟩; exact ⟨i, hi, p, hp, rfl⟩
  have hρ : ∀ i p j, j < cols.length →
      (nums.map fun r ↦ (r.getD i []).getD p O.zero).getD j O.zero =
        ((nums.getD j []).getD i []).getD p O.zero := by
    intro i p j hj
    have hjn : j < nums.length := by simpa [hnums] using hj
    rw [List.getD_eq_getElem _ _ (by simpa using hjn), List.getD_eq_getElem _ _ hjn]
    simp
  constructor
  · intro h
    funext i
    rcases lt_or_ge i (k + 1) with hi | hi
    · ext p
      rw [hcoef i hi p, Pi.zero_apply, Polynomial.coeff_zero]
      rcases lt_or_ge p Lm with hp | hp
      · have := h _ ((hrow _).2 ⟨i, hi, p, hp, rfl⟩)
        rw [← this]
        exact Finset.sum_congr rfl fun j hj ↦ by rw [hρ i p j (Finset.mem_range.1 hj)]
      · refine Finset.sum_eq_zero fun j hj ↦ ?_
        have hj' := Finset.mem_range.1 hj
        rw [hent i hi j hj', List.getD_eq_default _ _ ((hlen i hi j hj').trans hp), M.sem_zero,
          zero_mul]
    · exact hPs i hi
  · intro h ρ hρmem
    obtain ⟨i, hi, p, -, rfl⟩ := (hrow ρ).1 hρmem
    have := hcoef i hi p
    rw [h, Pi.zero_apply, Polynomial.coeff_zero] at this
    rw [this]
    exact Finset.sum_congr rfl fun j hj ↦ by rw [hρ i p j (Finset.mem_range.1 hj)]

end VerifiedRisch.R2
