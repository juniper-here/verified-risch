import VerifiedRisch.R2DivIdeal
import VerifiedRisch.R2ResCode

/-!
# The residue ideal's code, proved (milestone 2, step 6e, bridge T2c, part 1)

`fracI_resIdeal`: the code `resIdeal` stands for `gᵏ Ō + D Ō` (`k ≥ 1`) with `g = G − r D′`,
provided `one` codes `1`. On the way: `idOne` codes `Ō` (`fracI_idOne`), the rows of
`idOne` scaled by `D` code `D Ō`, `idGen` with one generator `e` codes `e Ō`, and `powMod`
computes `gᵏ` modulo `D Ō` (`powMod_cong`).
-/

open Polynomial Submodule

set_option linter.unusedSectionVars false

namespace VerifiedRisch.R2

open GPoly Ech Round2

variable {α K : Type*} [Field K] [Differential K] {O : COps α} {M : CField α K O}
variable {L : Type*} [Field L] [Algebra K[X] L] [NoZeroSMulDivisors K[X] L] {θ : L} {k : ℕ}
variable {fs : Row α} (S : Setup M θ k fs) {o : Ord α} (G : Good M k o)
  (Ob : Subalgebra K[X] L) (hO : ∀ x, x ∈ Ob ↔ x ∈ ordOf M θ k o)

/-- `a Ō`. -/
noncomputable def mulOb (a : L) : Submodule K[X] L :=
  (Subalgebra.toSubmodule Ob).map (LinearMap.mulLeft K[X] a)

lemma mem_mulOb {a z : L} : z ∈ mulOb Ob a ↔ ∃ y ∈ Ob, z = a * y := by
  simp only [mulOb, Submodule.mem_map, Subalgebra.mem_toSubmodule, LinearMap.mulLeft_apply]
  exact ⟨fun ⟨y, hy, h⟩ ↦ ⟨y, hy, h.symm⟩, fun ⟨y, hy, h⟩ ↦ ⟨y, hy, h.symm⟩⟩

/-- `elt` only reads the first `k + 1` coordinates. -/
lemma elt_congr {c c' : ℕ → K[X]} (h : ∀ i < k + 1, c i = c' i) :
    elt S G Ob hO c = elt S G Ob hO c' := by
  simp only [elt]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [h i i.2]

/-- The unit row `eᵢ`. -/
def unitRow (n i : ℕ) : Row α := mkRow n fun j ↦ if j = i then [O.one] else []

lemma rsem_unitRow (i j : ℕ) (hi : i < k + 1) :
    rsem M (unitRow (O := O) (k + 1) i) j = if j = i then 1 else 0 := by
  rw [unitRow, rsem_mkRow]
  split_ifs with h1 h2 h2 <;> simp_all [toPoly_one (M := M)]

lemma elt_unitRow (i : ℕ) (hi : i < k + 1) :
    (elt S G Ob hO (rsem M (unitRow (O := O) (k + 1) i)) : L) = wv M θ k o i := by
  rw [coe_elt, Finset.sum_eq_single i]
  · rw [rsem_unitRow (M := M) i i hi]; simp
  · intro j _ hj
    rw [rsem_unitRow (M := M) i j hi]; simp [hj]
  · intro h; exact absurd (Finset.mem_range.2 hi) h

include S G hO in
/-- **`e Ō` is spanned by the `e wᵢ`.** -/
lemma span_mul_wv (e : L) :
    span K[X] {x | ∃ i < k + 1, e * wv M θ k o i = x} = mulOb Ob e := by
  apply le_antisymm
  · refine span_le.2 ?_
    rintro _ ⟨i, hi, rfl⟩
    exact (mem_mulOb Ob).2 ⟨_, (hO _).2 (subset_span ⟨⟨i, hi⟩, rfl⟩), rfl⟩
  · intro z hz
    obtain ⟨y, hy, rfl⟩ := (mem_mulOb Ob).1 hz
    have : y = ∑ i ∈ Finset.range (k + 1), crd S G Ob hO ⟨y, hy⟩ i • wv M θ k o i := by
      rw [← coe_elt S G Ob hO, elt_crd]
    rw [this, Finset.mul_sum]
    refine sum_mem fun i hi ↦ ?_
    rw [mul_smul_comm]
    exact smul_mem _ _ (subset_span ⟨i, Finset.mem_range.1 hi, rfl⟩)

lemma unitRow_supp (i : ℕ) : rsem M (unitRow (O := O) (k + 1) i) ∈ supp (k + 1) := fun j hj ↦ by
  rw [unitRow, rsem_mkRow]; simp only [show ¬ j < k + 1 by omega, ↓reduceIte]

/-- **`idOne` codes `Ō`.** -/
theorem fracI_idOne : fracI M S G Ob hO (idOne O (k + 1)) = Subalgebra.toSubmodule Ob := by
  have h1 : mulOb Ob 1 = Subalgebra.toSubmodule Ob := by
    ext z; rw [mem_mulOb]; simp
  rw [← h1, ← span_mul_wv S G Ob hO, fracI_eq_span]
  congr 1
  ext x
  simp only [idOne, List.mem_map, List.mem_range, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨_, ⟨i, hi, rfl⟩, rfl⟩
    refine ⟨i, hi, ?_⟩
    rw [fsem_apply, toPoly_one (M := M), map_one, inv_one, one_mul, one_mul]
    exact (elt_unitRow S G Ob hO i hi).symm
  · rintro ⟨i, hi, rfl⟩
    refine ⟨_, ⟨i, hi, rfl⟩, ?_⟩
    rw [fsem_apply, toPoly_one (M := M), map_one, inv_one, one_mul, one_mul]
    exact elt_unitRow S G Ob hO i hi

/-- **`D Ō`**: the rows of `idOne` scaled by `D`. -/
theorem fracI_scaleOne (D : GPoly α) :
    fracI M S G Ob hO ([O.one], (idOne O (k + 1)).2.map (rSmul O D)) =
      mulOb Ob (algebraMap K[X] L (toPoly M D)) := by
  rw [← span_mul_wv S G Ob hO, fracI_eq_span]
  congr 1
  ext x
  simp only [idOne, List.map_map, List.mem_map, List.mem_range, Set.mem_ofPred_eq,
    Function.comp_apply]
  have key : ∀ i < k + 1, fsem M S G Ob hO [O.one] (rsem M (rSmul O D (unitRow (k + 1) i))) =
      algebraMap K[X] L (toPoly M D) * wv M θ k o i := fun i hi ↦ by
    rw [fsem_apply, toPoly_one (M := M), map_one, inv_one, one_mul, rsem_rSmul, elt_smul,
      Subalgebra.coe_smul, elt_unitRow S G Ob hO i hi, Algebra.smul_def]
  constructor
  · rintro ⟨_, ⟨i, hi, rfl⟩, rfl⟩
    exact ⟨i, hi, (key i hi).symm⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨_, ⟨i, hi, rfl⟩, key i hi⟩

lemma rsem_mkRow_supp (f : ℕ → GPoly α) : rsem M (mkRow (k + 1) f) ∈ supp (k + 1) := fun j hj ↦ by
  rw [rsem_mkRow]; simp only [show ¬ j < k + 1 by omega, ↓reduceIte]

/-- `mulWn` gives the coordinates of `wᵢ · elt g`. -/
lemma elt_mulWn (i : ℕ) (hi : i < k + 1) (g : Row α) :
    (elt S G Ob hO (rsem M (mulWn O (k + 1) (table O (k + 1) fs o) i g)) : L) =
      wv M θ k o i * (elt S G Ob hO (rsem M g) : L) := by
  have h1 : elt S G Ob hO (rsem M (mulWn O (k + 1) (table O (k + 1) fs o) i g)) =
      elt S G Ob hO (rsem M (mulW O (k + 1) (table O (k + 1) fs o) i g)) :=
    elt_congr S G Ob hO fun j hj ↦ by rw [mulWn, rsem_mkRow]; simp only [hj, ↓reduceIte]; rfl
  rw [h1, elt_mulW S G Ob hO ⟨i, hi⟩ g, Subalgebra.coe_mul, obasis_apply]

/-- **`idGen` with one generator `e` codes `e Ō`.** -/
theorem fracI_idGen1 (g : Row α) :
    fracI M S G Ob hO (idGen O (k + 1) (table O (k + 1) fs o) [O.one] [g]) =
      mulOb Ob (elt S G Ob hO (rsem M g) : L) := by
  rw [← span_mul_wv S G Ob hO, fracI, idGen]
  dsimp only
  rw [spanR_hnf M _ _ (fun r hr ↦ by
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_map,
        List.mem_range] at hr
      obtain ⟨i, -, rfl⟩ := hr
      exact rsem_mkRow_supp _),
    spanR_eq_span, Submodule.map_span]
  congr 1
  ext x
  simp only [Set.mem_image, Set.mem_ofPred_eq, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, List.mem_map, List.mem_range]
  have key : ∀ i < k + 1, fsem M S G Ob hO [O.one]
      (rsem M (mulWn O (k + 1) (table O (k + 1) fs o) i g)) =
      (elt S G Ob hO (rsem M g) : L) * wv M θ k o i := fun i hi ↦ by
    rw [fsem_apply, toPoly_one (M := M), map_one, inv_one, one_mul, elt_mulWn S G Ob hO i hi,
      mul_comm]
  constructor
  · rintro ⟨_, ⟨_, ⟨i, hi, rfl⟩, rfl⟩, rfl⟩
    exact ⟨i, hi, (key i hi).symm⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨_, ⟨_, ⟨i, hi, rfl⟩, rfl⟩, key i hi⟩

/-- Congruence modulo `D Ō`, as equality in `Ō / D Ō`. -/
noncomputable abbrev qD (D : K[X]) : Ob →+* Ob ⧸ Ideal.span {algebraMap K[X] Ob D} :=
  Ideal.Quotient.mk _

/-- **`rowMod` reduces modulo `D`.** -/
lemma rowMod_cong (D : GPoly α) (c : Row α) :
    qD Ob (toPoly M D) (elt S G Ob hO (rsem M (rowMod O (k + 1) D c))) =
      qD Ob (toPoly M D) (elt S G Ob hO (rsem M c)) := by
  set q : ℕ → K[X] := fun i ↦ toPoly M (GPoly.divMod O (ent i c) D).1
  have h : elt S G Ob hO (rsem M c) =
      elt S G Ob hO (rsem M (rowMod O (k + 1) D c)) + toPoly M D • elt S G Ob hO q := by
    rw [← elt_smul, ← elt_add]
    refine elt_congr S G Ob hO fun i hi ↦ ?_
    simp only [rowMod, rsem_mkRow, hi, ↓reduceIte, Pi.add_apply, Pi.smul_apply, smul_eq_mul, q]
    rw [rsem, GPoly.divMod_spec M (ent i c) D]; ring
  rw [h, map_add, Algebra.smul_def, map_mul]
  have : qD Ob (toPoly M D) (algebraMap K[X] Ob (toPoly M D)) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span rfl)
  rw [this, zero_mul, add_zero]

/-- **`powMod` computes `gʲ⁺¹` modulo `D Ō`.** -/
lemma powMod_cong (D : GPoly α) (g : Row α) (j : ℕ) :
    qD Ob (toPoly M D)
        (elt S G Ob hO (rsem M (powMod O (k + 1) (table O (k + 1) fs o) D g (j + 1)))) =
      qD Ob (toPoly M D) (elt S G Ob hO (rsem M g)) ^ (j + 1) := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    rcases j with _ | m
    · rw [powMod, rowMod_cong, pow_one]
    · have hlt : (m + 2) / 2 - 1 < m + 1 := by omega
      have hh := ih _ hlt
      rw [show (m + 2) / 2 - 1 + 1 = (m + 2) / 2 by omega] at hh
      rw [powMod]
      split_ifs with he
      · rw [rowMod_cong, elt_mulC, map_mul, hh, ← pow_add]
        congr 1; omega
      · rw [rowMod_cong, elt_mulC, map_mul, rowMod_cong, elt_mulC, map_mul, hh, ← pow_add,
          ← pow_succ]
        congr 1; omega

lemma sup_mulOb_congr {a b d y : L} (hy : y ∈ Ob) (h : a = b + d * y) :
    mulOb Ob a ⊔ mulOb Ob d = mulOb Ob b ⊔ mulOb Ob d := by
  have key : ∀ a b y : L, y ∈ Ob → a = b + d * y → mulOb Ob a ≤ mulOb Ob b ⊔ mulOb Ob d := by
    intro a b y hy h z hz
    obtain ⟨u, hu, rfl⟩ := (mem_mulOb Ob).1 hz
    rw [h, add_mul, mul_assoc]
    exact Submodule.add_mem_sup ((mem_mulOb Ob).2 ⟨u, hu, rfl⟩)
      ((mem_mulOb Ob).2 ⟨y * u, mul_mem hy hu, rfl⟩)
  apply le_antisymm
  · exact sup_le (key a b y hy h) le_sup_right
  · exact sup_le (key b a (-y) (neg_mem hy) (by rw [h]; ring)) le_sup_right

/-- The row of `G − r D′` (`one` codes `1`). -/
lemma elt_resRow {one : Row α} (hone : (elt S G Ob hO (rsem M one) : L) = 1) (D : GPoly α)
    (Gr : Row α) (r : α) :
    (elt S G Ob hO (rsem M (mkRow (k + 1) fun i ↦ GPoly.add O (ent i Gr)
        (GPoly.mul O (GPoly.smul O (O.neg r) (GPoly.derivX O D)) (ent i one)))) : L) =
      (elt S G Ob hO (rsem M Gr) : L) -
        algebraMap K[X] L (C (M.sem r) * derivative (toPoly M D)) := by
  have h : elt S G Ob hO (rsem M (mkRow (k + 1) fun i ↦ GPoly.add O (ent i Gr)
      (GPoly.mul O (GPoly.smul O (O.neg r) (GPoly.derivX O D)) (ent i one)))) =
      elt S G Ob hO (rsem M Gr + (-(C (M.sem r) * derivative (toPoly M D))) • rsem M one) :=
    elt_congr S G Ob hO fun i hi ↦ by
      rw [rsem_mkRow]
      simp [rsem, hi, M.sem_neg]
  rw [h, elt_add, elt_smul, Subalgebra.coe_add, Subalgebra.coe_smul, hone, Algebra.smul_def,
    mul_one, map_neg]
  ring

/-- **The residue ideal**: `resIdeal` codes `gʲ⁺¹ Ō + D Ō` with `g = G − r D′`, when `one` codes
`1` (`oneW`). -/
theorem fracI_resIdeal {one : Row α} (hone : (elt S G Ob hO (rsem M one) : L) = 1)
    (D : GPoly α) (Gr : Row α) (r : α) (j : ℕ) :
    fracI M S G Ob hO (resIdeal O (k + 1) (table O (k + 1) fs o) D Gr r (j + 1) one) =
      mulOb Ob (((elt S G Ob hO (rsem M Gr) : L) -
        algebraMap K[X] L (C (M.sem r) * derivative (toPoly M D))) ^ (j + 1)) ⊔
      mulOb Ob (algebraMap K[X] L (toPoly M D)) := by
  set g := mkRow (k + 1) fun i ↦ GPoly.add O (ent i Gr)
    (GPoly.mul O (GPoly.smul O (O.neg r) (GPoly.derivX O D)) (ent i one))
  have h1 : RowsOK M (k + 1) (idGen O (k + 1) (table O (k + 1) fs o) [O.one]
      [powMod O (k + 1) (table O (k + 1) fs o) D g (j + 1)]) := by
    refine hnf_supp M _ _ fun r hr ↦ ?_
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_map,
      List.mem_range] at hr
    obtain ⟨i, -, rfl⟩ := hr
    exact rsem_mkRow_supp _
  have h2 : RowsOK M (k + 1) (([O.one], (idOne O (k + 1)).2.map (rSmul O D)) : Idl α) :=
    rowsOK_rSmul M (fun r hr ↦ by
      simp only [idOne, List.mem_map, List.mem_range] at hr
      obtain ⟨i, -, rfl⟩ := hr
      exact unitRow_supp i) D
  have h1' : toPoly M [O.one] ≠ 0 := by rw [toPoly_one (M := M)]; exact one_ne_zero
  rw [resIdeal]
  rw [fracI_idAdd M S G Ob hO h1 h2 h1' h1', fracI_idGen1, fracI_scaleOne]
  have hc := powMod_cong S G Ob hO D g j
  rw [← map_pow, Ideal.Quotient.eq, Ideal.mem_span_singleton'] at hc
  obtain ⟨y, hy⟩ := hc
  rw [← elt_resRow S G Ob hO hone D Gr r]
  refine sup_mulOb_congr Ob y.2 ?_
  have := congrArg Subtype.val hy
  simp only [Subalgebra.coe_mul, Subalgebra.coe_sub, Subalgebra.coe_pow,
    Subalgebra.coe_algebraMap] at this
  change _ = (elt S G Ob hO (rsem M g) : L) ^ (j + 1) + _
  linear_combination -this
