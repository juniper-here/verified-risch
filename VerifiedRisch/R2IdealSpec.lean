import VerifiedRisch.R2IdealCode
import VerifiedRisch.R2Mult
import VerifiedRisch.R2StepCode
import VerifiedRisch.R2Ker

/-!
# Fractional ideals of an order: sums and products (milestone 2, step 6b)

The code `(h, C)` of `R2IdealCode` stands for the `K[t]`-module `fracI (h, C)` of `L` spanned by
the elements `(1/h) Σ_k c_k w_k`, `c` a row of `C`, with `w` the basis of the order `Ō`.

* `spanR_hnf`: dropping zero rows of an echelon form, trimming and reducing keep the span;
* `elt_mulC`: `mulC` multiplies coordinates;
* `fracI_idAdd`: `idAdd` codes `I + J`;
* `fracI_idMul`: `idMul` codes `I J`.
-/

open Polynomial Submodule

set_option linter.unusedSectionVars false

namespace VerifiedRisch.R2

open GPoly Ech Round2

variable {α K : Type*} [Field K] [Differential K] {O : COps α} (M : CField α K O)

/-- An all-zero row means the zero vector. -/
lemma rsem_eq_zero_of_all {r : Row α} (h : r.all (GPoly.isZero O) = true) : rsem M r = 0 := by
  funext j
  have hl := (take_all_isZero M r.length r).1 (by rwa [List.take_length])
  rcases lt_or_ge j r.length with hj | hj
  · exact hl j hj
  · simp [rsem, ent, List.getD_eq_getElem?_getD, List.getElem?_eq_none hj]

lemma spanR_filter_nz (L : List (Row α)) :
    spanR M (L.filter fun r ↦ !(r.all (GPoly.isZero O))) = spanR M L := by
  induction L with
  | nil => rfl
  | cons r L ih =>
    by_cases h : r.all (GPoly.isZero O) = true
    · simp only [List.filter_cons, h, Bool.not_true, Bool.false_eq_true, ite_false, ih, spanR,
        rsem_eq_zero_of_all M h, span_singleton_eq_bot.2 rfl, bot_sup_eq]
    · have h' : r.all (GPoly.isZero O) = false := by simpa using h
      simp only [List.filter_cons, h', Bool.not_false, ite_true, spanR, ih]

lemma rsem_mem_spanR {L : List (Row α)} {r : Row α} (hr : r ∈ L) : rsem M r ∈ spanR M L :=
  (spanR_le_iff M L _).1 le_rfl r hr

lemma rsem_map_trim (r : Row α) : rsem M (r.map (GPoly.trim O)) = rsem M r := by
  funext j
  simp only [rsem, ent]
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getD_eq_getElem?_getD]
  cases r[j]? with
  | none => simp
  | some p => exact toPoly_trim M p

lemma spanR_map_trim (L : List (Row α)) : spanR M (L.map fun r ↦ r.map (GPoly.trim O)) = spanR M L := by
  induction L with
  | nil => rfl
  | cons r L ih => simp only [List.map_cons, spanR, rsem_map_trim, ih]

lemma rsem_redBy (s r : Row α) : ∃ q : K[X], rsem M (redBy O s r) = rsem M r - q • rsem M s := by
  refine ⟨toPoly M (GPoly.divMod O (ent (pivCol O s) r) (ent (pivCol O s) s)).1, ?_⟩
  rw [redBy, rsem_map_trim, rsem_rAdd, rsem_rNeg, rsem_rSmul, sub_eq_add_neg]

lemma spanR_redBy (s : Row α) (acc : List (Row α)) :
    spanR M (acc.map (redBy O s) ++ [s]) = spanR M (acc ++ [s]) := by
  have hs : ∀ L : List (Row α), rsem M s ∈ spanR M (L ++ [s]) := fun L ↦
    rsem_mem_spanR M (List.mem_append_right _ (List.mem_singleton_self _))
  refine le_antisymm ((spanR_le_iff M _ _).2 fun r hr ↦ ?_) ((spanR_le_iff M _ _).2 fun r hr ↦ ?_)
  · rcases List.mem_append.1 hr with hr | hr
    · obtain ⟨r0, hr0, rfl⟩ := List.mem_map.1 hr
      obtain ⟨q, hq⟩ := rsem_redBy M s r0
      rw [hq]
      exact sub_mem (rsem_mem_spanR M (List.mem_append_left _ hr0)) (smul_mem _ _ (hs acc))
    · rw [List.mem_singleton.1 hr]; exact hs acc
  · rcases List.mem_append.1 hr with hr | hr
    · obtain ⟨q, hq⟩ := rsem_redBy M s r
      have : rsem M r = rsem M (redBy O s r) + q • rsem M s := by rw [hq]; abel
      rw [this]
      exact add_mem (rsem_mem_spanR M (List.mem_append_left _ (List.mem_map_of_mem hr)))
        (smul_mem _ _ (hs _))
    · rw [List.mem_singleton.1 hr]; exact hs _

lemma spanR_redAll (acc rest : List (Row α)) : spanR M (redAll O acc rest) = spanR M (acc ++ rest) := by
  induction rest generalizing acc with
  | nil => simp [redAll]
  | cons s rest ih =>
    rw [redAll, ih, spanR_append, spanR_redBy, ← spanR_append, List.append_assoc,
      List.singleton_append]

/-- **`hnf` keeps the span.** -/
lemma spanR_hnf (n : ℕ) (rows : List (Row α)) (h : ∀ r ∈ rows, rsem M r ∈ supp n) :
    spanR M (hnf O n rows) = spanR M rows := by
  rw [hnf, spanR_redAll, List.nil_append, spanR_map_trim, spanR_filter_nz, spanR_ech M n rows h]

lemma hnf_supp (n : ℕ) (rows : List (Row α)) (h : ∀ r ∈ rows, rsem M r ∈ supp n) :
    ∀ r ∈ hnf O n rows, rsem M r ∈ supp n := fun _ hr ↦
  (spanR_le_iff M rows _).2 h (spanR_hnf M n rows h ▸ rsem_mem_spanR M hr)

variable {L : Type*} [Field L] [Algebra K[X] L] [NoZeroSMulDivisors K[X] L] {θ : L} {k : ℕ}
variable {fs : Row α} (S : Setup M θ k fs) {o : Ord α} (G : Good M k o)
  (Ob : Subalgebra K[X] L) (hO : ∀ x, x ∈ Ob ↔ x ∈ ordOf M θ k o)

/-- `elt` as a linear map. -/
noncomputable def eltL : (ℕ → K[X]) →ₗ[K[X]] Ob where
  toFun := elt S G Ob hO
  map_add' := elt_add S G Ob hO
  map_smul' := elt_smul S G Ob hO

/-- `c ↦ (1/h) Σ c_k w_k`, in `L`. -/
noncomputable def fsem (h : GPoly α) : (ℕ → K[X]) →ₗ[K[X]] L :=
  LinearMap.mulLeft K[X] (algebraMap K[X] L (toPoly M h))⁻¹ ∘ₗ
    (Ob.val.toLinearMap ∘ₗ eltL M S G Ob hO)

lemma fsem_apply (h : GPoly α) (c : ℕ → K[X]) :
    fsem M S G Ob hO h c = (algebraMap K[X] L (toPoly M h))⁻¹ * (elt S G Ob hO c : L) := rfl

/-- **The fractional ideal coded by `I`.** -/
noncomputable def fracI (I : Idl α) : Submodule K[X] L := (spanR M I.2).map (fsem M S G Ob hO I.1)

/-- The rows of a code lie in the first `n` columns. -/
def RowsOK (n : ℕ) (I : Idl α) : Prop := ∀ r ∈ I.2, rsem M r ∈ supp n

lemma fsem_mul_smul {a b : GPoly α} (hb : toPoly M b ≠ 0) (c : ℕ → K[X]) :
    fsem M S G Ob hO (GPoly.mul O a b) (toPoly M b • c) = fsem M S G Ob hO a c := by
  have hb' : algebraMap K[X] L (toPoly M b) ≠ 0 :=
    (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective K[X] L)).2 hb
  rw [fsem_apply, fsem_apply, elt_smul, Subalgebra.coe_smul, Algebra.smul_def, toPoly_mul,
    map_mul, mul_inv, mul_assoc, ← mul_assoc _ (algebraMap K[X] L _), inv_mul_cancel₀ hb', one_mul]

lemma spanR_map_rSmul (c : GPoly α) (l : List (Row α)) :
    spanR M (l.map (rSmul O c)) = (spanR M l).map (toPoly M c • LinearMap.id) :=
  spanR_map M _ _ (fun r ↦ by rw [rsem_rSmul]; rfl) l

lemma rowsOK_rSmul {n : ℕ} {l : List (Row α)} (h : ∀ r ∈ l, rsem M r ∈ supp n) (c : GPoly α) :
    ∀ r ∈ l.map (rSmul O c), rsem M r ∈ supp n := by
  simp only [List.mem_map]
  rintro _ ⟨r, hr, rfl⟩
  rw [rsem_rSmul]
  exact smul_mem _ _ (h r hr)

/-- **`idAdd` codes the sum.** -/
theorem fracI_idAdd {I J : Idl α} (hI : RowsOK M (k + 1) I) (hJ : RowsOK M (k + 1) J)
    (hdI : toPoly M I.1 ≠ 0) (hdJ : toPoly M J.1 ≠ 0) :
    fracI M S G Ob hO (idAdd O (k + 1) I J) = fracI M S G Ob hO I ⊔ fracI M S G Ob hO J := by
  have hrows : ∀ r ∈ I.2.map (rSmul O J.1) ++ J.2.map (rSmul O I.1), rsem M r ∈ supp (k + 1) := by
    intro r hr
    rcases List.mem_append.1 hr with h | h
    · exact rowsOK_rSmul M hI _ r h
    · exact rowsOK_rSmul M hJ _ r h
  rw [fracI, idAdd, spanR_hnf M _ _ hrows, spanR_append, Submodule.map_sup, spanR_map_rSmul,
    spanR_map_rSmul, ← Submodule.map_comp, ← Submodule.map_comp]
  congr 1
  · congr 1
    ext c
    exact fsem_mul_smul M S G Ob hO hdJ c
  · congr 1
    ext c
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply]
    rw [show GPoly.mul O I.1 J.1 = GPoly.mul O I.1 J.1 from rfl]
    have := fsem_mul_smul M S G Ob hO (a := J.1) hdI c
    rw [← this]
    simp only [fsem_apply, toPoly_mul, mul_comm (toPoly M I.1)]

lemma fracI_eq_span (I : Idl α) : fracI M S G Ob hO I =
    span K[X] {x | ∃ r ∈ I.2, fsem M S G Ob hO I.1 (rsem M r) = x} := by
  rw [fracI, spanR_eq_span, Submodule.map_span]
  congr 1
  ext x
  simp

/-- **`mulC` multiplies coordinates.** -/
lemma elt_mulC (x y : Row α) :
    elt S G Ob hO (rsem M (mulC O (k + 1) (table O (k + 1) fs o) x y)) =
      elt S G Ob hO (rsem M x) * elt S G Ob hO (rsem M y) := by
  have h1 : ∀ j : Fin (k + 1), rsem M (mulC O (k + 1) (table O (k + 1) fs o) x y) j =
      ∑ i : Fin (k + 1), rsem M x i * rsem M (mulW O (k + 1) (table O (k + 1) fs o) i y) j := by
    intro j
    rw [mulC, rsem_mkRow]
    simp only [j.2, ↓reduceIte, toPoly_sumN, toPoly_mul]
    rw [Finset.sum_range (fun i ↦ toPoly M (ent i x) *
      toPoly M (ent (↑j) (mulW O (k + 1) (table O (k + 1) fs o) i y)))]
    rfl
  simp only [elt, h1, Finset.sum_smul, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have := elt_mulW S G Ob hO i y
  simp only [elt] at this
  rw [smul_mul_assoc, ← this, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [smul_smul]

/-- **`idMul` codes the product.** -/
theorem fracI_idMul (I J : Idl α) :
    fracI M S G Ob hO (idMul O (k + 1) (table O (k + 1) fs o) I J) =
      fracI M S G Ob hO I * fracI M S G Ob hO J := by
  have hrows : ∀ r ∈ I.2.flatMap (fun a ↦ J.2.map fun b ↦ mulC O (k + 1) (table O (k + 1) fs o) a b),
      rsem M r ∈ supp (k + 1) := by
    intro r hr
    simp only [List.mem_flatMap, List.mem_map] at hr
    obtain ⟨a, -, b, -, rfl⟩ := hr
    intro j hj
    rw [mulC, rsem_mkRow]
    simp [show ¬ j < k + 1 by omega]
  have hf : ∀ a b, fsem M S G Ob hO (GPoly.mul O I.1 J.1)
      (rsem M (mulC O (k + 1) (table O (k + 1) fs o) a b)) =
      fsem M S G Ob hO I.1 (rsem M a) * fsem M S G Ob hO J.1 (rsem M b) := by
    intro a b
    rw [fsem_apply, fsem_apply, fsem_apply, elt_mulC, Subalgebra.coe_mul, toPoly_mul, map_mul,
      mul_inv]
    ring
  rw [fracI, idMul, spanR_hnf M _ _ hrows, spanR_eq_span, Submodule.map_span, fracI_eq_span,
    fracI_eq_span, span_mul_span]
  congr 1
  ext z
  simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_mul, List.mem_flatMap, List.mem_map]
  constructor
  · rintro ⟨_, ⟨_, ⟨a, ha, b, hb, rfl⟩, rfl⟩, rfl⟩
    exact ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, (hf a b).symm⟩
  · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
    exact ⟨_, ⟨_, ⟨a, ha, b, hb, rfl⟩, rfl⟩, hf a b⟩

end VerifiedRisch.R2
