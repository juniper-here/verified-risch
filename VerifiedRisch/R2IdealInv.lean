import VerifiedRisch.R2IdealSpec
import VerifiedRisch.R2MultU
import VerifiedRisch.R2Det

/-!
# Fractional ideals of an order: the inverse (milestone 2, step 6b)

`mem_fracI_idInv`: `idInv` codes `(Ō : I) = {x | x I ⊆ Ō}`. The proof: with `q = det C`,
`q Ō ⊆ C` (`det_smul_mem_spanR`, by the adjugate), so every such `x` is `(h/q) y` with `y ∈ Ō`;
and `y` qualifies exactly when `y g ∈ q Ō` for the rows `g` of `C` (`mem_invKer`, a kernel modulo
`q`, `mem_kerMod`).
-/

open Polynomial Submodule

set_option linter.unusedSectionVars false

namespace VerifiedRisch.R2

open GPoly Ech Round2

variable {α K : Type*} [Field K] [Differential K] {O : COps α} (M : CField α K O)

/-- **`det C · v` lies in the span of the rows `C`**, for `v` in the first `k + 1` columns. -/
lemma det_smul_mem_spanR {k : ℕ} (rows : List (Row α)) (hl : rows.length = k + 1)
    (hr : ∀ r ∈ rows, rsem M r ∈ supp (k + 1)) {v : ℕ → K[X]} (hv : v ∈ supp (k + 1)) :
    (matOf M (k + 1) rows).det • v ∈ spanR M rows := by
  set A := matOf M (k + 1) rows
  have hmem : ∀ i : Fin (k + 1), rows.getD i [] ∈ rows := fun i ↦ by
    rw [List.getD_eq_getElem _ _ (by rw [hl]; exact i.2)]; exact List.getElem_mem _
  have key : A.det • v = ∑ i : Fin (k + 1),
      (∑ l : Fin (k + 1), v l * A.adjugate l i) • rsem M (rows.getD i []) := by
    funext j
    simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
    rcases lt_or_ge j (k + 1) with hj | hj
    · have hA : ∀ i : Fin (k + 1), rsem M (rows.getD i []) j = A i ⟨j, hj⟩ := fun i ↦ rfl
      simp only [hA, Finset.sum_mul, mul_assoc]
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum, ← Matrix.mul_apply, Matrix.adjugate_mul, Matrix.smul_apply,
        Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_eq_single ⟨j, hj⟩ (fun b _ hb ↦ by simp [hb]) (by simp)]
      simp [mul_comm]
    · rw [hv j hj, mul_zero]
      exact (Finset.sum_eq_zero fun i _ ↦ by rw [hr _ (hmem i) j hj, mul_zero]).symm
  rw [key]
  exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (rsem_mem_spanR M (hmem i))

variable {M}
variable {L : Type*} [Field L] [Algebra K[X] L] [NoZeroSMulDivisors K[X] L] {θ : L} {k : ℕ}
variable {fs : Row α} (S : Setup M θ k fs) {o : Ord α} (G : Good M k o)
  (Ob : Subalgebra K[X] L) (hO : ∀ x, x ∈ Ob ↔ x ∈ ordOf M θ k o)

/-- The matrix whose kernel modulo `q` gives the inverse. -/
def invMs (Gs : List (Row α)) : List (Row α) :=
  (List.range (k + 1)).map fun i ↦ Gs.flatMap fun g ↦ mulWn O (k + 1) (table O (k + 1) fs o) i g

lemma mat_invMs (Gs : List (Row α)) {i t s : ℕ} (hi : i < k + 1) (ht : t < Gs.length)
    (hs : s < k + 1) :
    mat (invMs (O := O) (k := k) (fs := fs) (o := o) Gs) i ((k + 1) * t + s) =
      ent s (mulW O (k + 1) (table O (k + 1) fs o) i Gs[t]) := by
  rw [mat, invMs, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi]
  simp only [Option.map_some, Option.getD_some]
  rw [ent_flatMap (k + 1) _ (fun g ↦ by simp [mulWn, mkRow]) Gs ht hs, mulWn, ent_mkRow _ _ hs]

/-- Coordinates divisible by `q` mean an element of `q Ō`. -/
lemma dvd_iff_mem_smul (q : K[X]) {y : ℕ → K[X]} (hy : y ∈ supp (k + 1)) :
    (∀ s < k + 1, q ∣ y s) ↔ ∃ u : Ob, elt S G Ob hO y = q • u := by
  constructor
  · intro h
    choose! e he using h
    refine ⟨elt S G Ob hO e, ?_⟩
    rw [← elt_smul]
    simp only [elt]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Pi.smul_apply, he i i.2, smul_eq_mul]
  · rintro ⟨u, hu⟩ s _
    have h1 : y = q • crd S G Ob hO u := by
      rw [← crd_elt S G Ob hO hy, hu,
        ← crd_elt S G Ob hO (Submodule.smul_mem _ q (crd_supp S G Ob hO u)), elt_smul, elt_crd]
    rw [h1, Pi.smul_apply, smul_eq_mul]
    exact dvd_mul_right _ _

/-- **The kernel of the inverse**: `c` qualifies exactly when `elt c · g ∈ q Ō` for every row
`g`. -/
lemma mem_invKer (Gs : List (Row α)) (q : GPoly α) {c : ℕ → K[X]} :
    c ∈ spanR M (kerMod O ((k + 1) * Gs.length) (k + 1)
      (invMs (O := O) (k := k) (fs := fs) (o := o) Gs) fun _ ↦ q) ↔
      c ∈ supp (k + 1) ∧ ∀ g ∈ Gs,
        ∃ u : Ob, elt S G Ob hO c * elt S G Ob hO (rsem M g) = toPoly M q • u := by
  set T := table O (k + 1) fs o
  rw [mem_kerMod]
  set y : Row α → ℕ → K[X] := fun g ↦ ∑ i ∈ Finset.range (k + 1),
    c i • rsem M (mulW O (k + 1) T i g)
  have hy : ∀ g, elt S G Ob hO (y g) = elt S G Ob hO c * elt S G Ob hO (rsem M g) := by
    intro g
    rw [elt_sum, elt, Finset.sum_mul, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [elt_mulW S G Ob hO i, smul_mul_assoc]
  have hysupp : ∀ g, y g ∈ supp (k + 1) := fun g ↦ Submodule.sum_mem _ fun i _ ↦
    Submodule.smul_mem _ _ (mulW_supp G i _)
  have hcol : ∀ t (ht : t < Gs.length) s, s < k + 1 →
      ∑ i ∈ Finset.range (k + 1), c i * toPoly M (mat (invMs (O := O) (k := k) (fs := fs)
        (o := o) Gs) i ((k + 1) * t + s)) = y Gs[t] s := by
    intro t ht s hs
    simp only [y, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [mat_invMs Gs (Finset.mem_range.1 hi) ht hs]; rfl
  have key : ∀ t (ht : t < Gs.length), (∀ s < k + 1, toPoly M q ∣ ∑ i ∈ Finset.range (k + 1),
      c i * toPoly M (mat (invMs (O := O) (k := k) (fs := fs) (o := o) Gs) i
        ((k + 1) * t + s))) ↔
      ∃ u : Ob, elt S G Ob hO c * elt S G Ob hO (rsem M Gs[t]) = toPoly M q • u := by
    intro t ht
    rw [← hy, ← dvd_iff_mem_smul S G Ob hO _ (hysupp _)]
    exact forall₂_congr fun s hs ↦ by rw [hcol t ht s hs]
  constructor
  · rintro ⟨hc, h⟩
    refine ⟨hc, fun g hg ↦ ?_⟩
    obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem hg
    exact (key t ht).1 fun s hs ↦ h _ (by nlinarith)
  · rintro ⟨hc, h⟩
    refine ⟨hc, fun j hj ↦ ?_⟩
    have hpos : 0 < k + 1 := by omega
    have ht : j / (k + 1) < Gs.length := by
      rw [Nat.div_lt_iff_lt_mul hpos]; linarith
    have := (key _ ht).2 (h _ (List.getElem_mem ht)) (j % (k + 1)) (Nat.mod_lt _ hpos)
    rwa [Nat.div_add_mod] at this

lemma elt_coe_smul (a : K[X]) (c : ℕ → K[X]) :
    (elt S G Ob hO (a • c) : L) = algebraMap K[X] L a * (elt S G Ob hO c : L) := by
  rw [elt_smul, Subalgebra.coe_smul, Algebra.smul_def]

/-- **`idInv` codes `(Ō : I)`.** -/
theorem mem_fracI_idInv {I : Idl α} (hI : RowsOK M (k + 1) I) (hl : I.2.length = k + 1)
    (hd : toPoly M I.1 ≠ 0) (hq : toPoly M (detL O (k + 1) I.2) ≠ 0) (x : L) :
    x ∈ fracI M S G Ob hO (idInv O (k + 1) (table O (k + 1) fs o) I) ↔
      ∀ z ∈ fracI M S G Ob hO I, x * z ∈ Ob := by
  set q := detL O (k + 1) I.2
  set Kr := kerMod O ((k + 1) * I.2.length) (k + 1)
    (invMs (O := O) (k := k) (fs := fs) (o := o) I.2) fun _ ↦ q
  have hK : ∀ r ∈ Kr, rsem M r ∈ supp (k + 1) := fun r hr ↦
    ((mem_kerMod M _ _ _ _ _).1 (rsem_mem_spanR M hr)).1
  have hrows := rowsOK_rSmul M hK I.1
  have hinj := FaithfulSMul.algebraMap_injective K[X] L
  set a := algebraMap K[X] L (toPoly M q)
  set b := algebraMap K[X] L (toPoly M I.1)
  have ha : a ≠ 0 := (map_ne_zero_iff _ hinj).2 hq
  have hb : b ≠ 0 := (map_ne_zero_iff _ hinj).2 hd
  have hunf : fracI M S G Ob hO (idInv O (k + 1) (table O (k + 1) fs o) I) =
      (spanR M Kr).map (fsem M S G Ob hO q ∘ₗ (toPoly M I.1 • LinearMap.id)) := by
    change Submodule.map (fsem M S G Ob hO q) (spanR M (hnf O (k + 1)
      (List.map (rSmul O I.1) Kr))) = _
    rw [spanR_hnf M _ _ hrows, spanR_map_rSmul, ← Submodule.map_comp]
  have hval : ∀ c, (fsem M S G Ob hO q ∘ₗ (toPoly M I.1 • LinearMap.id)) c =
      a⁻¹ * b * (elt S G Ob hO c : L) := by
    intro c
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply, fsem_apply,
      elt_coe_smul]
    ring
  rw [hunf, Submodule.mem_map]
  constructor
  · rintro ⟨c, hc, rfl⟩ z hz
    obtain ⟨-, hg⟩ := (mem_invKer S G Ob hO I.2 q).1 hc
    rw [fracI_eq_span] at hz
    induction hz using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨g, hgI, rfl⟩ := hz
      obtain ⟨u, hu⟩ := hg g hgI
      have hu' : (elt S G Ob hO c : L) * (elt S G Ob hO (rsem M g) : L) = a * (u : L) := by
        rw [← Subalgebra.coe_mul, hu, Subalgebra.coe_smul, Algebra.smul_def]
      have : a⁻¹ * b * (elt S G Ob hO c : L) * fsem M S G Ob hO I.1 (rsem M g) = u := by
        rw [fsem_apply]
        calc a⁻¹ * b * (elt S G Ob hO c : L) * (b⁻¹ * (elt S G Ob hO (rsem M g) : L))
            = a⁻¹ * (b * b⁻¹) * ((elt S G Ob hO c : L) * (elt S G Ob hO (rsem M g) : L)) := by
              ring
          _ = u := by rw [hu', mul_inv_cancel₀ hb, mul_one, ← mul_assoc, inv_mul_cancel₀ ha,
              one_mul]
      rw [hval, this]; exact u.2
    | zero => rw [mul_zero]; exact zero_mem _
    | add z w _ _ hz hw => rw [mul_add]; exact add_mem hz hw
    | smul e z _ hz => rw [mul_smul_comm]; exact Subalgebra.smul_mem _ hz e
  · intro h
    -- `(q/h) ∈ I`, so `y = (q/h) x ∈ Ō`
    have h1 : a * b⁻¹ ∈ fracI M S G Ob hO I := by
      have hm := det_smul_mem_spanR M I.2 hl hI (crd_supp S G Ob hO 1)
      rw [← toPoly_detL] at hm
      refine ⟨_, hm, ?_⟩
      simp only [fsem_apply, elt_coe_smul, elt_crd, OneMemClass.coe_one, mul_one]
      ring
    have hy : a * b⁻¹ * x ∈ Ob := by rw [mul_comm]; exact h _ h1
    set y : Ob := ⟨a * b⁻¹ * x, hy⟩
    refine ⟨crd S G Ob hO y, (mem_invKer S G Ob hO I.2 q).2 ⟨crd_supp S G Ob hO y,
      fun g hg ↦ ?_⟩, ?_⟩
    · have hz : fsem M S G Ob hO I.1 (rsem M g) ∈ fracI M S G Ob hO I :=
        ⟨_, rsem_mem_spanR M hg, rfl⟩
      refine ⟨⟨_, h _ hz⟩, Subtype.ext ?_⟩
      rw [Subalgebra.coe_mul, Subalgebra.coe_smul, Algebra.smul_def, elt_crd]
      change a * b⁻¹ * x * _ = a * (x * fsem M S G Ob hO I.1 (rsem M g))
      rw [fsem_apply]
      ring
    · rw [hval, elt_crd]
      change a⁻¹ * b * (a * b⁻¹ * x) = x
      field_simp

end VerifiedRisch.R2
