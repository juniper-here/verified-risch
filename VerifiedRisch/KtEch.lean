import RischTragerBronstein.Computable.GEuclidDegree
import Mathlib.LinearAlgebra.Span.Basic

/-!
# Echelon form over K[t] (milestone 2, step 4a)

Rows are vectors of polynomials over a computable model of a field `K` (any level of a tower).
`ech O n rows` brings rows of length at most `n` to echelon form over `K[t]` by unimodular
operations on pairs of rows: with `u a + v b = g = gcd(a, b)`, the pair `(r, s)` becomes
`(u r + v s, (b/g) r − (a/g) s)`, which clears `s` at the column and has an inverse over `K[t]`.

* `spanR_ech`: the output spans the same `K[t]`-module as the input;
* `isEch_ech`: each output row starts at a column where the rows before it are zero, strictly
  after the previous row's start, and is non-zero there.
-/

open Polynomial Submodule

set_option linter.unusedSectionVars false

namespace VerifiedRisch.Ech

open GPoly

variable {α K : Type*} [Field K] [Differential K]

/-- A row: a vector of polynomials. -/
abbrev Row (α : Type*) := List (GPoly α)

/-- The entry in column `j` (zero past the end). -/
def ent (j : ℕ) (r : Row α) : GPoly α := r.getD j []

section Ops

variable (O : COps α)

/-- Sum of rows. -/
def rAdd : Row α → Row α → Row α
  | [], s => s
  | r, [] => r
  | a :: r, b :: s => GPoly.add O a b :: rAdd r s

/-- A polynomial multiple of a row. -/
def rSmul (c : GPoly α) (r : Row α) : Row α := r.map (GPoly.mul O c)

/-- The negative of a row. -/
def rNeg (r : Row α) : Row α := r.map (GPoly.neg O)

/-- The unimodular step at column `j`: `(r', s')` with `s'` zero at `j`. -/
def comb (j : ℕ) (r s : Row α) : Row α × Row α :=
  if GPoly.isZero O (ent j s) then (r, s) else
  let e := egcd O (ent j r) (ent j s)
  let a' := (divMod O (ent j r) e.1).1
  let b' := (divMod O (ent j s) e.1).1
  (rAdd O (rSmul O e.2.1 r) (rSmul O e.2.2 s), rAdd O (rSmul O b' r) (rNeg O (rSmul O a' s)))

/-- Clear column `j` of every row of the list against the pivot row. -/
def elimCol (j : ℕ) : Row α → List (Row α) → Row α × List (Row α)
  | r, [] => (r, [])
  | r, s :: ss =>
    let c := comb O j r s
    let e := elimCol j c.1 ss
    (e.1, c.2 :: e.2)

/-- Echelon form on `k` columns from column `j`. -/
def echAux : ℕ → ℕ → List (Row α) → List (Row α)
  | 0, _, _ => []
  | _ + 1, _, [] => []
  | k + 1, j, r :: rs =>
    let e := elimCol O j r rs
    if GPoly.isZero O (ent j e.1) then echAux k (j + 1) (e.1 :: e.2)
    else e.1 :: echAux k (j + 1) e.2

/-- **Echelon form** of rows with `n` columns. -/
def ech (n : ℕ) (rows : List (Row α)) : List (Row α) := echAux O n 0 rows

end Ops

variable {O : COps α} (M : CField α K O)

/-- The vector a row denotes. -/
noncomputable def rsem (r : Row α) : ℕ → K[X] := fun j ↦ toPoly M (ent j r)

@[simp] lemma rsem_nil (j : ℕ) : rsem M [] j = 0 := by simp [rsem, ent]

@[simp] lemma rsem_cons_zero (a : GPoly α) (r : Row α) : rsem M (a :: r) 0 = toPoly M a := rfl

@[simp] lemma rsem_cons_succ (a : GPoly α) (r : Row α) (j : ℕ) :
    rsem M (a :: r) (j + 1) = rsem M r j := rfl

lemma rsem_rAdd (r s : Row α) : rsem M (rAdd O r s) = rsem M r + rsem M s := by
  induction r generalizing s with
  | nil => funext j; simp [rAdd]
  | cons a r ih =>
    cases s with
    | nil => funext j; simp [rAdd]
    | cons b s =>
      funext j
      cases j with
      | zero => simp [rAdd]
      | succ j => simp only [rAdd, rsem_cons_succ, ih, Pi.add_apply]

lemma rsem_rSmul (c : GPoly α) (r : Row α) : rsem M (rSmul O c r) = toPoly M c • rsem M r := by
  induction r with
  | nil => funext j; simp [rSmul]
  | cons a r ih =>
    funext j
    cases j with
    | zero => simp [rSmul]
    | succ j =>
      have := congrFun ih j
      simp only [rSmul, List.map_cons, rsem_cons_succ, Pi.smul_apply] at this ⊢
      exact this

lemma rsem_rNeg (r : Row α) : rsem M (rNeg O r) = -rsem M r := by
  induction r with
  | nil => funext j; simp [rNeg]
  | cons a r ih =>
    funext j
    cases j with
    | zero => simp [rNeg]
    | succ j =>
      have := congrFun ih j
      simp only [rNeg, List.map_cons, rsem_cons_succ, Pi.neg_apply] at this ⊢
      exact this

/-- The `K[t]`-module spanned by a list of rows. -/
noncomputable def spanR : List (Row α) → Submodule K[X] (ℕ → K[X])
  | [] => ⊥
  | r :: L => (K[X] ∙ rsem M r) ⊔ spanR L

lemma spanR_le_iff (L : List (Row α)) (P : Submodule K[X] (ℕ → K[X])) :
    spanR M L ≤ P ↔ ∀ r ∈ L, rsem M r ∈ P := by
  induction L with
  | nil => simp [spanR]
  | cons r L ih =>
    simp only [spanR, sup_le_iff, span_singleton_le_iff_mem, ih, List.mem_cons, forall_eq_or_imp]

lemma mem_spanR (L : List (Row α)) {r : Row α} (h : r ∈ L) : rsem M r ∈ spanR M L :=
  (spanR_le_iff M L _).1 le_rfl r h

/-- The pair step keeps the span of the pair. -/
lemma comb_pair (j : ℕ) (r s : Row α) :
    (K[X] ∙ rsem M (comb O j r s).1) ⊔ (K[X] ∙ rsem M (comb O j r s).2) =
      (K[X] ∙ rsem M r) ⊔ (K[X] ∙ rsem M s) := by
  unfold comb
  split_ifs with hb
  · rfl
  simp only
  set a := ent j r
  set b := ent j s
  set e := egcd O a b
  have hb0 : toPoly M b ≠ 0 := fun h ↦ hb ((isZero_iff M b).2 h)
  have hg : toPoly M e.1 ≠ 0 := by
    intro h
    have := (egcd_dvd M a b).2
    rw [h, zero_dvd_iff] at this
    exact hb0 this
  have ha := div_mul_of_dvd M a e.1 hg (egcd_dvd M a b).1
  have hb' := div_mul_of_dvd M b e.1 hg (egcd_dvd M a b).2
  have hbz : toPoly M e.2.1 * toPoly M a + toPoly M e.2.2 * toPoly M b = toPoly M e.1 :=
    egcd_spec M a b
  set a' := (divMod O a e.1).1
  set b' := (divMod O b e.1).1
  have h1 : toPoly M a' * toPoly M e.2.1 + toPoly M b' * toPoly M e.2.2 = 1 := by
    apply mul_right_cancel₀ hg
    linear_combination hbz - toPoly M e.2.1 * ha - toPoly M e.2.2 * hb'
  simp only [rsem_rAdd, rsem_rSmul, rsem_rNeg, ← span_union]
  apply le_antisymm
  · rw [span_le]
    rintro x (rfl | rfl)
    · exact add_mem (smul_mem _ _ (subset_span (by simp)))
        (smul_mem _ _ (subset_span (by simp)))
    · exact add_mem (smul_mem _ _ (subset_span (by simp)))
        (neg_mem (smul_mem _ _ (subset_span (by simp))))
  · rw [span_le]
    set R := rsem M r
    set S := rsem M s
    set r' := toPoly M e.2.1 • R + toPoly M e.2.2 • S
    set s' := toPoly M b' • R + -(toPoly M a' • S)
    have hR : R = toPoly M a' • r' + toPoly M e.2.2 • s' := by
      funext i
      simp only [r', s', Pi.add_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]
      linear_combination (-R i) * h1
    have hS : S = toPoly M b' • r' + -(toPoly M e.2.1 • s') := by
      funext i
      simp only [r', s', Pi.add_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]
      linear_combination (-S i) * h1
    have m1 : r' ∈ span K[X] ({r', s'} : Set (ℕ → K[X])) := subset_span (by simp)
    have m2 : s' ∈ span K[X] ({r', s'} : Set (ℕ → K[X])) := subset_span (by simp)
    rintro x (rfl | rfl)
    · rw [hR]; exact add_mem (smul_mem _ _ m1) (smul_mem _ _ m2)
    · rw [hS]; exact add_mem (smul_mem _ _ m1) (neg_mem (smul_mem _ _ m2))

/-- The pair step clears column `j` of the second row. -/
lemma comb_snd_zero (j : ℕ) (r s : Row α) : rsem M (comb O j r s).2 j = 0 := by
  unfold comb
  split_ifs with hb
  · exact (isZero_iff M _).1 hb
  simp only [rsem_rAdd, rsem_rNeg, rsem_rSmul, Pi.add_apply, Pi.neg_apply, Pi.smul_apply,
    smul_eq_mul]
  have hb0 : toPoly M (ent j s) ≠ 0 := fun h ↦ hb ((isZero_iff M _).2 h)
  have hg : toPoly M (egcd O (ent j r) (ent j s)).1 ≠ 0 := by
    intro h
    have := (egcd_dvd M (ent j r) (ent j s)).2
    rw [h, zero_dvd_iff] at this
    exact hb0 this
  have ha := div_mul_of_dvd M _ _ hg (egcd_dvd M (ent j r) (ent j s)).1
  have hb' := div_mul_of_dvd M _ _ hg (egcd_dvd M (ent j r) (ent j s)).2
  change _ * toPoly M (ent j r) + -(_ * toPoly M (ent j s)) = 0
  rw [ha, hb']
  ring

lemma elimCol_spanR (j : ℕ) (r : Row α) (ss : List (Row α)) :
    spanR M ((elimCol O j r ss).1 :: (elimCol O j r ss).2) = spanR M (r :: ss) := by
  induction ss generalizing r with
  | nil => rfl
  | cons s ss ih =>
    have h := ih (comb O j r s).1
    have hp := comb_pair M j r s
    simp only [elimCol, spanR] at h ⊢
    calc _ = (K[X] ∙ rsem M (comb O j r s).2) ⊔ ((K[X] ∙ rsem M (elimCol O j (comb O j r s).1 ss).1)
          ⊔ spanR M (elimCol O j (comb O j r s).1 ss).2) := by
            rw [sup_left_comm]
      _ = (K[X] ∙ rsem M (comb O j r s).2) ⊔ ((K[X] ∙ rsem M (comb O j r s).1) ⊔ spanR M ss) := by
            rw [h]
      _ = ((K[X] ∙ rsem M (comb O j r s).1) ⊔ (K[X] ∙ rsem M (comb O j r s).2)) ⊔ spanR M ss := by
            rw [← sup_assoc, sup_comm (K[X] ∙ rsem M (comb O j r s).2)]
      _ = _ := by rw [hp, sup_assoc]

lemma elimCol_zero (j : ℕ) (r : Row α) (ss : List (Row α)) :
    ∀ s ∈ (elimCol O j r ss).2, rsem M s j = 0 := by
  induction ss generalizing r with
  | nil => simp [elimCol]
  | cons s ss ih =>
    simp only [elimCol, List.mem_cons, forall_eq_or_imp]
    exact ⟨comb_snd_zero M j r s, ih _⟩

/-- Vectors that vanish in the columns before `j`. -/
def lowZero (j : ℕ) : Submodule K[X] (ℕ → K[X]) where
  carrier := {v | ∀ i < j, v i = 0}
  add_mem' ha hb i hi := by simp [ha i hi, hb i hi]
  zero_mem' _ _ := rfl
  smul_mem' c v hv i hi := by simp [hv i hi]

/-- Vectors that vanish from column `n` on. -/
def supp (n : ℕ) : Submodule K[X] (ℕ → K[X]) where
  carrier := {v | ∀ i, n ≤ i → v i = 0}
  add_mem' ha hb i hi := by simp [ha i hi, hb i hi]
  zero_mem' _ _ := rfl
  smul_mem' c v hv i hi := by simp [hv i hi]

lemma lowZero_inf_supp (j : ℕ) : lowZero (K := K) j ⊓ supp j = ⊥ := by
  rw [eq_bot_iff]
  intro v ⟨h1, h2⟩
  rw [mem_bot]
  funext i
  rcases lt_or_ge i j with hi | hi
  · exact h1 i hi
  · exact h2 i hi

/-- The echelon form spans the same module (rows inside `supp (j + k)`, zero before `j`). -/
lemma echAux_spanR (k j : ℕ) (rows : List (Row α))
    (h : spanR M rows ≤ lowZero j ⊓ supp (j + k)) : spanR M (echAux O k j rows) = spanR M rows := by
  induction k generalizing j rows with
  | zero =>
    rw [add_zero, lowZero_inf_supp, le_bot_iff] at h
    rw [h]; rfl
  | succ k ih =>
    cases rows with
    | nil => rfl
    | cons r rs =>
      have hE := elimCol_spanR M j r rs
      have hZ := elimCol_zero M j r rs
      set e := elimCol O j r rs
      have hle : spanR M (e.1 :: e.2) ≤ lowZero j ⊓ supp (j + (k + 1)) := hE ▸ h
      have hrow : ∀ x ∈ e.1 :: e.2, rsem M x ∈ lowZero j ⊓ supp (j + (k + 1)) :=
        (spanR_le_iff M _ _).1 hle
      simp only [echAux]
      split_ifs with hz
      · rw [ih (j + 1) _ ?_, hE]
        rw [spanR_le_iff]
        intro x hx
        obtain ⟨h1, h2⟩ := hrow x hx
        refine ⟨fun i hi ↦ ?_, by rwa [show j + 1 + k = j + (k + 1) by omega]⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
        · exact h1 i hi
        · rcases List.mem_cons.1 hx with rfl | hx
          · exact (isZero_iff M _).1 hz
          · exact hZ x hx
      · rw [spanR, ih (j + 1) _ ?_, ← hE]
        · rfl
        rw [spanR_le_iff]
        intro x hx
        obtain ⟨h1, h2⟩ := hrow x (List.mem_cons_of_mem _ hx)
        refine ⟨fun i hi ↦ ?_, by rwa [show j + 1 + k = j + (k + 1) by omega]⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
        · exact h1 i hi
        · exact hZ x hx

/-- **The echelon form spans the same `K[t]`-module** as rows that vanish from column `n` on. -/
theorem spanR_ech (n : ℕ) (rows : List (Row α)) (h : ∀ r ∈ rows, rsem M r ∈ supp n) :
    spanR M (ech O n rows) = spanR M rows := by
  refine echAux_spanR M n 0 rows ?_
  rw [spanR_le_iff]
  intro r hr
  exact ⟨fun i hi ↦ absurd hi (Nat.not_lt_zero _), by rw [zero_add]; exact h r hr⟩

/-- Echelon shape from column `j` on: each row vanishes before its own start `c ≥ j`, is
non-zero at `c`, and the next rows start after `c`. -/
def IsEch : ℕ → List (Row α) → Prop
  | _, [] => True
  | j, r :: L => ∃ c, j ≤ c ∧ (∀ i < c, rsem M r i = 0) ∧ rsem M r c ≠ 0 ∧ IsEch (c + 1) L

lemma IsEch.mono {j j' : ℕ} (hj : j ≤ j') {L : List (Row α)} (h : IsEch M j' L) : IsEch M j L := by
  cases L with
  | nil => trivial
  | cons r L =>
    obtain ⟨c, hc, h1, h2, h3⟩ := h
    exact ⟨c, hj.trans hc, h1, h2, h3⟩

lemma isEch_echAux (k j : ℕ) (rows : List (Row α)) (h : spanR M rows ≤ lowZero j) :
    IsEch M j (echAux O k j rows) := by
  induction k generalizing j rows with
  | zero => trivial
  | succ k ih =>
    cases rows with
    | nil => trivial
    | cons r rs =>
      have hE := elimCol_spanR M j r rs
      have hZ := elimCol_zero M j r rs
      set e := elimCol O j r rs
      have hrow : ∀ x ∈ e.1 :: e.2, rsem M x ∈ lowZero j :=
        (spanR_le_iff M _ _).1 (hE ▸ h)
      simp only [echAux]
      split_ifs with hz
      · refine IsEch.mono M (Nat.le_succ j) (ih (j + 1) _ ?_)
        rw [spanR_le_iff]
        intro x hx i hi
        rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
        · exact hrow x hx i hi
        · rcases List.mem_cons.1 hx with rfl | hx
          · exact (isZero_iff M _).1 hz
          · exact hZ x hx
      · refine ⟨j, le_rfl, hrow _ (List.mem_cons_self ..), fun h0 ↦ hz ((isZero_iff M _).2 h0),
          ih (j + 1) _ ?_⟩
        rw [spanR_le_iff]
        intro x hx i hi
        rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
        · exact hrow x (List.mem_cons_of_mem _ hx) i hi
        · exact hZ x hx

/-- **The output is in echelon form.** -/
theorem isEch_ech (n : ℕ) (rows : List (Row α)) : IsEch M 0 (ech O n rows) :=
  isEch_echAux M n 0 rows (by
    rw [spanR_le_iff]
    exact fun _ _ i hi ↦ absurd hi (Nat.not_lt_zero _))

lemma IsEch.spanR_le {j : ℕ} {L : List (Row α)} (h : IsEch M j L) : spanR M L ≤ lowZero j := by
  induction L generalizing j with
  | nil => exact bot_le
  | cons r L ih =>
    obtain ⟨c, hc, h1, _, h3⟩ := h
    refine sup_le ((span_singleton_le_iff_mem _ _).2 fun i hi ↦ h1 i (by omega)) ?_
    exact (ih h3).trans fun v hv i hi ↦ hv i (by omega)

/-- A vector in the span of an echelon list starting with a row that starts at `c` either lies
in the span of the rest, or vanishes before `c` and not at `c`. -/
lemma lead_cases {r : Row α} {L : List (Row α)} {c : ℕ} (h1 : ∀ i < c, rsem M r i = 0)
    (h2 : rsem M r c ≠ 0) {v : ℕ → K[X]} (hv : v ∈ spanR M (r :: L)) (hL : spanR M L ≤ lowZero (c + 1)) :
    v ∈ spanR M L ∨ (v ∈ lowZero c ∧ v c ≠ 0) := by
  obtain ⟨y, hy, z, hz, rfl⟩ := mem_sup.1 hv
  obtain ⟨a, rfl⟩ := mem_span_singleton.1 hy
  by_cases ha : a = 0
  · left; simpa [ha] using hz
  · right
    have hz' := hL hz
    refine ⟨fun i hi ↦ ?_, ?_⟩
    · simp [h1 i hi, hz' i (by omega)]
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hz' c (by omega), add_zero]
      exact mul_ne_zero ha h2

/-- Triangular with full diagonal: the row in position `k` starts exactly at column `j + k`,
and there are at least `n − j` rows. -/
def IsTri (n : ℕ) : ℕ → List (Row α) → Prop
  | j, [] => n ≤ j
  | j, r :: L => (∀ i < j, rsem M r i = 0) ∧ rsem M r j ≠ 0 ∧ IsTri n (j + 1) L

/-- **Full rank gives a triangular echelon form**: if, for each column `i` from `j` to `n − 1`,
the span has a vector that vanishes before `i` and not at `i`. -/
theorem IsEch.isTri {n j : ℕ} {L : List (Row α)} (hE : IsEch M j L) (hS : spanR M L ≤ supp n)
    (hR : ∀ i, j ≤ i → i < n → ∃ v ∈ spanR M L, v ∈ lowZero i ∧ v i ≠ 0) : IsTri M n j L := by
  induction L generalizing j with
  | nil =>
    by_contra hj
    obtain ⟨v, hv, _, hv0⟩ := hR j le_rfl (by simp only [IsTri] at hj; omega)
    rw [spanR, mem_bot] at hv
    exact hv0 (by rw [hv]; rfl)
  | cons r L ih =>
    obtain ⟨c, hc, h1, h2, h3⟩ := hE
    have hL := h3.spanR_le M
    have hrS : rsem M r ∈ supp n := hS (mem_spanR M _ (List.mem_cons_self ..))
    have hcn : c < n := by
      by_contra hcn
      exact h2 (hrS c (by omega))
    have hcj : c = j := by
      obtain ⟨v, hv, hv1, hv2⟩ := hR j le_rfl (by omega)
      rcases lead_cases M h1 h2 hv hL with hv | ⟨hv3, hv4⟩
      · exact absurd (hL hv j (by omega)) hv2
      · by_contra hne
        exact hv2 (hv3 j (by omega))
    subst hcj
    refine ⟨h1, h2, ih h3 ((le_sup_right).trans hS) fun i hi hin ↦ ?_⟩
    obtain ⟨v, hv, hv1, hv2⟩ := hR i (by omega) hin
    rcases lead_cases M h1 h2 hv hL with hv | ⟨_, hv4⟩
    · exact ⟨v, hv, hv1, hv2⟩
    · exact absurd (hv1 c (by omega)) hv4

end VerifiedRisch.Ech
