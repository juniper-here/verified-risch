import VerifiedRisch.FlatPoly

/-!
# Polynomials modulo relations of roots

The first atoms can be roots: `(n, q)` in the list `R` says `yⁿ = q` for the root `y`, with `q` of lower degree in `y` and otherwise in the roots before it. `red`
lowers the exponents of the roots below these degrees. `fix R N p` is a sorted polynomial with the value of `p`, with such exponents and with atoms before `N`
only (`Ok (Low R N)`).
-/

namespace VerifiedRisch.Flat

open AntiderivCheck

/-! ### Exponents of products -/

lemma getD_mul (j : ℕ) : ∀ a b : Mono, (Mono.mul a b).getD j 0 = a.getD j 0 + b.getD j 0
  | [], b => by simp [Mono.mul]
  | x :: a, [] => by simp [Mono.mul]
  | x :: a, y :: b => by
    cases j with
    | zero => simp [Mono.mul]
    | succ j => simpa [Mono.mul] using getD_mul j a b

lemma mono_eval_set (j : ℕ) : ∀ (m : Mono) {K : Type*} [Field K] (g : ℕ → K) (n : ℕ), n ≤ m.getD j 0 →
    Mono.eval g m = Mono.eval g (m.set j (m.getD j 0 - n)) * g j ^ n
  | [], _, _, g, n, h => by obtain rfl : n = 0 := by simpa using h
                            simp
  | k :: m, _, _, g, n, h => by
    cases j with
    | zero =>
      obtain ⟨c, hc⟩ := Nat.exists_eq_add_of_le (show n ≤ k from h)
      simp only [List.getD_cons_zero, List.set_cons_zero, Mono.eval, hc, Nat.add_sub_cancel_left, pow_add]; ring
    | succ j =>
      rw [List.getD_cons_succ] at h ⊢
      rw [List.set_cons_succ, Mono.eval, Mono.eval, mono_eval_set j m _ n h]; ring

lemma getD_set_self (j : ℕ) (c : ℕ) (m : Mono) (h : m.getD j 0 ≠ 0) : (m.set j c).getD j 0 = c := by
  have hj : j < m.length := by
    by_contra hj
    exact h (List.getD_eq_default _ _ (not_lt.1 hj))
  rw [List.getD_eq_getElem?_getD, List.getElem?_set_self hj]; rfl

lemma getD_set_ne {j k : ℕ} (h : j ≠ k) (c : ℕ) (m : Mono) : (m.set j c).getD k 0 = m.getD k 0 := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne h, List.getD_eq_getElem?_getD]

lemma le_degree {i : ℕ} {p : Poly} {t : ℚ × Mono} (ht : t ∈ p) : t.2.getD i 0 ≤ PP.degree i p := by
  have key : ∀ (p : Poly) (a : ℕ), a ≤ p.foldl (fun a t ↦ max a (t.2.getD i 0)) a ∧ ∀ t ∈ p, t.2.getD i 0 ≤ p.foldl (fun a t ↦ max a (t.2.getD i 0)) a := by
    intro p
    induction p with
    | nil => simp
    | cons s p ih =>
      intro a
      obtain ⟨h1, h2⟩ := ih (max a (s.2.getD i 0))
      exact ⟨(le_max_left _ _).trans h1, List.forall_mem_cons.2 ⟨(le_max_right _ _).trans h1, h2⟩⟩
  exact (key p 0).2 t ht

/-! ### Relations -/

/-- `(n, q)` for each root, the last root first: `yⁿ = q`. -/
abbrev Rels := List (ℕ × Poly)

/-- One use of `yⁿ = q` for the atom `y` with number `j`. -/
def redStep (j n : ℕ) (q p : Poly) : Poly :=
  PP.nz (p.flatMap fun t ↦ if t.2.getD j 0 < n then [t] else q.map fun s ↦ (t.1 * s.1, Mono.mul (t.2.set j (t.2.getD j 0 - n)) s.2))

/-- Use `yⁿ = q` until all exponents of `y` are below `n`. -/
def redAt (j n : ℕ) (q : Poly) : ℕ → Poly → Poly
  | 0, p => p
  | f + 1, p => if p.all fun t ↦ t.2.getD j 0 < n then p else redAt j n q f (redStep j n q p)

/-- **Lower the exponents of the roots.** -/
def red : Rels → Poly → Poly
  | [], p => p
  | r :: R, p => red R (redAt R.length r.1 r.2 (PP.degree R.length p) p)

/-- The exponents of the roots are below the degrees. -/
def Bd : Rels → Mono → Bool
  | [], _ => true
  | r :: R, m => m.getD R.length 0 < r.1 && Bd R m

/-- The relations have the form that is asked for, and hold for the values `g` of the atoms. -/
def RelVal {K : Type*} [Field K] : Rels → (ℕ → K) → Prop
  | [], _ => True
  | r :: R, g => 0 < r.1 ∧ (∀ s ∈ r.2, s.2.length ≤ R.length + 1 ∧ s.2.getD R.length 0 < r.1) ∧ g R.length ^ r.1 = Poly.eval g r.2 ∧ RelVal R g

section

variable {j n : ℕ} {q : Poly}

lemma mem_nz {p : Poly} {t : ℚ × Mono} (h : t ∈ PP.nz p) : ∃ s ∈ p, Mono.trim s.2 = t.2 :=
  (Ok.nz (P := fun m ↦ ∃ s ∈ p, Mono.trim s.2 = m) fun s hs ↦ ⟨s, hs, rfl⟩).mono t h

lemma mem_redStep {p : Poly} {t : ℚ × Mono} (h : t ∈ redStep j n q p) : ∃ s ∈ p, (s.2.getD j 0 < n ∧ ∀ i, t.2.getD i 0 = s.2.getD i 0) ∨
    n ≤ s.2.getD j 0 ∧ ∃ u ∈ q, ∀ i, t.2.getD i 0 = (s.2.set j (s.2.getD j 0 - n)).getD i 0 + u.2.getD i 0 := by
  obtain ⟨r, hr, e⟩ := mem_nz h
  obtain ⟨s, hs, hr⟩ := List.mem_flatMap.1 hr
  refine ⟨s, hs, ?_⟩
  split_ifs at hr with h1
  · rw [List.mem_singleton.1 hr] at e
    exact .inl ⟨h1, fun i ↦ by rw [← e, trim_getD]⟩
  · obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hr
    exact .inr ⟨not_lt.1 h1, u, hu, fun i ↦ by rw [← e, trim_getD, getD_mul]⟩

lemma redAt_lt (hn : 0 < n) (hq : ∀ s ∈ q, s.2.getD j 0 < n) : ∀ (f : ℕ) (p : Poly), (∀ t ∈ p, t.2.getD j 0 < n + f) →
    ∀ t ∈ redAt j n q f p, t.2.getD j 0 < n
  | 0, p, h, t, ht => h t ht
  | f + 1, p, h, t, ht => by
    rw [redAt] at ht
    split_ifs at ht with h1
    · simpa using List.all_eq_true.1 h1 t ht
    · refine redAt_lt hn hq f _ (fun t ht ↦ ?_) t ht
      obtain ⟨s, hs, ⟨h2, e⟩ | ⟨h2, u, hu, e⟩⟩ := mem_redStep ht
      · rw [e]; omega
      · have h3 := h s hs
        have h4 := hq u hu
        rw [e, getD_set_self _ _ _ (by omega)]; omega

lemma redAt_other {i b : ℕ} (hij : j ≠ i) (hq : ∀ s ∈ q, s.2.getD i 0 = 0) : ∀ (f : ℕ) (p : Poly), (∀ t ∈ p, t.2.getD i 0 < b) →
    ∀ t ∈ redAt j n q f p, t.2.getD i 0 < b
  | 0, p, h, t, ht => h t ht
  | f + 1, p, h, t, ht => by
    rw [redAt] at ht
    split_ifs at ht with h1
    · exact h t ht
    · refine redAt_other hij hq f _ (fun t ht ↦ ?_) t ht
      obtain ⟨s, hs, ⟨-, e⟩ | ⟨-, u, hu, e⟩⟩ := mem_redStep ht
      · rw [e]; exact h s hs
      · rw [e, getD_set_ne hij, hq u hu]; exact h s hs

variable {K : Type*} [Field K] {g : ℕ → K}

lemma red_other {i b : ℕ} : ∀ (R : Rels) (p : Poly), RelVal R g → R.length ≤ i → (∀ t ∈ p, t.2.getD i 0 < b) → ∀ t ∈ red R p, t.2.getD i 0 < b
  | [], p, _, _, h => h
  | r :: R, p, hR, hi, h => by
    rw [List.length_cons] at hi
    exact red_other R _ hR.2.2.2 (by omega) (redAt_other (by omega) (fun s hs ↦ List.getD_eq_default _ _ ((hR.2.1 s hs).1.trans hi)) _ _ h)

/-- The exponents of the roots are low afterwards. -/
lemma red_bd : ∀ (R : Rels) (p : Poly), RelVal R g → ∀ t ∈ red R p, Bd R t.2 = true
  | [], _, _, _, _ => rfl
  | r :: R, p, hR, t, ht => by
    rw [Bd, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨red_other R _ hR.2.2.2 le_rfl (redAt_lt hR.1 (fun s hs ↦ (hR.2.1 s hs).2) _ _ fun t ht ↦ by have := le_degree (i := R.length) ht; have := hR.1; omega) t ht,
      red_bd R _ hR.2.2.2 t ht⟩

variable [CharZero K]

lemma eval_redStep (h : g j ^ n = Poly.eval g q) (p : Poly) : Poly.eval g (redStep j n q p) = Poly.eval g p := by
  rw [redStep, PP.eval_nz]
  induction p with
  | nil => rfl
  | cons t p ih =>
    rw [List.flatMap_cons, Poly.eval_append, ih, Poly.eval_cons]
    congr 1
    split_ifs with h1
    · simp
    · refine (Poly.eval_map_mul (t.1, t.2.set j (t.2.getD j 0 - n)) q g).trans ?_
      rw [mono_eval_set j t.2 g n (not_lt.1 h1), h, mul_assoc]

lemma eval_redAt (h : g j ^ n = Poly.eval g q) : ∀ (f : ℕ) (p : Poly), Poly.eval g (redAt j n q f p) = Poly.eval g p
  | 0, _ => rfl
  | f + 1, p => by
    rw [redAt]
    split_ifs
    · rfl
    · rw [eval_redAt h f, eval_redStep h]

/-- **The value stays the same.** -/
lemma eval_red : ∀ (R : Rels) (p : Poly), RelVal R g → Poly.eval g (red R p) = Poly.eval g p
  | [], _, _ => rfl
  | _ :: R, _, hR => (eval_red R _ hR.2.2.2).trans (eval_redAt hR.2.2.1 _ _)

/-! ### Sorted polynomials with low exponents -/

lemma Bd_congr {m m' : Mono} (h : ∀ i, m.getD i 0 = m'.getD i 0) : ∀ R : Rels, Bd R m = Bd R m'
  | [] => rfl
  | r :: R => by rw [Bd, Bd, h, Bd_congr h R]

/-- The monomials that are used: low exponents of the roots, and atoms before `N` only. -/
abbrev Low (R : Rels) (N : ℕ) : Mono → Prop := Upto (fun m ↦ Bd R m = true) N

/-- Is it sorted already? -/
def isOk (R : Rels) (N : ℕ) (p : Poly) : Bool :=
  decide (p.IsChain fun s t ↦ monoLt t.2 s.2) && p.all fun t ↦ t.1 ≠ 0 && t.2.getLast? ≠ some 0 && t.2.length ≤ N && Bd R t.2

lemma isOk_spec {R : Rels} {N : ℕ} {p : Poly} (h : isOk R N p = true) : Ok (Low R N) p := by
  obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 h
  have h2 : ∀ t ∈ p, ((t.1 ≠ 0 ∧ t.2.getLast? ≠ some 0) ∧ t.2.length ≤ N) ∧ Bd R t.2 = true := fun t ht ↦ by simpa using List.all_eq_true.1 h2 t ht
  have h1 := of_decide_eq_true h1
  simp only [monoLt_iff] at h1
  have : IsTrans (ℚ × Mono) fun s t ↦ key t.2 < key s.2 := ⟨fun _ _ _ h h' ↦ h'.trans h⟩
  exact ⟨List.isChain_iff_pairwise.1 h1, fun t ht ↦ (h2 t ht).1.1.1, fun t ht ↦ ⟨(h2 t ht).1.1.2, (h2 t ht).1.2, (h2 t ht).2⟩⟩

/-- **The sorted form of `p`.** -/
def fix (R : Rels) (N : ℕ) (p : Poly) : Poly :=
  if isOk R N p then p else
    -- the filters change nothing for polynomials and relations that make sense
    PP.nz ((red R p).filter fun t ↦ Bd R t.2 && (Mono.trim t.2).length ≤ N)

lemma fix_ok (R : Rels) (N : ℕ) (p : Poly) : Ok (Low R N) (fix R N p) := by
  unfold fix
  split_ifs with h
  · exact isOk_spec h
  · refine .nz fun t ht ↦ ?_
    obtain ⟨h1, h2⟩ : Bd R t.2 = true ∧ (Mono.trim t.2).length ≤ N := by simpa using (List.mem_filter.1 ht).2
    exact ⟨trimmed_trim _, h2, (Bd_congr (trim_getD t.2) R).trans h1⟩

omit [CharZero K] in
lemma mono_eval_zero {N : ℕ} (h : ∀ j, N ≤ j → g j = 0) {m : Mono} (hm : N < (Mono.trim m).length) : Mono.eval g m = 0 := by
  rw [← Mono.eval_trim]
  rcases List.eq_nil_or_concat (Mono.trim m) with h1 | ⟨u, c, h1⟩
  · rw [h1] at hm; simp at hm
  · have h2 := trimmed_trim m
    rw [List.concat_eq_append] at h1
    rw [h1] at hm h2 ⊢
    rw [mono_eval_take u.length _ _ (by simp), h u.length (by rw [List.length_append, List.length_singleton] at hm; omega)]
    have : c ≠ 0 := by simpa [Trimmed] using h2
    simp [this]

lemma eval_fix {R : Rels} {N : ℕ} (hR : RelVal R g) (h : ∀ j, N ≤ j → g j = 0) (p : Poly) : Poly.eval g (fix R N p) = Poly.eval g p := by
  unfold fix
  split_ifs
  · rfl
  rw [PP.eval_nz, ← eval_red R p hR]
  have hb := red_bd R p hR
  generalize red R p = q at hb
  induction q with
  | nil => rfl
  | cons t q ih =>
    have hb := List.forall_mem_cons.1 hb
    rw [List.filter_cons, Poly.eval_cons, ← ih hb.2, hb.1, Bool.true_and]
    split_ifs with h1
    · rw [Poly.eval_cons]
    · rw [mono_eval_zero h (by simpa using h1), mul_zero, zero_add]

end

end VerifiedRisch.Flat
