import AntiderivCheck.Frac
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Ring.List
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Lex
import Mathlib.Data.Prod.Lex
import Mathlib.Order.Fin.Basic

/-!
# Sorted sparse polynomials

A polynomial over `ℚ` in numbered atoms (`AntiderivCheck.Poly`) is *sorted* here (`Ok`) if its terms are in strictly decreasing order, without zero coefficients,
and its monomials have a property that is given. `PP.add` and `PP.nz` give such polynomials.

`coef i k p` is the coefficient of the `k`-th power of the last atom `i`. It is sorted again, and one of them is not empty for `p ≠ []`: so a sorted polynomial that
is not empty has a value `≠ 0`, if this holds with one atom less and the powers of the value of atom `i` are independent (`eval_ne_zero`).
-/

namespace VerifiedRisch.Flat

open AntiderivCheck

/-! ### The order of the monomials -/

/-- The order `monoLt` as an order of pairs. -/
def key (m : Mono) : ℕ ×ₗ List ℕ := toLex (m.length, m.reverse)

lemma key_injective : Function.Injective key := fun a b h ↦ by
  have := congrArg (fun p : ℕ ×ₗ List ℕ ↦ (ofLex p).2) h
  exact List.reverse_injective this

lemma lex_zip : ∀ u v : List ℕ, u.length = v.length →
    ((u.zip v).foldr (fun p acc ↦ if p.1 < p.2 then true else if p.2 < p.1 then false else acc) false = true ↔ u < v)
  | [], [], _ => by simp
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | a :: u, b :: v, h => by
    rw [List.zip_cons_cons, List.foldr_cons, List.cons_lt_cons_iff, ← lex_zip u v (by simpa using h)]
    split_ifs with h1 h2
    · simp [h1]
    · simp [h1, (show b < a from h2).ne']
    · obtain rfl : a = b := le_antisymm (not_lt.1 h2) (not_lt.1 h1)
      simp

lemma monoLt_iff (a b : Mono) : monoLt a b = true ↔ key a < key b := by
  unfold monoLt key
  rw [Prod.Lex.toLex_lt_toLex]
  split_ifs with h
  · simp [h]
  · rw [lex_zip _ _ (by simpa using h)]; simp [not_not.1 h]

/-! ### Sorted polynomials -/

/-- The terms are in strictly decreasing order, the coefficients are `≠ 0`, and the monomials have the property `P`. -/
structure Ok (P : Mono → Prop) (p : Poly) : Prop where
  sorted : p.Pairwise fun s t ↦ key t.2 < key s.2
  ne : ∀ t ∈ p, t.1 ≠ 0
  mono : ∀ t ∈ p, P t.2

variable {P Q : Mono → Prop} {p q : Poly}

lemma Ok.nil : Ok P [] := ⟨.nil, by simp, by simp⟩

lemma Ok.imp (h : Ok P p) (hq : ∀ m, P m → Q m) : Ok Q p := ⟨h.sorted, h.ne, fun t ht ↦ hq _ (h.mono t ht)⟩

lemma Ok.tail {t : ℚ × Mono} (h : Ok P (t :: p)) : Ok P p :=
  ⟨(List.pairwise_cons.1 h.sorted).2, fun s hs ↦ h.ne s (List.mem_cons_of_mem _ hs), fun s hs ↦ h.mono s (List.mem_cons_of_mem _ hs)⟩

lemma Ok.cons {t : ℚ × Mono} (h : Ok P p) (h1 : ∀ s ∈ p, key s.2 < key t.2) (h2 : t.1 ≠ 0) (h3 : P t.2) : Ok P (t :: p) :=
  ⟨List.pairwise_cons.2 ⟨h1, h.sorted⟩, List.forall_mem_cons.2 ⟨h2, h.ne⟩, List.forall_mem_cons.2 ⟨h3, h.mono⟩⟩

lemma mem_merge : ∀ (n : ℕ) (a b : Poly) {t : ℚ × Mono}, t ∈ PP.merge n a b → ∃ s ∈ a ++ b, s.2 = t.2
  | 0, a, b, t, h => ⟨t, h, rfl⟩
  | n + 1, [], b, t, h => ⟨t, by simpa [PP.merge] using h, rfl⟩
  | n + 1, s :: a, [], t, h => ⟨t, by simpa [PP.merge] using h, rfl⟩
  | n + 1, s :: a, u :: b, t, h => by
    simp only [PP.merge] at h
    split_ifs at h
    · obtain ⟨r, hr, e⟩ := mem_merge n a b h
      exact ⟨r, by rcases List.mem_append.1 hr with h | h <;> simp [h], e⟩
    · rcases List.mem_cons.1 h with rfl | h
      · exact ⟨s, by simp, rfl⟩
      · obtain ⟨r, hr, e⟩ := mem_merge n a b h
        exact ⟨r, by rcases List.mem_append.1 hr with h | h <;> simp [h], e⟩
    · rcases List.mem_cons.1 h with rfl | h
      · exact ⟨t, by simp, rfl⟩
      · obtain ⟨r, hr, e⟩ := mem_merge n a (u :: b) h
        exact ⟨r, List.mem_append.2 ((List.mem_append.1 hr).imp_left (List.mem_cons_of_mem _)), e⟩
    · rcases List.mem_cons.1 h with rfl | h
      · exact ⟨t, by simp, rfl⟩
      · obtain ⟨r, hr, e⟩ := mem_merge n (s :: a) b h
        exact ⟨r, List.mem_append.2 ((List.mem_append.1 hr).imp_right (List.mem_cons_of_mem _)), e⟩

lemma Ok.merge : ∀ (n : ℕ) (a b : Poly), a.length + b.length ≤ n → Ok P a → Ok P b → Ok P (PP.merge n a b)
  | 0, a, b, h, _, hb => by
    obtain ⟨h1, h2⟩ := Nat.add_eq_zero_iff.1 (Nat.le_zero.1 h)
    rw [List.length_eq_zero_iff.1 h1]; exact hb
  | n + 1, [], b, _, _, hb => by simpa [PP.merge] using hb
  | n + 1, s :: a, [], _, ha, _ => by simpa [PP.merge] using ha
  | n + 1, s :: a, t :: b, h, ha, hb => by
    have h4 := (List.pairwise_cons.1 ha.sorted).1
    have h5 := (List.pairwise_cons.1 hb.sorted).1
    have hl (a b : Poly) (k : ℕ ×ₗ List ℕ) (h1 : ∀ r ∈ a, key r.2 < k) (h2 : ∀ r ∈ b, key r.2 < k) : ∀ r ∈ PP.merge n a b, key r.2 < k := by
      intro r hr
      obtain ⟨u, hu, e⟩ := mem_merge n a b hr
      rw [← e]
      exact (List.mem_append.1 hu).elim (h1 u) (h2 u)
    simp only [List.length_cons] at h
    simp only [PP.merge]
    split_ifs with h1 h2 h3
    · exact merge n a b (by omega) ha.tail hb.tail
    · exact (merge n a b (by omega) ha.tail hb.tail).cons (hl a b _ h4 (by rwa [← h1] at h5)) h2 (ha.mono s List.mem_cons_self)
    · have h3 := (monoLt_iff _ _).1 h3
      exact (merge n a (t :: b) (by simp; omega) ha.tail hb).cons (hl a (t :: b) _ h4 (List.forall_mem_cons.2 ⟨h3, fun r hr ↦ (h5 r hr).trans h3⟩))
        (ha.ne s List.mem_cons_self) (ha.mono s List.mem_cons_self)
    · have h3 : key s.2 < key t.2 := lt_of_le_of_ne (not_lt.1 fun h ↦ h3 ((monoLt_iff _ _).2 h)) fun h ↦ h1 (key_injective h)
      exact (merge n (s :: a) b (by simp; omega) ha hb.tail).cons (hl (s :: a) b _ (List.forall_mem_cons.2 ⟨h3, fun r hr ↦ (h4 r hr).trans h3⟩) h5)
        (hb.ne t List.mem_cons_self) (hb.mono t List.mem_cons_self)

lemma Ok.add (hp : Ok P p) (hq : Ok P q) : Ok P (PP.add p q) := .merge _ _ _ (by omega) hp hq

lemma Ok.pairs : ∀ {l : List Poly}, (∀ p ∈ l, Ok P p) → ∀ p ∈ PP.nz.pairs l, Ok P p
  | [], h => by simp [PP.nz.pairs]
  | [_], h => by simpa [PP.nz.pairs] using h
  | a :: b :: l, h => by
    simp only [List.mem_cons, forall_eq_or_imp] at h
    rw [PP.nz.pairs]
    exact List.forall_mem_cons.2 ⟨h.1.add h.2.1, pairs h.2.2⟩

lemma Ok.go : ∀ (n : ℕ) {l : List Poly}, (∀ p ∈ l, Ok P p) → Ok P (PP.nz.go n l)
  | 0, l, h => by
    rw [PP.nz.go]
    induction l with
    | nil => exact .nil
    | cons a l ih => exact (h a List.mem_cons_self).add (ih fun p hp ↦ h p (List.mem_cons_of_mem _ hp))
  | n + 1, [], _ => by simpa [PP.nz.go] using Ok.nil
  | n + 1, [a], h => by simpa [PP.nz.go] using h
  | n + 1, a :: b :: l, h => by
    rw [PP.nz.go]
    · exact go n (pairs h)
    all_goals simp

/-- **Sorting gives a sorted polynomial.** -/
lemma Ok.nz (h : ∀ t ∈ p, P (Mono.trim t.2)) : Ok P (PP.nz p) := by
  refine .go _ fun q hq ↦ ?_
  obtain ⟨t, ht, e⟩ := List.mem_filterMap.1 hq
  split_ifs at e with h0
  cases e
  exact ⟨List.pairwise_singleton _ _, by simpa using h0, by simpa using h t ht⟩

/-! ### Monomials without zeros at the end -/

/-- No exponent `0` at the end. -/
def Trimmed (m : Mono) : Prop := m.getLast? ≠ some 0

lemma trim_concat (c : ℕ) : ∀ m : Mono, Mono.trim (m ++ [c]) = if c = 0 then Mono.trim m else m ++ [c]
  | [] => by by_cases h : c = 0 <;> simp [Mono.trim, h]
  | k :: m => by
    rw [List.cons_append, Mono.trim, trim_concat c m]
    split_ifs <;> simp_all [Mono.trim]

lemma trim_length (m : Mono) : (Mono.trim m).length ≤ m.length := by
  induction m using List.reverseRecOn with
  | nil => simp [Mono.trim]
  | append_singleton m c ih => rw [trim_concat]; split_ifs <;> simp; omega

lemma trimmed_trim (m : Mono) : Trimmed (Mono.trim m) := by
  induction m using List.reverseRecOn with
  | nil => simp [Mono.trim, Trimmed]
  | append_singleton m c ih => rw [trim_concat]; split_ifs with h; exacts [ih, by simpa [Trimmed] using h]

lemma trim_getD (m : Mono) (i : ℕ) : (Mono.trim m).getD i 0 = m.getD i 0 := by
  induction m using List.reverseRecOn with
  | nil => simp [Mono.trim]
  | append_singleton m c ih =>
    rw [trim_concat]
    split_ifs with h
    · rw [ih, h]
      rcases lt_trichotomy i m.length with h | rfl | h
      · rw [List.getD_append _ _ _ _ h]
      · simp
      · rw [List.getD_eq_default _ _ h.le, List.getD_eq_default _ _ (by simp; omega)]
    · rfl

lemma Trimmed.trim {m : Mono} (h : Trimmed m) : Mono.trim m = m := by
  induction m using List.reverseRecOn with
  | nil => rfl
  | append_singleton m c ih => rw [trim_concat, ite_eq_right (by simpa [Trimmed] using h)]

/-- Trimming keeps the order of monomials of the same length. -/
lemma key_trim_lt : ∀ (u w : List ℕ), u.length = w.length → u.reverse < w.reverse → key (Mono.trim u) < key (Mono.trim w) := by
  intro u
  induction u using List.reverseRecOn with
  | nil => intro w h h1; rw [List.length_eq_zero_iff.1 h.symm] at h1; exact absurd h1 (lt_irrefl _)
  | append_singleton u c ih =>
    intro w h h1
    rcases List.eq_nil_or_concat w with rfl | ⟨w, d, rfl⟩
    · simp at h
    rw [List.concat_eq_append] at *
    rw [List.length_append, List.length_append, List.length_singleton, List.length_singleton] at h
    rw [List.reverse_append, List.reverse_append, List.reverse_singleton, List.singleton_append, List.reverse_singleton, List.singleton_append,
      List.cons_lt_cons_iff] at h1
    rw [trim_concat, trim_concat]
    have hk (h0 : c < d ∨ c = d ∧ u.reverse < w.reverse) : key (u ++ [c]) < key (w ++ [d]) := by
      rw [key, key, Prod.Lex.toLex_lt_toLex]
      exact .inr ⟨by simp; omega, by simpa [List.cons_lt_cons_iff] using h0⟩
    rcases h1 with h1 | ⟨rfl, h1⟩
    · rw [ite_eq_right (by omega : ¬d = 0)]
      split_ifs with hc
      · rw [key, key, Prod.Lex.toLex_lt_toLex]
        have := trim_length u
        exact .inl (by simp; omega)
      · exact hk (.inl h1)
    · split_ifs with hc
      · exact ih w (by omega) h1
      · exact hk (.inr ⟨rfl, h1⟩)

/-! ### The coefficients of the powers of the last atom -/

/-- The coefficient of the `k`-th power of the last atom `i`. -/
def coef (i k : ℕ) (p : Poly) : Poly :=
  (p.filter fun t ↦ t.2.getD i 0 = k).map fun t ↦ (t.1, if k = 0 then t.2 else Mono.trim (t.2.take i))

/-- The monomials in the atoms before `N` with the property `B`. -/
def Upto (B : Mono → Prop) (N : ℕ) (m : Mono) : Prop := Trimmed m ∧ m.length ≤ N ∧ B m

variable {B : Mono → Prop} {i k : ℕ}

lemma Upto.length_of {m : Mono} (h : Upto B (i + 1) m) : if m.getD i 0 = 0 then m.length ≤ i else ∃ u, u.length = i ∧ m = u ++ [m.getD i 0] := by
  obtain ⟨h1, h2, -⟩ := h
  rcases List.eq_nil_or_concat m with rfl | ⟨u, c, rfl⟩
  · simp
  · rw [List.concat_eq_append] at *
    have hc : c ≠ 0 := by simpa [Trimmed] using h1
    simp only [List.length_append, List.length_singleton] at h2 ⊢
    rcases Nat.lt_or_ge u.length i with h | h
    · rw [ite_eq_left (List.getD_eq_default _ _ (by simp; omega))]; omega
    · obtain rfl : i = u.length := by omega
      simp [hc]

/-- **A coefficient of a sorted polynomial is sorted.** -/
lemma Ok.coef (h : Ok (Upto B (i + 1)) p) (hB : ∀ m, B m → B (Mono.trim (m.take i))) (k : ℕ) : Ok (Upto B i) (coef i k p) := by
  have hm : ∀ t ∈ p.filter fun t ↦ t.2.getD i 0 = k, t ∈ p ∧ t.2.getD i 0 = k := fun t ht ↦ by simpa using List.mem_filter.1 ht
  refine ⟨?_, fun s hs ↦ ?_, fun s hs ↦ ?_⟩
  · refine List.pairwise_map.2 ((List.Pairwise.and_mem.1 (h.sorted.filter _)).imp fun {s t} hst ↦ ?_)
    obtain ⟨hs, ht, hlt⟩ := hst
    obtain ⟨hs, es⟩ := hm s hs
    obtain ⟨ht, et⟩ := hm t ht
    have h1 := (h.mono s hs).length_of
    have h2 := (h.mono t ht).length_of
    rw [es] at h1
    rw [et] at h2
    dsimp only
    split_ifs at h1 h2 ⊢ with hk
    · exact hlt
    · obtain ⟨u, hu, e1⟩ := h1
      obtain ⟨w, hw, e2⟩ := h2
      rw [e1, e2, List.take_left' hu, List.take_left' hw]
      refine key_trim_lt _ _ (hw.trans hu.symm) ?_
      rw [e1, e2, key, key, Prod.Lex.toLex_lt_toLex] at hlt
      simpa [hu, hw, List.cons_lt_cons_iff] using hlt
  · obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hs
    exact h.ne t (hm t ht).1
  · obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hs
    obtain ⟨ht, et⟩ := hm t ht
    have h1 := (h.mono t ht).length_of
    rw [et] at h1
    dsimp only
    split_ifs at h1 ⊢ with hk
    · exact ⟨(h.mono t ht).1, h1, (h.mono t ht).2.2⟩
    · refine ⟨trimmed_trim _, (trim_length _).trans (by simp), hB _ (h.mono t ht).2.2⟩

lemma coef_ne_nil {t : ℚ × Mono} (ht : t ∈ p) : Flat.coef i (t.2.getD i 0) p ≠ [] := by
  unfold Flat.coef
  rw [Ne, List.map_eq_nil_iff]
  exact List.ne_nil_of_mem (List.mem_filter.2 ⟨ht, by simp⟩)

/-! ### Values -/

section Values

variable {K : Type*} [Field K]

lemma mono_eval_take : ∀ (i : ℕ) (m : Mono) (g : ℕ → K), m.length ≤ i + 1 → Mono.eval g m = Mono.eval g (m.take i) * g i ^ m.getD i 0
  | _, [], _, _ => by simp [Mono.eval]
  | 0, [k], g, _ => by simp [Mono.eval]
  | 0, _ :: _ :: _, _, h => by simp at h
  | i + 1, k :: m, g, h => by
    rw [List.take_succ_cons, Mono.eval, Mono.eval, mono_eval_take i m _ (by simpa using h), List.getD_cons_succ, mul_assoc]

lemma mono_eval_congr : ∀ (N : ℕ) (m : Mono) {g g' : ℕ → K}, m.length ≤ N → (∀ j < N, g j = g' j) → Mono.eval g m = Mono.eval g' m
  | _, [], _, _, _, _ => by simp [Mono.eval]
  | N + 1, k :: m, g, g', h, hg => by
    rw [Mono.eval, Mono.eval, hg 0 (by omega), mono_eval_congr N m (by simpa using h) fun j hj ↦ hg (j + 1) (by omega)]

lemma eval_congr {N : ℕ} {g g' : ℕ → K} (hp : ∀ t ∈ p, t.2.length ≤ N) (hg : ∀ j < N, g j = g' j) : Poly.eval g p = Poly.eval g' p := by
  unfold Poly.eval
  exact congrArg List.sum (List.map_congr_left fun t ht ↦ by rw [mono_eval_congr N t.2 (hp t ht) hg])

lemma mono_eval_map {L : Type*} [Field L] (φ : K →+* L) : ∀ (m : Mono) (g : ℕ → K), Mono.eval (fun j ↦ φ (g j)) m = φ (Mono.eval g m)
  | [], _ => by simp [Mono.eval]
  | k :: m, g => by rw [Mono.eval, Mono.eval, map_mul, map_pow, mono_eval_map φ m fun j ↦ g (j + 1)]

lemma eval_map {L : Type*} [Field L] (φ : K →+* L) (g : ℕ → K) (p : Poly) : Poly.eval (fun j ↦ φ (g j)) p = φ (Poly.eval g p) := by
  unfold Poly.eval
  rw [map_list_sum, List.map_map]
  exact congrArg List.sum (List.map_congr_left fun t _ ↦ by simp [mono_eval_map])

variable {g : ℕ → K}

lemma eval_coef (hp : ∀ t ∈ p, t.2.length ≤ i + 1) (h0 : ∀ t ∈ p, t.2.getD i 0 = 0 → t.2.length ≤ i) (k : ℕ) :
    Poly.eval g (coef i k p) * g i ^ k = ((p.filter fun t ↦ t.2.getD i 0 = k).map fun t ↦ (t.1 : K) * Mono.eval g t.2).sum := by
  unfold Poly.eval coef
  rw [List.map_map, ← List.sum_map_mul_right]
  refine congrArg List.sum (List.map_congr_left fun t ht ↦ ?_)
  obtain ⟨ht, e⟩ : t ∈ p ∧ t.2.getD i 0 = k := by simpa using List.mem_filter.1 ht
  rw [mono_eval_take i t.2 g (hp t ht), e, Function.comp_apply]
  dsimp only
  split_ifs with hk
  · rw [List.take_of_length_le (h0 t ht (e.trans hk)), mul_assoc]
  · rw [Mono.eval_trim, mul_assoc]

/-- **A polynomial as the sum of its coefficients times the powers of the last atom.** -/
lemma eval_split (hp : Ok (Upto B (i + 1)) p) {n : ℕ} (hn : ∀ t ∈ p, t.2.getD i 0 < n) :
    Poly.eval g p = ∑ k ∈ Finset.range n, Poly.eval g (coef i k p) * g i ^ k := by
  have h1 : ∀ t ∈ p, t.2.length ≤ i + 1 := fun t ht ↦ (hp.mono t ht).2.1
  have h2 : ∀ t ∈ p, t.2.getD i 0 = 0 → t.2.length ≤ i := fun t ht h ↦ by
    have := (hp.mono t ht).length_of
    rwa [ite_eq_left h] at this
  rw [Finset.sum_congr rfl fun k _ ↦ eval_coef h1 h2 k]
  clear hp h1 h2
  unfold Poly.eval
  induction p with
  | nil => simp
  | cons t p ih =>
    rw [List.map_cons, List.sum_cons, ih fun s hs ↦ hn s (List.mem_cons_of_mem _ hs)]
    have h3 : ∀ k, (((t :: p).filter fun t ↦ t.2.getD i 0 = k).map fun t ↦ (t.1 : K) * Mono.eval g t.2).sum =
        (if t.2.getD i 0 = k then (t.1 : K) * Mono.eval g t.2 else 0) + ((p.filter fun t ↦ t.2.getD i 0 = k).map fun t ↦ (t.1 : K) * Mono.eval g t.2).sum := by
      intro k
      rw [List.filter_cons]
      split_ifs <;> simp_all
    rw [Finset.sum_congr rfl fun k _ ↦ h3 k, Finset.sum_add_distrib, Finset.sum_ite_eq, ite_eq_left (Finset.mem_range.2 (hn t List.mem_cons_self))]

/-- **A sorted polynomial that is not empty has a value `≠ 0`**, if this holds with one atom less and the powers of the value of the last atom are independent. -/
lemma eval_ne_zero (h0 : ∀ c, Ok (Upto B i) c → c ≠ [] → Poly.eval g c ≠ 0) (hB : ∀ m, B m → B (Mono.trim (m.take i))) {n : ℕ}
    (hind : ∀ c : ℕ → Poly, (∀ k, Ok (Upto B i) (c k)) → ∑ k ∈ Finset.range n, Poly.eval g (c k) * g i ^ k = 0 → ∀ k < n, Poly.eval g (c k) = 0)
    (hp : Ok (Upto B (i + 1)) p) (hn : ∀ t ∈ p, t.2.getD i 0 < n) (hne : p ≠ []) : Poly.eval g p ≠ 0 := by
  intro h
  rw [eval_split hp hn] at h
  obtain ⟨t, ht⟩ := List.exists_mem_of_ne_nil p hne
  exact h0 _ (hp.coef hB _) (coef_ne_nil ht) (hind _ (hp.coef hB) h _ (hn t ht))

end Values

end VerifiedRisch.Flat
