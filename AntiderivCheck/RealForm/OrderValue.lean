import AntiderivCheck.RealForm.Print
import AntiderivCheck.RealForm.Value

/-!
# The printing order keeps the value

`Is.order`: where `e` is defined, `order e` is defined and has the value of `e` (real values, `log` as `log |·|`).
-/

namespace AntiderivCheck.RealForm.Order

open Expr

set_option linter.unusedSectionVars false
variable [ParVal]

variable {x : ℝ}

/-! ### Products of integer powers -/

/-- The factors are defined, and those with a negative exponent are not `0`. -/
def ZOk (x : ℝ) (l : List (Expr × ℤ)) : Prop := ∀ s ∈ l, Good s.1 x ∧ (s.2 < 0 → eval s.1 x ≠ 0)

noncomputable def zval (x : ℝ) (l : List (Expr × ℤ)) : ℝ := (l.map fun s => eval s.1 x ^ s.2).prod

theorem zval_cons (s : Expr × ℤ) (l : List (Expr × ℤ)) : zval x (s :: l) = eval s.1 x ^ s.2 * zval x l := by simp [zval]

theorem ZOk.cons {s : Expr × ℤ} {l : List (Expr × ℤ)} : ZOk x (s :: l) ↔ (Good s.1 x ∧ (s.2 < 0 → eval s.1 x ≠ 0)) ∧ ZOk x l := by
  simp [ZOk]

theorem zpow_add_ok {a : ℝ} {m n : ℤ} (hm : m < 0 → a ≠ 0) (hn : n < 0 → a ≠ 0) : a ^ (m + n) = a ^ m * a ^ n := by
  by_cases h : a = 0
  · have h1 : 0 ≤ m := not_lt.1 fun h' => hm h' h
    have h2 : 0 ≤ n := not_lt.1 fun h' => hn h' h
    apply zpow_add'
    by_cases h3 : m + n = 0
    · exact .inr (.inr (by omega))
    · exact .inr (.inl h3)
  · exact zpow_add₀ h m n

theorem addPow_spec {e : Expr} {n : ℤ} (he : Good e x) (hn : n < 0 → eval e x ≠ 0) :
    ∀ {l : List (Expr × ℤ)}, ZOk x l → ZOk x (addPow e n l) ∧ zval x (addPow e n l) = zval x l * eval e x ^ n
  | [], _ => by simpa [addPow, ZOk, zval] using ⟨he, hn⟩
  | s :: l, h => by
    rw [ZOk.cons] at h
    unfold addPow
    split_ifs with hs
    · rw [hs] at h
      refine ⟨ZOk.cons.2 ⟨⟨he, fun h' => ?_⟩, h.2⟩, ?_⟩
      · rcases lt_or_ge n 0 with h1 | h1
        exacts [hn h1, h.1.2 (by simp only at h'; omega)]
      · rw [zval_cons, zval_cons, hs, zpow_add_ok h.1.2 hn]; ring
    · have := addPow_spec he hn h.2
      exact ⟨ZOk.cons.2 ⟨h.1, this.1⟩, by rw [zval_cons, zval_cons, this.2]; ring⟩

theorem takePow_spec {e : Expr} : ∀ {l : List (Expr × ℤ)} {r : ℤ × List (Expr × ℤ)}, takePow e l = some r → ZOk x l →
    (Good e x ∧ (r.1 < 0 → eval e x ≠ 0)) ∧ ZOk x r.2 ∧ zval x l = eval e x ^ r.1 * zval x r.2
  | [], _, h, _ => by simp [takePow] at h
  | s :: l, r, h, hl => by
    rw [ZOk.cons] at hl
    unfold takePow at h
    split_ifs at h with hs
    · obtain rfl := Option.some.inj h
      exact ⟨hs ▸ hl.1, hl.2, by rw [zval_cons, hs]⟩
    · obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.1 h
      obtain ⟨h1, h2, h3⟩ := takePow_spec hq hl.2
      exact ⟨h1, ZOk.cons.2 ⟨hl.1, h2⟩, by rw [zval_cons, h3, zval_cons]; ring⟩

/-! ### Terms -/

noncomputable def nval (x : ℝ) (l : List (Expr × ℕ)) : ℝ := (l.map fun s => eval s.1 x ^ s.2).prod

theorem nval_cons (s : Expr × ℕ) (l : List (Expr × ℕ)) : nval x (s :: l) = eval s.1 x ^ s.2 * nval x l := by simp [nval]
theorem nval_append (l l' : List (Expr × ℕ)) : nval x (l ++ l') = nval x l * nval x l' := by simp [nval]

/-- The factors are defined and the denominator is not `0`. -/
structure Term.Ok (x : ℝ) (t : Term) : Prop where
  num : ∀ s ∈ t.num, Good s.1 x
  den : ∀ s ∈ t.den, Good s.1 x
  ne : nval x t.den ≠ 0

noncomputable def Term.val (x : ℝ) (t : Term) : ℝ := t.c * nval x t.num / nval x t.den

/-- `t` is defined at `x` and has the value `y`. -/
def Term.Is (x : ℝ) (t : Term) (y : ℝ) : Prop := t.Ok x ∧ t.val x = y

/-- A sum of terms is defined at `x` and has the value `y`. -/
def Sums (x : ℝ) (l : List Term) (y : ℝ) : Prop := (∀ t ∈ l, t.Ok x) ∧ (l.map (Term.val x)).sum = y

theorem Sums.nil : Sums x [] 0 := ⟨by simp, by simp⟩
theorem Sums.cons {t : Term} {l : List Term} {y z : ℝ} (ht : t.Is x y) (hl : Sums x l z) : Sums x (t :: l) (y + z) :=
  ⟨by simpa using ⟨ht.1, hl.1⟩, by simp [ht.2, hl.2]⟩
theorem Sums.append {l l' : List Term} {y z : ℝ} (h : Sums x l y) (h' : Sums x l' z) : Sums x (l ++ l') (y + z) :=
  ⟨fun t ht => (List.mem_append.1 ht).elim (h.1 t) (h'.1 t), by simp [h.2, h'.2]⟩
theorem Sums.one {t : Term} {y : ℝ} (ht : t.Is x y) : Sums x [t] y := by simpa using Sums.cons ht .nil
theorem Sums.perm {l l' : List Term} {y : ℝ} (h : Sums x l y) (p : l'.Perm l) : Sums x l' y :=
  ⟨fun t ht => h.1 t (p.mem_iff.1 ht), by rw [(p.map _).sum_eq, h.2]⟩

theorem ne_of_nval_ne {l : List (Expr × ℕ)} (h : nval x l ≠ 0) {s : Expr × ℕ} (hs : s ∈ l) : eval s.1 x ^ s.2 ≠ 0 := fun h' =>
  h (List.prod_eq_zero (List.mem_map.2 ⟨s, hs, h'⟩))

theorem nval_perm {l l' : List (Expr × ℕ)} (p : l'.Perm l) : nval x l' = nval x l := (p.map _).prod_eq

theorem sorted_perm (l : List (Expr × ℕ)) : (sorted l).Perm l := by
  unfold sorted
  split_ifs
  · rfl
  · have := (List.mergeSort_perm (l.map fun t => (key t.1, t)) fun a b => le a.1 b.1).map (·.2)
    rwa [List.map_map, show ((·.2) ∘ fun t : Expr × ℕ => (key t.1, t)) = id from rfl, List.map_id] at this

theorem powers_spec {num den : List (Expr × ℕ)} (hn : ∀ s ∈ num, Good s.1 x) (hd : ∀ s ∈ den, Good s.1 x) (h0 : nval x den ≠ 0) :
    ZOk x (powers num den) ∧ zval x (powers num den) = nval x num / nval x den := by
  have key1 : ∀ {num : List (Expr × ℕ)} {l : List (Expr × ℤ)}, (∀ s ∈ num, Good s.1 x) → ZOk x l →
      ZOk x (num.foldl (fun l s => addPow s.1 s.2 l) l) ∧
        zval x (num.foldl (fun l s => addPow s.1 s.2 l) l) = zval x l * nval x num := by
    intro num
    induction num with
    | nil => intro l _ h; simpa [nval] using h
    | cons s num ih =>
      intro l hn h
      have := addPow_spec (n := (s.2 : ℤ)) (hn s (by simp)) (fun h => absurd h (by omega)) h
      have := ih (fun t ht => hn t (by simp [ht])) this.1 |>.imp_right (·.trans (by rw [this.2]))
      exact ⟨this.1, this.2.trans (by rw [nval_cons, zpow_natCast]; ring)⟩
  have key2 : ∀ {den : List (Expr × ℕ)} {l : List (Expr × ℤ)}, (∀ s ∈ den, Good s.1 x) → nval x den ≠ 0 → ZOk x l →
      ZOk x (den.foldl (fun l s => addPow s.1 (-(s.2 : ℤ)) l) l) ∧
        zval x (den.foldl (fun l s => addPow s.1 (-(s.2 : ℤ)) l) l) = zval x l / nval x den := by
    intro den
    induction den with
    | nil => intro l _ _ h; simpa [nval] using h
    | cons s den ih =>
      intro l hn h0 h
      have hs := ne_of_nval_ne h0 (List.mem_cons_self (a := s))
      rw [nval_cons] at h0
      have := addPow_spec (n := -(s.2 : ℤ)) (hn s (by simp)) (fun h h' => hs (by rw [h']; exact zero_pow (by omega))) h
      have := ih (fun t ht => hn t (by simp [ht])) (right_ne_zero_of_mul h0) this.1 |>.imp_right (·.trans (by rw [this.2]))
      exact ⟨this.1, this.2.trans (by rw [nval_cons, zpow_neg, zpow_natCast]; field_simp)⟩
  have h1 := key1 hn (l := []) (by simp [ZOk])
  have h2 := key2 hd h0 h1.1
  exact ⟨h2.1, h2.2.trans (by rw [h1.2]; simp [zval])⟩

theorem ofPowers_is {c : ℚ} {l : List (Expr × ℤ)} (h : ZOk x l) : (ofPowers c l).Is x (c * zval x l) := by
  have key1 : ∀ l : List (Expr × ℤ), ZOk x l → nval x ((l.filter (·.2 < 0)).map fun s => (s.1, (-s.2).toNat)) ≠ 0 ∧
      nval x ((l.filter (0 < ·.2)).map fun s => (s.1, s.2.toNat)) /
        nval x ((l.filter (·.2 < 0)).map fun s => (s.1, (-s.2).toNat)) = zval x l := by
    intro l
    induction l with
    | nil => simp [nval, zval]
    | cons s l ih =>
      intro h
      rw [ZOk.cons] at h
      obtain ⟨h1, h2⟩ := ih h.2
      rw [zval_cons, ← h2]
      rcases lt_trichotomy s.2 0 with h3 | h3 | h3
      · have h4 := h.1.2 h3
        have h5 : eval s.1 x ^ s.2 = (eval s.1 x ^ (-s.2).toNat)⁻¹ := by
          rw [← zpow_natCast, Int.toNat_of_nonneg (by omega), zpow_neg, inv_inv]
        simp only [List.filter_cons, decide_eq_true h3, decide_eq_false (not_lt.2 h3.le), ite_true, Bool.false_eq_true, ite_false, List.map_cons, nval_cons, h5]
        exact ⟨mul_ne_zero (pow_ne_zero _ h4) h1, by field_simp⟩
      · simp only [List.filter_cons, h3, lt_irrefl, decide_false, Bool.false_eq_true, ite_false, zpow_zero, one_mul]
        exact ⟨h1, trivial⟩
      · have h5 : eval s.1 x ^ s.2 = eval s.1 x ^ s.2.toNat := by rw [← zpow_natCast, Int.toNat_of_nonneg h3.le]
        simp only [List.filter_cons, decide_eq_true h3, decide_eq_false (not_lt.2 h3.le), ite_true, Bool.false_eq_true, ite_false, List.map_cons, nval_cons, h5]
        exact ⟨h1, by ring⟩
  obtain ⟨h1, h2⟩ := key1 l h
  refine ⟨⟨fun s hs => ?_, fun s hs => ?_, ?_⟩, ?_⟩
  · obtain ⟨t, ht, rfl⟩ := List.mem_map.1 ((sorted_perm _).mem_iff.1 hs)
    exact (h t (List.mem_of_mem_filter ht)).1
  · obtain ⟨t, ht, rfl⟩ := List.mem_map.1 ((sorted_perm _).mem_iff.1 hs)
    exact (h t (List.mem_of_mem_filter ht)).1
  · rw [ofPowers, nval_perm (sorted_perm _)]; exact h1
  · rw [Term.val, ofPowers]; simp only
    rw [nval_perm (sorted_perm _), nval_perm (sorted_perm _), mul_div_assoc, h2]

theorem factors_spec {l : List (Expr × ℕ)} (h : ∀ s ∈ l, Good s.1 x) :
    (∀ s ∈ factors l, Good s.1 x) ∧ nval x (factors l) = nval x l := by
  have key1 : ∀ (l : List (Expr × ℕ)) (z : List (Expr × ℤ)), (∀ s ∈ z, 0 ≤ s.2) → ∀ s ∈ l.foldl (fun l s => addPow s.1 s.2 l) z, 0 ≤ s.2 := by
    have key2 : ∀ (e : Expr) (n : ℕ) (z : List (Expr × ℤ)), (∀ s ∈ z, 0 ≤ s.2) → ∀ s ∈ addPow e n z, 0 ≤ s.2 := by
      intro e n z
      induction z with
      | nil => intro _; simp [addPow]
      | cons t z ih =>
        intro h
        simp only [List.forall_mem_cons] at h
        unfold addPow
        split_ifs
        · simp only [List.forall_mem_cons]; exact ⟨by omega, h.2⟩
        · simp only [List.forall_mem_cons]; exact ⟨h.1, ih h.2⟩
    intro l
    induction l with
    | nil => intro z h; exact h
    | cons s l ih => intro z h; exact ih _ (key2 _ _ _ h)
  obtain ⟨h1, h2⟩ := powers_spec (den := []) h (by simp) (by simp [nval])
  have h3 : ∀ s ∈ powers l [], 0 ≤ s.2 := key1 l [] (by simp)
  refine ⟨fun s hs => ?_, ?_⟩
  · obtain ⟨t, ht, rfl⟩ := List.mem_map.1 ((sorted_perm _).mem_iff.1 hs)
    exact (h1 t ht).1
  · rw [factors, nval_perm (sorted_perm _), ← div_one (nval x l), show (1 : ℝ) = nval x [] by simp [nval], ← h2, nval, zval, List.map_map]
    refine congrArg _ (List.map_congr_left fun s hs => ?_)
    simp only [Function.comp]
    rw [← zpow_natCast, Int.toNat_of_nonneg (h3 s hs)]

/-! ### Signs and rational factors -/

theorem negE_is {e : Expr} {y : ℝ} (h : RealForm.Is x e y) : RealForm.Is x (negE e) (-y) := by
  fun_induction negE e generalizing y with
  | case1 c => exact ⟨trivial, by rw [← h.2]; simp [eval]⟩
  | case2 a b iha ihb => exact ⟨⟨(iha ⟨h.1.1, rfl⟩).1, (ihb ⟨h.1.2, rfl⟩).1⟩, by rw [← h.2, eval, eval, (iha ⟨h.1.1, rfl⟩).2, (ihb ⟨h.1.2, rfl⟩).2]; ring⟩
  | case3 c a =>
    have := (Is.const x (-c)).smulE (⟨h.1.2, rfl⟩ : RealForm.Is x a _)
    rwa [← h.2, eval, eval, show -((c : ℝ) * eval a x) = ((-c : ℚ) : ℝ) * eval a x by push_cast; ring]
  | case4 a => exact ⟨⟨trivial, h.1⟩, by rw [← h.2]; simp [eval]⟩

theorem peel_is {e : Expr} {y : ℝ} (h : RealForm.Is x e y) : ∃ z, RealForm.Is x (peel e).2 z ∧ (peel e).1 * z = y := by
  fun_induction peel e generalizing y with
  | case1 c => exact ⟨1, by simpa using Is.const x 1, by rw [← h.2]; simp [eval]⟩
  | case2 a b c a' hp ih =>
    obtain ⟨z, h1, h2⟩ := ih ⟨h.1.1, rfl⟩
    rw [hp] at h1 h2
    exact ⟨_, h1.smulE ⟨h.1.2, rfl⟩, by rw [← h.2, eval, ← h2]; simp only; ring⟩
  | case3 a b c a' hp ih =>
    obtain ⟨z, h1, h2⟩ := ih ⟨h.1.1, rfl⟩
    rw [hp] at h1 h2
    exact ⟨_, h1.div ⟨h.1.2.1, rfl⟩ h.1.2.2, by rw [← h.2, eval, ← h2]; simp only; ring⟩
  | case4 e => exact ⟨y, h, by simp⟩

theorem unpeel_is {c : ℚ} {e : Expr} {y : ℝ} (h : RealForm.Is x e y) : RealForm.Is x (unpeel c e) (c * y) := by
  fun_induction unpeel c e generalizing y with
  | case1 => exact ⟨trivial, by rw [← h.2]; simp [eval]⟩
  | case2 a b ih => rw [← h.2, eval, ← mul_assoc]; exact (ih ⟨h.1.1, rfl⟩).smulE ⟨h.1.2, rfl⟩
  | case3 a b hc => rw [hc, Rat.cast_one, one_mul]; exact h
  | case4 | case5 => rw [← h.2]; exact ⟨⟨trivial, h.1⟩, rfl⟩
  | case6 a b _ _ _ ih => rw [← h.2, eval, ← mul_div_assoc]; exact (ih ⟨h.1.1, rfl⟩).div ⟨h.1.2.1, rfl⟩ h.1.2.2
  | case7 => exact (Is.const x c).smulE h

/-! ### Sums with rational coefficients -/

/-- `∑ cᵢ eᵢ` is defined and has the value `y`. -/
def Lin (x : ℝ) (l : List (ℚ × Expr)) (y : ℝ) : Prop := (∀ t ∈ l, Good t.2 x) ∧ (l.map fun t => t.1 * eval t.2 x).sum = y

theorem Lin.perm {l l' : List (ℚ × Expr)} {y : ℝ} (h : Lin x l y) (p : l'.Perm l) : Lin x l' y :=
  ⟨fun t ht => h.1 t (p.mem_iff.1 ht), by rw [(p.map _).sum_eq, h.2]⟩

theorem Lin.append {l l' : List (ℚ × Expr)} {y z : ℝ} (h : Lin x l y) (h' : Lin x l' z) : Lin x (l ++ l') (y + z) :=
  ⟨fun t ht => (List.mem_append.1 ht).elim (h.1 t) (h'.1 t), by rw [List.map_append, List.sum_append, h.2, h'.2]⟩

theorem addends_lin {e : Expr} {y : ℝ} (h : RealForm.Is x e y) : Lin x (addends e) y := by
  fun_induction addends e generalizing y with
  | case1 a b iha ihb => rw [← h.2]; exact (iha ⟨h.1.1, rfl⟩).append (ihb ⟨h.1.2, rfl⟩)
  | case2 e =>
    obtain ⟨z, h1, h2⟩ := peel_is h
    exact ⟨by simpa using h1.1, by simpa [h1.2] using h2⟩

theorem Lin.toE {l : List (ℚ × Expr)} {y : ℝ} (h : Lin x l y) :
    RealForm.Is x (l.foldl (fun e t => sadd e (unpeel t.1 t.2)) (const 0)) y := by
  have := Is.sum (Is.const x 0) fun t (ht : t ∈ l) => unpeel_is (c := t.1) (⟨h.1 t ht, rfl⟩ : RealForm.Is x t.2 _)
  rwa [Rat.cast_zero, zero_add, h.2] at this

theorem rev_is {e : Expr} {y : ℝ} (h : RealForm.Is x e y) : RealForm.Is x (rev e) y :=
  ((addends_lin h).perm (List.reverse_perm _)).toE

theorem argOf_is {l : List (ℚ × Expr)} {y : ℝ} (h : Lin x l y) : RealForm.Is x (argOf l) y := by
  unfold argOf
  refine Lin.toE ?_
  split
  · split_ifs
    exacts [h.perm (List.reverse_perm _), h]
  · exact h

theorem addTerm_lin {c : ℚ} {e : Expr} (he : Good e x) : ∀ {l : List (ℚ × Expr)} {y : ℝ}, Lin x l y → Lin x (addTerm c e l) (y + c * eval e x)
  | [], y, h => ⟨by simpa [addTerm] using he, by simp [addTerm, ← h.2]⟩
  | s :: l, y, h => by
    have hl : Lin x l _ := ⟨fun t ht => h.1 t (List.mem_cons_of_mem _ ht), rfl⟩
    rw [← h.2]
    unfold addTerm
    split_ifs with hs
    · refine ⟨fun t ht => ?_, ?_⟩
      · rcases List.mem_cons.1 ht with rfl | ht
        exacts [he, hl.1 t ht]
      · simp only [List.map_cons, List.sum_cons, hs, Rat.cast_add]; ring
    · have := addTerm_lin (c := c) he hl
      refine ⟨fun t ht => ?_, ?_⟩
      · rcases List.mem_cons.1 ht with rfl | ht
        exacts [h.1 _ List.mem_cons_self, this.1 t ht]
      · simp only [List.map_cons, List.sum_cons, this.2]; ring

theorem combine_lin {l : List (ℤ × Expr)} (h : ∀ a ∈ l, Good a.2 x) : Lin x (combine l) (l.map fun a => a.1 * eval a.2 x).sum := by
  have h1 : Lin x (l.flatMap fun a => (addends a.2).map fun t => ((a.1 : ℚ) * t.1, t.2)) (l.map fun a => a.1 * eval a.2 x).sum := by
    induction l with
    | nil => exact ⟨by simp, by simp⟩
    | cons a l ih =>
      rw [List.flatMap_cons, List.map_cons, List.sum_cons]
      refine Lin.append ?_ (ih fun b hb => h b (List.mem_cons_of_mem _ hb))
      have := addends_lin (⟨h a List.mem_cons_self, rfl⟩ : RealForm.Is x a.2 _)
      refine ⟨fun t ht => ?_, ?_⟩
      · obtain ⟨s, hs, rfl⟩ := List.mem_map.1 ht
        exact this.1 s hs
      · rw [List.map_map, ← this.2, ← List.sum_map_mul_left]
        refine congrArg _ (List.map_congr_left fun t _ => ?_)
        simp only [Function.comp]; push_cast; ring
  have h2 : ∀ {l l' : List (ℚ × Expr)} {y z : ℝ}, Lin x l y → Lin x l' z → Lin x (l.foldl (fun l t => addTerm t.1 t.2 l) l') (z + y) := by
    intro l
    induction l with
    | nil => intro l' y z h h'; simpa [← h.2] using h'
    | cons t l ih =>
      intro l' y z h h'
      have := ih ⟨fun s hs => h.1 s (List.mem_cons_of_mem _ hs), rfl⟩ (addTerm_lin (c := t.1) (h.1 t List.mem_cons_self) h')
      rwa [← h.2, List.map_cons, List.sum_cons, ← add_assoc]
  have h3 := h2 h1 (⟨by simp, by simp⟩ : Lin x [] 0)
  rw [zero_add] at h3
  have h4 : ∀ {l : List (ℚ × Expr)} {y : ℝ}, Lin x l y → Lin x (l.filter (·.1 ≠ 0)) y := by
    intro l y h
    refine ⟨fun t ht => h.1 t (List.mem_of_mem_filter ht), ?_⟩
    rw [← h.2]
    clear h
    induction l with
    | nil => rfl
    | cons t l ih => by_cases ht : t.1 = 0 <;> simp_all
  unfold combine
  refine (h4 h3).perm ?_
  have := (List.mergeSort_perm ((((l.flatMap fun a => (addends a.2).map fun t => ((a.1 : ℚ) * t.1, t.2)).foldl (fun l t => addTerm t.1 t.2 l) []).filter
    (·.1 ≠ 0)).map fun t => ((combine.deg t.2, key t.2), t)) fun a b => combine.le a.1 b.1).map (·.2)
  rwa [List.map_map, show ((·.2) ∘ fun t : ℚ × Expr => ((combine.deg t.2, key t.2), t)) = id from rfl, List.map_id] at this

/-! ### Products in lowest terms -/

theorem intoRoot_spec {a : ℚ × List (Expr × ℤ)} {minus : Bool} {e : Expr} (h : ZOk x a.2) :
    ZOk x (intoRoot a minus e).2 ∧ (intoRoot a minus e).1 * zval x (intoRoot a minus e).2 = a.1 * zval x a.2 := by
  unfold intoRoot
  split
  swap; · exact ⟨h, rfl⟩
  rename_i u q
  split
  · exact ⟨h, rfl⟩
  rename_i h0
  simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_false, List.any_eq_true, decide_eq_true_eq] at h0
  obtain ⟨s, hs, hse⟩ := h0.2
  have hg : Good (root u q) x := hse ▸ (h s hs).1
  obtain ⟨hu, hu0, hq⟩ := hg
  have hr0 : eval (root u q) x ≠ 0 := (Real.rpow_pos_of_pos hu0 _).ne'
  have hw : RealForm.Is x (if minus then negE u else u) (if minus then -eval u x else eval u x) := by
    cases minus
    exacts [⟨hu, rfl⟩, negE_is ⟨hu, rfl⟩]
  simp only
  split
  swap; · exact ⟨h, rfl⟩
  rename_i m l hm
  have key : ZOk x l ∧ zval x a.2 = (if minus then -eval u x else eval u x) ^ m * zval x l := by
    rcases h1 : takePow (if minus then negE u else u) a.2 with _ | r
    · rw [h1] at hm
      obtain ⟨_, h2, h3⟩ := takePow_spec hm h
      exact ⟨h2, by rw [h3, (rev_is hw).2]⟩
    · rw [h1] at hm
      obtain rfl : r = (m, l) := Option.some.inj hm
      obtain ⟨_, h2, h3⟩ := takePow_spec h1 h
      exact ⟨h2, by rw [h3, hw.2]⟩
  have hp : eval (root u q) x ^ ((q : ℤ) * m) = eval u x ^ m := by
    rw [zpow_mul, zpow_natCast]
    congr 1
    exact Real.rpow_inv_natCast_pow hu0.le hq.ne'
  have := addPow_spec (e := root u q) (n := (q : ℤ) * m) ⟨hu, hu0, hq⟩ (fun _ => hr0) key.1
  refine ⟨this.1, ?_⟩
  rw [this.2, hp, key.2]
  cases minus
  · simp only [Bool.false_and, Bool.false_eq_true, ite_false]; ring
  · simp only [Bool.true_and, decide_eq_true_eq, ite_true]
    rcases Int.even_or_odd m with hm | hm
    · rw [ite_eq_right (by have := Int.even_iff.1 hm; omega), hm.neg_zpow]; ring
    · rw [ite_eq_left (by have := Int.odd_iff.1 hm; omega), hm.neg_zpow]; push_cast; ring

theorem foldl_intoRoot {minus : Bool} (es : List Expr) : ∀ {a : ℚ × List (Expr × ℤ)}, ZOk x a.2 →
    ZOk x (es.foldl (intoRoot · minus ·) a).2 ∧
      (es.foldl (intoRoot · minus ·) a).1 * zval x (es.foldl (intoRoot · minus ·) a).2 = a.1 * zval x a.2 := by
  induction es with
  | nil => intro a h; exact ⟨h, rfl⟩
  | cons e es ih =>
    intro a h
    have h1 := intoRoot_spec (minus := minus) (e := e) h
    have h2 := ih h1.1
    exact ⟨h2.1, h2.2.trans h1.2⟩

/-- Of `√u` and `√(-u)` only one has a real value. -/
theorem twoRoots_eq {a : ℚ × List (Expr × ℤ)} {s : Expr × ℤ} (h : ZOk x a.2) (hs : Good s.1 x) : twoRoots a s = a := by
  unfold twoRoots
  split
  swap; · rfl
  rename_i u q hu
  rw [hu] at hs
  simp only
  split
  · rfl
  rename_i h0
  simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_false, List.any_eq_true, decide_eq_true_eq] at h0
  obtain ⟨t, ht, hte⟩ := h0.2
  have h1 : Good (root (negE u) q) x := hte ▸ (h t ht).1
  have h2 := h1.2.1
  rw [(negE_is ⟨hs.1, rfl⟩).2] at h2
  linarith [hs.2.1]

theorem foldl_twoRoots {a : ℚ × List (Expr × ℤ)} (h : ZOk x a.2) : ∀ {l : List (Expr × ℤ)}, (∀ s ∈ l, Good s.1 x) → l.foldl twoRoots a = a
  | [], _ => rfl
  | s :: l, hl => by
    rw [List.foldl_cons, twoRoots_eq h (hl s List.mem_cons_self)]
    exact foldl_twoRoots h fun t ht => hl t (List.mem_cons_of_mem _ ht)

theorem norm_is {t : Term} {y : ℝ} (h : t.Is x y) : t.norm.Is x y := by
  obtain ⟨h1, h2⟩ := powers_spec h.1.num h.1.den h.1.ne
  have h3 : ZOk x ((powers t.num t.den).filter (·.2 ≠ 0)) ∧ zval x ((powers t.num t.den).filter (·.2 ≠ 0)) = zval x (powers t.num t.den) := by
    refine ⟨fun s hs => h1 s (List.mem_of_mem_filter hs), ?_⟩
    clear h1 h2
    induction powers t.num t.den with
    | nil => rfl
    | cons s l ih => by_cases hs : s.2 = 0 <;> simp_all [zval_cons]
  unfold Term.norm
  simp only
  have h4 := foldl_intoRoot (minus := false) (((powers t.num t.den).filter (·.2 ≠ 0)).map (·.1)) (a := (t.c, _)) h3.1
  have h5 := foldl_intoRoot (minus := true) (((powers t.num t.den).filter (·.2 ≠ 0)).map (·.1)) h4.1
  rw [foldl_twoRoots h5.1 fun s hs => (h5.1 s hs).1]
  have h6 := ofPowers_is (c := (((((powers t.num t.den).filter (·.2 ≠ 0)).map (·.1)).foldl (intoRoot · true ·)
    ((((powers t.num t.den).filter (·.2 ≠ 0)).map (·.1)).foldl (intoRoot · false ·) (t.c, (powers t.num t.den).filter (·.2 ≠ 0)))).1)) h5.1
  rw [h5.2, h4.2, h3.2, h2, ← mul_div_assoc] at h6
  rwa [← h.2]

/-! ### Terms of an expression -/

theorem Term.Is.scale {t : Term} {y : ℝ} (h : t.Is x y) {c c' : ℚ} (hc : t.c * c = c') : Term.Is x { t with c := c' } (y * c) :=
  ⟨⟨h.1.num, h.1.den, h.1.ne⟩, by rw [← h.2, ← hc]; simp only [Term.val]; push_cast; ring⟩

theorem Term.Is.neg {t : Term} {y : ℝ} (h : t.Is x y) : t.neg.Is x (-y) := by
  have := h.scale (c := -1) (c' := -t.c) (by ring)
  rwa [Rat.cast_neg, Rat.cast_one, mul_neg_one] at this

theorem Sums.neg {l : List Term} {y : ℝ} (h : Sums x l y) : Sums x (l.map Term.neg) (-y) := by
  refine ⟨fun t ht => ?_, ?_⟩
  · obtain ⟨s, hs, rfl⟩ := List.mem_map.1 ht
    exact (Term.Is.neg ⟨h.1 s hs, rfl⟩).1
  · rw [List.map_map, ← h.2, neg_eq_neg_one_mul, ← List.sum_map_mul_left]
    exact congrArg _ (List.map_congr_left fun t ht => (Term.Is.neg ⟨h.1 t ht, rfl⟩).2.trans (neg_eq_neg_one_mul _))

theorem Term.is_const (c : ℚ) : Term.Is x { c := c } c := ⟨⟨by simp, by simp, by simp [nval]⟩, by simp [Term.val, nval]⟩

theorem Term.is_atom {e : Expr} {y : ℝ} (h : RealForm.Is x e y) (c : ℚ) : Term.Is x { c := c, num := [(e, 1)] } (c * y) :=
  ⟨⟨by simpa using h.1, by simp, by simp [nval]⟩, by simp [Term.val, nval, h.2]⟩

theorem Term.Is.mul {s t : Term} {y z : ℝ} (hs : s.Is x y) (ht : t.Is x z) : Term.Is x ⟨s.c * t.c, s.num ++ t.num, s.den ++ t.den⟩ (y * z) := by
  refine ⟨⟨fun a ha => (List.mem_append.1 ha).elim (hs.1.num a) (ht.1.num a), fun a ha => (List.mem_append.1 ha).elim (hs.1.den a) (ht.1.den a),
    by rw [nval_append]; exact mul_ne_zero hs.1.ne ht.1.ne⟩, ?_⟩
  rw [← hs.2, ← ht.2]; simp only [Term.val, nval_append]; push_cast; rw [div_mul_div_comm]; ring

theorem Term.Is.div {s t : Term} {y z : ℝ} (hs : s.Is x y) (ht : t.Is x z) (hz : z ≠ 0) :
    Term.Is x ⟨s.c / t.c, s.num ++ t.den, s.den ++ t.num⟩ (y / z) := by
  have h1 : nval x t.num ≠ 0 := fun h => hz (by rw [← ht.2, Term.val, h]; simp)
  refine ⟨⟨fun a ha => (List.mem_append.1 ha).elim (hs.1.num a) (ht.1.den a), fun a ha => (List.mem_append.1 ha).elim (hs.1.den a) (ht.1.num a),
    by rw [nval_append]; exact mul_ne_zero hs.1.ne h1⟩, ?_⟩
  rw [← hs.2, ← ht.2]; simp only [Term.val, nval_append]; push_cast; rw [div_div_div_eq, div_mul_eq_mul_div, div_div]
  congr 1 <;> ring

theorem nval_pow (n : ℕ) (l : List (Expr × ℕ)) : nval x (l.map fun t => (t.1, n * t.2)) = nval x l ^ n := by
  induction l with
  | nil => simp [nval]
  | cons s l ih => rw [List.map_cons, nval_cons, ih, nval_cons, mul_pow, ← pow_mul, mul_comm n]

theorem Term.Is.pow {s : Term} {y : ℝ} (hs : s.Is x y) (n : ℕ) :
    Term.Is x ⟨s.c ^ n, s.num.map fun t => (t.1, n * t.2), s.den.map fun t => (t.1, n * t.2)⟩ (y ^ n) := by
  refine ⟨⟨fun a ha => ?_, fun a ha => ?_, by rw [nval_pow]; exact pow_ne_zero _ hs.1.ne⟩, ?_⟩
  · obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ha; exact hs.1.num b hb
  · obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ha; exact hs.1.den b hb
  · rw [← hs.2]; simp only [Term.val, nval_pow]; push_cast; rw [div_pow, mul_pow]

theorem ofE_is {e : Expr} {y : ℝ} (h : RealForm.Is x e y) : (ofE e).Is x y := by
  fun_induction ofE e generalizing y with
  | case1 c => rw [← h.2]; exact Term.is_const c
  | case2 a b s t iha ihb => rw [← h.2]; exact (iha ⟨h.1.1, rfl⟩).mul (ihb ⟨h.1.2, rfl⟩)
  | case3 a b s t iha ihb => rw [← h.2]; exact (iha ⟨h.1.1, rfl⟩).div (ihb ⟨h.1.2.1, rfl⟩) h.1.2.2
  | case4 a s ih => rw [← h.2]; exact (ih ⟨h.1, rfl⟩).neg
  | case5 a n s ih => rw [← h.2]; exact (ih ⟨h.1, rfl⟩).pow n
  | case6 e => simpa using Term.is_atom h 1

theorem summands_sums {e : Expr} {y : ℝ} (h : RealForm.Is x e y) : Sums x (summands e) y := by
  fun_induction summands e generalizing y with
  | case1 => exact .one (ofE_is h)
  | case2 a b _ iha ihb => rw [← h.2]; exact (iha ⟨h.1.1, rfl⟩).append (ihb ⟨h.1.2, rfl⟩)
  | case3 => exact .one (ofE_is h)

theorem flat_sums {t : Term} {y : ℝ} (h : t.Is x y) : Sums x t.flat y := by
  have hn := norm_is h
  unfold Term.flat
  split
  · rename_i c a b heq
    rw [heq] at hn
    have h1 : Good (add a b) x := hn.1.num _ List.mem_cons_self
    have h2 := summands_sums (⟨h1, rfl⟩ : RealForm.Is x (add a b) _)
    have h3 : y = eval (add a b) x * c := by rw [← hn.2]; simp [Term.val, nval, mul_comm]
    have h4 : ∀ s ∈ summands (add a b), Term.Is x (Term.norm { s with c := c * s.c }) (s.val x * c) := fun s hs =>
      norm_is (Term.Is.scale ⟨h2.1 s hs, rfl⟩ (mul_comm _ _))
    refine ⟨fun s hs => ?_, ?_⟩
    · obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hs; exact (h4 r hr).1
    · rw [h3, ← h2.2, ← List.sum_map_mul_right, List.map_map]
      exact congrArg _ (List.map_congr_left fun s hs => (h4 s hs).2)
  · exact .one hn

theorem prod_is {l : List (Expr × ℕ)} (h : ∀ s ∈ l, Good s.1 x) : RealForm.Is x (prod l) (nval x l) := by
  have := Is.prod (Is.const x 1) (l := l) (f := fun t => if t.2 = 1 then t.1 else pow t.1 t.2) (g := fun s => eval s.1 x ^ s.2) fun s hs => by
    have h1 : RealForm.Is x s.1 _ := ⟨h s hs, rfl⟩
    split_ifs with h2
    · rw [h2, pow_one]; exact h1
    · exact h1.pow s.2
  rwa [Rat.cast_one, one_mul] at this

/-! ### One exponential, quotients of `sin` and `cos` -/

theorem exps_args {l : List (Expr × ℕ)} (h : ∀ s ∈ l, Good s.1 x) {σ : ℤ} (hσ : σ * σ = 1) :
    (∀ a ∈ exps.args l σ, Good a.2 x) ∧
      nval x l = nval x (l.filter (!exps.isExp ·.1)) * Real.exp (σ * ((exps.args l σ).map fun a => (a.1 : ℝ) * eval a.2 x).sum) := by
  induction l with
  | nil => simp [exps.args, nval]
  | cons s l ih =>
    simp only [List.forall_mem_cons] at h
    obtain ⟨h1, h2⟩ := ih h.2
    obtain ⟨e, n⟩ := s
    by_cases he : ∃ a, e = exp a
    · obtain ⟨a, rfl⟩ := he
      have h3 : exps.args ((exp a, n) :: l) σ = (σ * n, a) :: exps.args l σ := rfl
      rw [h3, List.filter_cons_of_neg (by simp [exps.isExp]), nval_cons, h2]
      refine ⟨by simp only [List.forall_mem_cons]; exact ⟨h.1, h1⟩, ?_⟩
      rw [List.map_cons, List.sum_cons, mul_add, Real.exp_add]
      have h4 : (σ : ℝ) * (((σ * n : ℤ) : ℝ) * eval a x) = n * eval a x := by
        have : (σ : ℝ) * σ = 1 := by exact_mod_cast hσ
        push_cast; linear_combination (n * eval a x) * this
      rw [h4, Real.exp_nat_mul]; simp only [eval]; ring
    · have h3 : exps.args ((e, n) :: l) σ = exps.args l σ := by
        unfold exps.args
        rw [List.filterMap_cons]
        split
        · rfl
        · rename_i heq; split at heq
          · rename_i a ha; exact absurd ⟨a, ha⟩ he
          · cases heq
      have h4 : exps.isExp e = false := by unfold exps.isExp; split <;> simp_all
      rw [h3, List.filter_cons_of_pos (by simp [h4]), nval_cons, nval_cons, h2]
      exact ⟨h1, by ring⟩

theorem exps_is {t : Term} {y : ℝ} (h : t.Is x y) : (exps t).Is x y := by
  have hn := exps_args h.1.num (σ := 1) (by norm_num)
  have hd := exps_args h.1.den (σ := -1) (by norm_num)
  unfold exps
  split
  · exact h
  simp only
  generalize hl : exps.args t.num 1 ++ exps.args t.den (-1) = l
  have hl' : ∀ a ∈ l, Good a.2 x := by rw [← hl]; exact fun a ha => (List.mem_append.1 ha).elim (hn.1 a) (hd.1 a)
  have hc := combine_lin hl'
  have hE : RealForm.Is x (exp (argOf (combine l))) (Real.exp (l.map fun a => (a.1 : ℝ) * eval a.2 x).sum) :=
    ⟨(argOf_is hc).1, congrArg Real.exp (argOf_is hc).2⟩
  have hv : nval x (if combine l = [] then t.num.filter (!exps.isExp ·.1) else
      t.num.filter (!exps.isExp ·.1) ++ [(exp (argOf (combine l)), 1)]) =
      nval x (t.num.filter (!exps.isExp ·.1)) * Real.exp (l.map fun a => (a.1 : ℝ) * eval a.2 x).sum := by
    split_ifs with h0
    · rw [← hc.2, h0]; simp
    · rw [nval_append, ← hE.2]; simp [nval]
  have hdn : nval x (t.den.filter (!exps.isExp ·.1)) ≠ 0 := fun h' => h.1.ne (by rw [hd.2, h', zero_mul])
  refine ⟨⟨fun s hs => ?_, fun s hs => h.1.den s (List.mem_of_mem_filter hs), hdn⟩, ?_⟩
  · simp only at hs
    split_ifs at hs with h0
    · exact h.1.num s (List.mem_of_mem_filter hs)
    · rcases List.mem_append.1 hs with hs | hs
      · exact h.1.num s (List.mem_of_mem_filter hs)
      · obtain rfl := List.mem_singleton.1 hs; exact hE.1
  · rw [← h.2, Term.val, Term.val, hn.2, hd.2]; simp only
    rw [hv, ← hl, List.map_append, List.sum_append, Real.exp_add]
    push_cast
    rw [one_mul, neg_one_mul, Real.exp_neg]
    field_simp

/-- The total exponent of `e`. -/
theorem quot_ex (e : Expr) : ∀ {l : List (Expr × ℕ)},
    0 ≤ ((l.filter (·.1 = e)).map fun s => (s.2 : ℤ)).sum ∧ (nval x l ≠ 0 → 0 < ((l.filter (·.1 = e)).map fun s => (s.2 : ℤ)).sum → eval e x ≠ 0) ∧
    nval x l = nval x (l.filter (·.1 ≠ e)) * eval e x ^ ((l.filter (·.1 = e)).map fun s => (s.2 : ℤ)).sum
  | [] => by simp [nval]
  | s :: l => by
    obtain ⟨h1, h2, h3⟩ := quot_ex e (l := l)
    by_cases hs : s.1 = e
    · rw [List.filter_cons_of_pos (by simpa using hs), List.filter_cons_of_neg (by simpa using hs), List.map_cons, List.sum_cons, nval_cons, hs]
      refine ⟨by omega, fun h h' => ?_, ?_⟩
      · by_cases h4 : s.2 = 0
        · exact h2 (right_ne_zero_of_mul h) (by simpa [h4] using h')
        · exact fun h5 => left_ne_zero_of_mul h (by rw [h5, zero_pow h4])
      · rw [zpow_add_ok (by omega) (by omega), h3, zpow_natCast]; ring
    · rw [List.filter_cons_of_neg (by simpa using hs), List.filter_cons_of_pos (by simpa using hs), nval_cons, nval_cons]
      refine ⟨h1, fun h => h2 (right_ne_zero_of_mul h), ?_⟩
      rw [mul_assoc, ← h3]

theorem quot_is {t : Term} {y : ℝ} (h : t.Is x y) {b : Bool} {a : Expr} (ha : Good a x) : (quots.quot t (b, a)).Is x y := by
  unfold quots.quot
  simp only
  generalize hS : fn (if b then .sinh else .sin) a = S
  generalize hC : fn (if b then .cosh else .cos) a = C
  have hSC : S ≠ C := by rw [← hS, ← hC]; cases b <;> simp
  have gS : Good S x := by rw [← hS]; exact ⟨ha, by cases b <;> trivial⟩
  have gC : Good C x := by rw [← hC]; exact ⟨ha, by cases b <;> trivial⟩
  have key : ∀ l : List (Expr × ℕ),
      (l.filter fun s => s.1 ≠ S && s.1 ≠ C) = (l.filter (·.1 ≠ S)).filter (·.1 ≠ C) ∧
      ((l.filter (·.1 ≠ S)).filter (·.1 = C)) = l.filter (·.1 = C) := fun l => by
    rw [List.filter_filter, List.filter_filter]
    refine ⟨List.filter_congr fun s _ => ?_, List.filter_congr fun s _ => ?_⟩
    · exact Bool.and_comm _ _
    · by_cases hs : s.1 = C
      · simp [hs, hSC.symm]
      · simp [hs]
  have split : ∀ l : List (Expr × ℕ), nval x l = nval x (l.filter fun s => s.1 ≠ S && s.1 ≠ C) *
      eval S x ^ ((l.filter (·.1 = S)).map fun s => (s.2 : ℤ)).sum * eval C x ^ ((l.filter (·.1 = C)).map fun s => (s.2 : ℤ)).sum := fun l => by
    rw [(quot_ex S (l := l)).2.2, (quot_ex C (l := l.filter (·.1 ≠ S))).2.2, (key l).1, (key l).2]; ring
  have n1 := quot_ex (x := x) S (l := t.num)
  have n2 := quot_ex (x := x) C (l := t.num)
  have d1 := quot_ex (x := x) S (l := t.den)
  have d2 := quot_ex (x := x) C (l := t.den)
  have hv := h.2
  have hd0 := h.1.ne
  rw [Term.val, split t.num, split t.den] at hv
  rw [split t.den] at hd0
  replace d1 := (⟨d1.1, d1.2.1 h.1.ne⟩ : _ ∧ _)
  replace d2 := (⟨d2.1, d2.2.1 h.1.ne⟩ : _ ∧ _)
  replace n1 := n1.1
  replace n2 := n2.1
  generalize ((t.num.filter (·.1 = S)).map fun s => (s.2 : ℤ)).sum = p at *
  generalize ((t.num.filter (·.1 = C)).map fun s => (s.2 : ℤ)).sum = q at *
  generalize ((t.den.filter (·.1 = S)).map fun s => (s.2 : ℤ)).sum = p' at *
  generalize ((t.den.filter (·.1 = C)).map fun s => (s.2 : ℤ)).sum = q' at *
  have hr0 := left_ne_zero_of_mul (left_ne_zero_of_mul hd0)
  have hS0 : p - p' < 0 → eval S x ≠ 0 := fun h => d1.2 (by omega)
  have hC0 : q - q' < 0 → eval C x ≠ 0 := fun h => d2.2 (by omega)
  have drop0 : ∀ l : List (Expr × ℕ), nval x (l.filter (·.2 ≠ 0)) = nval x l := fun l => by
    induction l with
    | nil => rfl
    | cons s l ih =>
      by_cases hs : s.2 = 0
      · rw [List.filter_cons_of_neg (by simpa using hs), ih, nval_cons, hs, pow_zero, one_mul]
      · rw [List.filter_cons_of_pos (by simpa using hs), nval_cons, nval_cons, ih]
  have sub_ok : ∀ {a : ℝ} {m n : ℤ}, 0 ≤ m → 0 ≤ n → (0 < n → a ≠ 0) → a ^ m / a ^ n = a ^ (m - n) := fun {a m n} hm hn h => by
    rcases hn.eq_or_lt with rfl | hn
    · simp
    · rw [zpow_sub₀ (h hn)]
  -- the new factors
  generalize hnew : (if 0 ≤ p - p' ∧ 0 ≤ q - q' then [(S, (p - p').natAbs), (C, (q - q').natAbs)] else
      if p - p' < 0 ∧ q - q' < 0 then [(div (const 1) S, (p - p').natAbs), (div (const 1) C, (q - q').natAbs)] else
      if q - q' < 0 then [(div S C, min (p - p').natAbs (q - q').natAbs), (S, (p - p').natAbs - min (p - p').natAbs (q - q').natAbs),
        (div (const 1) C, (q - q').natAbs - min (p - p').natAbs (q - q').natAbs)]
      else [(div C S, min (p - p').natAbs (q - q').natAbs), (C, (q - q').natAbs - min (p - p').natAbs (q - q').natAbs),
        (div (const 1) S, (p - p').natAbs - min (p - p').natAbs (q - q').natAbs)] : List (Expr × ℕ)) = new
  have hN : (∀ s ∈ new, Good s.1 x) ∧ nval x new = eval S x ^ (p - p') * eval C x ^ (q - q') := by
    have pos : ∀ {a : ℝ} {i : ℤ}, 0 ≤ i → a ^ i = a ^ i.natAbs := fun {a i} hi => by rw [← zpow_natCast, Int.natAbs_of_nonneg hi]
    have neg : ∀ {a : ℝ} {i : ℤ}, i < 0 → a ^ i = (1 / a) ^ i.natAbs := fun {a i} hi => by
      rw [← zpow_natCast, one_div, inv_zpow', Int.ofNat_natAbs_of_nonpos hi.le, neg_neg]
    have mix : ∀ {a b : ℝ} {i j : ℕ}, (a / b) ^ min i j * (a ^ (i - min i j) * (1 / b) ^ (j - min i j)) = a ^ i * (1 / b) ^ j := fun {a b i j} => by
      rw [show a / b = a * (1 / b) by ring, mul_pow]
      calc _ = (a ^ min i j * a ^ (i - min i j)) * ((1 / b) ^ min i j * (1 / b) ^ (j - min i j)) := by ring
        _ = _ := by rw [← pow_add, ← pow_add, Nat.add_sub_cancel' (min_le_left _ _), Nat.add_sub_cancel' (min_le_right _ _)]
    rw [← hnew]
    split_ifs with h1 h2 h3
    · refine ⟨by simp only [List.forall_mem_cons]; exact ⟨gS, gC, by simp⟩, ?_⟩
      rw [pos h1.1, pos h1.2]; simp [nval]
    · refine ⟨by simp only [List.forall_mem_cons]; exact ⟨⟨trivial, gS, hS0 h2.1⟩, ⟨trivial, gC, hC0 h2.2⟩, by simp⟩, ?_⟩
      rw [neg h2.1, neg h2.2]; simp [nval, eval]
    · refine ⟨by simp only [List.forall_mem_cons]; exact ⟨⟨gS, gC, hC0 h3⟩, gS, ⟨trivial, gC, hC0 h3⟩, by simp⟩, ?_⟩
      rw [pos (by omega : 0 ≤ p - p'), neg h3, ← mix]; simp [nval, eval]
    · have h4 : p - p' < 0 := by omega
      refine ⟨by simp only [List.forall_mem_cons]; exact ⟨⟨gC, gS, hS0 h4⟩, gC, ⟨trivial, gS, hS0 h4⟩, by simp⟩, ?_⟩
      rw [pos (by omega : 0 ≤ q - q'), neg h4, mul_comm, ← mix, min_comm]; simp [nval, eval]
  refine ⟨⟨fun s hs => ?_, fun s hs => h.1.den s (List.mem_of_mem_filter hs), hr0⟩, ?_⟩
  · rcases List.mem_append.1 hs with hs | hs
    exacts [h.1.num s (List.mem_of_mem_filter hs), hN.1 s (List.mem_of_mem_filter hs)]
  · rw [Term.val]; simp only
    rw [nval_append, drop0, hN.2, ← sub_ok n1 d1.1 d1.2, ← sub_ok n2 d2.1 d2.2, ← hv]
    have h5 := right_ne_zero_of_mul (left_ne_zero_of_mul hd0)
    have h6 := right_ne_zero_of_mul hd0
    field_simp

theorem quots_is {t : Term} {y : ℝ} (h : t.Is x y) : (quots t).Is x y := by
  have key : ∀ (l : List (Bool × Expr)) {t : Term}, (∀ a ∈ l, Good a.2 x) → t.Is x y → (l.foldl quots.quot t).Is x y := by
    intro l
    induction l with
    | nil => intro t _ h; exact h
    | cons a l ih =>
      intro t hl h
      exact ih (fun b hb => hl b (List.mem_cons_of_mem _ hb)) (quot_is h (hl a List.mem_cons_self))
  unfold quots
  simp only
  refine (fun {t : Term} (h : t.Is x y) => ?_ : ∀ {t : Term}, t.Is x y → Term.Is x { t with num := factors t.num } y) (key _ (fun a ha => ?_) h)
  · obtain ⟨h1, h2⟩ := factors_spec h.1.num
    exact ⟨⟨h1, h.1.den, h.1.ne⟩, by rw [← h.2, Term.val, Term.val, h2]⟩
  · obtain ⟨s, hs, hsa⟩ := List.mem_filterMap.1 (List.mem_dedup.1 ha)
    have := h.1.den s hs
    split at hsa <;> (first | cases hsa) <;> (rename_i heq; rw [heq] at this; exact this.1)

theorem toE_is {t : Term} {y : ℝ} (h : t.Is x y) : RealForm.Is x t.toE y := by
  have h1 := quots_is (exps_is h)
  unfold Term.toE
  simp only
  generalize quots (exps t) = t at h1
  have hp : nval x (t.num.partition (isHead ·.1)).1 * nval x (t.num.partition (isHead ·.1)).2 = nval x t.num := by
    rw [List.partition_eq_filter_filter]
    induction t.num with
    | nil => simp [nval]
    | cons s l ih => by_cases hs : isHead s.1 <;> simp [hs, nval_cons, ← ih] <;> ring
  have g1 : ∀ s ∈ (t.num.partition (isHead ·.1)).1, Good s.1 x := fun s hs => h1.1.num s (by
    rw [List.partition_eq_filter_filter] at hs; exact List.mem_of_mem_filter hs)
  have g2 : ∀ s ∈ (t.num.partition (isHead ·.1)).2, Good s.1 x := fun s hs => h1.1.num s (by
    rw [List.partition_eq_filter_filter] at hs; exact List.mem_of_mem_filter hs)
  have h2 := (Is.const x t.c).smulE (prod_is g2)
  have h3 : RealForm.Is x (if t.den = [] then smulE (const t.c) (prod (t.num.partition (isHead ·.1)).2) else
      div (smulE (const t.c) (prod (t.num.partition (isHead ·.1)).2)) (prod t.den)) (t.c * nval x (t.num.partition (isHead ·.1)).2 / nval x t.den) := by
    split_ifs with h0
    · rw [h0]; simpa [nval] using h2
    · exact h2.div (prod_is h1.1.den) h1.1.ne
  have h4 := h3.smulE (prod_is g1)
  rwa [show t.c * nval x (t.num.partition (isHead ·.1)).2 / nval x t.den * nval x (t.num.partition (isHead ·.1)).1 = y by
    rw [← h1.2, Term.val, ← hp]; ring] at h4

/-! ### Sums in order -/

theorem sumE_is {l : List Term} {y : ℝ} (h : Sums x l y) : RealForm.Is x (sumE l) y := by
  have := Is.sum (Is.const x 0) fun t (ht : t ∈ l) => toE_is ⟨h.1 t ht, rfl⟩
  rwa [Rat.cast_zero, zero_add, h.2] at this

theorem argE_is {l : List Term} {y : ℝ} (h : Sums x l y) : RealForm.Is x (argE l) y := by
  have key : ∀ t ∈ l, Good (peel t.toE).2 x ∧ (peel t.toE).1 * eval (peel t.toE).2 x = t.val x := fun t ht => by
    obtain ⟨z, h1, h2⟩ := peel_is (toE_is ⟨h.1 t ht, rfl⟩)
    exact ⟨h1.1, by rw [h1.2, h2]⟩
  refine argOf_is ⟨fun t ht => ?_, ?_⟩
  · obtain ⟨s, hs, rfl⟩ := List.mem_map.1 ht; exact (key s hs).1
  · rw [List.map_map, ← h.2]; exact congrArg _ (List.map_congr_left fun s hs => (key s hs).2)

theorem join_sums : ∀ {l : List ((ℚ × ℚ × String × String) × Term)} {y : ℝ}, Sums x (l.map (·.2)) y → Sums x ((join l).map (·.2)) y
  | [], _, h => h
  | t :: l, y, h => by
    have ht : Term.Is x t.2 _ := ⟨h.1 t.2 (by simp), rfl⟩
    have ih := join_sums (l := l) ⟨fun s hs => h.1 s (by rw [List.map_cons]; exact List.mem_cons_of_mem _ hs), rfl⟩
    rw [← h.2, List.map_cons, List.map_cons, List.sum_cons]
    unfold join at ih ⊢
    rw [List.foldr_cons]
    split
    · rename_i s r heq
      rw [heq] at ih
      split_ifs with he
      · have hr : Sums x (r.map (·.2)) _ := ⟨fun s hs => ih.1 s (by rw [List.map_cons]; exact List.mem_cons_of_mem _ hs), rfl⟩
        have := Sums.cons (⟨⟨ht.1.num, ht.1.den, ht.1.ne⟩, rfl⟩ : Term.Is x { t.2 with c := t.2.c + s.2.c } _) hr
        rw [← ih.2]
        have e : t.2.val x + s.2.val x = Term.val x { t.2 with c := t.2.c + s.2.c } := by
          simp only [Term.val, he.1, he.2]; push_cast; ring
        simp only [List.map_cons, List.sum_cons]
        rw [← add_assoc, e]; exact this
      · rw [heq]; exact Sums.cons ht ih
    · rename_i heq
      rw [heq] at ih
      exact Sums.cons ht ih

theorem sum_sums {l : List Term} {y : ℝ} (h : Sums x l y) : Sums x (sum l).1 y := by
  have h1 : Sums x (l.flatMap Term.flat) y := by
    rw [← h.2]
    replace h := h.1
    induction l with
    | nil => exact .nil
    | cons t l ih =>
      rw [List.flatMap_cons, List.map_cons, List.sum_cons]
      exact (flat_sums ⟨h t List.mem_cons_self, rfl⟩).append (ih fun s hs => h s (List.mem_cons_of_mem _ hs))
  unfold sum
  simp only
  split
  · rename_i t heq
    rw [heq] at h1
    split_ifs with h0
    · rw [← h1.2]; simpa [Term.val, h0] using Sums.nil
    · exact h1
  · have h2 := h1.perm (((List.mergeSort_perm ((l.flatMap Term.flat).map fun t => (t.key, t)) fun a b => Term.le a.1 b.1).map (·.2)).trans
      (by rw [List.map_map, show ((·.2) ∘ fun t : Term => (t.key, t)) = id from rfl, List.map_id]))
    have h3 := join_sums h2
    have h4 : ∀ {l : List ((ℚ × ℚ × String × String) × Term)}, Sums x (l.map (·.2)) y → Sums x ((l.filter (·.2.c ≠ 0)).map (·.2)) y := fun {l} h => by
      refine ⟨fun t ht => ?_, ?_⟩
      · obtain ⟨s, hs, rfl⟩ := List.mem_map.1 ht; exact h.1 _ (List.mem_map.2 ⟨s, List.mem_of_mem_filter hs, rfl⟩)
      · rw [← h.2]
        clear h
        induction l with
        | nil => rfl
        | cons t l ih => by_cases ht : t.2.c = 0 <;> simp_all [Term.val]
    have h5 := h4 h3
    split
    · rename_i heq; rw [heq] at h5; exact h5
    · rename_i heq; rw [heq] at h5; rw [heq]; exact h5

theorem single_is {l : List Term} {y : ℝ} (h : Sums x l y) : (single l).Is x y := by
  have h1 := sum_sums h
  unfold single
  split
  · rename_i heq; rw [heq] at h1; rw [← h1.2]; simpa using Term.is_const 0
  · rename_i heq; rw [heq] at h1; exact ⟨h1.1 _ List.mem_cons_self, by rw [← h1.2]; simp⟩
  · rename_i l b _ _ heq
    rw [heq] at h1
    simp only at h1 ⊢
    generalize hc : PP.content (l.map fun t => (t.c, [])) * (if b then -1 else 1) = c
    have hc0 : (c : ℝ) ≠ 0 := by
      rw [← hc]; exact_mod_cast mul_ne_zero (PP.content_pos _).ne' (by split_ifs <;> norm_num)
    have h2 : Sums x (l.map fun t => { t with c := t.c / c }) (y / c) := by
      refine ⟨fun t ht => ?_, ?_⟩
      · obtain ⟨s, hs, rfl⟩ := List.mem_map.1 ht
        exact ⟨(h1.1 s hs).num, (h1.1 s hs).den, (h1.1 s hs).ne⟩
      · rw [List.map_map, ← h1.2, div_eq_mul_inv, ← List.sum_map_mul_right]
        refine congrArg _ (List.map_congr_left fun s _ => ?_)
        simp only [Function.comp, Term.val]; push_cast; ring
    have h3 := Term.is_atom (sumE_is h2) c
    rwa [mul_div_cancel₀ _ hc0] at h3

/-! ### All terms -/

theorem atom_sums {e : Expr} {y : ℝ} (h : RealForm.Is x e y) : Sums x (atom e) y := .one (by simpa using Term.is_atom h 1)

theorem coTerms_sums {c : ℚ} {f : Fn} {a : Expr} {l : List Term × Bool} (h : Sums x l.1 (eval a x)) (hf : f.Dom (eval a x)) :
    Sums x (coTerms c f l) (c * Real.pi - f.val (eval a x)) := by
  have hE := sumE_is h
  unfold coTerms
  simp only
  split_ifs with h0 h1
  · rw [sub_eq_add_neg]
    exact .cons (Term.is_atom (e := pi) ⟨trivial, rfl⟩ c) (atom_sums (e := fn f (sumE l.1)) ⟨⟨hE.1, by rw [hE.2]; exact hf⟩, by rw [eval, hE.2]⟩).neg
  · simp only [ne_eq, Bool.not_eq_true', not_or, not_not, Bool.not_eq_false] at h0
    have hN := sumE_is h.neg
    have h2 := Term.is_atom (x := x) (e := pi) (y := Real.pi) ⟨trivial, rfl⟩ 1
    have h3 := Term.is_atom (x := x) (e := add (mul (const c) pi) (neg (fn f (sumE (l.1.map Term.neg)))))
      ⟨⟨⟨trivial, trivial⟩, hN.1, by rw [hN.2]; exact Fn.Dom_neg (.inl h0.2) hf⟩, rfl⟩ (-1)
    have := Sums.cons h2 (.one h3)
    convert this using 1
    simp only [eval, hN.2, Fn.val_neg_odd h0.2, h0.1]; push_cast; ring
  · have h3 : Good (add (mul (const c) pi) (neg (fn f (sumE l.1)))) x := ⟨⟨trivial, trivial⟩, hE.1, by rw [hE.2]; exact hf⟩
    exact atom_sums ⟨h3, by simp only [eval, hE.2]; ring⟩

theorem terms_sums {e : Expr} {y : ℝ} (h : RealForm.Is x e y) : Sums x (terms e) y := by
  fun_induction terms e generalizing y with
  | case1 c f a ih | case2 c f a ih | case3 f a c ih | case4 f a c ih =>
    rw [← h.2]
    have hf : Good (fn f a) x := by first | exact h.1.2 | exact h.1.1
    convert coTerms_sums (c := c) (sum_sums (ih ⟨hf.1, rfl⟩)) hf.2 using 1
    simp only [eval]; ring
  | case5 => rw [← h.2]; simpa [eval] using Sums.nil (x := x)
  | case6 c => rw [← h.2]; exact .one (Term.is_const c)
  | case7 | case8 => exact atom_sums h
  | case9 a b _ _ _ _ iha ihb => rw [← h.2]; exact (iha ⟨h.1.1, rfl⟩).append (ihb ⟨h.1.2, rfl⟩)
  | case10 a ih => rw [← h.2]; exact (ih ⟨h.1, rfl⟩).neg
  | case11 c a ih =>
    have := ih ⟨h.1.2, rfl⟩
    refine ⟨fun t ht => ?_, ?_⟩
    · obtain ⟨s, hs, rfl⟩ := List.mem_map.1 ht; exact (Term.Is.scale (c := c) ⟨this.1 s hs, rfl⟩ (mul_comm _ _)).1
    · rw [← h.2, eval, ← this.2, List.map_map, ← List.sum_map_mul_left]
      exact congrArg _ (List.map_congr_left fun s hs => (Term.Is.scale (c := c) ⟨this.1 s hs, rfl⟩ (mul_comm _ _)).2.trans (mul_comm _ _))
  | case12 a b _ s t iha ihb => rw [← h.2]; exact .one ((single_is (iha ⟨h.1.1, rfl⟩)).mul (single_is (ihb ⟨h.1.2, rfl⟩)))
  | case13 a b s t iha ihb => rw [← h.2]; exact .one ((single_is (iha ⟨h.1.1, rfl⟩)).div (single_is (ihb ⟨h.1.2.1, rfl⟩)) h.1.2.2)
  | case14 a n s ih => rw [← h.2]; exact .one ((single_is (ih ⟨h.1, rfl⟩)).pow n)
  | case15 a ih => have := argE_is (sum_sums (ih ⟨h.1, rfl⟩)); exact atom_sums ⟨this.1, by rw [eval, this.2]; exact h.2⟩
  | case16 a ih => have := argE_is (sum_sums (ih ⟨h.1.1, rfl⟩)); exact atom_sums ⟨⟨this.1, by rw [this.2]; exact h.1.2⟩, by rw [eval, this.2]; exact h.2⟩
  | case17 a q ih => have := argE_is (sum_sums (ih ⟨h.1.1, rfl⟩)); exact atom_sums ⟨⟨this.1, by rw [this.2]; exact h.1.2⟩, by rw [eval, this.2]; exact h.2⟩
  | case18 f a l s heq hs ih =>
    have h1 := sum_sums (ih ⟨h.1.1, rfl⟩)
    rw [heq] at h1
    have h2 := sumE_is h1.neg
    simp only [Bool.and_eq_true, Bool.or_eq_true] at hs
    have h3 : RealForm.Is x (fn f (sumE (l.map Term.neg))) (f.val (-eval a x)) := ⟨⟨h2.1, by rw [h2.2]; exact Fn.Dom_neg hs.2 h.1.2⟩, by rw [eval, h2.2]⟩
    refine .one ?_
    convert Term.is_atom h3 _ using 1
    rw [← h.2, eval]
    split_ifs with ho
    · rw [Fn.val_neg_odd ho]; push_cast; ring
    · rw [Fn.val_neg_even (hs.2.resolve_left ho)]; push_cast; ring
  | case19 f a l s heq hs ih =>
    have h1 := sum_sums (ih ⟨h.1.1, rfl⟩)
    rw [heq] at h1
    have := argE_is h1
    exact atom_sums ⟨⟨this.1, by rw [this.2]; exact h.1.2⟩, by rw [eval, this.2]; exact h.2⟩

theorem logSign_is {t : Term} {y : ℝ} (h : t.Is x y) : (logSign t).Is x y := by
  unfold logSign
  split
  swap; · exact h
  rename_i u hu _
  split
  swap; · exact h
  rename_i l heq
  have hmem : (log u, 1) ∈ t.num := List.mem_of_mem_filter (by rw [hu]; exact List.mem_cons_self)
  have hg : Good (log u) x := h.1.num _ hmem
  have h1 := sum_sums (terms_sums (⟨hg.1, rfl⟩ : RealForm.Is x u _))
  rw [heq] at h1
  have h2 := sumE_is h1.neg
  have h3 : RealForm.Is x (log (sumE (l.map Term.neg))) (eval (log u) x) :=
    ⟨⟨h2.1, by rw [h2.2]; exact neg_ne_zero.2 hg.2⟩, by rw [eval, h2.2, Real.log_neg_eq_log, eval]⟩
  have h4 : nval x t.num = nval x (t.num.filter (!·.1.hasVar)) * eval (log u) x := by
    have : nval x (t.num.filter (·.1.hasVar)) = eval (log u) x := by rw [hu]; simp [nval]
    rw [← this]
    clear * -
    induction t.num with
    | nil => simp [nval]
    | cons s l ih => by_cases hs : s.1.hasVar <;> simp [hs, nval_cons, ih] <;> ring
  refine ⟨⟨fun s hs => ?_, h.1.den, h.1.ne⟩, ?_⟩
  · rcases List.mem_append.1 hs with hs | hs
    · exact h.1.num s (List.mem_of_mem_filter hs)
    · obtain rfl := List.mem_singleton.1 hs; exact h3.1
  · rw [← h.2, Term.val, Term.val, h4]; simp only
    rw [nval_append, ← h3.2]; simp [nval]

end Order

/-- **The printing order keeps the value**, and the printed expression is defined where `e` is. -/
theorem Is.order [ParVal] {x : ℝ} {e : Expr} {y : ℝ} (h : Is x e y) : Is x (order e) y := by
  have h1 := Order.sum_sums (Order.terms_sums h)
  refine Order.sumE_is (Order.sum_sums ⟨fun t ht => ?_, ?_⟩)
  · obtain ⟨s, hs, rfl⟩ := List.mem_map.1 ht; exact (Order.logSign_is ⟨h1.1 s hs, rfl⟩).1
  · rw [List.map_map, ← h1.2]
    exact congrArg _ (List.map_congr_left fun s hs => (Order.logSign_is ⟨h1.1 s hs, rfl⟩).2)

end AntiderivCheck.RealForm
