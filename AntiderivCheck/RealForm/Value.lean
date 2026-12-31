import AntiderivCheck.RealForm.Split

/-!
# The value of a written polynomial
-/

namespace AntiderivCheck.RealForm

open Expr

set_option linter.unusedSectionVars false
variable [ParVal]

theorem eval_sadd (a b : Expr) (x : ℝ) : eval (sadd a b) x = eval a x + eval b x := by
  unfold sadd
  split <;> simp [eval]

theorem eval_smulE (a b : Expr) (x : ℝ) : eval (smulE a b) x = eval a x * eval b x := by
  unfold smulE
  split <;> simp [eval]

/-- `e` is defined at `x` and has the value `y`. -/
def Is (x : ℝ) (e : Expr) (y : ℝ) : Prop := Good e x ∧ eval e x = y

theorem Is.sadd {x : ℝ} {a b : Expr} {y z : ℝ} (ha : Is x a y) (hb : Is x b z) : Is x (sadd a b) (y + z) :=
  ⟨by unfold RealForm.sadd; split <;> [exact hb.1; exact ha.1; exact ⟨ha.1, hb.1⟩], by rw [eval_sadd, ha.2, hb.2]⟩

theorem Is.smulE {x : ℝ} {a b : Expr} {y z : ℝ} (ha : Is x a y) (hb : Is x b z) : Is x (smulE a b) (y * z) :=
  ⟨by unfold RealForm.smulE; split <;> [trivial; exact hb.1; exact ha.1; exact ⟨ha.1, hb.1⟩], by rw [eval_smulE, ha.2, hb.2]⟩

theorem Is.pow {x : ℝ} {a : Expr} {y : ℝ} (ha : Is x a y) (n : ℕ) : Is x (pow a n) (y ^ n) := ⟨ha.1, by rw [eval, ha.2]⟩

theorem Is.div {x : ℝ} {a b : Expr} {y z : ℝ} (ha : Is x a y) (hb : Is x b z) (hz : z ≠ 0) : Is x (div a b) (y / z) :=
  ⟨⟨ha.1, hb.1, by rw [hb.2]; exact hz⟩, by rw [eval, ha.2, hb.2]⟩

theorem Is.const (x : ℝ) (c : ℚ) : Is x (const c) c := ⟨trivial, rfl⟩

/-- A sum written term by term. -/
theorem Is.sum {α : Type} {x : ℝ} {f : α → Expr} {g : α → ℝ} : ∀ {l : List α} {e : Expr} {y : ℝ}, Is x e y → (∀ a ∈ l, Is x (f a) (g a)) →
    Is x (l.foldl (fun e a => RealForm.sadd e (f a)) e) (y + (l.map g).sum)
  | [], _, _, h, _ => by simpa using h
  | a :: l, e, y, h, hl => by
    have := Is.sum (l := l) (h.sadd (hl a List.mem_cons_self)) fun b hb => hl b (List.mem_cons_of_mem _ hb)
    rwa [List.map_cons, List.sum_cons, ← add_assoc]

/-- A product written factor by factor. -/
theorem Is.prod {α : Type} {x : ℝ} {f : α → Expr} {g : α → ℝ} : ∀ {l : List α} {e : Expr} {y : ℝ}, Is x e y → (∀ a ∈ l, Is x (f a) (g a)) →
    Is x (l.foldl (fun e a => RealForm.smulE e (f a)) e) (y * (l.map g).prod)
  | [], _, _, h, _ => by simpa using h
  | a :: l, e, y, h, hl => by
    have := Is.prod (l := l) (h.smulE (hl a List.mem_cons_self)) fun b hb => hl b (List.mem_cons_of_mem _ hb)
    rwa [List.map_cons, List.prod_cons, ← mul_assoc]

theorem mono_eval_eq (v : ℕ → ℝ) (m : Mono) (n : ℕ) :
    Mono.eval (fun i => v (i + n)) m = ((m.zipIdx n).map fun ei => v ei.2 ^ ei.1).prod := by
  induction m generalizing n with
  | nil => rfl
  | cons k m ih =>
    rw [Mono.eval, List.zipIdx_cons, List.map_cons, List.prod_cons, ← ih (n + 1), Nat.zero_add]
    congr 2; funext i; congr 1; omega

/-- The value of the atoms. -/
noncomputable def vals (at_ : ℕ → Expr) (x : ℝ) (i : ℕ) : ℝ := eval (at_ i) x

/-- `G` is what `atomStep` writes and `H` what `intStep` collects under the root. -/
theorem termE_aux {at_ : ℕ → Expr} {x : ℝ} (h : ∀ i, Good (at_ i) x) : ∀ l : List (ℕ × ℕ), ∃ G H : ℝ,
    G * H = (l.map fun ei => vals at_ x ei.2 ^ ei.1).prod ∧
    (∀ {e : Expr} {y : ℝ}, Is x e y → Is x (l.foldl (atomStep at_) e) (y * G)) ∧
    ∀ r : ℚ, 0 < r → 0 < l.foldl (intStep at_) r ∧ √((l.foldl (intStep at_) r : ℚ) : ℝ) = √(r : ℝ) * H
  | [] => ⟨1, 1, by simp, fun h => by simpa using h, fun r hr => by simpa using hr⟩
  | (k, i) :: l => by
    obtain ⟨G, H, h1, h2, h3⟩ := termE_aux h l
    have ha : Is x (at_ i) (vals at_ x i) := ⟨h i, rfl⟩
    by_cases hk : ∃ p : ℚ, at_ i = root (const p) 2 ∧ k = 1 ∧ p.den = 1
    · obtain ⟨p, hp, rfl, hd⟩ := hk
      refine ⟨G, √(p : ℝ) * H, ?_, fun {e y} he => ?_, fun r hr => ?_⟩
      · rw [List.map_cons, List.prod_cons, ← h1]
        have : vals at_ x i = √(p : ℝ) := by rw [vals, hp, eval_root_two]; rfl
        simp only [this]; ring
      · rw [List.foldl_cons, show atomStep at_ e (1, i) = e by simp [atomStep, hp, hd]]
        exact h2 he
      · have h0 : 0 < p := by have := h i; rw [hp] at this; exact Rat.cast_pos.1 (show (0 : ℝ) < p from this.2.1)
        have := h3 (r * p) (mul_pos hr h0)
        rw [List.foldl_cons, show intStep at_ r (1, i) = r * p by simp [intStep, hp, hd]]
        refine ⟨this.1, this.2.trans ?_⟩
        push_cast
        rw [Real.sqrt_mul (by exact_mod_cast hr.le)]; ring
    · refine ⟨vals at_ x i ^ k * G, H, ?_, fun {e y} he => ?_, fun r hr => ?_⟩
      · rw [List.map_cons, List.prod_cons, ← h1]; ring
      · rw [List.foldl_cons, ← mul_assoc]
        apply h2
        unfold atomStep
        split_ifs with h0
        · simpa [show k = 0 from h0] using he
        · split
          · next p hp h1 =>
            split_ifs with hd
            · exact absurd ⟨p, hp, h1, hd⟩ hk
            · rw [show k = 1 from h1, pow_one, ← hp]; exact he.smulE ha
          · next hk' _ => rw [show k = 1 from hk', pow_one]; exact he.smulE ha
          · exact he.smulE (ha.pow k)
      · have e : intStep at_ r (k, i) = r := by
          unfold intStep
          split
          · next p hp => split_ifs with c; exacts [absurd ⟨p, hp, c⟩ hk, rfl]
          · rfl
        rw [List.foldl_cons, e]
        exact h3 r hr

/-- A term has its value: square roots of integers may be collected. -/
theorem is_termE {at_ : ℕ → Expr} {x : ℝ} (h : ∀ i, Good (at_ i) x) (t : ℚ × Mono) :
    Is x (termE at_ t) (t.1 * Mono.eval (vals at_ x) t.2) := by
  obtain ⟨G, H, h1, h2, h3⟩ := termE_aux h t.2.zipIdx
  have h4 := h3 1 zero_lt_one
  rw [Rat.cast_one, Real.sqrt_one, one_mul] at h4
  have h5 := mono_eval_eq (vals at_ x) t.2 0
  simp only [Nat.add_zero] at h5
  rw [h5, ← h1, mul_comm G, ← mul_assoc]
  apply h2
  split_ifs with hr
  · rw [← h4.2, hr]; simpa using Is.const x t.1
  · exact (Is.const x t.1).smulE ⟨⟨trivial, show (0 : ℝ) < _ from Rat.cast_pos.2 h4.1, two_pos⟩, by rw [eval_root_two, ← h4.2]; rfl⟩

theorem is_polyE {at_ : ℕ → Expr} {x : ℝ} (h : ∀ i, Good (at_ i) x) (p : Poly) :
    Is x (polyE at_ p) (Poly.eval (vals at_ x) p) := by
  have := Is.sum (l := p) (Is.const x 0) fun t _ => is_termE h t
  rwa [Rat.cast_zero, zero_add] at this

end AntiderivCheck.RealForm
