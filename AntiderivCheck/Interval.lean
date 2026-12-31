import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.Floor.Ring

/-!
# Rational interval arithmetic (field operations)

An interval is a pair `(l, h)` of rationals; `Iv.Mem I v` means `l ≤ v ≤ h` for a real `v`.
Results are rounded outward to multiples of `2 ^ -prec` to keep the numbers small.
Every operation has a membership lemma.
-/

namespace AntiderivCheck

abbrev Iv := ℚ × ℚ

namespace Iv

def Mem (I : Iv) (v : ℝ) : Prop := (I.1 : ℝ) ≤ v ∧ v ≤ I.2

/-- Bits kept after the binary point. -/
def prec : ℕ := 40

/-- Binary digits after the point for `q`: `prec` significant ones when `q` is small. -/
def digits (q : ℚ) : ℕ := prec + (q.den.log2 - q.num.natAbs.log2)

def rdown (q : ℚ) : ℚ := (⌊q * 2 ^ digits q⌋ : ℚ) / 2 ^ digits q
def rup (q : ℚ) : ℚ := (⌈q * 2 ^ digits q⌉ : ℚ) / 2 ^ digits q

theorem rdown_le (q : ℚ) : rdown q ≤ q := by
  unfold rdown
  rw [div_le_iff₀ (by positivity)]
  exact Int.floor_le _

theorem le_rup (q : ℚ) : q ≤ rup q := by
  unfold rup
  rw [le_div_iff₀ (by positivity)]
  exact Int.le_ceil _

def rnd (I : Iv) : Iv := (rdown I.1, rup I.2)

theorem mem_rnd {I : Iv} {v : ℝ} (h : Mem I v) : Mem (rnd I) v :=
  ⟨le_trans (by exact_mod_cast rdown_le I.1) h.1, le_trans h.2 (by exact_mod_cast le_rup I.2)⟩

def add (I J : Iv) : Iv := (I.1 + J.1, I.2 + J.2)
def neg (I : Iv) : Iv := (-I.2, -I.1)
def mul (I J : Iv) : Iv :=
  rnd (min (min (I.1 * J.1) (I.1 * J.2)) (min (I.2 * J.1) (I.2 * J.2)),
       max (max (I.1 * J.1) (I.1 * J.2)) (max (I.2 * J.1) (I.2 * J.2)))
/-- The inverse of an interval that excludes `0`. -/
def inv (I : Iv) : Option Iv :=
  if 0 < I.1 ∨ I.2 < 0 then some (rnd (1 / I.2, 1 / I.1)) else none
def pow (I : Iv) : ℕ → Iv
  | 0 => (1, 1)
  | n + 1 => mul (pow I n) I

theorem mem_add {I J : Iv} {v w : ℝ} (h : Mem I v) (h' : Mem J w) : Mem (add I J) (v + w) := by
  simp only [Mem, add, Rat.cast_add] at *
  constructor <;> linarith [h.1, h.2, h'.1, h'.2]

theorem mem_neg {I : Iv} {v : ℝ} (h : Mem I v) : Mem (neg I) (-v) := by
  simp only [Mem, neg, Rat.cast_neg] at *
  constructor <;> linarith [h.1, h.2]

theorem lin {a b x : ℝ} (c : ℝ) (h1 : a ≤ x) (h2 : x ≤ b) :
    min (a * c) (b * c) ≤ x * c ∧ x * c ≤ max (a * c) (b * c) := by
  rcases le_total 0 c with hc | hc
  · exact ⟨min_le_of_left_le (mul_le_mul_of_nonneg_right h1 hc),
      le_max_of_le_right (mul_le_mul_of_nonneg_right h2 hc)⟩
  · exact ⟨min_le_of_right_le (mul_le_mul_of_nonpos_right h2 hc),
      le_max_of_le_left (mul_le_mul_of_nonpos_right h1 hc)⟩

theorem mem_mul {I J : Iv} {v w : ℝ} (h : Mem I v) (h' : Mem J w) : Mem (mul I J) (v * w) := by
  apply mem_rnd
  obtain ⟨a1, a2⟩ := h; obtain ⟨b1, b2⟩ := h'
  set a : ℝ := (I.1 : ℝ); set b : ℝ := (I.2 : ℝ); set c : ℝ := (J.1 : ℝ); set d : ℝ := (J.2 : ℝ)
  have hx := lin w a1 a2
  have ha := lin a b1 b2
  have hb := lin b b1 b2
  simp only [Mem]
  push_cast
  constructor
  · have : min (min (a * c) (a * d)) (min (b * c) (b * d)) ≤ min (a * w) (b * w) := by
      refine le_min ?_ ?_
      · calc _ ≤ min (a * c) (a * d) := min_le_left _ _
          _ = min (c * a) (d * a) := by rw [mul_comm a c, mul_comm a d]
          _ ≤ w * a := ha.1
          _ = a * w := mul_comm _ _
      · calc _ ≤ min (b * c) (b * d) := min_le_right _ _
          _ = min (c * b) (d * b) := by rw [mul_comm b c, mul_comm b d]
          _ ≤ w * b := hb.1
          _ = b * w := mul_comm _ _
    exact this.trans hx.1
  · have : max (a * w) (b * w) ≤ max (max (a * c) (a * d)) (max (b * c) (b * d)) := by
      refine max_le ?_ ?_
      · calc a * w = w * a := mul_comm _ _
          _ ≤ max (c * a) (d * a) := ha.2
          _ = max (a * c) (a * d) := by rw [mul_comm a c, mul_comm a d]
          _ ≤ _ := le_max_left _ _
      · calc b * w = w * b := mul_comm _ _
          _ ≤ max (c * b) (d * b) := hb.2
          _ = max (b * c) (b * d) := by rw [mul_comm b c, mul_comm b d]
          _ ≤ _ := le_max_right _ _
    exact hx.2.trans this

theorem mem_inv {I J : Iv} {v : ℝ} (h : Mem I v) (hJ : inv I = some J) :
    v ≠ 0 ∧ Mem J v⁻¹ := by
  simp only [inv] at hJ
  split_ifs at hJ with hs
  cases hJ
  obtain ⟨h1, h2⟩ := h
  rcases hs with hp | hn
  · have hp' : (0 : ℝ) < I.1 := by exact_mod_cast hp
    have hv : 0 < v := hp'.trans_le h1
    refine ⟨hv.ne', mem_rnd ⟨?_, ?_⟩⟩
    · push_cast; rw [one_div]; exact inv_anti₀ hv h2
    · push_cast; rw [one_div]; exact inv_anti₀ hp' h1
  · have hn' : (I.2 : ℝ) < 0 := by exact_mod_cast hn
    have hv : v < 0 := h2.trans_lt hn'
    refine ⟨hv.ne, mem_rnd ⟨?_, ?_⟩⟩
    · push_cast; rw [one_div]; exact (inv_le_inv_of_neg hn' hv).mpr h2
    · push_cast; rw [one_div]; exact (inv_le_inv_of_neg hv ((hv.trans_le' h1))).mpr h1

theorem mem_pow {I : Iv} {v : ℝ} (h : Mem I v) (n : ℕ) : Mem (pow I n) (v ^ n) := by
  induction n with
  | zero => simp [pow, Mem]
  | succ n ih => rw [pow_succ]; exact mem_mul ih h

end Iv

end AntiderivCheck
