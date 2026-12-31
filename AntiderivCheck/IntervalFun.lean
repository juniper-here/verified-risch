import AntiderivCheck.Interval
import AntiderivCheck.MultiQuad
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Rational bounds for `exp`, `log` and roots

* `exp`: Taylor polynomial with Mathlib's remainder bound `Real.exp_bound` on `|s| ≤ 1`, then
  `k` squarings for `t = 2 ^ k * s`.
* `log`: a candidate found by bisection, accepted only if the `exp` bounds confirm it; otherwise
  the always-valid bounds `1 - 1/a ≤ log a ≤ a - 1`.
* roots: a candidate from an integer root, accepted only if `m ^ q` confirms it.
-/

namespace AntiderivCheck

namespace Iv

/-- Taylor terms used. -/
def nTerms : ℕ := 16

def taylor (s : ℚ) : ℚ := ∑ i ∈ Finset.range nTerms, s ^ i / (i.factorial : ℚ)
def terr (s : ℚ) : ℚ := |s| ^ nTerms * ((nTerms.succ : ℚ) / ((nTerms.factorial : ℚ) * nTerms))

theorem exp_mem_base {s : ℚ} (hs : |s| ≤ 1) :
    ((taylor s - terr s : ℚ) : ℝ) ≤ Real.exp s ∧ Real.exp s ≤ ((taylor s + terr s : ℚ) : ℝ) := by
  have hs' : |(s : ℝ)| ≤ 1 := by exact_mod_cast hs
  have hb := Real.exp_bound hs' (n := nTerms) (by decide)
  have ht : ((taylor s : ℚ) : ℝ) = ∑ i ∈ Finset.range nTerms, (s : ℝ) ^ i / (i.factorial : ℝ) := by
    simp [taylor]
  have he : ((terr s : ℚ) : ℝ) = |(s : ℝ)| ^ nTerms * ((nTerms.succ : ℝ) / ((nTerms.factorial : ℝ) * nTerms)) := by
    simp [terr]
  rw [abs_le] at hb
  push_cast [ht, he] at *
  constructor <;> linarith [hb.1, hb.2]

/-- `k` squarings, rounding down from a nonnegative lower bound. -/
def sqDown : ℕ → ℚ → ℚ
  | 0, l => l
  | k + 1, l => sqDown k (rdown (l * l))
/-- `k` squarings, rounding up. -/
def sqUp : ℕ → ℚ → ℚ
  | 0, h => h
  | k + 1, h => sqUp k (rup (h * h))

theorem rdown_nonneg {q : ℚ} (h : 0 ≤ q) : 0 ≤ rdown q := by
  unfold rdown
  apply div_nonneg _ (by positivity)
  exact_mod_cast Int.floor_nonneg.mpr (by positivity)

theorem sqDown_le (k : ℕ) {l : ℚ} {y : ℝ} (h0 : 0 ≤ l) (h : (l : ℝ) ≤ Real.exp y) :
    (sqDown k l : ℝ) ≤ Real.exp (2 ^ k * y) := by
  induction k generalizing l y with
  | zero => simpa [sqDown] using h
  | succ k ih =>
    simp only [sqDown]
    have h2 : ((rdown (l * l) : ℚ) : ℝ) ≤ Real.exp (2 * y) := by
      calc ((rdown (l * l) : ℚ) : ℝ) ≤ ((l * l : ℚ) : ℝ) := by exact_mod_cast rdown_le _
        _ = (l : ℝ) * l := by push_cast; ring
        _ ≤ Real.exp y * Real.exp y := mul_le_mul h h (by exact_mod_cast h0) (Real.exp_pos y).le
        _ = Real.exp (2 * y) := by rw [← Real.exp_add]; ring_nf
    have := ih (rdown_nonneg (mul_nonneg h0 h0)) h2
    rw [pow_succ, mul_assoc]
    exact this

theorem le_sqUp (k : ℕ) {h : ℚ} {y : ℝ} (hh : Real.exp y ≤ (h : ℝ)) :
    Real.exp (2 ^ k * y) ≤ (sqUp k h : ℝ) := by
  induction k generalizing h y with
  | zero => simpa [sqUp] using hh
  | succ k ih =>
    simp only [sqUp]
    have h2 : Real.exp (2 * y) ≤ ((rup (h * h) : ℚ) : ℝ) := by
      have hp := Real.exp_pos y
      calc Real.exp (2 * y) = Real.exp y * Real.exp y := by rw [← Real.exp_add]; ring_nf
        _ ≤ (h : ℝ) * h := mul_le_mul hh hh hp.le (hp.le.trans hh)
        _ = ((h * h : ℚ) : ℝ) := by push_cast; ring
        _ ≤ _ := by exact_mod_cast le_rup _
    have := ih h2
    rw [pow_succ, mul_assoc]
    exact this

/-- Halvings needed to bring `t` into `[-1, 1]`, found by search. -/
def halvings (t : ℚ) : ℕ := (List.range 64).find? (fun k => |t / 2 ^ k| ≤ 1) |>.getD 64

/-- Rational bounds for `exp t`; none for `|t| > 1000`, where they would be very long. -/
def expI (t : ℚ) : Option Iv :=
  let k := halvings t
  let s := t / 2 ^ k
  if |t| ≤ 1000 ∧ |s| ≤ 1 then
    some (sqDown k (max (taylor s - terr s) 0), sqUp k (taylor s + terr s))
  else none

theorem mem_expI {t : ℚ} {I : Iv} (h : expI t = some I) : Mem I (Real.exp t) := by
  simp only [expI] at h
  split_ifs at h with hs
  cases h
  obtain ⟨b1, b2⟩ := exp_mem_base hs.2
  have ht : (t : ℝ) = 2 ^ halvings t * ((t / 2 ^ halvings t : ℚ) : ℝ) := by
    push_cast; field_simp
  constructor
  · rw [ht]
    apply sqDown_le _ (le_max_right _ _)
    rcases le_total (taylor (t / 2 ^ halvings t) - terr (t / 2 ^ halvings t)) 0 with hn | hp
    · rw [max_eq_right hn]; simpa using (Real.exp_pos _).le
    · rw [max_eq_left hp]; exact b1
  · rw [ht]; exact le_sqUp _ b2

/-- Bisection keeping the lower end where `good` holds. -/
def bisectLo (good : ℚ → Bool) : ℕ → ℚ → ℚ → ℚ
  | 0, lo, _ => lo
  | n + 1, lo, hi =>
    let m := rdown ((lo + hi) / 2)
    if good m then bisectLo good n m hi else bisectLo good n lo m
/-- Bisection keeping the upper end where `good` holds. -/
def bisectHi (good : ℚ → Bool) : ℕ → ℚ → ℚ → ℚ
  | 0, _, hi => hi
  | n + 1, lo, hi =>
    let m := rup ((lo + hi) / 2)
    if good m then bisectHi good n lo m else bisectHi good n m hi

/-- Lower bound for `log a`, `a > 0`. -/
def logLo (a : ℚ) : ℚ :=
  let good := fun m => match expI m with | some I => decide (I.2 ≤ a) | none => false
  let L := bisectLo good 50 (1 - 1 / a) (a - 1)
  if good L then L else 1 - 1 / a

/-- Upper bound for `log b`, `b > 0`. -/
def logHi (b : ℚ) : ℚ :=
  let good := fun m => match expI m with | some I => decide (b ≤ I.1) | none => false
  let U := bisectHi good 50 (1 - 1 / b) (b - 1)
  if good U then U else b - 1

theorem logLo_le {a : ℚ} (ha : 0 < a) : (logLo a : ℝ) ≤ Real.log a := by
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  simp only [logLo]
  split_ifs with hg
  · revert hg
    generalize bisectLo _ 50 _ _ = L
    intro hg
    split at hg
    · next I hI =>
      have := (mem_expI hI).2
      have hle : (I.2 : ℝ) ≤ a := by exact_mod_cast of_decide_eq_true hg
      rw [Real.le_log_iff_exp_le ha']
      linarith
    · simp at hg
  · have := Real.one_sub_inv_le_log_of_pos ha'
    push_cast; simpa [one_div] using this

theorem le_logHi {b : ℚ} (hb : 0 < b) : Real.log b ≤ (logHi b : ℝ) := by
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  simp only [logHi]
  split_ifs with hg
  · revert hg
    generalize bisectHi _ 50 _ _ = U
    intro hg
    split at hg
    · next I hI =>
      have := (mem_expI hI).1
      have hle : (b : ℝ) ≤ I.1 := by exact_mod_cast of_decide_eq_true hg
      rw [Real.log_le_iff_le_exp hb']
      linarith
    · simp at hg
  · have := Real.log_le_sub_one_of_pos hb'
    push_cast; simpa using this

/-- `(⌊2 ^ k a ^ (1 / q)⌋, 2 ^ k)`, with about 60 correct bits also for a small `a`. -/
def rootQ (a : ℚ) (q : ℕ) : ℕ × ℕ :=
  let s := 2 ^ (61 + (a.den.log2 - a.num.natAbs.log2) / q)
  (MQ.natRoot q (a.num.natAbs * s ^ q / a.den), s)

/-- Lower bound for `a ^ (1 / q)`, `a > 0`, `q > 0`. -/
def rootLo (a : ℚ) (q : ℕ) : ℚ :=
  let r := rootQ a q
  let L : ℚ := r.1 / r.2
  if 0 ≤ L ∧ L ^ q ≤ a then L else 0

/-- Upper bound for `b ^ (1 / q)`, if one is confirmed. -/
def rootHi (b : ℚ) (q : ℕ) : Option ℚ :=
  let r := rootQ b q
  let U : ℚ := (r.1 + 1) / r.2
  if 0 ≤ U ∧ b ≤ U ^ q then some U else none

theorem rootLo_le {a : ℚ} {q : ℕ} (ha : 0 < a) (hq : 0 < q) :
    (rootLo a q : ℝ) ≤ (a : ℝ) ^ ((q : ℝ)⁻¹) := by
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  simp only [rootLo]
  split_ifs with hL
  · generalize ((rootQ a q).1 / (rootQ a q).2 : ℚ) = L at hL ⊢
    obtain ⟨h0, h1⟩ := hL
    have h0' : (0 : ℝ) ≤ L := by exact_mod_cast h0
    have h1' : (L : ℝ) ^ q ≤ a := by exact_mod_cast h1
    calc (L : ℝ) = ((L : ℝ) ^ q) ^ ((q : ℝ)⁻¹) := (Real.pow_rpow_inv_natCast h0' hq.ne').symm
      _ ≤ _ := Real.rpow_le_rpow (by positivity) h1' (by positivity)
  · simp only [Rat.cast_zero]; positivity

theorem le_rootHi {b U : ℚ} {q : ℕ} (hb : 0 < b) (hq : 0 < q) (h : rootHi b q = some U) :
    (b : ℝ) ^ ((q : ℝ)⁻¹) ≤ U := by
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  simp only [rootHi] at h
  split_ifs at h with hU
  cases h
  generalize (((rootQ b q).1 + 1) / (rootQ b q).2 : ℚ) = U at hU ⊢
  obtain ⟨h0, h1⟩ := hU
  have h0' : (0 : ℝ) ≤ U := by exact_mod_cast h0
  have h1' : (b : ℝ) ≤ (U : ℝ) ^ q := by exact_mod_cast h1
  calc (b : ℝ) ^ ((q : ℝ)⁻¹) ≤ ((U : ℝ) ^ q) ^ ((q : ℝ)⁻¹) :=
        Real.rpow_le_rpow hb'.le h1' (by positivity)
    _ = U := Real.pow_rpow_inv_natCast h0' hq.ne'

end Iv

end AntiderivCheck
