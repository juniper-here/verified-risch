import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Topology.Algebra.Order.Floor
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic

/-!
# Complex numbers computed to any precision

`CSeq` is a sequence of balls with Gaussian rational centres, one for each working precision `k`;
a precision may give nothing. `f.To x` says that every ball contains `x` and that the radii tend
to `0`. The operations `add`, `neg`, `mul`, `inv`, `exp`, `logNear` and `round` run, and each has
a theorem that it converges to the right number. `To.ne_of_sep` and `To.sep_of_ne`: a number is
nonzero exactly when some ball shows it. `CNum` is a convergent sequence, `CNum.val` its limit.
-/

open Filter Topology

namespace VerifiedRisch

/-! ### Gaussian rationals -/

/-- Gaussian rationals, as pairs (real part, imaginary part). The multiplication is `QI.mul`. -/
abbrev QI := ℚ × ℚ

namespace QI

/-- The value. -/
def toC (a : QI) : ℂ := ⟨a.1, a.2⟩

def mul (a b : QI) : QI := (a.1 * b.1 - a.2 * b.2, a.1 * b.2 + a.2 * b.1)

lemma toC_I : toC (0, 1) = Complex.I := by apply Complex.ext <;> simp [toC]
lemma toC_negI : toC (0, -1) = -Complex.I := by apply Complex.ext <;> simp [toC]

/-- An upper bound for the absolute value, at most twice as large. -/
def nrm (a : QI) : ℚ := |a.1| + |a.2|

def smul (q : ℚ) (a : QI) : QI := (q * a.1, q * a.2)

/-- The inverse, with `0⁻¹ = 0`. -/
def inv (a : QI) : QI := (a.1 / (a.1 ^ 2 + a.2 ^ 2), -a.2 / (a.1 ^ 2 + a.2 ^ 2))

/-- Rounding to `k` bits after the point. -/
def rnd (k : ℕ) (a : QI) : QI := ((⌊a.1 * 2 ^ k⌋ : ℚ) / 2 ^ k, (⌊a.2 * 2 ^ k⌋ : ℚ) / 2 ^ k)

@[simp] lemma toC_add (a b : QI) : toC (a + b) = toC a + toC b := by
  apply Complex.ext <;> simp [toC]
@[simp] lemma toC_neg (a : QI) : toC (-a) = -toC a := by apply Complex.ext <;> simp [toC]
@[simp] lemma toC_mul (a b : QI) : toC (mul a b) = toC a * toC b := by
  apply Complex.ext <;> simp [toC, mul]
@[simp] lemma toC_smul (q : ℚ) (a : QI) : toC (smul q a) = (q : ℂ) * toC a := by
  apply Complex.ext <;> simp [toC, smul]
@[simp] lemma toC_zero : toC 0 = 0 := by apply Complex.ext <;> simp [toC]
@[simp] lemma toC_rat (q : ℚ) : toC (q, 0) = q := by apply Complex.ext <;> simp [toC]
@[simp] lemma toC_inv (a : QI) : toC (inv a) = (toC a)⁻¹ := by
  apply Complex.ext <;> simp [toC, inv, Complex.inv_re, Complex.inv_im, Complex.normSq_apply, pow_two]

lemma toC_injective : Function.Injective toC := fun a b h ↦ by
  have h1 := congrArg Complex.re h
  have h2 := congrArg Complex.im h
  simp only [toC] at h1 h2
  exact Prod.ext (by exact_mod_cast h1) (by exact_mod_cast h2)

lemma norm_le (a : QI) : ‖toC a‖ ≤ nrm a := by
  have := Complex.norm_le_abs_re_add_abs_im (toC a)
  simpa [toC, nrm] using this
lemma nrm_le (a : QI) : (nrm a : ℝ) ≤ 2 * ‖toC a‖ := by
  have h1 := Complex.abs_re_le_norm (toC a)
  have h2 := Complex.abs_im_le_norm (toC a)
  simp only [toC] at h1 h2
  push_cast [nrm]; simp only [toC]; linarith
lemma nrm_nonneg (a : QI) : 0 ≤ nrm a := by unfold nrm; positivity

lemma rnd_err (k : ℕ) (a : QI) : ‖toC (rnd k a) - toC a‖ ≤ 2 * (1 / 2) ^ k := by
  have key : ∀ q : ℚ, |((⌊q * 2 ^ k⌋ : ℚ) / 2 ^ k - q : ℚ)| ≤ (1 / 2) ^ k := fun q ↦ by
    have hp : (0 : ℚ) < 2 ^ k := by positivity
    have h1 := Int.floor_le (q * 2 ^ k)
    have h2 := Int.lt_floor_add_one (q * 2 ^ k)
    rw [div_sub' hp.ne', abs_div, abs_of_pos hp, one_div, inv_pow, div_le_iff₀ hp,
      inv_mul_cancel₀ hp.ne', abs_le]
    constructor <;> linarith
  have h := norm_le (rnd k a + -a)
  rw [toC_add, toC_neg, ← sub_eq_add_neg] at h
  refine h.trans ?_
  have := add_le_add (key a.1) (key a.2)
  have h3 : nrm (rnd k a + -a) ≤ 2 * (1 / 2) ^ k := by
    change |_ + -a.1| + |_ + -a.2| ≤ _
    rw [← sub_eq_add_neg, ← sub_eq_add_neg]
    refine this.trans (le_of_eq (by ring))
  have h4 : ((rnd k a + -a).nrm : ℝ) ≤ ((2 * (1 / 2) ^ k : ℚ) : ℝ) := Rat.cast_le.2 h3
  simpa using h4

/-- `Σ_{j < n} v ^ j m! / (m + j)!` by Horner's rule, each step rounded to `p` bits; for `m = 0` the
partial sum of `exp`. -/
def expT (p : ℕ) (v : QI) : ℕ → ℕ → QI
  | 0, _ => 0
  | n + 1, m => rnd p ((1, 0) + mul (smul (1 / (m + 1 : ℚ)) v) (expT p v n (m + 1)))

/-- The sum that `expT` rounds. -/
def expS {F : Type*} [Field F] (x : F) (n m : ℕ) : F :=
  ∑ j ∈ Finset.range n, x ^ j * (m.factorial / (m + j).factorial : F)

lemma expS_succ {F : Type*} [Field F] [CharZero F] (x : F) (n m : ℕ) :
    expS x (n + 1) m = 1 + 1 / (m + 1 : F) * x * expS x n (m + 1) := by
  have hf (k : ℕ) : (k.factorial : F) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
  rw [expS, expS, Finset.sum_range_succ', add_comm, Finset.mul_sum]
  congr 1
  · simp [hf m]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    have h1 : ((m + 1 : ℕ) : F) ≠ 0 := by exact_mod_cast m.succ_ne_zero
    have h2 := hf (m + 1 + j)
    have e : m + (j + 1) = m + 1 + j := by ring
    rw [e, Nat.factorial_succ m]
    push_cast at h1 ⊢
    field_simp
    ring

lemma expT_round (p : ℕ) (v : QI) (n m : ℕ) :
    ‖toC (expT p v n m) - expS (toC v) n m‖ ≤ 2 * (1 / 2) ^ p * expS (nrm v : ℝ) n m := by
  induction n generalizing m with
  | zero => simp [expT, expS]
  | succ n ih =>
    have h0 : (0 : ℝ) ≤ nrm v := by exact_mod_cast nrm_nonneg v
    have h1 := rnd_err p ((1, 0) + mul (smul (1 / (m + 1 : ℚ)) v) (expT p v n (m + 1)))
    have e : toC ((1, 0) + mul (smul (1 / (m + 1 : ℚ)) v) (expT p v n (m + 1))) - expS (toC v) (n + 1) m =
        1 / (m + 1 : ℂ) * toC v * (toC (expT p v n (m + 1)) - expS (toC v) n (m + 1)) := by
      rw [expS_succ, toC_add, toC_mul, toC_smul, toC_rat]; push_cast; ring
    have h2 : ‖1 / (m + 1 : ℂ) * toC v‖ ≤ 1 / (m + 1 : ℝ) * nrm v := by
      rw [norm_mul, norm_div, norm_one, show (m + 1 : ℂ) = ((m + 1 : ℕ) : ℂ) by push_cast; rfl,
        Complex.norm_natCast]
      push_cast
      exact mul_le_mul_of_nonneg_left (norm_le v) (by positivity)
    have h3 := mul_le_mul h2 (ih (m + 1)) (norm_nonneg _) (by positivity)
    rw [← norm_mul, ← e] at h3
    rw [expT, expS_succ (nrm v : ℝ)]
    refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add h1 h3).trans (le_of_eq ?_))
    ring

/-- A natural number above the absolute value. -/
def top (v : QI) : ℕ := ⌈nrm v⌉₊

lemma nrm_le_top (v : QI) : (nrm v : ℝ) ≤ top v := by exact_mod_cast Nat.le_ceil (nrm v)

/-- The number of terms of the exponential series at precision `k`. -/
def expN (k : ℕ) (v : QI) : ℕ := k + 3 * top v

/-- `exp v` at precision `k`. -/
def expQ (k : ℕ) (v : QI) : QI := expT (k + 20 + 2 * top v) v (expN k v) 0

/-- A bound for the error of `expQ`: the terms left out, and the rounding. -/
def expE (k : ℕ) (v : QI) : ℚ := (top v : ℚ) ^ expN k v / (expN k v).factorial * 2 + (1 / 2) ^ k

lemma expQ_err (k : ℕ) (v : QI) : ‖toC (expQ k v) - Complex.exp (toC v)‖ ≤ expE k v := by
  have h0 : (0 : ℝ) ≤ nrm v := by exact_mod_cast nrm_nonneg v
  have hv : ‖toC v‖ ≤ top v := (norm_le v).trans (nrm_le_top v)
  have h1 := expT_round (k + 20 + 2 * top v) v (expN k v) 0
  have e1 : expS (nrm v : ℝ) (expN k v) 0 ≤ 4 ^ top v := by
    refine le_trans (le_of_eq ?_) ((Real.sum_le_exp_of_nonneg h0 (expN k v)).trans ?_)
    · simp [expS, div_eq_mul_inv]
    · calc Real.exp (nrm v) ≤ Real.exp (top v) := Real.exp_le_exp.2 (nrm_le_top v)
        _ = Real.exp 1 ^ top v := by rw [← Real.exp_nat_mul, mul_one]
        _ ≤ 4 ^ top v := by gcongr; linarith [Real.exp_one_lt_three]
  have e2 : (2 : ℝ) * (1 / 2) ^ (k + 20 + 2 * top v) * expS (nrm v : ℝ) (expN k v) 0 ≤ (1 / 2) ^ k := by
    refine (mul_le_mul_of_nonneg_left e1 (by positivity)).trans ?_
    have : ((1 : ℝ) / 2) ^ (2 * top v) * 4 ^ top v = 1 := by
      rw [pow_mul, ← mul_pow]; norm_num
    calc (2 : ℝ) * (1 / 2) ^ (k + 20 + 2 * top v) * 4 ^ top v
        = 2 * (1 / 2) ^ 20 * (1 / 2) ^ k * ((1 / 2) ^ (2 * top v) * 4 ^ top v) := by ring
      _ ≤ (1 / 2) ^ k := by
        rw [this, mul_one]; exact mul_le_of_le_one_left (by positivity) (by norm_num)
  have h2 : ‖expS (toC v) (expN k v) 0 - Complex.exp (toC v)‖ ≤
      (top v : ℝ) ^ expN k v / (expN k v).factorial * 2 := by
    rw [norm_sub_rev, show expS (toC v) (expN k v) 0 =
      ∑ m ∈ Finset.range (expN k v), toC v ^ m / (m.factorial : ℂ) by simp [expS, div_eq_mul_inv]]
    refine (Complex.exp_bound' ?_).trans (by gcongr)
    rw [div_le_iff₀ (by positivity)]
    push_cast [expN]
    linarith [(k.cast_nonneg : (0 : ℝ) ≤ k), (Nat.cast_nonneg (top v) : (0 : ℝ) ≤ _)]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (expS (toC v) (expN k v) 0) _).trans ?_
  push_cast [expE]
  rw [expQ]
  linarith

lemma pow_div_factorial_le {t : ℝ} (h0 : 0 ≤ t) {k n : ℕ} (hk : t ≤ k + 1) (h : k ≤ n) :
    t ^ n / n.factorial ≤ t ^ k / k.factorial := by
  induction n, h using Nat.le_induction with
  | base => exact le_rfl
  | succ n hn ih =>
    refine le_trans ?_ ih
    have h1 : t ≤ n + 1 := hk.trans (by gcongr)
    have hf : (0 : ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
    have e : t ^ (n + 1) / (n + 1).factorial = t ^ n / n.factorial * (t / (n + 1)) := by
      rw [Nat.factorial_succ, pow_succ]; push_cast; field_simp
    rw [e]
    exact mul_le_of_le_one_right (by positivity) ((div_le_one (by positivity)).2 h1)

/-- `Σ_{j < n} (-v) ^ j / (m + j)` by Horner's rule, each step rounded to `p` bits. -/
def logH (p : ℕ) (v : QI) : ℕ → ℕ → QI
  | 0, _ => 0
  | n + 1, m => rnd p ((1 / (m : ℚ), 0) + -mul v (logH p v n (m + 1)))

/-- The sum that `logH` rounds. -/
noncomputable def logS (v : ℂ) (n m : ℕ) : ℂ := ∑ j ∈ Finset.range n, (-v) ^ j / ((m + j : ℕ) : ℂ)

lemma logS_succ (v : ℂ) (n m : ℕ) : logS v (n + 1) m = 1 / m - v * logS v n (m + 1) := by
  rw [logS, logS, Finset.sum_range_succ', add_comm, Finset.mul_sum, sub_eq_add_neg,
    ← Finset.sum_neg_distrib]
  refine congrArg₂ _ (by simp) (Finset.sum_congr rfl fun j _ ↦ ?_)
  rw [show m + 1 + j = m + (j + 1) by ring]; ring

lemma logH_round (p : ℕ) {v : QI} (hv : ‖toC v‖ ≤ 3 / 4) (n m : ℕ) :
    ‖toC (logH p v n m) - logS (toC v) n m‖ ≤ 8 * (1 / 2) ^ p := by
  induction n generalizing m with
  | zero => simp [logH, logS]
  | succ n ih =>
    have h1 := rnd_err p ((1 / (m : ℚ), 0) + -mul v (logH p v n (m + 1)))
    have e : toC ((1 / (m : ℚ), 0) + -mul v (logH p v n (m + 1))) - logS (toC v) (n + 1) m =
        -(toC v * (toC (logH p v n (m + 1)) - logS (toC v) n (m + 1))) := by
      rw [logS_succ, toC_add, toC_neg, toC_mul, toC_rat]; push_cast; ring
    have h3 := mul_le_mul hv (ih (m + 1)) (norm_nonneg _) (by norm_num)
    rw [← norm_mul, ← norm_neg, ← e] at h3
    rw [logH]
    refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add h1 h3).trans (le_of_eq ?_))
    ring

/-- The first `k` terms of `log (1 + v)`. -/
def logT (k : ℕ) (v : QI) : QI := mul v (logH (k + 20) v k 1)

lemma logT_err {k : ℕ} {v : QI} (hv : ‖toC v‖ ≤ 3 / 4) :
    ‖toC (logT k v) - Complex.logTaylor (k + 1) (toC v)‖ ≤ (1 / 2) ^ k := by
  have e : Complex.logTaylor (k + 1) (toC v) = toC v * logS (toC v) k 1 := by
    rw [logS, Complex.logTaylor, Finset.sum_range_succ', Finset.mul_sum]
    simp only [CharP.cast_eq_zero, div_zero, pow_zero, mul_one, add_zero]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [neg_pow, add_comm 1 j, pow_succ' (-1 : ℂ) (j + 1), pow_succ' (-1 : ℂ) j, pow_succ']
    ring
  rw [e, logT, toC_mul, ← mul_sub, norm_mul]
  refine (mul_le_mul hv (logH_round (k + 20) hv k 1) (norm_nonneg _) (by norm_num)).trans ?_
  rw [pow_add, show (3 : ℝ) / 4 * (8 * ((1 / 2) ^ k * (1 / 2) ^ 20)) = 6 * (1 / 2) ^ 20 * (1 / 2) ^ k by ring]
  exact mul_le_of_le_one_left (by positivity) (by norm_num)

/-- A bound for the absolute value with ten bits after the point. -/
def upper (v : QI) : ℚ := (⌈nrm v * 1024⌉₊ : ℚ) / 1024

lemma nrm_le_upper (v : QI) : nrm v ≤ upper v := by
  rw [upper, le_div_iff₀ (by norm_num)]; exact Nat.le_ceil _

lemma upper_le (v : QI) : upper v ≤ nrm v + 1 / 1024 := by
  have h := Nat.ceil_lt_add_one (show 0 ≤ nrm v * 1024 by have := nrm_nonneg v; positivity)
  rw [upper, div_le_iff₀ (by norm_num)]; linarith

end QI

open QI

/-! ### Sequences of balls -/

/-- A ball: centre and radius. -/
abbrev CBall := QI × ℚ

/-- For each precision a ball, or nothing. -/
abbrev CSeq := ℕ → Option CBall

namespace CSeq

/-- The balls contain `x` and shrink to it. -/
def To (f : CSeq) (x : ℂ) : Prop :=
  (∀ k b, f k = some b → ‖toC b.1 - x‖ ≤ b.2) ∧
    ∃ g : ℕ → ℝ, Tendsto g atTop (𝓝 0) ∧ ∀ᶠ k in atTop, ∃ b, f k = some b ∧ (b.2 : ℝ) ≤ g k

/-- An exact Gaussian rational. -/
def const (q : QI) : CSeq := fun _ ↦ some (q, 0)

def add (f g : CSeq) : CSeq := fun k ↦
  (f k).bind fun a ↦ (g k).map fun b ↦ (a.1 + b.1, a.2 + b.2)

def neg (f : CSeq) : CSeq := fun k ↦ (f k).map fun a ↦ (-a.1, a.2)

/-- Rounding keeps the numbers small. The radius is rounded up. -/
def round (f : CSeq) : CSeq := fun k ↦
  (f k).map fun a ↦ (rnd k a.1, ((⌈a.2 * 2 ^ k⌉ + 2 : ℤ) : ℚ) / 2 ^ k)

def mul (f g : CSeq) : CSeq := fun k ↦
  (f k).bind fun a ↦ (g k).map fun b ↦
    (QI.mul a.1 b.1, (nrm a.1 + a.2) * b.2 + nrm b.1 * a.2)

/-- A computed proof that the number is not `0`. -/
def sep (f : CSeq) (k : ℕ) : Bool := (f k).any fun a ↦ 2 * a.2 < nrm a.1

def inv (f : CSeq) : CSeq := fun k ↦ (f k).bind fun a ↦
  if 2 * a.2 < nrm a.1 then some (QI.inv a.1, a.2 / (nrm a.1 / 2 * (nrm a.1 / 2 - a.2))) else none

def exp (f : CSeq) : CSeq := fun k ↦ (f k).bind fun a ↦
  if a.2 ≤ 1 then
    let P := expQ k a.1
    let t := expE k a.1
    some (P, t + (nrm P + t) * (2 * a.2)) else none

/-- `log (1 + x)` for `|x| ≤ 1 / 4`. -/
def log1p (f : CSeq) : CSeq := fun k ↦ (f k).bind fun a ↦
  if nrm a.1 ≤ 3 / 4 then some (logT k a.1, upper a.1 ^ (k + 1) * 4 + (1 / 2) ^ k + 4 * a.2)
  else none

/-- `exp (-q)`, with a small relative error. -/
def expNeg (q : QI) : CSeq := if 0 < q.1 then (const q).exp.inv else (const (-q)).exp

/-- The logarithm of `x` that lies near `q`. -/
def logNear (f : CSeq) (q : QI) : CSeq :=
  (const q).add ((((f.mul (expNeg q)).round.add (const (-1, 0))).round.log1p).round)

variable {f g : CSeq} {x y : ℂ}

lemma To.cast (h : f.To x) (e : x = y) : f.To y := e ▸ h

lemma To.r_nonneg (h : f.To x) {k b} (hb : f k = some b) : 0 ≤ (b.2 : ℝ) :=
  (norm_nonneg _).trans (h.1 k b hb)

/-- The centres are bounded and the radii become small. -/
lemma To.eventually (h : f.To x) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop, ∃ b, f k = some b ∧ (b.2 : ℝ) < ε ∧ (nrm b.1 : ℝ) ≤ 2 * (‖x‖ + 1) := by
  obtain ⟨g, hg, hb⟩ := h.2
  filter_upwards [hb, hg.eventually (gt_mem_nhds hε), hg.eventually (gt_mem_nhds one_pos)]
    with k ⟨b, hk, hr⟩ h1 h2
  refine ⟨b, hk, hr.trans_lt h1, ?_⟩
  have h3 := norm_le_norm_add_norm_sub x (toC b.1)
  rw [norm_sub_rev] at h3
  linarith [nrm_le b.1, h.1 k b hk]

/-- The limit is unique. -/
theorem To.unique (hx : f.To x) (hy : f.To y) : x = y := by
  by_contra hne
  have hp : 0 < ‖x - y‖ / 2 := by have := norm_pos_iff.2 (sub_ne_zero.2 hne); positivity
  obtain ⟨k, b, hb, hr, -⟩ := (hx.eventually hp).exists
  have h1 := norm_sub_le_norm_sub_add_norm_sub x (toC b.1) y
  rw [norm_sub_rev x (toC b.1)] at h1
  linarith [hx.1 k b hb, hy.1 k b hb]

lemma to_const (q : QI) : (const q).To (toC q) :=
  ⟨by rintro k b ⟨⟩; simp, fun _ ↦ 0, tendsto_const_nhds, .of_forall fun k ↦ ⟨_, rfl, by simp⟩⟩

lemma To.add (hx : f.To x) (hy : g.To y) : (f.add g).To (x + y) := by
  obtain ⟨u, hu, hu'⟩ := hx.2
  obtain ⟨v, hv, hv'⟩ := hy.2
  refine ⟨fun k c hc ↦ ?_, _, by simpa using hu.add hv, ?_⟩
  · obtain ⟨a, ha, hc⟩ := Option.bind_eq_some_iff.1 hc
    obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.1 hc
    rw [toC_add, add_sub_add_comm]; push_cast
    exact (norm_add_le _ _).trans (add_le_add (hx.1 k a ha) (hy.1 k b hb))
  · filter_upwards [hu', hv'] with k ⟨a, ha, h1⟩ ⟨b, hb, h2⟩
    exact ⟨_, by rw [CSeq.add, ha, hb]; rfl, by push_cast; exact add_le_add h1 h2⟩

lemma To.neg (hx : f.To x) : f.neg.To (-x) := by
  obtain ⟨u, hu, hu'⟩ := hx.2
  refine ⟨fun k c hc ↦ ?_, u, hu, ?_⟩
  · obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.1 hc
    rw [toC_neg, neg_sub_neg, norm_sub_rev]; exact hx.1 k a ha
  · filter_upwards [hu'] with k ⟨a, ha, h1⟩
    exact ⟨(-a.1, a.2), by rw [CSeq.neg, ha]; rfl, h1⟩

lemma To.round (hx : f.To x) : f.round.To x := by
  obtain ⟨u, hu, hu'⟩ := hx.2
  have hr (k : ℕ) (r : ℚ) : (r : ℝ) + 2 * (1 / 2) ^ k ≤ (((⌈r * 2 ^ k⌉ + 2 : ℤ) : ℚ) / 2 ^ k : ℚ) ∧
      ((((⌈r * 2 ^ k⌉ + 2 : ℤ) : ℚ) / 2 ^ k : ℚ) : ℝ) ≤ r + 3 * (1 / 2) ^ k := by
    have hp : (0 : ℚ) < 2 ^ k := by positivity
    have h1 := Int.le_ceil (r * 2 ^ k)
    have h2 := (Int.ceil_lt_add_one (r * 2 ^ k)).le
    have e : ((1 : ℚ) / 2) ^ k = 1 / 2 ^ k := by rw [div_pow, one_pow]
    have h3 : r + 2 * (1 / 2) ^ k ≤ ((⌈r * 2 ^ k⌉ + 2 : ℤ) : ℚ) / 2 ^ k := by
      rw [le_div_iff₀ hp, e, add_mul, mul_assoc, one_div_mul_cancel hp.ne']; push_cast; linarith
    have h4 : ((⌈r * 2 ^ k⌉ + 2 : ℤ) : ℚ) / 2 ^ k ≤ r + 3 * (1 / 2) ^ k := by
      rw [div_le_iff₀ hp, e, add_mul, mul_assoc, one_div_mul_cancel hp.ne']; push_cast; linarith
    exact ⟨by simpa using (Rat.cast_le (K := ℝ)).2 h3, by simpa using (Rat.cast_le (K := ℝ)).2 h4⟩
  refine ⟨fun k c hc ↦ ?_, fun k ↦ u k + 3 * (1 / 2) ^ k, ?_, ?_⟩
  · obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.1 hc
    have h := norm_add_le (toC (rnd k a.1) - toC a.1) (toC a.1 - x)
    rw [sub_add_sub_cancel] at h
    exact (by linarith [rnd_err k a.1, hx.1 k a ha] : _ ≤ (a.2 : ℝ) + 2 * (1 / 2) ^ k).trans (hr k a.2).1
  · simpa using hu.add ((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ))
      (by norm_num) (by norm_num)).const_mul 3)
  · filter_upwards [hu'] with k ⟨a, ha, h1⟩
    exact ⟨_, by rw [CSeq.round, ha]; rfl, (hr k a.2).2.trans (add_le_add_left h1 _)⟩

lemma To.mul (hx : f.To x) (hy : g.To y) : (f.mul g).To (x * y) := by
  obtain ⟨u, hu, hu'⟩ := hx.2
  obtain ⟨v, hv, hv'⟩ := hy.2
  refine ⟨fun k c hc ↦ ?_,
    fun k ↦ (2 * (‖x‖ + 1) + u k) * v k + 2 * (‖y‖ + 1) * u k, ?_, ?_⟩
  · obtain ⟨a, ha, hc⟩ := Option.bind_eq_some_iff.1 hc
    obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.1 hc
    have h2 := hx.1 k a ha
    have e : toC a.1 * toC b.1 - x * y =
      x * (toC b.1 - y) + (toC a.1 - x) * toC b.1 := by ring
    have hn : ‖x‖ ≤ nrm a.1 + a.2 := by
      have h1 := norm_le_norm_add_norm_sub (toC a.1) x
      linarith [norm_le a.1]
    rw [toC_mul, e]; push_cast
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul]
      exact mul_le_mul hn (hy.1 k b hb) (norm_nonneg _) ((norm_nonneg _).trans hn)
    · rw [norm_mul, mul_comm]
      exact mul_le_mul (norm_le _) h2 (norm_nonneg _) ((norm_nonneg _).trans (norm_le _))
  · simpa using ((tendsto_const_nhds.add hu).mul hv).add (tendsto_const_nhds.mul hu)
  · filter_upwards [hu', hv', hx.eventually one_pos, hy.eventually one_pos]
      with k ⟨a, ha, h1⟩ ⟨b, hb, h2⟩ ⟨a', ha', _, h3⟩ ⟨b', hb', _, h4⟩
    obtain rfl : a = a' := Option.some_injective _ (ha.symm.trans ha')
    obtain rfl : b = b' := Option.some_injective _ (hb.symm.trans hb')
    refine ⟨_, by rw [CSeq.mul, ha, hb]; rfl, ?_⟩
    have := hx.r_nonneg ha
    have := hy.r_nonneg hb
    have := this.trans h2
    have : 0 ≤ u k := (hx.r_nonneg ha).trans h1
    push_cast
    gcongr

/-- **A computed proof is a proof.** -/
theorem To.ne_of_sep (hx : f.To x) {k : ℕ} (h : f.sep k = true) : x ≠ 0 := by
  rintro rfl
  obtain ⟨a, ha, h⟩ := (Option.any_eq_true _ _).1 h
  have h1 : (2 * a.2 : ℝ) < nrm a.1 := by exact_mod_cast of_decide_eq_true h
  have h2 := hx.1 k a ha
  rw [sub_zero] at h2
  linarith [nrm_le a.1]

/-- **Numerics settles `x ≠ 0`** at every large enough precision. -/
theorem To.sep_of_ne (hx : f.To x) (h : x ≠ 0) : ∀ᶠ k in atTop, f.sep k = true := by
  have hp : 0 < ‖x‖ / 4 := by positivity
  filter_upwards [hx.eventually hp] with k ⟨a, ha, hk, _⟩
  have h1 := norm_le_norm_add_norm_sub (toC a.1) x
  have h2 := hx.1 k a ha
  have h3 := norm_le a.1
  have : (2 * a.2 : ℝ) < nrm a.1 := by linarith
  exact (Option.any_eq_true _ _).2 ⟨a, ha, decide_eq_true (by exact_mod_cast this)⟩

lemma To.inv (hx : f.To x) (h : x ≠ 0) : f.inv.To x⁻¹ := by
  obtain ⟨u, hu, hu'⟩ := hx.2
  refine ⟨fun k c hc ↦ ?_, fun k ↦ u k / (‖x‖ / 4) ^ 2, by simpa using hu.div_const _, ?_⟩
  · obtain ⟨a, ha, hc⟩ := Option.bind_eq_some_iff.1 hc
    split_ifs at hc with hs
    cases hc
    have h1 : (2 * a.2 : ℝ) < nrm a.1 := by exact_mod_cast hs
    have h2 := hx.1 k a ha
    have h3 := nrm_le a.1
    have h4 := norm_le_norm_add_norm_sub x (toC a.1)
    rw [norm_sub_rev] at h4
    have h0 := hx.r_nonneg ha
    have hv : toC a.1 ≠ 0 := by rw [← norm_pos_iff]; linarith
    have hN : (0 : ℝ) < nrm a.1 / 2 - a.2 := by linarith
    rw [toC_inv, inv_sub_inv hv h, norm_div, norm_mul, norm_sub_rev]
    push_cast
    gcongr
    · nlinarith
    · linarith
    · linarith
  · have hp : 0 < ‖x‖ / 8 := by positivity
    filter_upwards [hu', hx.eventually hp] with k ⟨a, ha, hr⟩ ⟨a', ha', hk, _⟩
    obtain rfl : a = a' := Option.some_injective _ (ha.symm.trans ha')
    have h1 := norm_le_norm_add_norm_sub (toC a.1) x
    have h2 := hx.1 k a ha
    have h3 := norm_le a.1
    have h0 := hx.r_nonneg ha
    have hs : (2 * a.2 : ℝ) < nrm a.1 := by linarith
    refine ⟨_, by rw [CSeq.inv, ha]; exact ite_eq_left (by exact_mod_cast hs), ?_⟩
    push_cast
    rw [pow_two]
    have hx0 : 0 < ‖x‖ := by positivity
    have h5 : ‖x‖ / 4 ≤ nrm a.1 / 2 := by linarith
    have h6 : ‖x‖ / 4 ≤ nrm a.1 / 2 - a.2 := by linarith
    have h7 : (0 : ℝ) ≤ nrm a.1 / 2 := by linarith
    have h8 := h0.trans hr
    gcongr

lemma To.exp (hx : f.To x) : f.exp.To (Complex.exp x) := by
  obtain ⟨u, hu, hu'⟩ := hx.2
  let T : ℝ := 2 * (‖x‖ + 1) + 1
  have ht : Tendsto (fun k : ℕ ↦ T ^ k / (k.factorial : ℝ) * 2 + (1 / 2) ^ k) atTop (𝓝 0) := by
    simpa using ((FloorSemiring.tendsto_pow_div_factorial_atTop T).mul_const 2).add
      (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num))
  refine ⟨fun k c hc ↦ ?_, fun k ↦ (T ^ k / k.factorial * 2 + (1 / 2) ^ k) +
      (2 * (Real.exp T + 1) + 1) * (2 * u k), by
      simpa using ht.add ((hu.const_mul 2).const_mul (2 * (Real.exp T + 1) + 1)), ?_⟩
  · obtain ⟨a, ha, hc⟩ := Option.bind_eq_some_iff.1 hc
    simp only at hc
    split_ifs at hc with hs
    cases hc
    have h1 := expQ_err k a.1
    have hr : (a.2 : ℝ) ≤ 1 := by exact_mod_cast hs
    have h2 := hx.1 k a ha
    have h3 : ‖Complex.exp (toC a.1)‖ ≤ nrm (expQ k a.1) + expE k a.1 := by
      have := norm_le_norm_add_norm_sub (toC (expQ k a.1)) (Complex.exp (toC a.1))
      linarith [norm_le (expQ k a.1)]
    have h4 : ‖Complex.exp (toC a.1) - Complex.exp x‖ ≤
        (nrm (expQ k a.1) + expE k a.1) * (2 * a.2) := by
      have e : Complex.exp (toC a.1) - Complex.exp x =
          -(Complex.exp (toC a.1) * (Complex.exp (x - toC a.1) - 1)) := by
        rw [mul_sub, ← Complex.exp_add]; ring_nf
      have hd : ‖x - toC a.1‖ ≤ a.2 := by rw [norm_sub_rev]; exact h2
      rw [e, norm_neg, norm_mul]
      refine mul_le_mul h3 ((Complex.norm_exp_sub_one_le (hd.trans hr)).trans ?_)
        (norm_nonneg _) ((norm_nonneg _).trans h3)
      linarith
    have h5 := norm_add_le (toC (expQ k a.1) - Complex.exp (toC a.1))
      (Complex.exp (toC a.1) - Complex.exp x)
    rw [sub_add_sub_cancel] at h5
    push_cast
    linarith
  · filter_upwards [hu', hx.eventually one_pos, ht.eventually (ge_mem_nhds one_pos),
      eventually_ge_atTop ⌈T⌉₊] with k ⟨a, ha, hr'⟩ ⟨a', ha', hr, hb⟩ h1 hk
    obtain rfl : a = a' := Option.some_injective _ (ha.symm.trans ha')
    have hk' : T ≤ k := (Nat.le_ceil _).trans (by exact_mod_cast hk)
    have hT : (top a.1 : ℝ) ≤ T := by
      have h0 : (0 : ℝ) ≤ nrm a.1 := by exact_mod_cast nrm_nonneg a.1
      have : (top a.1 : ℝ) < nrm a.1 + 1 := by
        exact_mod_cast Nat.ceil_lt_add_one (nrm_nonneg a.1)
      exact this.le.trans (by simp only [T]; linarith)
    refine ⟨_, by rw [CSeq.exp, ha]; exact ite_eq_left (by exact_mod_cast hr.le), ?_⟩
    have h2 : (expE k a.1 : ℝ) ≤ T ^ k / k.factorial * 2 + (1 / 2) ^ k := by
      have h := pow_div_factorial_le (Nat.cast_nonneg (top a.1)) (k := k) (n := expN k a.1)
        (by linarith) (Nat.le_add_right _ _)
      push_cast [expE]
      have : (top a.1 : ℝ) ^ k / k.factorial ≤ T ^ k / k.factorial := by gcongr
      linarith
    have h3 : (nrm (expQ k a.1) : ℝ) ≤ 2 * (Real.exp T + 1) := by
      refine (nrm_le _).trans ?_
      have e1 := expQ_err k a.1
      have e2 := norm_le_norm_add_norm_sub (Complex.exp (toC a.1)) (toC (expQ k a.1))
      rw [norm_sub_rev (Complex.exp _)] at e2
      have e3 : ‖Complex.exp (toC a.1)‖ ≤ Real.exp T := (Complex.norm_exp_le_exp_norm _).trans
        (Real.exp_le_exp.2 ((norm_le _).trans ((nrm_le_top _).trans hT)))
      linarith
    have h4 : (0 : ℝ) ≤ expE k a.1 := (norm_nonneg _).trans (expQ_err k a.1)
    have h5 : (0 : ℝ) ≤ nrm (expQ k a.1) := by exact_mod_cast nrm_nonneg _
    push_cast
    have := hx.r_nonneg ha
    have := this.trans hr'
    gcongr
    linarith

lemma log_lip {u v : ℂ} (hu : ‖u‖ ≤ 3 / 4) (hv : ‖v‖ ≤ 3 / 4) :
    ‖Complex.log (1 + v) - Complex.log (1 + u)‖ ≤ 4 * ‖v - u‖ := by
  have hd : ∀ z ∈ Metric.closedBall (0 : ℂ) (3 / 4), HasDerivWithinAt
      (fun z ↦ Complex.log (1 + z)) (1 + z)⁻¹ (Metric.closedBall 0 (3 / 4)) z := by
    intro z hz
    have hz' : ‖z‖ < 1 := by rw [mem_closedBall_zero_iff] at hz; linarith
    exact ((Complex.hasDerivAt_log
      (Complex.mem_slitPlane_of_norm_lt_one hz')).comp_const_add 1 z).hasDerivWithinAt
  refine Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hd (fun z hz ↦ ?_)
    (convex_closedBall _ _) (mem_closedBall_zero_iff.2 hu) (mem_closedBall_zero_iff.2 hv)
  rw [mem_closedBall_zero_iff] at hz
  have h1 := norm_sub_norm_le (1 : ℂ) (-z)
  rw [sub_neg_eq_add, norm_neg, norm_one] at h1
  rw [norm_inv, inv_le_comm₀ (by linarith) (by norm_num)]
  linarith

lemma To.log1p (hx : f.To x) (h : ‖x‖ ≤ 1 / 4) : f.log1p.To (Complex.log (1 + x)) := by
  obtain ⟨u, hu, hu'⟩ := hx.2
  refine ⟨fun k c hc ↦ ?_, fun k ↦ (4 / 5) ^ (k + 1) * 4 + (1 / 2) ^ k + 4 * u k, ?_, ?_⟩
  · obtain ⟨a, ha, hc⟩ := Option.bind_eq_some_iff.1 hc
    split_ifs at hc with hs
    cases hc
    have hs' : (nrm a.1 : ℝ) ≤ 3 / 4 := by simpa using (Rat.cast_le (K := ℝ)).2 hs
    have hn := norm_le a.1
    have hup : ‖toC a.1‖ ≤ upper a.1 := hn.trans (by exact_mod_cast nrm_le_upper a.1)
    have hv : ‖toC a.1‖ ≤ 3 / 4 := hn.trans hs'
    have h1 := log_lip (by linarith) hv (u := x)
    have h2 := Complex.norm_log_sub_logTaylor_le k (show ‖toC a.1‖ < 1 by linarith)
    have h3 : ‖toC a.1‖ ^ (k + 1) * (1 - ‖toC a.1‖)⁻¹ / (k + 1) ≤ upper a.1 ^ (k + 1) * 4 := by
      have h4 : (1 - ‖toC a.1‖)⁻¹ ≤ 4 := by
        rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
      have h6 : 0 ≤ (1 - ‖toC a.1‖)⁻¹ := inv_nonneg.2 (by linarith)
      refine (div_le_self (by have : 0 ≤ 1 - ‖toC a.1‖ := by linarith
                              positivity) (by linarith [k.cast_nonneg (α := ℝ)])).trans ?_
      have h7 : (0 : ℝ) ≤ upper a.1 := (norm_nonneg _).trans hup
      gcongr
    have h8 := logT_err (k := k) hv
    have h5 := norm_add_le (Complex.logTaylor (k + 1) (toC a.1) - Complex.log (1 + toC a.1))
      (Complex.log (1 + toC a.1) - Complex.log (1 + x))
    rw [sub_add_sub_cancel, norm_sub_rev _ (Complex.log (1 + toC a.1))] at h5
    have h9 := norm_sub_le_norm_sub_add_norm_sub (toC (logT k a.1))
      (Complex.logTaylor (k + 1) (toC a.1)) (Complex.log (1 + x))
    push_cast
    linarith [hx.1 k a ha]
  · simpa using ((((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (4 / 5 : ℝ)) (by norm_num)
      (by norm_num)).comp (tendsto_add_atTop_nat 1)).mul_const 4).add
      (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num))).add
      (hu.const_mul 4)
  · filter_upwards [hu', hx.eventually (show (0 : ℝ) < 1 / 8 by norm_num)]
      with k ⟨a, ha, hr⟩ ⟨a', ha', hk, _⟩
    obtain rfl : a = a' := Option.some_injective _ (ha.symm.trans ha')
    have h1 := norm_le_norm_add_norm_sub x (toC a.1)
    rw [norm_sub_rev] at h1
    have h2 : (nrm a.1 : ℝ) ≤ 3 / 4 := by linarith [nrm_le a.1, hx.1 k a ha]
    have h3 : nrm a.1 ≤ 3 / 4 := (Rat.cast_le (K := ℝ)).1 (by push_cast; exact h2)
    have h0 : (0 : ℝ) ≤ upper a.1 := by exact_mod_cast (nrm_nonneg _).trans (nrm_le_upper a.1)
    have h4 : (upper a.1 : ℝ) ≤ 4 / 5 := by
      have h : upper a.1 ≤ 4 / 5 := (upper_le a.1).trans (by linarith)
      simpa using (Rat.cast_le (K := ℝ)).2 h
    refine ⟨_, by rw [CSeq.log1p, ha]; exact ite_eq_left h3, ?_⟩
    push_cast
    gcongr

lemma expNeg_to (q : QI) : (expNeg q).To (Complex.exp (toC (-q))) := by
  rw [expNeg]
  split_ifs
  · exact ((to_const q).exp.inv (Complex.exp_ne_zero _)).cast (by rw [toC_neg, Complex.exp_neg])
  · exact (to_const (-q)).exp

/-- **The logarithm `l` of `x` near `q`.** -/
theorem To.logNear {l : ℂ} {q : QI} (hx : f.To x) (hl : Complex.exp l = x)
    (hq : ‖l - toC q‖ ≤ 1 / 8) : (f.logNear q).To l := by
  have e : x * Complex.exp (toC (-q)) + toC (-1, 0) = Complex.exp (l - toC q) - 1 := by
    rw [← hl, ← Complex.exp_add, toC_neg, toC_rat]; push_cast; ring_nf
  have h1 : ‖x * Complex.exp (toC (-q)) + toC (-1, 0)‖ ≤ 1 / 4 := by
    rw [e]; exact (Complex.norm_exp_sub_one_le (hq.trans (by norm_num))).trans (by linarith)
  refine ((to_const q).add
    ((((hx.mul (expNeg_to q)).round.add (to_const (-1, 0))).round.log1p h1).round)).cast ?_
  have him := (Complex.abs_im_le_norm (l - toC q)).trans hq
  rw [e, add_sub_cancel, Complex.log_exp] <;> [ring; skip; skip] <;>
    linarith [Real.pi_gt_d2, (abs_le.1 him).1, (abs_le.1 him).2]

/-- `Σ aᵢ xⁱ`, the coefficients `aᵢ = g a` given by numbers. -/
noncomputable def _root_.VerifiedRisch.polyEval {α : Type} (g : α → ℂ) : List α → ℂ → ℂ
  | [], _ => 0
  | a :: p, x => g a + x * polyEval g p x

/-- `Σ aᵢ xⁱ`, the coefficients `aᵢ` given by balls. -/
def horner {α : Type} (f : α → CSeq) (x : CSeq) : List α → CSeq
  | [] => const 0
  | [a] => f a
  | a :: p => ((f a).add (x.mul (horner f x p))).round

lemma horner_to {α : Type} {f : α → CSeq} {g : α → ℂ} {x : CSeq} {X : ℂ} (hx : x.To X) (p : List α)
    (h : ∀ a ∈ p, (f a).To (g a)) : (horner f x p).To (polyEval g p X) := by
  induction p using horner.induct with
  | case1 => simpa [horner, polyEval] using to_const 0
  | case2 a => simpa [horner, polyEval] using h a List.mem_cons_self
  | case3 a p hp ih =>
    rw [horner.eq_3 _ _ _ _ hp]
    exact ((h a List.mem_cons_self).add (hx.mul (ih fun b hb ↦ h b (List.mem_cons_of_mem _ hb)))).round

/-- `f`, with the balls at the precisions `32 · 2 ^ i` taken from a table. -/
def look (t : Array (Thunk (Option CBall))) (f : CSeq) : CSeq := fun k ↦
  let i := (k / 32).log2
  if k = 32 * 2 ^ i then
    match t[i]? with
    | some b => b.get
    | none => f k
  else f k

/-- The table of `f`; each entry is computed at most once. -/
def table (f : CSeq) : Array (Thunk (Option CBall)) :=
  Array.ofFn fun i : Fin 12 ↦ Thunk.mk fun _ ↦ f (32 * 2 ^ i.1)

@[simp] lemma look_empty (f : CSeq) : look #[] f = f := by
  funext k; simp [look]

@[simp] lemma look_table (f : CSeq) : look f.table f = f := by
  funext k
  simp only [look]
  split_ifs with h
  · split
    · rename_i b hb
      obtain ⟨h1, rfl⟩ := Array.getElem?_eq_some_iff.1 hb
      simp only [table, Array.getElem_ofFn]
      conv_rhs => rw [h]
      rfl
    · rfl
  · rfl

end CSeq

/-! ### Computable complex numbers -/

/-- A complex number given by balls that shrink to it, with a table of balls already asked for. -/
structure CNum where
  tab : Array (Thunk (Option CBall))
  raw : CSeq
  ex : ∃ x, (CSeq.look tab raw).To x

namespace CNum

/-- The balls. -/
def f (a : CNum) : CSeq := CSeq.look a.tab a.raw

/-- The number. -/
noncomputable def val (a : CNum) : ℂ := a.ex.choose

lemma to_val (a : CNum) : a.f.To a.val := a.ex.choose_spec

lemma val_eq {a : CNum} {x : ℂ} (h : a.f.To x) : a.val = x := a.to_val.unique h

/-- From a sequence and its limit, computed anew at each use. -/
def of (f : CSeq) (h : ∃ x, f.To x) : CNum := ⟨#[], f, by simpa using h⟩

lemma val_of {f : CSeq} {x : ℂ} (h : f.To x) : (of f ⟨x, h⟩).val = x :=
  val_eq (by simpa [CNum.f, of] using h)

/-- From a sequence and its limit; the balls at the precisions `32 · 2 ^ i` are kept. -/
def mk' (f : CSeq) (h : ∃ x, f.To x) : CNum := ⟨f.table, f, by simpa using h⟩

lemma val_mk' {f : CSeq} {x : ℂ} (h : f.To x) : (mk' f ⟨x, h⟩).val = x :=
  val_eq (by simpa [CNum.f, mk'] using h)

end CNum

end VerifiedRisch
