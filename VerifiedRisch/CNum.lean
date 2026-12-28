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

/-- `Σ_{j < n} v ^ j m! / (m + j)!` by Horner's rule; for `m = 0` the partial sum of `exp`. -/
def expT (v : QI) : ℕ → ℕ → QI
  | 0, _ => 0
  | n + 1, m => (1, 0) + mul (smul (1 / (m + 1 : ℚ)) v) (expT v n (m + 1))

lemma toC_expT' (v : QI) (n m : ℕ) : toC (expT v n m) =
    ∑ j ∈ Finset.range n, toC v ^ j * (m.factorial / (m + j).factorial : ℂ) := by
  induction n generalizing m with
  | zero => simp [expT]
  | succ n ih =>
    have hf (k : ℕ) : (k.factorial : ℂ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
    rw [expT, toC_add, toC_mul, ih, Finset.sum_range_succ', toC_rat, toC_smul, add_comm,
      Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      have h1 : ((m + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast m.succ_ne_zero
      have h2 := hf (m + 1 + j)
      have e : m + (j + 1) = m + 1 + j := by ring
      rw [e, Nat.factorial_succ m]
      push_cast at h1 ⊢
      field_simp
      ring
    · simp [hf m]

lemma toC_expT (v : QI) (n : ℕ) :
    toC (expT v n 0) = ∑ m ∈ Finset.range n, toC v ^ m / (m.factorial : ℂ) := by
  simp [toC_expT', div_eq_mul_inv]

lemma expT_err {v : QI} {n : ℕ} (h : 2 * nrm v ≤ n + 1) :
    ‖toC (expT v n 0) - Complex.exp (toC v)‖ ≤ (nrm v ^ n / n.factorial * 2 : ℚ) := by
  have h' : (2 * nrm v : ℝ) ≤ n + 1 := by exact_mod_cast h
  have h1 := norm_le v
  rw [norm_sub_rev, toC_expT]
  refine (Complex.exp_bound' ?_).trans ?_
  · rw [div_le_iff₀ (by positivity)]; push_cast; linarith
  · push_cast; gcongr

/-- The number of terms of the exponential series at precision `k`. -/
def expN (k : ℕ) (v : QI) : ℕ := k + 3 * ⌈nrm v⌉₊

lemma le_expN (k : ℕ) (v : QI) : 2 * nrm v ≤ expN k v + 1 := by
  have h1 := Nat.le_ceil (nrm v)
  have h2 := nrm_nonneg v
  have h3 : (0 : ℚ) ≤ k := k.cast_nonneg
  push_cast [expN]; linarith

lemma pow_div_factorial_le {t : ℚ} (h0 : 0 ≤ t) {k n : ℕ} (hk : t ≤ k + 1) (h : k ≤ n) :
    t ^ n / n.factorial ≤ t ^ k / k.factorial := by
  induction n, h using Nat.le_induction with
  | base => exact le_rfl
  | succ n hn ih =>
    refine le_trans ?_ ih
    have h1 : t ≤ n + 1 := hk.trans (by gcongr)
    have hf : (0 : ℚ) < n.factorial := by exact_mod_cast n.factorial_pos
    have e : t ^ (n + 1) / (n + 1).factorial = t ^ n / n.factorial * (t / (n + 1)) := by
      rw [Nat.factorial_succ, pow_succ]; push_cast; field_simp
    rw [e]
    exact mul_le_of_le_one_right (by positivity) ((div_le_one (by positivity)).2 h1)

/-- `Σ_{j < n} (-v) ^ j / (m + j)` by Horner's rule. -/
def logH (v : QI) : ℕ → ℕ → QI
  | 0, _ => 0
  | n + 1, m => (1 / (m : ℚ), 0) + -mul v (logH v n (m + 1))

lemma toC_logH (v : QI) (n m : ℕ) :
    toC (logH v n m) = ∑ j ∈ Finset.range n, (-toC v) ^ j / ((m + j : ℕ) : ℂ) := by
  induction n generalizing m with
  | zero => simp [logH]
  | succ n ih =>
    rw [logH, toC_add, toC_neg, toC_mul, ih, Finset.sum_range_succ', toC_rat, add_comm,
      Finset.mul_sum, ← Finset.sum_neg_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [show m + 1 + j = m + (j + 1) by ring]; ring
    · simp

/-- The partial sums of `log (1 + v)`. -/
def logT (v : QI) (n : ℕ) : QI := mul v (logH v n 1)

lemma toC_logT (v : QI) (n : ℕ) : toC (logT v n) = Complex.logTaylor (n + 1) (toC v) := by
  rw [logT, toC_mul, toC_logH, Complex.logTaylor, Finset.sum_range_succ', Finset.mul_sum]
  simp only [CharP.cast_eq_zero, div_zero, pow_zero, mul_one, add_zero]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [neg_pow, add_comm 1 j, pow_succ' (-1 : ℂ) (j + 1), pow_succ' (-1 : ℂ) j, pow_succ']
  ring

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

/-- Rounding keeps the numbers small. -/
def round (f : CSeq) : CSeq := fun k ↦ (f k).map fun a ↦ (rnd k a.1, a.2 + 2 * (1 / 2) ^ k)

def mul (f g : CSeq) : CSeq := fun k ↦
  (f k).bind fun a ↦ (g k).map fun b ↦
    (QI.mul a.1 b.1, (nrm a.1 + a.2) * b.2 + nrm b.1 * a.2)

/-- A computed proof that the number is not `0`. -/
def sep (f : CSeq) (k : ℕ) : Bool := (f k).any fun a ↦ 2 * a.2 < nrm a.1

def inv (f : CSeq) : CSeq := fun k ↦ (f k).bind fun a ↦
  if 2 * a.2 < nrm a.1 then some (QI.inv a.1, a.2 / (nrm a.1 / 2 * (nrm a.1 / 2 - a.2))) else none

def exp (f : CSeq) : CSeq := fun k ↦ (f k).bind fun a ↦
  if a.2 ≤ 1 then
    let n := expN k a.1
    let P := expT a.1 n 0
    let t := nrm a.1 ^ n / n.factorial * 2
    some (P, t + (nrm P + t) * (2 * a.2)) else none

/-- `log (1 + x)` for `|x| ≤ 1 / 4`. -/
def log1p (f : CSeq) : CSeq := fun k ↦ (f k).bind fun a ↦
  if nrm a.1 ≤ 3 / 4 then some (logT a.1 k, nrm a.1 ^ (k + 1) * 4 + 4 * a.2) else none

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
  refine ⟨fun k c hc ↦ ?_, fun k ↦ u k + 2 * (1 / 2) ^ k, ?_, ?_⟩
  · obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.1 hc
    push_cast
    have h := norm_add_le (toC (rnd k a.1) - toC a.1) (toC a.1 - x)
    rw [sub_add_sub_cancel] at h
    linarith [rnd_err k a.1, hx.1 k a ha]
  · simpa using hu.add ((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ))
      (by norm_num) (by norm_num)).const_mul 2)
  · filter_upwards [hu'] with k ⟨a, ha, h1⟩
    exact ⟨_, by rw [CSeq.round, ha]; rfl, by push_cast; linarith⟩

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
  have ht : Tendsto (fun k : ℕ ↦ (2 * (‖x‖ + 1)) ^ k / (k.factorial : ℝ) * 2) atTop (𝓝 0) := by
    simpa using (FloorSemiring.tendsto_pow_div_factorial_atTop (2 * (‖x‖ + 1))).mul_const 2
  refine ⟨fun k c hc ↦ ?_, fun k ↦ (2 * (‖x‖ + 1)) ^ k / k.factorial * 2 +
      (2 * (Real.exp (2 * (‖x‖ + 1)) + 1) + 1) * (2 * u k), by
      simpa using ht.add ((hu.const_mul 2).const_mul
        (2 * (Real.exp (2 * (‖x‖ + 1)) + 1) + 1)), ?_⟩
  · obtain ⟨a, ha, hc⟩ := Option.bind_eq_some_iff.1 hc
    simp only at hc
    split_ifs at hc with hs
    cases hc
    have h1 := expT_err (le_expN k a.1)
    have hr : (a.2 : ℝ) ≤ 1 := by exact_mod_cast hs
    have h2 := hx.1 k a ha
    have h3 : ‖Complex.exp (toC a.1)‖ ≤
        nrm (expT a.1 (expN k a.1) 0) + (nrm a.1 ^ expN k a.1 / (expN k a.1).factorial * 2 : ℚ) := by
      have := norm_le_norm_add_norm_sub (toC (expT a.1 (expN k a.1) 0)) (Complex.exp (toC a.1))
      linarith [norm_le (expT a.1 (expN k a.1) 0)]
    have h4 : ‖Complex.exp (toC a.1) - Complex.exp x‖ ≤
        (nrm (expT a.1 (expN k a.1) 0) + (nrm a.1 ^ expN k a.1 / (expN k a.1).factorial * 2 : ℚ)) * (2 * a.2) := by
      have e : Complex.exp (toC a.1) - Complex.exp x =
          -(Complex.exp (toC a.1) * (Complex.exp (x - toC a.1) - 1)) := by
        rw [mul_sub, ← Complex.exp_add]; ring_nf
      have hd : ‖x - toC a.1‖ ≤ a.2 := by rw [norm_sub_rev]; exact h2
      rw [e, norm_neg, norm_mul]
      refine mul_le_mul h3 ((Complex.norm_exp_sub_one_le (hd.trans hr)).trans ?_)
        (norm_nonneg _) ((norm_nonneg _).trans h3)
      linarith
    have h5 := norm_add_le (toC (expT a.1 (expN k a.1) 0) - Complex.exp (toC a.1))
      (Complex.exp (toC a.1) - Complex.exp x)
    rw [sub_add_sub_cancel] at h5
    push_cast at h1 h4 ⊢
    linarith
  · filter_upwards [hu', hx.eventually one_pos, ht.eventually (ge_mem_nhds one_pos),
      eventually_ge_atTop (⌈4 * (‖x‖ + 1)⌉₊)] with k ⟨a, ha, hr'⟩ ⟨a', ha', hr, hb⟩ h1 hk
    obtain rfl : a = a' := Option.some_injective _ (ha.symm.trans ha')
    have hk' : 4 * (‖x‖ + 1) ≤ k := (Nat.le_ceil _).trans (by exact_mod_cast hk)
    have hc : 2 * nrm a.1 ≤ k + 1 := by
      have : (2 * nrm a.1 : ℝ) ≤ k + 1 := by linarith
      exact_mod_cast this
    refine ⟨_, by rw [CSeq.exp, ha]; exact ite_eq_left (by exact_mod_cast hr.le), ?_⟩
    have h0 : (0 : ℝ) ≤ nrm a.1 := by exact_mod_cast nrm_nonneg _
    have h2 : (nrm a.1 : ℝ) ^ expN k a.1 / (expN k a.1).factorial * 2 ≤
        (2 * (‖x‖ + 1)) ^ k / k.factorial * 2 := by
      have h := pow_div_factorial_le (nrm_nonneg a.1) (k := k) (n := expN k a.1)
        (by linarith [nrm_nonneg a.1]) (Nat.le_add_right _ _)
      have h : (nrm a.1 : ℝ) ^ expN k a.1 / (expN k a.1).factorial ≤
          (nrm a.1 : ℝ) ^ k / k.factorial := by exact_mod_cast h
      refine (mul_le_mul_of_nonneg_right h zero_le_two).trans ?_
      gcongr
    have h3 : (nrm (expT a.1 (expN k a.1) 0) : ℝ) ≤ 2 * (Real.exp (2 * (‖x‖ + 1)) + 1) := by
      refine (nrm_le _).trans ?_
      have e1 := expT_err (le_expN k a.1)
      push_cast at e1
      have e2 := norm_le_norm_add_norm_sub (Complex.exp (toC a.1)) (toC (expT a.1 (expN k a.1) 0))
      rw [norm_sub_rev (Complex.exp _)] at e2
      have e3 : ‖Complex.exp (toC a.1)‖ ≤ Real.exp (2 * (‖x‖ + 1)) :=
        (Complex.norm_exp_le_exp_norm _).trans (Real.exp_le_exp.2 ((norm_le _).trans hb))
      linarith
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
  refine ⟨fun k c hc ↦ ?_, fun k ↦ (3 / 4) ^ (k + 1) * 4 + 4 * u k, ?_, ?_⟩
  · obtain ⟨a, ha, hc⟩ := Option.bind_eq_some_iff.1 hc
    split_ifs at hc with hs
    cases hc
    have hs' : (nrm a.1 : ℝ) ≤ 3 / 4 := by simpa using (Rat.cast_le (K := ℝ)).2 hs
    have hn := norm_le a.1
    have hv : ‖toC a.1‖ ≤ 3 / 4 := hn.trans hs'
    have h1 := log_lip (by linarith) hv (u := x)
    have h2 := Complex.norm_log_sub_logTaylor_le k (show ‖toC a.1‖ < 1 by linarith)
    have h3 : ‖toC a.1‖ ^ (k + 1) * (1 - ‖toC a.1‖)⁻¹ / (k + 1) ≤ nrm a.1 ^ (k + 1) * 4 := by
      have h4 : (1 - ‖toC a.1‖)⁻¹ ≤ 4 := by
        rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
      have h6 : 0 ≤ (1 - ‖toC a.1‖)⁻¹ := inv_nonneg.2 (by linarith)
      refine (div_le_self (by have : 0 ≤ 1 - ‖toC a.1‖ := by linarith
                              positivity) (by linarith [k.cast_nonneg (α := ℝ)])).trans ?_
      have h7 : (0 : ℝ) ≤ nrm a.1 := (norm_nonneg _).trans hn
      gcongr
    rw [toC_logT]
    have h5 := norm_add_le (Complex.logTaylor (k + 1) (toC a.1) - Complex.log (1 + toC a.1))
      (Complex.log (1 + toC a.1) - Complex.log (1 + x))
    rw [sub_add_sub_cancel, norm_sub_rev _ (Complex.log (1 + toC a.1))] at h5
    push_cast
    linarith [hx.1 k a ha]
  · simpa using (((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (3 / 4 : ℝ)) (by norm_num)
      (by norm_num)).comp (tendsto_add_atTop_nat 1)).mul_const 4).add (hu.const_mul 4)
  · filter_upwards [hu', hx.eventually (show (0 : ℝ) < 1 / 8 by norm_num)]
      with k ⟨a, ha, hr⟩ ⟨a', ha', hk, _⟩
    obtain rfl : a = a' := Option.some_injective _ (ha.symm.trans ha')
    have h1 := norm_le_norm_add_norm_sub x (toC a.1)
    rw [norm_sub_rev] at h1
    have h2 : (nrm a.1 : ℝ) ≤ 3 / 4 := by linarith [nrm_le a.1, hx.1 k a ha]
    have h3 : nrm a.1 ≤ 3 / 4 := (Rat.cast_le (K := ℝ)).1 (by push_cast; exact h2)
    have h0 : (0 : ℝ) ≤ nrm a.1 := by exact_mod_cast nrm_nonneg _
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
