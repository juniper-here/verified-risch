import AntiderivCheck.Expr
import AntiderivCheck.IntervalFun
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Rational bounds for expressions

`ival x₀ e` computes rational bounds for `e` at the rational point `x₀`, and fails unless every divisor and `log`
argument is bounded away from `0` and every root argument is positive there. `good_of_ival`: if it succeeds, `e` is good
at `x₀` and lies within the bounds. An expression without `x` has the same value everywhere (`eval_const_expr`).
-/

namespace AntiderivCheck

open Expr

set_option linter.unusedSectionVars false
variable [ParVal]

/-- Bounds for `sin u` when `u ∈ I`: the Taylor polynomial of degree 3 for `|u| ≤ 1`, else `[-1, 1]`. -/
def Iv.sinT (I : Iv) : Iv :=
  if -1 ≤ I.1 ∧ I.2 ≤ 1 then
    let e := Iv.mul (5 / 96, 5 / 96) (Iv.pow (0, max (-I.1) I.2) 4)
    Iv.add (Iv.add I (Iv.neg (Iv.mul (1 / 6, 1 / 6) (Iv.pow I 3)))) (-e.2, e.2)
  else (-1, 1)

/-- Bounds for `cos u`, in the same way. -/
def Iv.cosT (I : Iv) : Iv :=
  if -1 ≤ I.1 ∧ I.2 ≤ 1 then
    let e := Iv.mul (5 / 96, 5 / 96) (Iv.pow (0, max (-I.1) I.2) 4)
    Iv.add (Iv.add (1, 1) (Iv.neg (Iv.mul (1 / 2, 1 / 2) (Iv.pow I 2)))) (-e.2, e.2)
  else (-1, 1)

/-- Bounds for `sin (u + n π / 2)`, reduced to an angle around `0`. -/
def Iv.sinShift (I : Iv) (n : ℤ) : Iv :=
  let k : ℤ := ⌊(I.1 + I.2) / 314 * 100 + 1 / 2⌋
  let J := Iv.add I (Iv.neg (Iv.mul (k, k) (314159265358979323846 / 200000000000000000000, 314159265358979323847 / 200000000000000000000)))
  match (k + n) % 4 with
  | 0 => Iv.sinT J
  | 1 => Iv.cosT J
  | 2 => Iv.neg (Iv.sinT J)
  | _ => Iv.neg (Iv.cosT J)

/-- Bounds for `sin u` and `cos u` when `u ∈ I`. -/
def Iv.sinI (I : Iv) : Iv := Iv.sinShift I 0
def Iv.cosI (I : Iv) : Iv := Iv.sinShift I 1

/-- Bounds for `exp u` and `exp (-u)`. -/
def Iv.exp2 (I : Iv) : Option (Iv × Iv) := do
  let A ← Iv.expI I.1
  let B ← Iv.expI I.2
  let C ← Iv.expI (-I.2)
  let D ← Iv.expI (-I.1)
  pure ((A.1, B.2), (C.1, D.2))

theorem Iv.mem_exp2 {I : Iv} {u : ℝ} {J : Iv × Iv} (h : Iv.Mem I u) (hJ : Iv.exp2 I = some J) :
    Iv.Mem J.1 (Real.exp u) ∧ Iv.Mem J.2 (Real.exp (-u)) := by
  simp only [Iv.exp2, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hJ
  obtain ⟨A, hA, B, hB, C, hC, D, hD, rfl⟩ := hJ
  have hC := (Iv.mem_expI hC).1
  have hD := (Iv.mem_expI hD).2
  push_cast at hC hD
  exact ⟨⟨(Iv.mem_expI hA).1.trans (Real.exp_le_exp.2 h.1), (Real.exp_le_exp.2 h.2).trans (Iv.mem_expI hB).2⟩,
    ⟨hC.trans (Real.exp_le_exp.2 (neg_le_neg h.2)), (Real.exp_le_exp.2 (neg_le_neg h.1)).trans hD⟩⟩

/-- An upper bound for `arctan`. -/
def atanHi (t : ℚ) : ℚ := if 0 ≤ t then min t (1571 / 1000 - 1 / (1 + t)) else t / (1 - t)

theorem arctan_le_atanHi (t : ℚ) : Real.arctan t ≤ atanHi t := by
  have key : ∀ s : ℝ, 0 ≤ s → s / (1 + s) ≤ Real.arctan s := by
    intro s hs
    refine le_trans ?_ (Real.sin_le (Real.arctan_nonneg.2 hs))
    rw [Real.sin_arctan]
    have h3 : √(1 + s ^ 2) ≤ 1 + s := Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩
    exact div_le_div_of_nonneg_left hs (by positivity) h3
  have hpi := Real.pi_lt_d4
  unfold atanHi
  split_ifs with h
  · have h : (0 : ℝ) ≤ t := by exact_mod_cast h
    push_cast
    refine le_min (Real.arctan_le_self h) ?_
    rcases h.eq_or_lt with h | h
    · rw [← h]; norm_num
    · have h1 := key _ (inv_nonneg.2 h.le)
      rw [Real.arctan_inv_of_pos h] at h1
      have h2 : (t : ℝ)⁻¹ / (1 + (t : ℝ)⁻¹) = 1 / (1 + t) := by field_simp; ring
      linarith
  · have h : (t : ℝ) < 0 := by exact_mod_cast not_le.1 h
    have h1 := key (-t) (by linarith)
    rw [Real.arctan_neg] at h1
    push_cast
    have h2 : -(t : ℝ) / (1 + -t) = -(t / (1 - t)) := by rw [neg_div, sub_eq_add_neg]
    linarith

/-- An upper bound for `arcsin`. -/
def asinHi (t : ℚ) : ℚ := if t < -1 ∨ 1 < t then 1571 / 1000 else
  if 0 ≤ t then (if t < 1 then min (t / (1 - t ^ 2)) (571 / 1000 + t ^ 2) else 1571 / 1000) else t

theorem arcsin_le_asinHi (t : ℚ) : Real.arcsin t ≤ asinHi t := by
  have hpi := Real.pi_lt_d4
  unfold asinHi
  split_ifs with h h0 h6
  · push_cast; linarith [Real.arcsin_le_pi_div_two t]
  · push Not at h
    have h1 : (-1 : ℝ) ≤ t := by exact_mod_cast h.1
    have h2 : (t : ℝ) ≤ 1 := by exact_mod_cast h.2
    have h3 := Real.sin_le (Real.arccos_nonneg t)
    rw [Real.sin_arccos] at h3
    have h4 : 1 - (t : ℝ) ^ 2 ≤ √(1 - (t : ℝ) ^ 2) := Real.le_sqrt_of_sq_le (by
      have : (t : ℝ) ^ 2 ≤ 1 := by nlinarith
      nlinarith [sq_nonneg (t : ℝ)])
    have h5 : Real.arcsin t = Real.pi / 2 - Real.arccos t := Real.arcsin_eq_pi_div_two_sub_arccos _
    push_cast
    refine le_min ?_ (by linarith)
    have h7 : (0 : ℝ) ≤ t := by exact_mod_cast h0
    have h8 : (t : ℝ) < 1 := by exact_mod_cast h6
    have h9 : 0 < 1 - (t : ℝ) ^ 2 := by nlinarith
    rw [Real.arcsin_eq_arctan ⟨by linarith, h8⟩]
    refine (Real.arctan_le_self (by positivity)).trans ?_
    exact div_le_div_of_nonneg_left h7 h9 h4
  · push_cast; linarith [Real.arcsin_le_pi_div_two t]
  · push Not at h
    have h1 : (-1 : ℝ) ≤ t := by exact_mod_cast h.1
    have h2 : (t : ℝ) < 0 := by exact_mod_cast not_le.1 h0
    have h3 := Real.sin_le (Real.arcsin_nonneg.2 (by linarith : (0 : ℝ) ≤ -t))
    rw [Real.sin_arcsin (by linarith) (by linarith), Real.arcsin_neg] at h3
    linarith

/-- Bounds for a table function on an interval; `none` for the functions defined by integrals. -/
def Fn.iv : Fn → Iv → Option Iv
  | .sin, I => some (Iv.sinI I)
  | .cos, I => some (Iv.cosI I)
  | .cosh, I => do let (P, N) ← Iv.exp2 I; pure (Iv.mul (1 / 2, 1 / 2) (Iv.add P N))
  | .sinh, I => do let (P, N) ← Iv.exp2 I; pure (Iv.mul (1 / 2, 1 / 2) (Iv.add P (Iv.neg N)))
  | .arctan, I => some (-atanHi (-I.1), atanHi I.2)
  | .arcsin, I => some (-asinHi (-I.1), asinHi I.2)
  | .par i, _ => (parNear i).map fun c : ℤ => (((c : ℚ) - 1) / 10 ^ 6, ((c : ℚ) + 1) / 10 ^ 6)
  | _, _ => none

theorem Iv.mem_taylorErr {I : Iv} {u : ℝ} (h : Iv.Mem I u) (y : ℝ) (hy : |y| ≤ |u| ^ 4 * (5 / 96)) :
    Iv.Mem (-(Iv.mul (5 / 96, 5 / 96) (Iv.pow (0, max (-I.1) I.2) 4)).2,
      (Iv.mul (5 / 96, 5 / 96) (Iv.pow (0, max (-I.1) I.2) 4)).2) y := by
  have hu : Iv.Mem (0, max (-I.1) I.2) |u| := by
    refine ⟨by simp, ?_⟩
    push_cast
    rcases abs_cases u with ⟨h1, _⟩ | ⟨h1, _⟩ <;> rw [h1]
    · exact h.2.trans (le_max_right _ _)
    · exact (neg_le_neg h.1).trans (le_max_left _ _)
  have h5 : Iv.Mem ((5 / 96, 5 / 96) : Iv) ((5 : ℝ) / 96) := by constructor <;> norm_num
  have := (Iv.mem_mul h5 (Iv.mem_pow hu 4)).2
  rw [abs_le] at hy
  constructor <;> push_cast at * <;> linarith [hy.1, hy.2]

theorem Iv.mem_sinT {I : Iv} {u : ℝ} (h : Iv.Mem I u) : Iv.Mem (Iv.sinT I) (Real.sin u) := by
  unfold Iv.sinT
  split_ifs with hI
  · have hu : |u| ≤ 1 := abs_le.2 ⟨le_trans (by exact_mod_cast hI.1) h.1, h.2.trans (by exact_mod_cast hI.2)⟩
    have h6 : Iv.Mem ((1 / 6, 1 / 6) : Iv) ((1 : ℝ) / 6) := by constructor <;> norm_num
    have := Iv.mem_add (Iv.mem_add h (Iv.mem_neg (Iv.mem_mul h6 (Iv.mem_pow h 3))))
      (Iv.mem_taylorErr h _ ((Real.sin_bound hu).trans (by
        have h4 : 0 ≤ |u| ^ 4 := by positivity
        nlinarith [mul_le_mul_of_nonneg_left hu h4, pow_succ |u| 4])))
    convert this using 1; ring
  · exact ⟨by simpa using Real.neg_one_le_sin u, by simpa using Real.sin_le_one u⟩

theorem Iv.mem_cosT {I : Iv} {u : ℝ} (h : Iv.Mem I u) : Iv.Mem (Iv.cosT I) (Real.cos u) := by
  unfold Iv.cosT
  split_ifs with hI
  · have hu : |u| ≤ 1 := abs_le.2 ⟨le_trans (by exact_mod_cast hI.1) h.1, h.2.trans (by exact_mod_cast hI.2)⟩
    have h2 : Iv.Mem ((1 / 2, 1 / 2) : Iv) ((1 : ℝ) / 2) := by constructor <;> norm_num
    have h1 : Iv.Mem ((1, 1) : Iv) (1 : ℝ) := by constructor <;> norm_num
    have := Iv.mem_add (Iv.mem_add h1 (Iv.mem_neg (Iv.mem_mul h2 (Iv.mem_pow h 2))))
      (Iv.mem_taylorErr h _ (Real.cos_bound hu))
    convert this using 1; ring
  · exact ⟨by simpa using Real.neg_one_le_cos u, by simpa using Real.cos_le_one u⟩

theorem Iv.mem_sinShift {I : Iv} {u : ℝ} (h : Iv.Mem I u) (n : ℤ) :
    Iv.Mem (Iv.sinShift I n) (Real.sin (u + n * (Real.pi / 2))) := by
  unfold Iv.sinShift
  generalize ⌊(I.1 + I.2) / 314 * 100 + 1 / 2⌋ = k
  dsimp only
  have hpi : Iv.Mem ((314159265358979323846 / 200000000000000000000, 314159265358979323847 / 200000000000000000000) : Iv)
      (Real.pi / 2) := by
    have h1 := Real.pi_gt_d20
    have h2 := Real.pi_lt_d20
    constructor <;> push_cast <;> linarith
  have hk : Iv.Mem (((k : ℚ), (k : ℚ)) : Iv) (k : ℝ) := by constructor <;> push_cast <;> rfl
  have hJ := Iv.mem_add h (Iv.mem_neg (Iv.mem_mul hk hpi))
  set v : ℝ := u + -((k : ℝ) * (Real.pi / 2)) with hv
  have e : ∀ r : ℤ, (k + n) % 4 = r → Real.sin (u + n * (Real.pi / 2)) = Real.sin (v + r * (Real.pi / 2)) := by
    intro r hr
    have h1 : k + n = r + 4 * ((k + n) / 4) := by omega
    have h2 : ((k : ℝ) + n) = r + 4 * (((k + n) / 4 : ℤ) : ℝ) := by exact_mod_cast h1
    rw [← Real.sin_add_int_mul_two_pi (v + r * (Real.pi / 2)) ((k + n) / 4)]
    congr 1
    rw [hv]; linear_combination (Real.pi / 2) * h2
  have hr : (k + n) % 4 = 0 ∨ (k + n) % 4 = 1 ∨ (k + n) % 4 = 2 ∨ (k + n) % 4 = 3 := by omega
  rcases hr with hr | hr | hr | hr <;> rw [e _ hr] <;> simp only [hr]
  · simpa using Iv.mem_sinT hJ
  · simpa [Real.sin_add_pi_div_two] using Iv.mem_cosT hJ
  · rw [show v + ((2 : ℤ) : ℝ) * (Real.pi / 2) = v + Real.pi by push_cast; ring, Real.sin_add_pi]
    exact Iv.mem_neg (Iv.mem_sinT hJ)
  · rw [show v + ((3 : ℤ) : ℝ) * (Real.pi / 2) = v + Real.pi / 2 + Real.pi by push_cast; ring, Real.sin_add_pi,
      Real.sin_add_pi_div_two]
    exact Iv.mem_neg (Iv.mem_cosT hJ)

theorem Iv.mem_sinI {I : Iv} {u : ℝ} (h : Iv.Mem I u) : Iv.Mem (Iv.sinI I) (Real.sin u) := by
  have := Iv.mem_sinShift h 0
  rwa [show u + ((0 : ℤ) : ℝ) * (Real.pi / 2) = u by push_cast; ring] at this

theorem Iv.mem_cosI {I : Iv} {u : ℝ} (h : Iv.Mem I u) : Iv.Mem (Iv.cosI I) (Real.cos u) := by
  have := Iv.mem_sinShift h 1
  rwa [show u + ((1 : ℤ) : ℝ) * (Real.pi / 2) = u + Real.pi / 2 by push_cast; ring, Real.sin_add_pi_div_two] at this

theorem Fn.mem_iv {f : Fn} {I J : Iv} {u : ℝ} (h : Iv.Mem I u) (hJ : f.iv I = some J) : Iv.Mem J (f.val u) := by
  have h2 : Iv.Mem ((1 / 2, 1 / 2) : Iv) ((1 : ℝ) / 2) := by constructor <;> norm_num
  cases f <;> simp only [Fn.iv, reduceCtorEq, Option.some.injEq, Option.bind_eq_bind, Option.bind_eq_some_iff,
    Option.pure_def] at hJ
  case sin => subst hJ; exact Iv.mem_sinI h
  case cos => subst hJ; exact Iv.mem_cosI h
  case cosh =>
    obtain ⟨⟨P, N⟩, hE, hJ⟩ := hJ
    subst hJ
    obtain ⟨h3, h4⟩ := Iv.mem_exp2 h hE
    convert Iv.mem_mul h2 (Iv.mem_add h3 h4) using 1
    simp only [Fn.val, Real.cosh_eq]; ring
  case sinh =>
    obtain ⟨⟨P, N⟩, hE, hJ⟩ := hJ
    subst hJ
    obtain ⟨h3, h4⟩ := Iv.mem_exp2 h hE
    convert Iv.mem_mul h2 (Iv.mem_add h3 (Iv.mem_neg h4)) using 1
    simp only [Fn.val, Real.sinh_eq]; ring
  case arctan =>
    subst hJ
    have h3 := arctan_le_atanHi (-I.1)
    have h4 := arctan_le_atanHi I.2
    have h5 := Real.arctan_strictMono.monotone h.1
    have h6 := Real.arctan_strictMono.monotone h.2
    push_cast at h3
    rw [Real.arctan_neg] at h3
    constructor <;> simp only [Fn.val] <;> push_cast <;> linarith
  case arcsin =>
    subst hJ
    have h3 := arcsin_le_asinHi (-I.1)
    have h4 := arcsin_le_asinHi I.2
    have h5 := Real.monotone_arcsin h.1
    have h6 := Real.monotone_arcsin h.2
    push_cast at h3
    rw [Real.arcsin_neg] at h3
    constructor <;> simp only [Fn.val] <;> push_cast <;> linarith
  case par i =>
    obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.1 hJ
    have := ParVal.near i c hc
    constructor <;> simp only [Fn.val] <;> push_cast
    · exact this.1
    · exact this.2

/-- The domain condition of a table function on an interval. -/
def domI : Fn → Iv → Bool
  | .arcsin, I => -1 < I.1 && I.2 < 1
  | .artanh, I => (-1 < I.1 && I.2 < 1) || 1 < I.1 || I.2 < -1
  | _, _ => true

theorem dom_of_domI {f : Fn} {I : Iv} {u : ℝ} (h : Iv.Mem I u) (hd : domI f I = true) : f.Dom u := by
  cases f <;> simp only [domI, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hd
  case artanh =>
    show u ^ 2 ≠ 1
    rcases hd with (⟨h1, h2⟩ | h1) | h1
    · have h1 : (-1 : ℝ) < I.1 := by exact_mod_cast h1
      have h2 : (I.2 : ℝ) < 1 := by exact_mod_cast h2
      nlinarith [h.1, h.2]
    · have h1 : (1 : ℝ) < I.1 := by exact_mod_cast h1
      nlinarith [h.1]
    · have h1 : (I.2 : ℝ) < -1 := by exact_mod_cast h1
      nlinarith [h.2]
  case arcsin =>
    have h1 : (-1 : ℝ) < I.1 := by exact_mod_cast hd.1
    have h2 : (I.2 : ℝ) < 1 := by exact_mod_cast hd.2
    have h3 := h1.trans_le h.1
    have h4 := h.2.trans_lt h2
    show 0 < 1 - u ^ 2
    nlinarith
  all_goals trivial

/-- Rational bounds for `e` at `x₀`, certifying that `e` is good there. -/
def ival (x₀ : ℚ) : Expr → Option Iv
  | const c => some (c, c)
  | var => some (x₀, x₀)
  | add a b => do let I ← ival x₀ a; let J ← ival x₀ b; pure (Iv.add I J)
  | mul a b => do let I ← ival x₀ a; let J ← ival x₀ b; pure (Iv.mul I J)
  | neg a => (ival x₀ a).map Iv.neg
  | div a b => do let I ← ival x₀ a; let J ← ival x₀ b; let K ← Iv.inv J; pure (Iv.mul I K)
  | pow a n => (ival x₀ a).map (Iv.pow · n)
  | exp a => do
    let I ← ival x₀ a; let L ← Iv.expI I.1; let H ← Iv.expI I.2; pure (L.1, H.2)
  | log a => do
    let I ← ival x₀ a
    if 0 < I.1 then pure (Iv.logLo I.1, Iv.logHi I.2)
    else if I.2 < 0 then pure (Iv.logLo (-I.2), Iv.logHi (-I.1)) else none
  | root a q => do
    let I ← ival x₀ a
    if 0 < I.1 ∧ 0 < q then do let H ← Iv.rootHi I.2 q; pure (Iv.rootLo I.1 q, H) else none
  | .pi => some (314 / 100, 315 / 100)
  | fn f a => do let I ← ival x₀ a; if domI f I then f.iv I else none

theorem good_of_ival {x₀ : ℚ} (e : Expr) {I : Iv} (h : ival x₀ e = some I) :
    Good e x₀ ∧ Iv.Mem I (eval e x₀) := by
  induction e generalizing I with
  | const c => cases h; exact ⟨trivial, le_refl _, le_refl _⟩
  | var => cases h; exact ⟨trivial, le_refl _, le_refl _⟩
  | add a b iha ihb =>
    simp only [ival, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨I1, h1, I2, h2, rfl⟩ := h
    obtain ⟨g1, m1⟩ := iha h1; obtain ⟨g2, m2⟩ := ihb h2
    exact ⟨⟨g1, g2⟩, Iv.mem_add m1 m2⟩
  | mul a b iha ihb =>
    simp only [ival, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨I1, h1, I2, h2, rfl⟩ := h
    obtain ⟨g1, m1⟩ := iha h1; obtain ⟨g2, m2⟩ := ihb h2
    exact ⟨⟨g1, g2⟩, Iv.mem_mul m1 m2⟩
  | neg a iha =>
    simp only [ival, Option.map_eq_some_iff] at h
    obtain ⟨I1, h1, rfl⟩ := h
    obtain ⟨g1, m1⟩ := iha h1
    exact ⟨g1, Iv.mem_neg m1⟩
  | div a b iha ihb =>
    simp only [ival, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨I1, h1, I2, h2, K, hK, rfl⟩ := h
    obtain ⟨g1, m1⟩ := iha h1; obtain ⟨g2, m2⟩ := ihb h2
    obtain ⟨hne, mK⟩ := Iv.mem_inv m2 hK
    exact ⟨⟨g1, g2, hne⟩, by simpa [eval, div_eq_mul_inv] using Iv.mem_mul m1 mK⟩
  | pow a n iha =>
    simp only [ival, Option.map_eq_some_iff] at h
    obtain ⟨I1, h1, rfl⟩ := h
    obtain ⟨g1, m1⟩ := iha h1
    exact ⟨g1, Iv.mem_pow m1 n⟩
  | exp a iha =>
    simp only [ival, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨I1, h1, L, hL, H, hH, rfl⟩ := h
    obtain ⟨g1, m1⟩ := iha h1
    refine ⟨g1, ?_, ?_⟩
    · exact (Iv.mem_expI hL).1.trans (Real.exp_le_exp.mpr m1.1)
    · exact (Real.exp_le_exp.mpr m1.2).trans (Iv.mem_expI hH).2
  | log a iha =>
    simp only [ival, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨I1, h1, h⟩ := h
    obtain ⟨g1, m1, m2⟩ := iha h1
    split_ifs at h with hp hn
    · cases h
      have hp' : (0 : ℝ) < I1.1 := by exact_mod_cast hp
      have hv : 0 < eval a x₀ := hp'.trans_le m1
      refine ⟨⟨g1, hv.ne'⟩, ?_, ?_⟩
      · exact (Iv.logLo_le hp).trans (Real.log_le_log hp' m1)
      · exact (Real.log_le_log hv m2).trans (Iv.le_logHi (hp.trans_le (by exact_mod_cast
          (show (I1.1 : ℝ) ≤ I1.2 from m1.trans m2))))
    · cases h
      have hn' : (I1.2 : ℝ) < 0 := by exact_mod_cast hn
      have hv : eval a x₀ < 0 := m2.trans_lt hn'
      have hpos : (0 : ℚ) < -I1.2 := by linarith
      have hpos2 : (0 : ℚ) < -I1.1 := by
        have : (I1.1 : ℝ) < 0 := m1.trans_lt hv
        have : I1.1 < 0 := by exact_mod_cast this
        linarith
      refine ⟨⟨g1, hv.ne⟩, ?_, ?_⟩
      · simp only [eval]
        rw [← Real.log_neg_eq_log]
        refine (Iv.logLo_le hpos).trans (Real.log_le_log (by exact_mod_cast hpos) ?_)
        push_cast; linarith
      · simp only [eval]
        rw [← Real.log_neg_eq_log]
        refine (Real.log_le_log (by linarith) ?_).trans (Iv.le_logHi hpos2)
        push_cast; linarith
  | root a q iha =>
    simp only [ival, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨I1, h1, h⟩ := h
    obtain ⟨g1, m1, m2⟩ := iha h1
    split_ifs at h with hc
    simp only [Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨H, hH, rfl⟩ := h
    obtain ⟨hp, hq⟩ := hc
    have hp' : (0 : ℝ) < I1.1 := by exact_mod_cast hp
    have hv : 0 < eval a x₀ := hp'.trans_le m1
    have hb : (0 : ℚ) < I1.2 := by exact_mod_cast hp'.trans_le (m1.trans m2)
    refine ⟨⟨g1, hv, hq⟩, ?_, ?_⟩
    · exact (Iv.rootLo_le hp hq).trans (Real.rpow_le_rpow hp'.le m1 (by positivity))
    · exact (Real.rpow_le_rpow hv.le m2 (by positivity)).trans (Iv.le_rootHi hb hq hH)
  | pi =>
    cases h
    refine ⟨trivial, ?_, ?_⟩ <;> simp only [eval] <;> push_cast <;> linarith [Real.pi_gt_d2, Real.pi_lt_d2]
  | fn f a iha =>
    simp only [ival, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨I1, h1, h⟩ := h
    obtain ⟨g1, m1⟩ := iha h1
    split_ifs at h with hd
    exact ⟨⟨g1, dom_of_domI m1 hd⟩, Fn.mem_iv m1 h⟩

/-- Does `x` occur? -/
def Expr.hasVar : Expr → Bool
  | .var => true
  | .const _ | .pi => false
  | .add a b | .mul a b | .div a b => a.hasVar || b.hasVar
  | .neg a | .pow a _ | .root a _ | .log a | .exp a | .fn _ a => a.hasVar

/-- The parameters in an expression, in order. -/
def Expr.pars : Expr → List ℕ
  | .const _ | .var | .pi => []
  | .add a b | .mul a b | .div a b => pars a ++ pars b
  | .neg a | .pow a _ | .root a _ | .log a | .exp a => pars a
  | .fn (.par i) _ => [i]
  | .fn _ a => pars a

theorem eval_const_expr {e : Expr} (h : e.hasVar = false) (x y : ℝ) : eval e x = eval e y ∧ (Good e x ↔ Good e y) := by
  induction e with
  | var => simp [Expr.hasVar] at h
  | const _ | pi => simp [eval, Good]
  | add a b iha ihb | mul a b iha ihb | div a b iha ihb =>
    simp only [Expr.hasVar, Bool.or_eq_false_iff] at h
    simp only [eval, Good, (iha h.1).1, (ihb h.2).1, (iha h.1).2, (ihb h.2).2, true_and]
  | neg a iha | pow a _ iha | root a _ iha | log a iha | exp a iha | fn _ a iha =>
    simp only [Expr.hasVar] at h
    simp only [eval, Good, (iha h).1, (iha h).2, true_and]

/-- A test for constant expressions: good and positive. -/
def constPos (e : Expr) : Bool := !e.hasVar && (ival 0 e).any fun I => 0 < I.1

theorem constPos_sound {e : Expr} (h : constPos e = true) (x : ℝ) : Good e x ∧ 0 < eval e x := by
  simp only [constPos, Bool.and_eq_true, Bool.not_eq_true', Option.any_eq_true, decide_eq_true_eq] at h
  obtain ⟨h1, I, hI, h0⟩ := h
  obtain ⟨g1, m1⟩ := good_of_ival e hI
  obtain ⟨e1, e2⟩ := eval_const_expr h1 x ((0 : ℚ) : ℝ)
  exact ⟨e2.2 g1, by rw [e1]; exact lt_of_lt_of_le (by exact_mod_cast h0) m1.1⟩

end AntiderivCheck
