import AntiderivCheck.Special

/-!
# Arctangents of `tan (x / 2)` without jumps

For `p s - q r > 0` the angle of the vector `(p c + q σ, r c + s σ)`, with `c = cos (x / 2)` and `σ = sin (x / 2)`, is a continuous function of
`x`, but `arctan ((r c + s σ) / (p c + q σ))` jumps where `p c + q σ = 0`. The angle is `x / 2`, a constant, and an arctangent whose denominator
is positive at every real `x`.

For `a + b cos x + c sin x` with `a ^ 2 < b ^ 2 + c ^ 2` the same step gives one `artanh` whose argument has no pole and is `±1` only where the integrand has one.
-/

namespace AntiderivCheck.TanHalf

/-- The constant term of the denominator. -/
def N (p q r s : ℝ) : ℝ := p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 + 2 * (p * s - q * r)
/-- The coefficient of `cos x`. -/
def C (p q r s : ℝ) : ℝ := p ^ 2 + r ^ 2 - q ^ 2 - s ^ 2
/-- The coefficient of `sin x`. -/
def S (p q r s : ℝ) : ℝ := 2 * (p * q + r * s)

/-- The common derivative. -/
noncomputable def slope (p q r s x : ℝ) : ℝ :=
  (p * s - q * r) / 2 / ((p * Real.cos (x / 2) + q * Real.sin (x / 2)) ^ 2 + (r * Real.cos (x / 2) + s * Real.sin (x / 2)) ^ 2)

variable {p q r s : ℝ}

/-- The denominator has no real zero. -/
theorem den_pos (h : 0 < p * s - q * r) (x : ℝ) : 0 < N p q r s + C p q r s * Real.cos x + S p q r s * Real.sin x := by
  have h1 := Real.sin_sq_add_cos_sq x
  have hN : 0 < N p q r s := by unfold N; nlinarith [sq_nonneg (p + s), sq_nonneg (r - q), sq_nonneg (p - s), sq_nonneg (r + q)]
  have h2 : C p q r s ^ 2 + S p q r s ^ 2 = N p q r s ^ 2 - 4 * (p * s - q * r) * N p q r s := by unfold N C S; ring
  have h3 : (C p q r s * Real.cos x + S p q r s * Real.sin x) ^ 2 ≤ C p q r s ^ 2 + S p q r s ^ 2 := by
    nlinarith [sq_nonneg (C p q r s * Real.sin x - S p q r s * Real.cos x)]
  have h4 := abs_lt_of_sq_lt_sq (h3.trans_lt (by rw [h2]; nlinarith [mul_pos h hN] : _ < N p q r s ^ 2)) hN.le
  linarith [(abs_lt.1 h4).1]

theorem vec_ne (h : 0 < p * s - q * r) (x : ℝ) :
    (p * Real.cos (x / 2) + q * Real.sin (x / 2)) ^ 2 + (r * Real.cos (x / 2) + s * Real.sin (x / 2)) ^ 2 ≠ 0 := by
  have e1 := Real.sin_sq_add_cos_sq (x / 2)
  generalize Real.cos (x / 2) = c at *
  generalize Real.sin (x / 2) = σ at *
  intro h0
  have h1 : p * c + q * σ = 0 := by nlinarith [sq_nonneg (p * c + q * σ), sq_nonneg (r * c + s * σ)]
  have h2 : r * c + s * σ = 0 := by nlinarith [sq_nonneg (p * c + q * σ), sq_nonneg (r * c + s * σ)]
  have h3 : (p * s - q * r) * c = 0 := by linear_combination s * h1 - q * h2
  have h4 : (p * s - q * r) * σ = 0 := by linear_combination p * h2 - r * h1
  have h5 := (mul_eq_zero.1 h3).resolve_left h.ne'
  have h6 := (mul_eq_zero.1 h4).resolve_left h.ne'
  rw [h5, h6] at e1; norm_num at e1

/-- The form without jumps, at every real `x`. -/
theorem hasDerivAt_continuous (h : 0 < p * s - q * r) (x : ℝ) :
    HasDerivAt (fun y => y / 2 + Real.arctan ((S p q r s * Real.cos y - C p q r s * Real.sin y) /
      (N p q r s + C p q r s * Real.cos y + S p q r s * Real.sin y))) (slope p q r s x) x := by
  have hd := den_pos h x
  have hc := Real.hasDerivAt_cos x
  have hs := Real.hasDerivAt_sin x
  have h1 := ((hasDerivAt_id x).div_const 2).add (((hc.const_mul (S p q r s)).sub (hs.const_mul (C p q r s))).div
    (((hc.const_mul (C p q r s)).const_add (N p q r s)).add (hs.const_mul (S p q r s))) hd.ne').arctan
  refine h1.congr_deriv ?_
  have hN : 0 < N p q r s := by unfold N; nlinarith [sq_nonneg (p + s), sq_nonneg (r - q), sq_nonneg (p - s), sq_nonneg (r + q)]
  have hv := vec_ne h x
  have ec : Real.cos x = Real.cos (x / 2) ^ 2 - Real.sin (x / 2) ^ 2 := by rw [← Real.cos_two_mul']; ring_nf
  have es : Real.sin x = 2 * Real.sin (x / 2) * Real.cos (x / 2) := by rw [← Real.sin_two_mul]; ring_nf
  have e1 := Real.sin_sq_add_cos_sq (x / 2)
  have e2 := Real.sin_sq_add_cos_sq x
  -- the denominator, and the sum of the two squares
  have h2 : N p q r s + C p q r s * Real.cos x + S p q r s * Real.sin x =
      2 * ((p * Real.cos (x / 2) + q * Real.sin (x / 2)) ^ 2 + (r * Real.cos (x / 2) + s * Real.sin (x / 2)) ^ 2) + 2 * (p * s - q * r) := by
    rw [ec, es]; unfold N C S; linear_combination (-(p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2)) * e1
  have h3 : (N p q r s + C p q r s * Real.cos x + S p q r s * Real.sin x) ^ 2 + (S p q r s * Real.cos x - C p q r s * Real.sin x) ^ 2 =
      4 * N p q r s * ((p * Real.cos (x / 2) + q * Real.sin (x / 2)) ^ 2 + (r * Real.cos (x / 2) + s * Real.sin (x / 2)) ^ 2) := by
    have h4 : C p q r s ^ 2 + S p q r s ^ 2 = N p q r s ^ 2 - 4 * (p * s - q * r) * N p q r s := by unfold N C S; ring
    linear_combination (C p q r s ^ 2 + S p q r s ^ 2) * e2 + h4 + 2 * N p q r s * h2
  simp only [Pi.add_apply, Pi.sub_apply, Pi.div_apply] at hd ⊢
  unfold slope
  generalize (p * Real.cos (x / 2) + q * Real.sin (x / 2)) ^ 2 + (r * Real.cos (x / 2) + s * Real.sin (x / 2)) ^ 2 = V at *
  have h5 : S p q r s * -Real.sin x - C p q r s * Real.cos x = N p q r s - (N p q r s + C p q r s * Real.cos x + S p q r s * Real.sin x) := by ring
  have h6 : C p q r s * -Real.sin x + S p q r s * Real.cos x = S p q r s * Real.cos x - C p q r s * Real.sin x := by ring
  rw [h5, h6]
  generalize N p q r s + C p q r s * Real.cos x + S p q r s * Real.sin x = d at *
  generalize S p q r s * Real.cos x - C p q r s * Real.sin x = n at *
  have h7 : 1 + (n / d) ^ 2 = 4 * N p q r s * V / d ^ 2 := by rw [← h3]; field_simp
  rw [h7]
  have hN' := hN.ne'
  field_simp
  linear_combination 2 * N p q r s * h2 - 2 * h3

/-- The form with jumps has the same derivative wherever it is defined. -/
theorem hasDerivAt_quotient (h : 0 < p * s - q * r) {x : ℝ} (hx : p * Real.cos (x / 2) + q * Real.sin (x / 2) ≠ 0) :
    HasDerivAt (fun y => Real.arctan ((r * Real.cos (y / 2) + s * Real.sin (y / 2)) / (p * Real.cos (y / 2) + q * Real.sin (y / 2))))
      (slope p q r s x) x := by
  have hc := (Real.hasDerivAt_cos (x / 2)).comp x ((hasDerivAt_id x).div_const 2)
  have hs := (Real.hasDerivAt_sin (x / 2)).comp x ((hasDerivAt_id x).div_const 2)
  have h1 := (((hc.const_mul r).add (hs.const_mul s)).div ((hc.const_mul p).add (hs.const_mul q)) hx).arctan
  refine h1.congr_deriv ?_
  have hv := vec_ne h x
  have e1 := Real.sin_sq_add_cos_sq (x / 2)
  simp only [id, Pi.add_apply, Pi.div_apply, Function.comp] at hx ⊢
  unfold slope
  generalize Real.cos (x / 2) = c at *
  generalize Real.sin (x / 2) = σ at *
  have h2 : 1 + ((r * c + s * σ) / (p * c + q * σ)) ^ 2 = ((p * c + q * σ) ^ 2 + (r * c + s * σ) ^ 2) / (p * c + q * σ) ^ 2 := by
    rw [div_pow, eq_div_iff (pow_ne_zero 2 hx), add_mul, div_mul_cancel₀ _ (pow_ne_zero 2 hx), one_mul]
  rw [h2]
  field_simp
  linear_combination (p * s - q * r) * e1

/-! ### `artanh` -/

section artanh

variable [ParVal] {a b c D x : ℝ}

/-- The denominator of the argument of `artanh` has no real zero. -/
theorem den_pos_artanh (hD : D ^ 2 = b ^ 2 + c ^ 2 - a ^ 2) (h0 : D ≠ 0) (x : ℝ) :
    0 < b ^ 2 + c ^ 2 + a * (b * Real.cos x + c * Real.sin x) := by
  have h1 := Real.sin_sq_add_cos_sq x
  have h2 : 0 < D ^ 2 := by positivity
  have hR : 0 < b ^ 2 + c ^ 2 := by nlinarith [sq_nonneg a]
  have h3 : (b * Real.cos x + c * Real.sin x) ^ 2 ≤ b ^ 2 + c ^ 2 := by nlinarith [sq_nonneg (b * Real.sin x - c * Real.cos x)]
  have h4 : (a * (b * Real.cos x + c * Real.sin x)) ^ 2 < (b ^ 2 + c ^ 2) ^ 2 := by
    rw [mul_pow]
    nlinarith [mul_le_mul_of_nonneg_left h3 (sq_nonneg a), mul_pos h2 hR]
  linarith [(abs_lt.1 (abs_lt_of_sq_lt_sq h4 hR.le)).1]

/-- The argument. -/
noncomputable def arg (a b c D x : ℝ) : ℝ := D * (b * Real.sin x - c * Real.cos x) / (b ^ 2 + c ^ 2 + a * (b * Real.cos x + c * Real.sin x))

theorem one_sub_arg_sq (hD : D ^ 2 = b ^ 2 + c ^ 2 - a ^ 2) (h0 : D ≠ 0) (x : ℝ) :
    1 - arg a b c D x ^ 2 = (b ^ 2 + c ^ 2) * (a + b * Real.cos x + c * Real.sin x) ^ 2 / (b ^ 2 + c ^ 2 + a * (b * Real.cos x + c * Real.sin x)) ^ 2 := by
  have hd := (den_pos_artanh hD h0 x).ne'
  have h1 := Real.sin_sq_add_cos_sq x
  rw [arg, div_pow, eq_div_iff (pow_ne_zero 2 hd), sub_mul, div_mul_cancel₀ _ (pow_ne_zero 2 hd), mul_pow, hD]
  linear_combination (-(b ^ 2 + c ^ 2) * (b ^ 2 + c ^ 2 - a ^ 2)) * h1

/-- The argument lies in `[-1, 1]`, and it is `±1` only at the poles of `1 / (a + b cos x + c sin x)`. -/
theorem arg_sq (hD : D ^ 2 = b ^ 2 + c ^ 2 - a ^ 2) (h0 : D ≠ 0) (x : ℝ) :
    arg a b c D x ^ 2 ≤ 1 ∧ (arg a b c D x ^ 2 = 1 ↔ a + b * Real.cos x + c * Real.sin x = 0) := by
  have h := one_sub_arg_sq hD h0 x
  have hd := (den_pos_artanh hD h0 x).ne'
  have hR : b ^ 2 + c ^ 2 ≠ 0 := by have : 0 < D ^ 2 := by positivity
                                    nlinarith [sq_nonneg a]
  refine ⟨by have : 0 ≤ 1 - arg a b c D x ^ 2 := by rw [h]; positivity
             linarith, fun e => ?_, fun e => ?_⟩
  · rw [e, sub_self, eq_comm, div_eq_zero_iff] at h
    simpa [hR, hd] using h
  · rw [e] at h; simp at h; linarith

/-- **The form with one `artanh`, wherever the integrand is defined.** -/
theorem hasDerivAt_artanh (hD : D ^ 2 = b ^ 2 + c ^ 2 - a ^ 2) (h0 : D ≠ 0) (hx : a + b * Real.cos x + c * Real.sin x ≠ 0) :
    HasDerivAt (fun y => Fn.artanh.val (arg a b c D y) / D) (1 / (a + b * Real.cos x + c * Real.sin x)) x := by
  have hd := (den_pos_artanh hD h0 x).ne'
  have hs := Real.hasDerivAt_sin x
  have hc := Real.hasDerivAt_cos x
  have h1 : HasDerivAt (arg a b c D) _ x := (((hs.const_mul b).sub (hc.const_mul c)).const_mul D).div
    ((((hc.const_mul b).add (hs.const_mul c)).const_mul a).const_add (b ^ 2 + c ^ 2)) hd
  have h2 := ((Fn.hasDerivAt .artanh (u := arg a b c D x) (mt (arg_sq hD h0 x).2.1 hx)).comp x h1).div_const D
  refine h2.congr_deriv ?_
  have hR : b ^ 2 + c ^ 2 ≠ 0 := by have : 0 < D ^ 2 := by positivity
                                    nlinarith [sq_nonneg a]
  have e := Real.sin_sq_add_cos_sq x
  simp only [Fn.der, one_sub_arg_sq hD h0 x, Pi.sub_apply]
  field_simp
  linear_combination (a * (b ^ 2 + c ^ 2)) * e

end artanh

end AntiderivCheck.TanHalf
