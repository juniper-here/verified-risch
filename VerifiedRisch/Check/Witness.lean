import VerifiedRisch.Check.IntervalFun
import VerifiedRisch.Check.Main

/-!
# A witness point: the domain is not empty

`ival x₀ e` computes rational bounds for `e` at the rational point `x₀`, and fails unless every
divisor and `log` argument is bounded away from `0` and every root argument is positive there.
`good_of_ival`: if it succeeds, `e` is good at `x₀`. `eventually_good`: a good point has a
neighbourhood of good points. Together with `hasDerivAt_of_check` this gives
`hasDerivAt_near`: `F′ = f` on a whole neighbourhood of `x₀`, so the theorem is never vacuous.
-/

namespace VerifiedRisch.Check

open Expr Filter Topology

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

/-- Goodness is an open condition. -/
theorem eventually_good (e : Expr) {x : ℝ} (h : Good e x) : ∀ᶠ y in 𝓝 x, Good e y := by
  induction e with
  | const c => exact Eventually.of_forall fun _ => trivial
  | var => exact Eventually.of_forall fun _ => trivial
  | add a b iha ihb | mul a b iha ihb => exact (iha h.1).and (ihb h.2)
  | neg a iha | pow a _ iha | exp a iha => exact iha h
  | div a b iha ihb =>
    have hc := (hasDerivAt_D b x h.2.1).continuousAt
    exact ((iha h.1).and (ihb h.2.1)).and (hc.eventually_ne h.2.2) |>.mono
      fun y hy => ⟨hy.1.1, hy.1.2, hy.2⟩
  | log a iha =>
    have hc := (hasDerivAt_D a x h.1).continuousAt
    exact (iha h.1).and (hc.eventually_ne h.2)
  | root a q iha =>
    have hc := (hasDerivAt_D a x h.1).continuousAt
    exact ((iha h.1).and (hc.eventually (lt_mem_nhds h.2.1))).mono
      fun y hy => ⟨hy.1, hy.2, h.2.2⟩

/-- The witness test. -/
def witness (F f : Expr) (x₀ : ℚ) : Bool := (ival x₀ F).isSome && (ival x₀ f).isSome

/-- **Non-vacuous form.** If `check F f` and the witness test at `x₀` succeed, then `F′ = f`
at every point of a neighbourhood of `x₀` (and, by `hasDerivAt_of_check`, wherever `F` and `f`
are good). -/
theorem hasDerivAt_near {F f : Expr} {fuel : ℕ} (h : check F f fuel = true) {x₀ : ℚ}
    (hw : witness F f x₀ = true) :
    ∀ᶠ y in 𝓝 (x₀ : ℝ), HasDerivAt (fun z => eval F z) (eval f y) y := by
  simp only [witness, Bool.and_eq_true, Option.isSome_iff_exists] at hw
  obtain ⟨⟨I, hI⟩, ⟨J, hJ⟩⟩ := hw
  have gF := (good_of_ival F hI).1
  have gf := (good_of_ival f hJ).1
  exact ((eventually_good F gF).and (eventually_good f gf)).mono
    fun y hy => hasDerivAt_of_check h hy.1 hy.2

end VerifiedRisch.Check
