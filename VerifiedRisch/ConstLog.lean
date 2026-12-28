import VerifiedRisch.ConstAdjoin

/-!
# The principal logarithm, computed

`logNum w cut` computes `Complex.log w` for a nonzero computable number `w`, given whether `w` is
real (`cut`). That cannot be read off from balls when `w` is near the negative axis, so it is
asked for; over a level it is settled by the zero test for `w - w̄`.

`w` is turned by `c ∈ {1, i, -i, -1}` until `u = w / c` has positive real part (`dir`), and
`log w = log u + log c`. For `u`, a rational number near `log u` is found by Newton's method for
`exp q = u` (`logGuess`, checked by `logTestQ`), with all Gaussian rationals as a fallback.
-/

open Filter Topology

namespace VerifiedRisch.ExpLog

open QI

/-! ### Positive real part -/

/-- `u exp (-q) - 1`. -/
def quotSub (f : CSeq) (q : QI) : CSeq :=
  (f.mul (CSeq.expNeg q)).round.add (CSeq.const (-1, 0))

/-- The test that `q` is close to `log u`, at step `r.1`. -/
def logTestQ (f : CSeq) (r : ℕ × QI) : Option QI :=
  if |r.2.2| ≤ 2 ∧ (quotSub f r.2 (prec r.1)).any (fun b ↦ nrm b.1 + b.2 ≤ 1 / 12) = true then some r.2
  else none

/-- Newton's method for `exp q = c`, with rounding; a suggestion only. -/
def newtonLog (c : QI) : ℕ → QI → QI
  | 0, q => q
  | n + 1, q =>
    let t := top q
    let f := fun v ↦ expT (40 + 2 * t) v (24 + 4 * t) 0
    let e := if 0 < q.1 then QI.inv (f q) else f (-q)
    newtonLog c n (rnd 24 (q + QI.mul c e + (-1, 0)))

/-- A number near `log u`, for step `i`. -/
def logGuess (f : CSeq) (i : ℕ) : List (ℕ × QI) :=
  match f (prec i) with
  | none => []
  | some b =>
    let t := nrm b.1
    [(i, newtonLog b.1 24 (((t.num.toNat.log2 : ℚ) - t.den.log2) * (7 / 10), 0))]

lemma quotSub_to {f : CSeq} {u : ℂ} (hf : f.To u) (q : QI) :
    (quotSub f q).To (u * Complex.exp (-toC q) - 1) := by
  refine ((hf.mul (CSeq.expNeg_to q)).round.add (CSeq.to_const (-1, 0))).cast ?_
  rw [toC_neg, toC_rat]; push_cast; ring

lemma logTestQ_sound {f : CSeq} {u : ℂ} (hf : f.To u) {r : ℕ × QI} {q : QI}
    (h : logTestQ f r = some q) : u ≠ 0 ∧ ‖Complex.log u - toC q‖ ≤ 1 / 8 := by
  rw [logTestQ] at h
  split_ifs at h with h1
  cases h
  obtain ⟨hq, hb⟩ := h1
  obtain ⟨b, hb, h1⟩ := (Option.any_eq_true _ _).1 hb
  have h1' : (nrm b.1 : ℝ) + b.2 ≤ 1 / 12 := by
    simpa using (Rat.cast_le (K := ℝ)).2 (of_decide_eq_true h1)
  set z := u * Complex.exp (-toC r.2) - 1 with hz
  have hz1 : ‖z‖ ≤ 1 / 12 := by
    have h2 := (quotSub_to hf r.2).1 _ b hb
    have h3 := norm_le_norm_add_norm_sub (toC b.1) z
    linarith [norm_le b.1]
  have hz0 : 1 + z ≠ 0 := fun h0 ↦ by
    rw [eq_neg_of_add_eq_zero_right h0, norm_neg, norm_one] at hz1; norm_num at hz1
  have hu : u = Complex.exp (toC r.2 + Complex.log (1 + z)) := by
    rw [Complex.exp_add, Complex.exp_log hz0, hz, add_sub_cancel, mul_left_comm, ← Complex.exp_add,
      add_neg_cancel, Complex.exp_zero, mul_one]
  have hl : ‖Complex.log (1 + z)‖ ≤ 1 / 8 :=
    (Complex.norm_log_one_add_half_le_self (by linarith)).trans (by linarith)
  have him := abs_le.1 ((Complex.abs_im_le_norm _).trans hl)
  have hq' : |(toC r.2).im| ≤ 2 := by
    change |((r.2.2 : ℚ) : ℝ)| ≤ 2
    exact_mod_cast hq
  have hq' := abs_le.1 hq'
  refine ⟨hu ▸ Complex.exp_ne_zero _, ?_⟩
  rw [hu, Complex.log_exp, add_sub_cancel_left]
  · exact hl
  all_goals rw [Complex.add_im]; linarith [Real.pi_gt_three]

lemma exists_logTestQ {f : CSeq} {u : ℂ} (hf : f.To u) (hu : 0 < u.re) :
    ∃ r, (logTestQ f r).isSome = true := by
  have hu0 : u ≠ 0 := by rintro rfl; simp at hu
  have him : |(Complex.log u).im| < 1.6 := by
    rw [Complex.log_im]
    have := Complex.abs_arg_lt_pi_div_two_iff.2 (.inl hu)
    linarith [Real.pi_lt_d2]
  obtain ⟨a, ha1, ha2⟩ := exists_rat_btwn (show (Complex.log u).re - 1 / 200 < (Complex.log u).re by linarith)
  obtain ⟨b, hb1, hb2⟩ := exists_rat_btwn (show (Complex.log u).im - 1 / 200 < (Complex.log u).im by linarith)
  have hq : ‖Complex.log u - toC (a, b)‖ ≤ 1 / 100 := by
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    simp only [Complex.sub_re, Complex.sub_im, toC]
    rw [abs_of_pos (by linarith), abs_of_pos (by linarith)]; linarith
  have hz : ‖u * Complex.exp (-toC (a, b)) - 1‖ ≤ 1 / 50 := by
    nth_rw 1 [← Complex.exp_log hu0]
    rw [← Complex.exp_add, ← sub_eq_add_neg]
    exact (Complex.norm_exp_sub_one_le (hq.trans (by norm_num))).trans (by linarith)
  obtain ⟨i, c, hc, hr, -⟩ := (tendsto_prec.eventually
    ((quotSub_to hf (a, b)).eventually (show (0 : ℝ) < 1 / 100 by norm_num))).exists
  refine ⟨(i, (a, b)), ?_⟩
  have h1 := (quotSub_to hf (a, b)).1 _ c hc
  have h2 := norm_le_norm_add_norm_sub' (toC c.1) (u * Complex.exp (-toC (a, b)) - 1)
  have h3 : (nrm c.1 : ℝ) + c.2 ≤ 1 / 12 := by linarith [nrm_le c.1]
  have h4 : nrm c.1 + c.2 ≤ 1 / 12 := (Rat.cast_le (K := ℝ)).1 (by push_cast; exact h3)
  have h5 : |b| ≤ 2 := by
    have := abs_lt.1 him
    have : |(b : ℝ)| ≤ 2 := abs_le.2 ⟨by linarith, by linarith⟩
    exact_mod_cast this
  have h6 : (quotSub f (a, b) (prec i)).any (fun b ↦ nrm b.1 + b.2 ≤ 1 / 12) = true :=
    (Option.any_eq_true _ _).2 ⟨c, hc, decide_eq_true h4⟩
  rw [logTestQ, ite_eq_left ⟨h5, h6⟩]; rfl

lemma exists_logSearch {f : CSeq} {u : ℂ} (hf : f.To u) (hu : 0 < u.re) :
    ∃ i, (searchStep (logGuess f) (logTestQ f) i).isSome = true :=
  let ⟨_, h⟩ := exists_logTestQ hf hu
  exists_searchStep _ h

/-- `log u`, from the search. -/
def logPos (f : CSeq) (h : ∃ i, (searchStep (logGuess f) (logTestQ f) i).isSome = true) : CSeq :=
  f.logNear ((searchStep (logGuess f) (logTestQ f) (Nat.find h)).get (Nat.find_spec h))

lemma logPos_to {f : CSeq} {u : ℂ} (hf : f.To u) (h) : (logPos f h).To (Complex.log u) := by
  obtain ⟨r, hr⟩ := test_of_searchStep (Option.some_get (Nat.find_spec h)).symm
  obtain ⟨h0, h1⟩ := logTestQ_sound hf hr
  exact hf.logNear (Complex.exp_log h0) h1

/-! ### Turning by a fourth root of unity -/

/-- A Gaussian rational near `log c`, for `c ∈ {1, i, -i, -1}`. -/
def unitLogQ (c : QI) : QI :=
  if c = (1, 0) then 0 else if c = (0, 1) then (0, 11 / 7) else if c = (0, -1) then (0, -11 / 7)
  else (0, 22 / 7)

/-- The four directions. -/
def IsDir (c : QI) : Prop := c = (1, 0) ∨ c = (0, 1) ∨ c = (0, -1) ∨ c = (-1, 0)

lemma unitLog_to {c : QI} (hc : IsDir c) :
    ((CSeq.const c).logNear (unitLogQ c)).To (Complex.log (toC c)) := by
  have hI : toC (0, 1) = Complex.I := by apply Complex.ext <;> simp [toC]
  have hI' : toC (0, -1) = -Complex.I := by apply Complex.ext <;> simp [toC]
  have h1 := Real.pi_gt_d2
  have h2 := Real.pi_lt_d2
  have hne : ¬(-1 : ℚ) = 1 := by norm_num
  have key (q : ℚ) (r : ℝ) (h : |r - q| ≤ 1 / 8) : ‖(r : ℂ) * Complex.I - toC (0, q)‖ ≤ 1 / 8 := by
    have : (r : ℂ) * Complex.I - toC (0, q) = ((r - q : ℝ) : ℂ) * Complex.I := by
      apply Complex.ext <;> simp [toC]
    rwa [this, norm_mul, Complex.norm_I, mul_one, Complex.norm_real]
  refine (CSeq.to_const c).logNear (Complex.exp_log ?_) ?_
  · rcases hc with rfl | rfl | rfl | rfl <;> simp [hI, hI']
  · rcases hc with rfl | rfl | rfl | rfl
    · simp [unitLogQ]
    · have := key (11 / 7) (Real.pi / 2) (by rw [abs_le]; push_cast; constructor <;> linarith)
      simpa [unitLogQ, hI, Complex.log_I] using this
    · have := key (-11 / 7) (-(Real.pi / 2)) (by rw [abs_le]; push_cast; constructor <;> linarith)
      simpa [unitLogQ, hne, hI', Complex.log_neg_I] using this
    · have := key (22 / 7) Real.pi (by rw [abs_le]; push_cast; constructor <;> linarith)
      simpa [unitLogQ, hne, Complex.log_neg_one] using this

/-- The direction in which the ball lies, if it shows one. -/
def dirOf (cut : Bool) (b : CBall) : Option QI :=
  if b.2 < b.1.1 then some (1, 0)
  else if cut then (if b.1.1 < -b.2 then some (-1, 0) else none)
  else if b.2 < b.1.2 then some (0, 1)
  else if b.1.2 < -b.2 then some (0, -1) else none

lemma re_im_near {b : CBall} {w : ℂ} (h : ‖toC b.1 - w‖ ≤ b.2) :
    |(b.1.1 : ℝ) - w.re| ≤ b.2 ∧ |(b.1.2 : ℝ) - w.im| ≤ b.2 :=
  ⟨(Complex.abs_re_le_norm (toC b.1 - w)).trans h, (Complex.abs_im_le_norm (toC b.1 - w)).trans h⟩

/-- The logarithm splits along the direction. -/
lemma dirOf_sound {b : CBall} {w : ℂ} {cut : Bool} (hw : cut = true → w.im = 0)
    (h : ‖toC b.1 - w‖ ≤ b.2) {c : QI} (hc : dirOf cut b = some c) :
    IsDir c ∧ 0 < (w * toC (QI.inv c)).re ∧
      Complex.log w = Complex.log (w * toC (QI.inv c)) + Complex.log (toC c) := by
  obtain ⟨h1, h2⟩ := re_im_near h
  rw [abs_le] at h1 h2
  have hI : toC (0, 1) = Complex.I := by apply Complex.ext <;> simp [toC]
  have hI' : toC (0, -1) = -Complex.I := by apply Complex.ext <;> simp [toC]
  have split : ∀ c : QI, toC c ≠ 0 → 0 < (w * toC (QI.inv c)).re →
      (w * toC (QI.inv c)).arg + (toC c).arg ∈ Set.Ioc (-Real.pi) Real.pi →
      Complex.log w = Complex.log (w * toC (QI.inv c)) + Complex.log (toC c) := by
    intro c h0 hp ha
    rw [← Complex.log_mul (by intro h; rw [h] at hp; exact lt_irrefl _ hp) h0 ha, toC_inv, inv_mul_cancel_right₀ h0]
  have harg {u : ℂ} (hu : 0 < u.re) := abs_lt.1 (Complex.abs_arg_lt_pi_div_two_iff.2 (.inl hu))
  have hpi := Real.pi_pos
  unfold dirOf at hc
  split_ifs at hc with g1 g2 g3 g4 g5 <;> cases hc
  · have g : (b.2 : ℝ) < b.1.1 := by exact_mod_cast g1
    have hp : 0 < (w * toC (QI.inv (1, 0))).re := by simp; linarith
    refine ⟨.inl rfl, hp, split _ (by simp) hp ?_⟩
    have := harg hp
    simp only [toC_rat, Rat.cast_one, Complex.arg_one, add_zero]
    constructor <;> linarith
  · have g : (b.1.1 : ℝ) < -b.2 := by exact_mod_cast g3
    have e : w * toC (QI.inv (-1, 0)) = ((-w.re : ℝ) : ℂ) := by
      apply Complex.ext <;> simp [toC, QI.inv, hw g2]
    have hp : 0 < (w * toC (QI.inv (-1, 0))).re := by rw [e, Complex.ofReal_re]; linarith
    refine ⟨.inr (.inr (.inr rfl)), hp, split _ (by simp) hp ?_⟩
    have h0 : (w * toC (QI.inv (-1, 0))).arg = 0 := by
      rw [e]; exact Complex.arg_ofReal_of_nonneg (by linarith)
    rw [h0, toC_rat]; push_cast; rw [Complex.arg_neg_one]
    constructor <;> linarith
  · have g : (b.2 : ℝ) < b.1.2 := by exact_mod_cast g4
    have hp : 0 < (w * toC (QI.inv (0, 1))).re := by rw [toC_inv, hI]; simp; linarith
    refine ⟨.inr (.inl rfl), hp, split _ (by simp [hI]) hp ?_⟩
    have := harg hp
    rw [hI, Complex.arg_I]
    constructor <;> linarith
  · have g : (b.1.2 : ℝ) < -b.2 := by exact_mod_cast g5
    have hp : 0 < (w * toC (QI.inv (0, -1))).re := by rw [toC_inv, hI']; simp; linarith
    refine ⟨.inr (.inr (.inl rfl)), hp, split _ (by simp [hI']) hp ?_⟩
    have := harg hp
    rw [hI', Complex.arg_neg_I]
    constructor <;> linarith

lemma exists_dir {f : CSeq} {w : ℂ} (hf : f.To w) (h0 : w ≠ 0) {cut : Bool}
    (hw : cut = true ↔ w.im = 0) : ∃ i, ((f (prec i)).bind (dirOf cut)).isSome = true := by
  let ε : ℝ := (if w.im = 0 then |w.re| else |w.im|) / 2
  have hε : 0 < ε := by
    simp only [ε]
    split_ifs with h
    · have : w.re ≠ 0 := fun h' ↦ h0 (Complex.ext h' h)
      positivity
    · positivity
  obtain ⟨i, b, hb, hr, -⟩ := (tendsto_prec.eventually (hf.eventually hε)).exists
  refine ⟨i, ?_⟩
  obtain ⟨h1, h2⟩ := re_im_near (hf.1 _ b hb)
  rw [abs_le] at h1 h2
  rw [hb, Option.bind_some, dirOf]
  by_cases h : w.im = 0
  · simp only [ε, ite_eq_left h] at hr
    rw [ite_eq_left (hw.2 h)]
    rcases lt_or_ge 0 w.re with hp | hp
    · rw [abs_of_pos hp] at hr
      have : (b.2 : ℝ) < b.1.1 := by linarith
      rw [ite_eq_left (by exact_mod_cast this)]; rfl
    · rw [abs_of_nonpos hp] at hr
      have : (b.1.1 : ℝ) < -b.2 := by linarith
      split_ifs with g1 g2
      · rfl
      · rfl
      · exact absurd (by exact_mod_cast this) g2
  · simp only [ε, ite_eq_right h] at hr
    rw [ite_eq_right fun h' ↦ h (hw.1 h')]
    rcases lt_or_gt_of_ne h with hp | hp
    · rw [abs_of_neg hp] at hr
      have : (b.1.2 : ℝ) < -b.2 := by linarith
      split_ifs with g1 g2 g3
      · rfl
      · rfl
      · rfl
      · exact absurd (by exact_mod_cast this) g3
    · rw [abs_of_pos hp] at hr
      have : (b.2 : ℝ) < b.1.2 := by linarith
      split_ifs with g1 g2 g3
      · rfl
      · rfl
      · rfl
      · exact absurd (by exact_mod_cast this) g2

/-! ### The principal logarithm -/

section

variable (w : CNum) (cut : Bool) (h0 : w.val ≠ 0) (hw : cut = true ↔ w.val.im = 0)

/-- The direction of `w`. -/
def dir : QI := ((w.f (prec (Nat.find (exists_dir w.to_val h0 hw)))).bind (dirOf cut)).get
  (Nat.find_spec (exists_dir w.to_val h0 hw))

lemma dir_spec : IsDir (dir w cut h0 hw) ∧ 0 < (w.val * toC (QI.inv (dir w cut h0 hw))).re ∧
    Complex.log w.val = Complex.log (w.val * toC (QI.inv (dir w cut h0 hw))) +
      Complex.log (toC (dir w cut h0 hw)) := by
  obtain ⟨b, hb, h⟩ := Option.bind_eq_some_iff.1
    (Option.some_get (Nat.find_spec (exists_dir w.to_val h0 hw))).symm
  exact dirOf_sound hw.1 (w.to_val.1 _ b hb) h

/-- `w / c`. -/
def turned : CSeq := (w.f.mul (CSeq.const (QI.inv (dir w cut h0 hw)))).round

lemma turned_to : (turned w cut h0 hw).To (w.val * toC (QI.inv (dir w cut h0 hw))) :=
  (w.to_val.mul (CSeq.to_const _)).round

/-- **`log w`, computed.** -/
def logNum : CNum :=
  .mk' ((logPos (turned w cut h0 hw)
      (exists_logSearch (turned_to w cut h0 hw) (dir_spec w cut h0 hw).2.1)).add
    ((CSeq.const (dir w cut h0 hw)).logNear (unitLogQ (dir w cut h0 hw))))
    ⟨_, (logPos_to (turned_to w cut h0 hw) _).add (unitLog_to (dir_spec w cut h0 hw).1)⟩

theorem val_logNum : (logNum w cut h0 hw).val = Complex.log w.val :=
  (CNum.val_mk' ((logPos_to (turned_to w cut h0 hw) _).add
    (unitLog_to (dir_spec w cut h0 hw).1))).trans (dir_spec w cut h0 hw).2.2.symm

end

end VerifiedRisch.ExpLog
