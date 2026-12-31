import AntiderivCheck.Main

/-!
# A witness point: the domain is not empty

`goodAt x₀ e` shows with rational bounds (`ival`) that `e` is good at the rational point `x₀`. `eventually_good`: a good point has a
neighbourhood of good points. Together with `hasDerivAt_of_check` this gives
`hasDerivAt_near`: `F′ = f` on a whole neighbourhood of `x₀`, so the theorem is never vacuous.
-/

namespace AntiderivCheck

open Expr Filter Topology

set_option linter.unusedSectionVars false
variable [ParVal]

/-- Goodness at `x₀`. Bounds are needed only for divisors and for the arguments of `log`, roots and table functions, so
functions without bounds may occur anywhere else. -/
def goodAt (x₀ : ℚ) : Expr → Bool
  | const _ | var | .pi => true
  | add a b | mul a b => goodAt x₀ a && goodAt x₀ b
  | neg a | pow a _ | exp a => goodAt x₀ a
  | div a b => goodAt x₀ a && ((ival x₀ b).bind Iv.inv).isSome
  | log a => (ival x₀ a).any fun I => 0 < I.1 || I.2 < 0
  | root a q => 0 < q && (ival x₀ a).any fun I => 0 < I.1
  | fn f a => (ival x₀ a).any (domI f)

theorem good_of_goodAt {x₀ : ℚ} (e : Expr) (h : goodAt x₀ e = true) : Good e x₀ := by
  induction e with
  | const c | var | pi => trivial
  | add a b iha ihb | mul a b iha ihb =>
    simp only [goodAt, Bool.and_eq_true] at h
    exact ⟨iha h.1, ihb h.2⟩
  | neg a iha | pow a _ iha | exp a iha => exact iha h
  | div a b iha ihb =>
    simp only [goodAt, Bool.and_eq_true, Option.isSome_iff_exists, Option.bind_eq_some_iff] at h
    obtain ⟨h1, K, I, hI, hK⟩ := h
    obtain ⟨g2, m2⟩ := good_of_ival b hI
    exact ⟨iha h1, g2, (Iv.mem_inv m2 hK).1⟩
  | log a iha =>
    simp only [goodAt, Option.any_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
    obtain ⟨I, hI, h⟩ := h
    obtain ⟨g1, m1⟩ := good_of_ival a hI
    refine ⟨g1, ?_⟩
    rcases h with h | h
    · exact (lt_of_lt_of_le (by exact_mod_cast h) m1.1).ne'
    · exact (lt_of_le_of_lt m1.2 (by exact_mod_cast h)).ne
  | root a q iha =>
    simp only [goodAt, Bool.and_eq_true, Option.any_eq_true, decide_eq_true_eq] at h
    obtain ⟨hq, I, hI, h⟩ := h
    obtain ⟨g1, m1⟩ := good_of_ival a hI
    exact ⟨g1, lt_of_lt_of_le (by exact_mod_cast h) m1.1, hq⟩
  | fn f a iha =>
    simp only [goodAt, Option.any_eq_true] at h
    obtain ⟨I, hI, h⟩ := h
    obtain ⟨g1, m1⟩ := good_of_ival a hI
    exact ⟨g1, dom_of_domI m1 h⟩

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
  | pi => exact Eventually.of_forall fun _ => trivial
  | fn f a iha =>
    have hc := (hasDerivAt_D a x h.1).continuousAt
    exact (iha h.1).and (hc.eventually (f.isOpen_dom.mem_nhds h.2))

/-- The witness test: `F` and `f` are good at `x₀`. -/
def witness (F f : Expr) (x₀ : ℚ) : Bool := goodAt x₀ F && goodAt x₀ f

/-- The witness test for the positivity hypotheses. -/
def posAt (g : Cfg) (x₀ : ℚ) : Bool := g.pos.all fun e => (ival x₀ e).any fun I => 0 < I.1

theorem eventually_posOK {g : Cfg} {x₀ : ℚ} (h : posAt g x₀ = true) : ∀ᶠ y in 𝓝 (x₀ : ℝ), PosOK g y := by
  unfold PosOK
  simp only [posAt, List.all_eq_true, Option.any_eq_true, decide_eq_true_eq] at h
  have : ∀ e ∈ g.pos.toFinset, ∀ᶠ y in 𝓝 (x₀ : ℝ), Good e y ∧ 0 < eval e y := by
    intro e he
    obtain ⟨I, hI, h0⟩ := h e (List.mem_toFinset.1 he)
    obtain ⟨g1, m1⟩ := good_of_ival e hI
    refine (eventually_good e g1).and ?_
    exact (hasDerivAt_D e _ g1).continuousAt.eventually (lt_mem_nhds (lt_of_lt_of_le (by exact_mod_cast h0) m1.1))
  exact ((Filter.eventually_all_finset _).2 this).mono fun y hy e he => hy e (List.mem_toFinset.2 he)

/-- Where to look for a witness. -/
def samplePts : List ℚ :=
  [1 / 2, 1 / 5, 21 / 10, 31 / 10, 1 / 20, 5 / 4, 7, 20, 1 / 100, -1 / 5, -1 / 2, -5 / 4, -31 / 10, -20, 9 / 10, -9 / 10, 3 / 2, 21 / 5,
    16 / 3, 3 / 4]

/-- Are the expressions in `l` good at `x₀`, and those in `pos` positive? -/
def validAt (pos l : List Expr) (x₀ : ℚ) : Bool := l.all (goodAt x₀) && posAt { pos := pos } x₀

theorem eventually_validAt {pos l : List Expr} {x₀ : ℚ} (h : validAt pos l x₀ = true) :
    ∀ᶠ y in 𝓝 (x₀ : ℝ), (∀ e ∈ l, Good e y) ∧ PosOK { pos := pos } y := by
  simp only [validAt, Bool.and_eq_true, List.all_eq_true] at h
  refine Filter.Eventually.and ?_ (eventually_posOK h.2)
  exact ((Filter.eventually_all_finset l.toFinset).2 fun e he =>
    eventually_good e (good_of_goodAt e (h.1 e (List.mem_toFinset.1 he)))).mono
      fun y hy e he => hy e (List.mem_toFinset.2 he)

/-- **Non-vacuous form.** If the check and the witness tests at `x₀` succeed, then `F′ = f` at every point of a
neighbourhood of `x₀`. -/
theorem hasDerivAt_nearWith {g : Cfg} {F f : Expr} {fuel : ℕ} (h : checkWith g F f fuel = true) {x₀ : ℚ}
    (hw : witness F f x₀ = true) (hp : posAt g x₀ = true) :
    ∀ᶠ y in 𝓝 (x₀ : ℝ), HasDerivAt (fun z => eval F z) (eval f y) y := by
  simp only [witness, Bool.and_eq_true] at hw
  exact ((eventually_good F (good_of_goodAt F hw.1)).and ((eventually_good f (good_of_goodAt f hw.2)).and
    (eventually_posOK hp))).mono fun y hy => hasDerivAt_of_checkWith h hy.2.2 hy.1 hy.2.1

/-- **Non-vacuous form**, default choices (and, by `hasDerivAt_of_check`, wherever `F` and `f` are good). -/
theorem hasDerivAt_near {F f : Expr} {fuel : ℕ} (h : check F f fuel = true) {x₀ : ℚ}
    (hw : witness F f x₀ = true) :
    ∀ᶠ y in 𝓝 (x₀ : ℝ), HasDerivAt (fun z => eval F z) (eval f y) y := by
  simp only [witness, Bool.and_eq_true] at hw
  exact ((eventually_good F (good_of_goodAt F hw.1)).and (eventually_good f (good_of_goodAt f hw.2))).mono
    fun y hy => hasDerivAt_of_check h hy.1 hy.2

end AntiderivCheck
