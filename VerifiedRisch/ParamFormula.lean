import VerifiedRisch.ChangeSound
import VerifiedRisch.ParamGerm

/-!
# "Not elementary" for symbolic parameters

The path runs with a number for each parameter. Here the parameters are functions `ν i ∈ ℂ⟦X⟧` of a new symbol `X`, a constant for the derivation, with
that number as the value at `X = 0`. They can be any such functions, for example ones that are algebraically independent over `ℂ`, also with all constants
of the formula, and then they are symbols.

* `IsSer b ν f F`: the series `F`, over the elementary germs at `b`, is the formula `f` with the parameters `ν`.
* `exists_ser`: there is one, with the germ of `f` for the numbers as its constant coefficient, if `f` has a value at `b` (`valueAt`).
* `decide_notElem_symbolic`: when `decide` says "not elementary" and `f` has a value at that point, the series has no elementary integral, over any
  extension and with any constants, so also with constants that depend on the parameters.
* **`withParams_notElem`**: the same for the verdict that is printed, where the parameters were renumbered.
-/

open Differential RTB.Germ
open scoped PowerSeries LaurentSeries

namespace VerifiedRisch.Formula

open Ser (D T)

variable {b : ℂ} {ν : ℕ → ℂ⟦X⟧}

/-- `x` as an elementary germ. -/
noncomputable def EGerm.x (b : ℂ) : EGerm b := ⟨germX b, .x⟩

/-- A complex number as a series over the elementary germs. -/
noncomputable def serCst (b c : ℂ) : (EGerm b)⟦X⟧ := PowerSeries.C (EGerm.cst b c)

/-- The value at `X = 0` and at `b` is `z`. -/
def At0 (F : (EGerm b)⟦X⟧) (z : ℂ) : Prop := At (PowerSeries.constantCoeff F : EGerm b).1 z

/-- **The formula `f` with the parameters `ν i`**, as a series in `X` over the elementary germs at `b`. `D` is the derivative in `x`, and `T` the one in `X`. An
exponential, a logarithm and a root have the principal value at `X = 0`, `x = b`, and satisfy their equation in `x` and in `X`. No denominator vanishes at `X = 0`. -/
inductive IsSer (b : ℂ) (ν : ℕ → ℂ⟦X⟧) : Cx → (EGerm b)⟦X⟧ → Prop
  | const (c : ℚ) : IsSer b ν (.const c) (serCst b c)
  | I : IsSer b ν .I (serCst b Complex.I)
  | pi : IsSer b ν .pi (serCst b Real.pi)
  | var : IsSer b ν .var (PowerSeries.C (EGerm.x b))
  | par (i : ℕ) (a : Cx) : IsSer b ν (.fn (.par i) a) (PowerSeries.map (EGerm.cst b) (ν i))
  | add {f g F G} : IsSer b ν f F → IsSer b ν g G → IsSer b ν (.add f g) (F + G)
  | mul {f g F G} : IsSer b ν f F → IsSer b ν g G → IsSer b ν (.mul f g) (F * G)
  | neg {f F} : IsSer b ν f F → IsSer b ν (.neg f) (-F)
  | div {f g F G} : IsSer b ν f F → IsSer b ν g G → PowerSeries.constantCoeff G ≠ 0 → IsSer b ν (.div f g) (F * G⁻¹)
  | pow {f F} (n : ℕ) : IsSer b ν f F → IsSer b ν (.pow f n) (F ^ n)
  | exp {f F G} {z : ℂ} : IsSer b ν f F → At0 F z → At0 G (Complex.exp z) → D G = D F * G → T G = T F * G → IsSer b ν (.exp f) G
  | log {f F G} {z : ℂ} : IsSer b ν f F → At0 F z → z ≠ 0 → At0 G (Complex.log z) → F * D G = D F → F * T G = T F → IsSer b ν (.log f) G
  | root {f F G} {z : ℂ} {n : ℕ} : IsSer b ν f F → At0 F z → z ≠ 0 → n ≠ 0 → At0 G (z ^ ((n : ℂ)⁻¹)) → G ^ n = F → IsSer b ν (.root f n) G

/-- The parameters have the numbers that the path runs with as their values at `X = 0`. -/
def Sample (ν : ℕ → ℂ⟦X⟧) : Prop := ∀ i c, parConst i = some c → PowerSeries.constantCoeff (ν i) = c.val

lemma coe_constantCoeff_D (F : (EGerm b)⟦X⟧) : PowerSeries.constantCoeff (D F) = (PowerSeries.constantCoeff F)′ := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, Ser.coeff_D, PowerSeries.coeff_zero_eq_constantCoeff_apply]

/-- The constant coefficient of the series is the germ of the formula for the numbers. -/
theorem IsSer.germ {f : Cx} {F : (EGerm b)⟦X⟧} (hν : ∀ i, ∃ c, parConst i = some c ∧ PowerSeries.constantCoeff (ν i) = c.val) (h : IsSer b ν f F) :
    IsGerm b f (PowerSeries.constantCoeff F : EGerm b).1 := by
  induction h with
  | const c => rw [serCst, PowerSeries.constantCoeff_C]; exact .const c
  | I => rw [serCst, PowerSeries.constantCoeff_C]; exact .I
  | pi => rw [serCst, PowerSeries.constantCoeff_C]; exact .pi
  | var => rw [PowerSeries.constantCoeff_C]; exact .var
  | par i a =>
    obtain ⟨c, h1, h2⟩ := hν i
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map, PowerSeries.coeff_zero_eq_constantCoeff_apply, h2]
    exact .par a h1
  | add _ _ iha ihb => rw [map_add]; exact iha.add ihb
  | mul _ _ iha ihb => rw [map_mul]; exact iha.mul ihb
  | neg _ ih => rw [map_neg]; exact ih.neg
  | div _ _ _ iha ihb => rw [map_mul, PowerSeries.constantCoeff_inv]; exact iha.div ihb
  | pow n _ ih => rw [map_pow]; exact ih.pow n
  | exp _ hz hg hd _ ih =>
    refine ih.exp hz hg ?_
    have := congrArg PowerSeries.constantCoeff hd
    rw [map_mul, coe_constantCoeff_D, coe_constantCoeff_D] at this
    exact congrArg Subtype.val this
  | log _ hz h0 hg hd _ ih =>
    refine ih.log hz h0 hg ?_
    have := congrArg PowerSeries.constantCoeff hd
    rw [map_mul, coe_constantCoeff_D, coe_constantCoeff_D] at this
    exact eq_div_of_mul_eq (hz.ne_zero h0) ((mul_comm _ _).trans (congrArg Subtype.val this))
  | root _ hz h0 hn hg hd ih => exact ih.root hz h0 hn hg (by rw [← hd, map_pow]; rfl)

/-- **The series of a formula exists** when the formula has a value at `b`, the value of `x₀`, and its constant coefficient is the germ `g` of the formula for the
numbers. -/
theorem exists_ser (hS : RTB.Schanuel.Statement) {x₀ : CExpr} (hν : Sample ν) {f : Cx} {g : Mer x₀.val} (h : IsGerm x₀.val f g) :
    ∀ {c : CExpr}, valueAt (some x₀) f = some c → At g c.val ∧ ∃ F, IsSer x₀.val ν f F ∧ (PowerSeries.constantCoeff F : EGerm x₀.val).1 = g := by
  induction h with
  | const q =>
    intro c hc
    cases hc
    exact ⟨by rw [CExpr.val, QI.toC_rat]; exact .cst _, _, .const q, by rw [serCst, PowerSeries.constantCoeff_C]; rfl⟩
  | I => intro c hc; cases hc; exact ⟨by simpa using At.cst Complex.I, _, .I, by rw [serCst, PowerSeries.constantCoeff_C]; rfl⟩
  | pi => intro c hc; cases hc; exact ⟨by simpa using At.cst (Real.pi : ℂ), _, .pi, by rw [serCst, PowerSeries.constantCoeff_C]; rfl⟩
  | var => intro c hc; cases hc; exact ⟨germX_at, _, .var, by rw [PowerSeries.constantCoeff_C]; rfl⟩
  | @par i d a h1 =>
    intro c hc
    cases h1.symm.trans hc
    refine ⟨.cst _, _, .par i a, ?_⟩
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map, PowerSeries.coeff_zero_eq_constantCoeff_apply, hν i _ h1]; rfl
  | @add a b u v _ _ iha ihb =>
    intro c hc
    obtain ⟨p, hp, q, hq, rfl⟩ : ∃ p, valueAt (some x₀) a = some p ∧ ∃ q, valueAt (some x₀) b = some q ∧ CExpr.cadd p q = c := by
      simpa [valueAt, Option.bind_eq_some_iff] using hc
    obtain ⟨h1, F, hF, rfl⟩ := iha hp
    obtain ⟨h2, G, hG, rfl⟩ := ihb hq
    exact ⟨by rw [CExpr.cadd_val]; exact h1.add h2, _, hF.add hG, by rw [map_add]; rfl⟩
  | @mul a b u v _ _ iha ihb =>
    intro c hc
    obtain ⟨p, hp, q, hq, rfl⟩ : ∃ p, valueAt (some x₀) a = some p ∧ ∃ q, valueAt (some x₀) b = some q ∧ CExpr.cmul p q = c := by
      simpa [valueAt, Option.bind_eq_some_iff] using hc
    obtain ⟨h1, F, hF, rfl⟩ := iha hp
    obtain ⟨h2, G, hG, rfl⟩ := ihb hq
    exact ⟨by rw [CExpr.cmul_val]; exact h1.mul h2, _, hF.mul hG, by rw [map_mul]; rfl⟩
  | @neg a u _ ih =>
    intro c hc
    obtain ⟨p, hp, rfl⟩ : ∃ p, valueAt (some x₀) a = some p ∧ CExpr.cneg p = c := by simpa [valueAt, Option.bind_eq_some_iff] using hc
    obtain ⟨h1, F, hF, rfl⟩ := ih hp
    exact ⟨by rw [CExpr.cneg_val]; exact h1.neg, _, hF.neg, by rw [map_neg]; rfl⟩
  | @div a b u v _ _ iha ihb =>
    intro c hc
    obtain ⟨p, hp, q, hq, h0, rfl⟩ : ∃ p, valueAt (some x₀) a = some p ∧ ∃ q, valueAt (some x₀) b = some q ∧ q.nz = true ∧ CExpr.cmul p (.cinv q) = c := by
      simpa [valueAt, Option.bind_eq_some_iff] using hc
    obtain ⟨h1, F, hF, rfl⟩ := iha hp
    obtain ⟨h2, G, hG, rfl⟩ := ihb hq
    have h3 := CExpr.nz_spec hS h0
    exact ⟨by rw [CExpr.cmul_val, CExpr.cinv_val]; exact h1.mul (h2.inv h3), _,
      hF.div hG fun h ↦ h2.ne_zero h3 (congrArg Subtype.val h), by rw [map_mul, PowerSeries.constantCoeff_inv]; rfl⟩
  | @pow a u n _ ih =>
    intro c hc
    obtain ⟨p, hp, rfl⟩ : ∃ p, valueAt (some x₀) a = some p ∧ n.repeat (CExpr.cmul p) (.num (1, 0)) = c := by
      simpa [valueAt, Option.bind_eq_some_iff] using hc
    obtain ⟨h1, F, hF, rfl⟩ := ih hp
    exact ⟨by rw [repeat_val]; exact h1.pow n, _, hF.pow n, by rw [map_pow]; rfl⟩
  | @exp a u g z h hz hg hd ih =>
    intro c hc
    obtain ⟨p, hp, rfl⟩ : ∃ p, valueAt (some x₀) a = some p ∧ CExpr.cexp p = c := by simpa [valueAt, Option.bind_eq_some_iff] using hc
    obtain ⟨h1, F, hF, rfl⟩ := ih hp
    obtain rfl := hz.unique h1
    obtain ⟨G, hG, h2, h3⟩ := Ser.exists_exp F (g := ⟨g, (h.exp hz hg hd).elem⟩) (Subtype.ext hd)
    exact ⟨by rw [CExpr.cexp_val]; exact hg, G, hF.exp h1 (by rw [At0, hG]; exact hg) h2 h3, by rw [hG]⟩
  | @log a u g z h hz h0 hg hd ih =>
    intro c hc
    obtain ⟨p, hp, _, rfl⟩ : ∃ p, valueAt (some x₀) a = some p ∧ p.nz = true ∧ CExpr.clog p = c := by
      simpa [valueAt, Option.bind_eq_some_iff] using hc
    obtain ⟨h1, F, hF, rfl⟩ := ih hp
    obtain rfl := hz.unique h1
    have hF0 : PowerSeries.constantCoeff F ≠ 0 := fun h ↦ h1.ne_zero h0 (congrArg Subtype.val h)
    obtain ⟨G, hG, h2, h3⟩ := Ser.exists_log hF0 (g := ⟨g, (h.log hz h0 hg hd).elem⟩) (Subtype.ext hd)
    exact ⟨by rw [CExpr.clog_val]; exact hg, G, hF.log h1 h0 (by rw [At0, hG]; exact hg) h2 h3, by rw [hG]⟩
  | @root a u g z n h hz h0 hn hg hd ih =>
    intro c hc
    obtain ⟨p, hp, _, rfl⟩ : ∃ p, valueAt (some x₀) a = some p ∧ (n ≠ 0 ∧ p.nz = true) ∧ CExpr.expLogMul p (1 / n, 0) = c := by
      simpa [valueAt, Option.bind_eq_some_iff] using hc
    obtain ⟨h1, F, hF, rfl⟩ := ih hp
    obtain rfl := hz.unique h1
    have hF0 : PowerSeries.constantCoeff F ≠ 0 := fun h ↦ h1.ne_zero h0 (congrArg Subtype.val h)
    obtain ⟨G, hG, h2⟩ := Ser.exists_root hn hF0 (g := ⟨g, (h.root hz h0 hn hg hd).elem⟩) (Subtype.ext hd)
    exact ⟨by rw [root_val h0]; exact hg, G, hF.root h1 h0 hn (by rw [At0, hG]; exact hg) h2, by rw [hG]⟩

/-- **Not elementary for symbolic parameters**: near `b`, the value of `v` at `p`, the formula `f` with the parameters `ν` has no elementary integral. -/
def NotElemSymbolic (f : Cx) (p : QI) (v : Cx) (ν : ℕ → ℂ⟦X⟧) : Prop :=
  ∃ b, (∃ q, IsGerm p.toC v q ∧ At q b) ∧ ∃ F : (EGerm b)⟦X⟧, IsSer b ν f F ∧ ¬ HasElementaryIntegral (HahnSeries.ofPowerSeries ℤ (EGerm b) F)

theorem decide_notElem_symbolic (hS : RTB.Schanuel.Statement) {f v : Cx} {t : Bool} {p : QI} (h : decide f t = .notElem true p v)
    (hv : hasValueAt f p v = true) (hν : Sample ν) : NotElemSymbolic f p v ν := by
  obtain ⟨b, ⟨q, hq, hb⟩, g, hg, -, hL⟩ := decide_notElem hS h
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 hv
  obtain ⟨c, hc, hy⟩ := Option.bind_eq_some_iff.1 hy
  obtain rfl := hb.unique (exists_ser (x₀ := .num p) hS hν hq hc).1
  obtain ⟨-, F, hF, rfl⟩ := exists_ser hS hν hg hy
  exact ⟨_, ⟨q, hq, hb⟩, F, hF, not_hasElementaryIntegral_series hL⟩

/-- Renumbering the parameters. -/
theorem IsSer.of_renumber {μ : ℕ → ℂ⟦X⟧} {σ : ℕ → ℕ} : ∀ {f : Cx} {F : (EGerm b)⟦X⟧}, IsSer b ν (renumber σ f) F → (∀ i ∈ pars f, ν (σ i) = μ i) → IsSer b μ f F
  | .const _, _, .const c, _ => .const c
  | .I, _, .I, _ => .I
  | .pi, _, .pi, _ => .pi
  | .var, _, .var, _ => .var
  | .add _ _, _, .add h1 h2, hi => (h1.of_renumber fun i hm ↦ hi i (List.mem_append_left _ hm)).add (h2.of_renumber fun i hm ↦ hi i (List.mem_append_right _ hm))
  | .mul _ _, _, .mul h1 h2, hi => (h1.of_renumber fun i hm ↦ hi i (List.mem_append_left _ hm)).mul (h2.of_renumber fun i hm ↦ hi i (List.mem_append_right _ hm))
  | .div _ _, _, .div h1 h2 h0, hi =>
    (h1.of_renumber fun i hm ↦ hi i (List.mem_append_left _ hm)).div (h2.of_renumber fun i hm ↦ hi i (List.mem_append_right _ hm)) h0
  | .neg _, _, .neg h, hi => (h.of_renumber hi).neg
  | .pow _ _, _, .pow n h, hi => (h.of_renumber hi).pow n
  | .exp _, _, .exp h h1 h2 h3 h4, hi => (h.of_renumber hi).exp h1 h2 h3 h4
  | .log _, _, .log h h1 h2 h3 h4 h5, hi => (h.of_renumber hi).log h1 h2 h3 h4 h5
  | .root _ _, _, .root h h1 h2 h3 h4 h5, hi => (h.of_renumber hi).root h1 h2 h3 h4 h5
  | .fn (.par i) a, _, .par _ _, hi => by rw [hi i (by simp [pars])]; exact .par i a

omit b ν in
lemma withParams_eq {by' : Cx → Verdict} {f v : Cx} {p : QI} (h : withParams by' f = .notElem true p v) (hf : params f ≠ []) :
    by' (renumber (newNumber f) f) = .notElem true p v ∧ ((params f).map (newNumber f)).Nodup ∧ hasValueAt (renumber (newNumber f) f) p v = true := by
  rw [withParams, ite_eq_right hf] at h
  change (match by' (renumber (newNumber f) f) with
    | .elem F => .elem _ | .found F => .found _
    | .notElem s p v => .notElem (s && Decidable.decide ((params f).map (newNumber f)).Nodup && hasValueAt (renumber (newNumber f) f) p v) p v
    | v => v) = Verdict.notElem true p v at h
  generalize by' (renumber (newNumber f) f) = w at h ⊢
  cases w with
  | notElem s p' v' =>
    injection h with h1 h2 h3
    subst h2 h3
    simpa [and_assoc] using h1
  | _ => cases h

/-- **"Not elementary" with parameters is right for symbols**: when the verdict for `f` is "not elementary" without the mark, then `f` has no elementary integral
for any functions `μ i ∈ ℂ⟦X⟧` in place of its parameters that have the numbers of the run as their values at `X = 0`. Schanuel's conjecture is
assumed for the constants. -/
theorem withParams_notElem (hS : RTB.Schanuel.Statement) {f v : Cx} {p : QI} (h : withParams decide f = .notElem true p v) (hf : params f ≠ [])
    {μ : ℕ → ℂ⟦X⟧} (hμ : ∀ i ∈ params f, ∀ c, parConst (newNumber f i) = some c → PowerSeries.constantCoeff (μ i) = c.val) :
    NotElemSymbolic f p v μ := by
  classical
  obtain ⟨hd, h1, h2⟩ := withParams_eq h hf
  have hin {i j : ℕ} (hi : i ∈ params f) (hj : j ∈ params f) (e : newNumber f i = newNumber f j) : i = j := List.inj_on_of_nodup_map h1 hi hj e
  let ν (j : ℕ) : ℂ⟦X⟧ := if h : ∃ i ∈ params f, newNumber f i = j then μ h.choose else PowerSeries.C ((parConst j).elim 0 CExpr.val)
  have hν1 {i : ℕ} (hi : i ∈ params f) : ν (newNumber f i) = μ i := by
    have h : ∃ k ∈ params f, newNumber f k = newNumber f i := ⟨i, hi, rfl⟩
    simp only [ν, dite_eq_left h]
    rw [hin h.choose_spec.1 hi h.choose_spec.2]
  have hν : Sample ν := fun j c hc ↦ by
    by_cases h : ∃ i ∈ params f, newNumber f i = j
    · obtain ⟨i, hi, rfl⟩ := h
      rw [hν1 hi]; exact hμ i hi c hc
    · simp only [ν, dite_eq_right h, hc]; simp
  obtain ⟨b, hb, F, hF, hn⟩ := decide_notElem_symbolic hS hd h2 hν
  exact ⟨b, hb, F, hF.of_renumber fun i hi ↦ hν1 (List.mem_dedup.2 hi), hn⟩

end VerifiedRisch.Formula
