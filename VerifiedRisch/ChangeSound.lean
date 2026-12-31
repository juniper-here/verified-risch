import VerifiedRisch.FormulaSound
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic

/-!
# A change of the variable keeps the question

For a formula `v` in the new variable with values `≠ 0` of `v` and `v′` at a point `p`, the integrand `pull v f = f(v) v′` near `p` is `f` near `v(p)`,
seen through a change of coordinates. So if no elementary germ at `p` is an antiderivative of `pull v f`, none at `v(p)` is one of `f`
(`not_elem_of_pull`). This holds for every formula `v`; how the program finds it does not matter.

`Mer.comp φ` is composition with an analytic function that is locally invertible: a homomorphism of fields from the germs at `φ p` to those at `p`.
-/

open Polynomial Differential Filter Topology

namespace RTB.Germ.Mer

/-- `φ` is analytic at `a` with value `b` and a derivative `≠ 0`. -/
structure Coord (φ : ℂ → ℂ) (a b : ℂ) : Prop where
  an : AnalyticAt ℂ φ a
  val : φ a = b
  ne : deriv φ a ≠ 0

variable {φ ψ : ℂ → ℂ} {a b : ℂ}

lemma Coord.tendsto (h : Coord φ a b) : Tendsto φ (𝓝[≠] a) (𝓝[≠] b) :=
  h.val ▸ h.an.differentiableAt.hasDerivAt.tendsto_nhdsNE h.ne

lemma Coord.mer (h : Coord φ a b) {f : ℂ → ℂ} (hf : MeromorphicAt f b) : MeromorphicAt (f ∘ φ) a :=
  (h.val ▸ hf : MeromorphicAt f (φ a)).comp_analyticAt h.an

/-- The germ of `g ∘ φ`. -/
noncomputable def compFun (h : Coord φ a b) (g : Mer b) : Mer a :=
  mk (g.exists_mk.choose ∘ φ) (h.mer g.exists_mk.choose_spec.choose)

lemma compFun_mk (h : Coord φ a b) {f : ℂ → ℂ} (hf : MeromorphicAt f b) : compFun h (mk f hf) = mk (f ∘ φ) (h.mer hf) :=
  (mk_eq_mk _ _).2 (h.tendsto.eventually ((mk_eq_mk _ hf).1 (mk f hf).exists_mk.choose_spec.choose_spec.symm))

/-- **Composition with `φ`**, from the germs at `b = φ(a)` to those at `a`. -/
noncomputable def comp (h : Coord φ a b) : Mer b →+* Mer a where
  toFun := compFun h
  map_one' := compFun_mk h (MeromorphicAt.const 1 b)
  map_zero' := compFun_mk h (MeromorphicAt.const 0 b)
  map_add' x y := by
    obtain ⟨f, hf, rfl⟩ := x.exists_mk
    obtain ⟨g, hg, rfl⟩ := y.exists_mk
    rw [compFun_mk, compFun_mk]; exact compFun_mk h (hf.add hg)
  map_mul' x y := by
    obtain ⟨f, hf, rfl⟩ := x.exists_mk
    obtain ⟨g, hg, rfl⟩ := y.exists_mk
    rw [compFun_mk, compFun_mk]; exact compFun_mk h (hf.mul hg)

lemma comp_mk (h : Coord φ a b) {f : ℂ → ℂ} (hf : MeromorphicAt f b) : comp h (mk f hf) = mk (f ∘ φ) (h.mer hf) := compFun_mk h hf

/-- The germ of `φ`. -/
noncomputable def Coord.germ (h : Coord φ a b) : Mer a := Mer.mk φ h.an.meromorphicAt

/-- The chain rule. -/
lemma comp_deriv (h : Coord φ a b) (g : Mer b) : (comp h g)′ = h.germ′ * comp h g′ := by
  obtain ⟨f, hf, rfl⟩ := g.exists_mk
  rw [comp_mk, deriv_mk, deriv_mk, comp_mk, Coord.germ, deriv_mk]
  refine (mk_eq_mk _ (h.an.meromorphicAt.deriv.mul (h.mer hf.deriv))).2 ?_
  filter_upwards [h.tendsto.eventually (eventually_differentiableAt hf), h.an.eventually_analyticAt.filter_mono nhdsWithin_le_nhds] with z h1 h2
  rw [Pi.mul_apply, deriv_comp z h1 h2.differentiableAt, mul_comm]; rfl

lemma comp_cst (h : Coord φ a b) (c : ℂ) : comp h (cst c) = cst c := comp_mk h (MeromorphicAt.const c b)

lemma comp_id (h : Coord φ a b) : comp h (mk id analyticAt_id.meromorphicAt) = h.germ := comp_mk h analyticAt_id.meromorphicAt

/-- The inverse coordinate. -/
lemma Coord.exists_inv (h : Coord φ a b) : ∃ ψ, ∃ h' : Coord ψ b a, (∀ g, comp h' (comp h g) = g) ∧ ∀ g, comp h (comp h' g) = g := by
  obtain ⟨an, rfl, ne⟩ := h
  have hd := an.hasStrictDerivAt
  have h' : Coord (hd.localInverse _ _ _ ne) (φ a) a := ⟨an.analyticAt_localInverse ne, HasStrictFDerivAt.localInverse_apply_image .., by
    rw [(hd.to_localInverse ne).hasDerivAt.deriv]; exact inv_ne_zero ne⟩
  refine ⟨_, h', fun g ↦ ?_, fun g ↦ ?_⟩ <;> obtain ⟨f, hf, rfl⟩ := g.exists_mk <;> rw [comp_mk, comp_mk, mk_eq_mk]
  · filter_upwards [(HasStrictDerivAt.eventually_right_inverse hd ne).filter_mono nhdsWithin_le_nhds] with z hz
    exact congrArg f hz
  · filter_upwards [(HasStrictDerivAt.eventually_left_inverse hd ne).filter_mono nhdsWithin_le_nhds] with z hz
    exact congrArg f hz

end RTB.Germ.Mer

namespace VerifiedRisch.Formula

open RTB.Germ RTB.Germ.Mer

variable {φ : ℂ → ℂ} {a b : ℂ}

lemma _root_.VerifiedRisch.At.comp (h : Coord φ a b) {g : Mer b} {z : ℂ} (hg : At g z) : At (Mer.comp h g) z := by
  obtain ⟨f, hf, rfl, rfl⟩ := hg
  obtain ⟨an, rfl, ne⟩ := h
  exact ⟨f ∘ φ, hf.comp an, comp_mk _ _, rfl⟩

lemma comp_logDeriv (h : Coord φ a b) (g : Mer b) : Differential.logDeriv (Mer.comp h g) = h.germ′ * Mer.comp h (Differential.logDeriv g) := by
  rw [Differential.logDeriv, comp_deriv, Differential.logDeriv, map_div₀, mul_div_assoc]

/-- **Elementary germs stay elementary** under an elementary change of coordinates. -/
theorem _root_.VerifiedRisch.ElemGerm.comp (h : Coord φ a b) (hφ : ElemGerm a h.germ) {g : Mer b} (hg : ElemGerm b g) : ElemGerm a (Mer.comp h g) := by
  induction hg with
  | cst c => exact (comp_cst h c).symm ▸ .cst c
  | x => rw [comp_id]; exact hφ
  | add _ _ iha ihb => rw [map_add]; exact iha.add ihb
  | mul _ _ iha ihb => rw [map_mul]; exact iha.mul ihb
  | inv _ ih => rw [map_inv₀]; exact ih.inv
  | exp _ h0 hd ih => exact ih.exp ((_root_.map_ne_zero _).2 h0) (by rw [comp_deriv, hd, map_mul, comp_deriv, mul_assoc])
  | log _ h0 hd ih => exact ih.log ((_root_.map_ne_zero _).2 h0) (by rw [comp_deriv, hd, comp_logDeriv])
  | @alg p g h0 _ hr ih =>
    refine .alg (p := p.map (Mer.comp h)) ((Polynomial.map_ne_zero_iff (Mer.comp h).injective).2 h0) (fun i ↦ by rw [coeff_map]; exact ih i) ?_
    rw [eval_map, eval₂_hom, hr, map_zero]

theorem _root_.VerifiedRisch.LogForm.comp (h : Coord φ a b) (hφ : ElemGerm a h.germ) {g : Mer b} : LogForm b g → LogForm a (h.germ′ * Mer.comp h g)
  | ⟨v, L, hv, hL, e⟩ => ⟨Mer.comp h v, L.map fun p ↦ (p.1, Mer.comp h p.2), ElemGerm.comp h hφ hv, fun p hp ↦ by
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
      exact ⟨ElemGerm.comp h hφ (hL q hq).1, (_root_.map_ne_zero _).2 (hL q hq).2⟩, by
      rw [e, map_add, mul_add, comp_deriv, map_list_sum, ← List.sum_map_mul_left, List.map_map, List.map_map]
      refine congrArg _ (congrArg _ (List.map_congr_left fun q _ ↦ ?_))
      simp only [Function.comp, map_mul, comp_logDeriv]
      rw [show Mer.comp h (algebraMap ℂ (Mer b) q.1) = algebraMap ℂ (Mer a) q.1 from comp_cst h _]; ring⟩

/-- The germ of a formula is elementary. -/
theorem IsGerm.elem {f : Cx} {g : Mer a} (h : IsGerm a f g) : ElemGerm a g := by
  induction h with
  | const c => exact .cst _
  | I => exact .cst _
  | pi => exact .cst _
  | par => exact .cst _
  | var => exact .x
  | add _ _ iha ihb => exact iha.add ihb
  | mul _ _ iha ihb => exact iha.mul ihb
  | neg _ ih => rw [← neg_one_mul]; exact .mul (by simpa using ElemGerm.cst (z₀ := a) (-1)) ih
  | div _ _ iha ihb => exact iha.mul ihb.inv
  | @pow _ u n _ ih =>
    induction n with
    | zero => simpa using ElemGerm.cst (z₀ := a) 1
    | succ n h => rw [pow_succ]; exact h.mul ih
  | exp _ _ hg hd ih => exact ih.exp (hg.ne_zero (Complex.exp_ne_zero _)) hd
  | log _ hz h0 _ hd ih => exact ih.log (hz.ne_zero h0) hd
  | @root _ u g z n _ _ _ hn _ hd ih =>
    refine .alg (p := X ^ n - C u) (X_pow_sub_C_ne_zero (Nat.pos_of_ne_zero hn) u) (fun i ↦ ?_) (by simp [hd])
    rw [coeff_sub, coeff_X_pow, coeff_C]
    have h0 : ElemGerm a (0 : Mer a) := by simpa using ElemGerm.cst (z₀ := a) 0
    have h1 : ElemGerm a (1 : Mer a) := by simpa using ElemGerm.cst (z₀ := a) 1
    have hn1 : ElemGerm a (-1 : Mer a) := by simpa using ElemGerm.cst (z₀ := a) (-1)
    rw [sub_eq_add_neg, ← neg_one_mul]
    refine .add ?_ (hn1.mul ?_) <;> split_ifs <;> assumption

/-- **A formula in the new variable is the old formula**, read near `b`. -/
theorem IsGerm.of_comp {ψ : ℂ → ℂ} (h : Coord ψ b a) {v : Cx} {p : Mer a} (hv : IsGerm a v p) (hp : Mer.comp h p = germX b) :
    ∀ {f : Cx} {g : Mer a}, IsGerm a (comp v f) g → IsGerm b f (Mer.comp h g)
  | .var, g, hg => by rw [hg.unique hv, hp]; exact .var
  | .const c, _, .const _ => by rw [comp_cst]; exact .const c
  | .I, _, .I => by rw [comp_cst]; exact .I
  | .pi, _, .pi => by rw [comp_cst]; exact .pi
  | .fn (.par _) _, _, .par _ h1 => by rw [comp_cst]; exact .par _ h1
  | .add _ _, _, .add h1 h2 => by rw [map_add]; exact (of_comp h hv hp h1).add (of_comp h hv hp h2)
  | .mul _ _, _, .mul h1 h2 => by rw [map_mul]; exact (of_comp h hv hp h1).mul (of_comp h hv hp h2)
  | .div _ _, _, .div h1 h2 => by rw [map_mul, map_inv₀]; exact (of_comp h hv hp h1).div (of_comp h hv hp h2)
  | .neg _, _, .neg h1 => by rw [map_neg]; exact (of_comp h hv hp h1).neg
  | .pow _ _, _, .pow n h1 => by rw [map_pow]; exact (of_comp h hv hp h1).pow n
  | .exp _, _, .exp h1 hz hg hd => (of_comp h hv hp h1).exp (hz.comp h) (hg.comp h) (by rw [comp_deriv, hd, map_mul, comp_deriv, mul_assoc])
  | .log _, _, .log h1 hz h0 hg hd => (of_comp h hv hp h1).log (hz.comp h) h0 (hg.comp h) (by rw [comp_deriv, hd, comp_logDeriv])
  | .root _ _, _, .root h1 hz h0 hn hg hd => (of_comp h hv hp h1).root (hz.comp h) h0 hn (hg.comp h) (by rw [← map_pow, hd])

/-- **`der` is the derivative.** -/
theorem IsGerm.der {f : Cx} {g : Mer a} (h : IsGerm a f g) : IsGerm a (Formula.der f) g′ := by
  have zero : IsGerm a (.const 0) (0 : Mer a) := by simpa using IsGerm.const (z₀ := a) 0
  induction h with
  | const c => rw [show (Mer.cst (c : ℂ) : Mer a)′ = 0 from Mer.deriv_algebraMap _]; exact zero
  | I => rw [show (Mer.cst Complex.I : Mer a)′ = 0 from Mer.deriv_algebraMap _]; exact zero
  | pi => rw [show (Mer.cst (Real.pi : ℂ) : Mer a)′ = 0 from Mer.deriv_algebraMap _]; exact zero
  | par => rw [show (Mer.cst (CExpr.val _) : Mer a)′ = 0 from Mer.deriv_algebraMap _]; exact zero
  | var => rw [germX_deriv, Formula.der]; simpa using IsGerm.const (z₀ := a) 1
  | add _ _ iha ihb => rw [map_add]; exact iha.add ihb
  | mul h1 h2 iha ihb => rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, add_comm, mul_comm _ (_′ : Mer a)]; exact (iha.mul h2).add (h1.mul ihb)
  | neg _ ih => rw [map_neg]; exact ih.neg
  | @div _ _ u v h1 h2 iha ihb =>
    have e : (u * v⁻¹)′ = (u′ * v + -(u * v′)) * (v ^ 2)⁻¹ := by
      rcases eq_or_ne v 0 with rfl | hv
      · simp
      · rw [deriv_mul_inv hv, div_eq_mul_inv, sub_eq_add_neg]
    rw [e]; exact ((iha.mul h2).add (h1.mul ihb).neg).div (h2.pow 2)
  | @pow _ u n h1 ih =>
    have e : (u ^ n)′ = Mer.cst ((n : ℚ) : ℂ) * u ^ (n - 1) * u′ := by
      rw [Derivation.leibniz_pow, show (Mer.cst ((n : ℚ) : ℂ) : Mer a) = n by simp]; simp [smul_eq_mul, mul_assoc]
    rw [e]; exact ((IsGerm.const _).mul (h1.pow _)).mul ih
  | exp h1 hz hg hd ih => rw [hd]; exact ih.mul (h1.exp hz hg hd)
  | log h1 _ _ _ hd ih => rw [hd, Differential.logDeriv, div_eq_mul_inv]; exact ih.div h1
  | @root _ u g z n h1 hz h0 hn hg hd ih =>
    have hu : u ≠ 0 := hz.ne_zero h0
    have hg0 : g ≠ 0 := by rintro rfl; rw [zero_pow hn] at hd; exact hu hd.symm
    have hn' : (n : Mer a) ≠ 0 := Nat.cast_ne_zero.2 hn
    have e : g′ = g * u′ * (Mer.cst ((n : ℚ) : ℂ) * u)⁻¹ := by
      have h2 := congrArg (fun a : Mer _ ↦ a′) hd
      simp only [Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul] at h2
      rw [show (Mer.cst ((n : ℚ) : ℂ) : Mer a) = n by simp, ← h2, ← hd, eq_mul_inv_iff_mul_eq₀ (mul_ne_zero hn' (pow_ne_zero _ hg0))]
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
      rw [Nat.succ_sub_one, pow_succ]; ring
    rw [e]; exact ((h1.root hz h0 hn hg hd).mul ih).div ((IsGerm.const _).mul h1)

/-- **A change of the variable keeps "not elementary"**: if `pull v f = f(v) v′` has no elementary antiderivative near `a`, then `f` has none near
the value of `v` at `a`. -/
theorem not_elem_of_pull {v f : Cx} {g : Mer a} (hg : IsGerm a (pull v f) g) (hy : ∃ y, At g y) (h : ¬ LogForm a g) :
    ∃ b, (∃ q, IsGerm a v q ∧ At q b) ∧ NotElemAt f b := by
  cases hg with | add h1 h2 =>
  cases h1 with | @mul _ _ g₁ d h1 hd =>
  cases h2 with | mul h0 h2 =>
  cases h2 with | add h2 h3 =>
  cases h2 with | root h2 hb hb0 _ _ _ =>
  cases h2 with | @add _ _ p _ hp h4 =>
  cases h4
  replace hb := hb.add (At.cst (-((17 / 3 : ℚ) : ℂ)))
  rw [map_neg, add_neg_cancel_right] at hb
  cases h3 with | @root _ d' _ c _ hd' hc hc0 _ _ _ =>
  obtain rfl := hd'.unique hp.der
  obtain rfl := hd.unique hd'
  cases h0
  generalize _ + -((17 / 3 : ℚ) : ℂ) = b at hb
  obtain ⟨φ, an, rfl, hb⟩ := hb
  have hφ : Coord φ a b := ⟨an, hb, by
    have h := At.unique ⟨deriv φ, an.deriv, rfl, rfl⟩ hc
    rwa [h]⟩
  obtain ⟨ψ, hψ, i1, i2⟩ := hφ.exists_inv
  have hx : Mer.comp hψ hφ.germ = germX b := by rw [← comp_id hφ, i1]; rfl
  obtain ⟨y, hy⟩ := hy
  have hv : At g₁ (y * c⁻¹) := by
    have h := hy.mul (hc.inv hc0)
    rwa [Rat.cast_zero, map_zero, zero_mul, add_zero, mul_assoc, mul_inv_cancel₀ (hc.ne_zero hc0), mul_one] at h
  refine ⟨b, ⟨_, hp, φ, an, rfl, hb⟩, _, IsGerm.of_comp hψ hp hx h1, ⟨_, hv.comp hψ⟩, fun hF ↦ h ?_⟩
  have h' := hF.comp hφ hp.elem
  rw [i2] at h'
  convert h' using 1
  rw [Coord.germ]
  simp [mul_comm]

/-! ### Exponentials of logarithms -/

/-- `u = Σ qᵢ aᵢ` for the germs of the formulas `aᵢ`. -/
def SumGerm (a : ℂ) : List (ℚ × Cx) → Mer a → Prop
  | [], u => u = 0
  | (q, e) :: l, u => ∃ w v, IsGerm a e w ∧ SumGerm a l v ∧ u = Mer.cst (q : ℂ) * w + v

lemma SumGerm.append : ∀ {l m : List (ℚ × Cx)} {u : Mer a}, SumGerm a (l ++ m) u → ∃ v w, SumGerm a l v ∧ SumGerm a m w ∧ u = v + w
  | [], m, u, h => ⟨0, u, rfl, h, (zero_add u).symm⟩
  | (q, e) :: l, m, u, h => by
    obtain ⟨w, v, hw, hv, rfl⟩ := h
    obtain ⟨v₁, v₂, h₁, h₂, rfl⟩ := append hv
    exact ⟨_, v₂, ⟨w, v₁, hw, h₁, rfl⟩, h₂, (add_assoc _ _ _).symm⟩

lemma SumGerm.smul {c : ℚ} : ∀ {l : List (ℚ × Cx)} {u : Mer a}, SumGerm a (l.map fun e ↦ (c * e.1, e.2)) u → ∃ v, SumGerm a l v ∧ u = Mer.cst (c : ℂ) * v
  | [], u, h => ⟨0, rfl, by rw [mul_zero]; exact h⟩
  | (q, e) :: l, u, h => by
    obtain ⟨w, v, hw, hv, rfl⟩ := h
    obtain ⟨v', hv', rfl⟩ := smul hv
    exact ⟨_, ⟨w, v', hw, hv', rfl⟩, by push_cast; rw [map_mul]; ring⟩

/-- `linear` keeps the germ. -/
lemma linear_ok : ∀ {f : Cx} {u : Mer a}, SumGerm a (linear f) u → IsGerm a f u := by
  have one : ∀ {f : Cx} {u : Mer a}, SumGerm a [(1, f)] u → IsGerm a f u := by
    rintro f u ⟨w, v, hw, rfl, rfl⟩
    simpa using hw
  intro f
  induction f using linear.induct with
  | case1 f g ihf ihg =>
    intro u h
    rw [linear] at h
    obtain ⟨v, w, hv, hw, rfl⟩ := h.append
    exact (ihf hv).add (ihg hw)
  | case2 f ih =>
    intro u h
    rw [linear, show (fun e : ℚ × Cx ↦ (-e.1, e.2)) = fun e ↦ (-1 * e.1, e.2) by simp] at h
    obtain ⟨v, hv, rfl⟩ := h.smul
    simpa using (ih hv).neg
  | case3 c f ih => intro u h; rw [linear] at h; obtain ⟨v, hv, rfl⟩ := h.smul; exact (IsGerm.const c).mul (ih hv)
  | case4 f c _ ih => intro u h; rw [linear] at h; obtain ⟨v, hv, rfl⟩ := h.smul; rw [mul_comm]; exact (ih hv).mul (.const c); assumption
  | case5 f c ih =>
    intro u h
    rw [linear] at h
    obtain ⟨v, hv, rfl⟩ := h.smul
    rw [mul_comm, Rat.cast_inv, map_inv₀]; exact (ih hv).div (.const c)
  | case6 f => intro u h; unfold linear at h; split at h <;> first | exact one h | simp_all

/-- `g = exp u` near `a`, with the principal value. -/
def ExpOf (g u : Mer a) : Prop := ∃ z, At u z ∧ At g (Complex.exp z) ∧ g′ = u′ * g

lemma ExpOf.mul {g u h v : Mer a} : ExpOf g u → ExpOf h v → ExpOf (g * h) (u + v)
  | ⟨z, h1, h2, h3⟩, ⟨w, k1, k2, k3⟩ => ⟨z + w, h1.add k1, by rw [Complex.exp_add]; exact h2.mul k2, by
    rw [Derivation.leibniz, h3, k3, map_add]; simp only [smul_eq_mul]; ring⟩

lemma ExpOf.neg {g u : Mer a} : ExpOf g u → ExpOf g⁻¹ (-u)
  | ⟨z, h1, h2, h3⟩ => ⟨-z, h1.neg, by rw [Complex.exp_neg]; exact h2.inv (Complex.exp_ne_zero _), by
    have h0 := h2.ne_zero (Complex.exp_ne_zero _)
    rw [Derivation.leibniz_inv, h3, map_neg, smul_eq_mul]; field_simp⟩

/-- The power of a root is the exponential of the logarithm. -/
lemma rootPow_ok {b : Cx} {q : ℚ} {r : Mer a} (h : IsGerm a (.pow (.root b q.den) q.num.natAbs) r) :
    ∃ w, IsGerm a (.log b) w ∧ ExpOf r (Mer.cst ((|q| : ℚ) : ℂ) * w) := by
  cases h with | @pow _ y _ h =>
  cases h with | @root _ u _ z _ h1 hz h0 hd hy hr =>
  obtain ⟨w, hw, hw'⟩ := hz.exists_log h0
  have hy0 : y ≠ 0 := hy.ne_zero (by simp [Complex.cpow_eq_zero_iff, h0])
  have hd' : (q.den : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hd
  have hq : ((|q| : ℚ) : ℂ) * q.den = q.num.natAbs := by
    have : |q| * q.den = q.num.natAbs := by
      rw [← abs_of_pos (Nat.cast_pos (α := ℚ).2 (Nat.pos_of_ne_zero hd)), ← abs_mul, Rat.mul_den_eq_num, ← Int.cast_abs, Int.abs_eq_natAbs]; rfl
    exact_mod_cast this
  refine ⟨w, h1.log hz h0 hw' hw, _, (At.cst _).mul hw', ?_, ?_⟩
  · have e : Complex.exp (((|q| : ℚ) : ℂ) * Complex.log z) = (z ^ ((q.den : ℂ)⁻¹)) ^ q.num.natAbs := by
      rw [Complex.cpow_def_of_ne_zero h0, ← Complex.exp_nat_mul, ← hq]; congr 1; field_simp
    rw [e]; exact hy.pow _
  · have e1 : Differential.logDeriv u = q.den * Differential.logDeriv y := by rw [← hr, Differential.logDeriv_pow]
    have e2 : (y ^ q.num.natAbs)′ = (q.num.natAbs * Differential.logDeriv y) * y ^ q.num.natAbs := by
      rw [← Differential.logDeriv_pow, Differential.logDeriv, div_mul_cancel₀ _ (pow_ne_zero _ hy0)]
    have e3 : (Mer.cst ((|q| : ℚ) : ℂ) : Mer a) * q.den = q.num.natAbs := by
      have := congrArg (Mer.cst (z₀ := a)) hq
      simpa using this
    rw [e2, Derivation.leibniz, show (Mer.cst ((|q| : ℚ) : ℂ) : Mer a)′ = 0 from Mer.deriv_algebraMap _, hw, e1, smul_zero, add_zero, smul_eq_mul,
      ← mul_assoc (Mer.cst _), e3]

lemma expSum_ok : ∀ {l : List (ℚ × Cx)} {g : Mer a}, IsGerm a (expSum true l) g → ∃ u, SumGerm a l u ∧ ExpOf g u
  | [], g, h => by
    rw [expSum] at h
    cases h
    exact ⟨0, rfl, 0, by simpa using At.cst (z₀ := a) 0, by simpa using At.cst (z₀ := a) 1, by simp⟩
  | (q, e) :: l, g, h => by
    have key : ∃ (g₁ g₂ w : Mer a), g = g₁ * g₂ ∧ IsGerm a e w ∧ ExpOf g₁ (Mer.cst (q : ℂ) * w) ∧ IsGerm a (expSum true l) g₂ := by
      unfold expSum at h
      split at h
      · rename_i h'; cases h'
      · rename_i q' b l' h'
        obtain ⟨⟨rfl, rfl⟩, rfl⟩ : (q = q' ∧ e = .log b) ∧ l = l' := by simpa using h'
        cases h with | @mul _ _ g₁ g₂ h1 h2 =>
        simp only [Bool.not_true, Bool.false_eq_true, and_false, ite_false] at h1
        split_ifs at h1 with h0
        · obtain ⟨w, hw, he⟩ := rootPow_ok h1
          refine ⟨g₁, g₂, w, rfl, hw, ?_, h2⟩
          rwa [abs_of_nonneg h0] at he
        · cases h1 with | @div _ _ _ r h3 h1 =>
          cases h3
          obtain ⟨w, hw, he⟩ := rootPow_ok h1
          refine ⟨_, g₂, w, rfl, hw, ?_, h2⟩
          rw [abs_of_neg (not_le.1 h0)] at he
          simpa using he.neg
      · rename_i q' e' l' _ h'
        obtain ⟨⟨rfl, rfl⟩, rfl⟩ : (q = q' ∧ e = e') ∧ l = l' := by simpa using h'
        cases h with | @mul _ _ g₁ g₂ h1 h2 =>
        cases h1 with | @exp _ _ _ z h1 hz hg hd =>
        cases h1 with | mul h0 h1 =>
        cases h0
        exact ⟨g₁, g₂, _, rfl, h1, ⟨z, hz, hg, hd⟩, h2⟩
    obtain ⟨g₁, g₂, w, rfl, hw, h1, h2⟩ := key
    obtain ⟨v, hv, h3⟩ := expSum_ok h2
    exact ⟨_, ⟨w, v, hw, hv, rfl⟩, h1.mul h3⟩

/-- **`expLog` with roots of index `1` keeps the germ.** -/
theorem expLog_ok : ∀ {f : Cx} {g : Mer a}, IsGerm a (expLog true f) g → IsGerm a f g
  | .add _ _, _, .add h1 h2 => (expLog_ok h1).add (expLog_ok h2)
  | .mul _ _, _, .mul h1 h2 => (expLog_ok h1).mul (expLog_ok h2)
  | .div _ _, _, .div h1 h2 => (expLog_ok h1).div (expLog_ok h2)
  | .neg _, _, .neg h1 => (expLog_ok h1).neg
  | .pow _ _, _, .pow n h1 => (expLog_ok h1).pow n
  | .log _, _, .log h1 hz h0 hg hd => (expLog_ok h1).log hz h0 hg hd
  | .root _ _, _, .root h1 hz h0 hn hg hd => (expLog_ok h1).root hz h0 hn hg hd
  | .const _, _, h | .I, _, h | .pi, _, h | .var, _, h | .fn (.par _) _, _, h => h
  | .exp f, g, h => by
    rw [expLog] at h
    split_ifs at h
    · obtain ⟨u, hu, z, hz, hg, hd⟩ := expSum_ok h
      exact (expLog_ok (linear_ok hu)).exp hz hg hd
    · cases h with | exp h1 hz hg hd => exact (expLog_ok h1).exp hz hg hd

/-- `rootsFirst` keeps the germ. -/
theorem rootsFirst_ok {f : Cx} {g : Mer a} (h : IsGerm a (rootsFirst f) g) : IsGerm a f g := by
  unfold rootsFirst at h
  generalize (({} : Info).collect f).roots = l at h
  induction l generalizing g with
  | nil => exact h
  | cons e l ih =>
    obtain ⟨w, n⟩ := e
    rw [List.foldr_cons] at h
    dsimp only at h
    split_ifs at h
    · cases h with | add h1 h2 =>
      cases h1 with | mul h0 h1 =>
      cases h0
      simpa using ih h2
    · exact ih h

/-! ### The verdict -/

/-- "Not elementary" for `pulled f` is right for `f`, near the value of the old variable. -/
theorem decideHere_pulled (hS : RTB.Schanuel.Statement) {f v : Cx} {p : QI} (h : decideHere (pulled f) = .notElem true p v) :
    ∃ b, (∃ q, IsGerm p.toC (pulledVar f) q ∧ At q b) ∧ NotElemAt f b := by
  obtain ⟨-, g, hg, hy, h⟩ := decideHere_notElem hS h
  obtain ⟨b, hb, G, hG, h⟩ := not_elem_of_pull (rootsFirst_ok hg) hy h
  exact ⟨b, hb, G, expLog_ok hG, h⟩

/-- **"Not elementary" is right**: when `decide` says so without the mark, with or without a change of the variable, `f` has no elementary antiderivative
near the value of `v` at `p`, which is the point that `pointText` prints. Schanuel's conjecture is assumed for the constants. -/
theorem decide_notElem (hS : RTB.Schanuel.Statement) {f v : Cx} {t : Bool} {p : QI} (h : decide f t = .notElem true p v) :
    ∃ b, (∃ q, IsGerm p.toC v q ∧ At q b) ∧ NotElemAt f b := by
  have here (h : decideHere f = .notElem true p v) : ∃ b, (∃ q, IsGerm p.toC v q ∧ At q b) ∧ NotElemAt f b := by
    obtain ⟨rfl, h1⟩ := decideHere_notElem hS h
    exact ⟨_, ⟨_, .var, germX_at⟩, h1⟩
  unfold decide at h
  dsimp only at h
  split_ifs at h with h1 h2
  · generalize search _ = r at h
    cases r <;> cases t <;> cases h
  · exact here h
  · generalize decideHere (changes f).f = r at h
    generalize hv : decideHere (pulled f) = w at h
    generalize hr : decideHere f = z at h here
    have last {p' : QI} {v' : Cx} (h : (match z with | .refused _ _ => Verdict.notElem false p' v' | z => z) = .notElem true p v) :
        ∃ b, (∃ q, IsGerm p.toC v q ∧ At q b) ∧ NotElemAt f b := by
      cases z <;> first | exact here h | cases h
    cases r with
    | notElem _ p' v' =>
      cases w with
      | notElem s p'' v'' =>
        cases s with
        | true => cases h; exact decideHere_pulled hS hv
        | false => exact last h
      | elem _ | elemOnly _ _ => cases h
      | _ => exact last h
    | _ => cases h

end VerifiedRisch.Formula
