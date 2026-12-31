import VerifiedRisch.ElemGerm
import VerifiedRisch.Formula

/-!
# The reader is right

`IsGerm z₀ f g`: near `z₀`, the formula `f` is the germ `g`, with principal values of logarithms and roots at `z₀`. There is at most one such germ
(`IsGerm.unique`).

`read_ok`: the expression that `read` returns has this germ as its value, for the germs of the steps that `towerAt_decide` gives.
-/

open Polynomial Differential

namespace VerifiedRisch.Formula

open RTB.Germ

/-- **The germ of a formula at `z₀`**: analytic branches with the principal value at `z₀`. The argument of a logarithm or a root is not `0` there. -/
inductive IsGerm (z₀ : ℂ) : Cx → Mer z₀ → Prop
  | const (c : ℚ) : IsGerm z₀ (.const c) (Mer.cst c)
  | I : IsGerm z₀ .I (Mer.cst Complex.I)
  | pi : IsGerm z₀ .pi (Mer.cst Real.pi)
  | var : IsGerm z₀ .var (germX z₀)
  | par {i : ℕ} {c : CExpr} (a : Cx) : parConst i = some c → IsGerm z₀ (.fn (.par i) a) (Mer.cst c.val)
  | add {a b u v} : IsGerm z₀ a u → IsGerm z₀ b v → IsGerm z₀ (.add a b) (u + v)
  | mul {a b u v} : IsGerm z₀ a u → IsGerm z₀ b v → IsGerm z₀ (.mul a b) (u * v)
  | neg {a u} : IsGerm z₀ a u → IsGerm z₀ (.neg a) (-u)
  | div {a b u v} : IsGerm z₀ a u → IsGerm z₀ b v → IsGerm z₀ (.div a b) (u * v⁻¹)
  | pow {a u} (n : ℕ) : IsGerm z₀ a u → IsGerm z₀ (.pow a n) (u ^ n)
  | exp {a u g} {z : ℂ} : IsGerm z₀ a u → At u z → At g (Complex.exp z) → g′ = u′ * g → IsGerm z₀ (.exp a) g
  | log {a u g} {z : ℂ} : IsGerm z₀ a u → At u z → z ≠ 0 → At g (Complex.log z) → g′ = Differential.logDeriv u → IsGerm z₀ (.log a) g
  | root {a u g} {z : ℂ} {n : ℕ} : IsGerm z₀ a u → At u z → z ≠ 0 → n ≠ 0 → At g (z ^ ((n : ℂ)⁻¹)) → g ^ n = u → IsGerm z₀ (.root a n) g

variable {z₀ : ℂ}

lemma _root_.VerifiedRisch.At.pow {a : Mer z₀} {y : ℂ} (h : At a y) (n : ℕ) : At (a ^ n) (y ^ n) := by
  induction n with
  | zero => simpa using At.cst (z₀ := z₀) 1
  | succ n ih => rw [pow_succ, pow_succ]; exact ih.mul h

lemma _root_.VerifiedRisch.At.zpow {a : Mer z₀} {y : ℂ} (h : At a y) (hy : y ≠ 0) : ∀ k : ℤ, At (a ^ k) (y ^ k)
  | .ofNat n => by simpa using h.pow n
  | .negSucc n => by rw [zpow_negSucc, zpow_negSucc]; exact (h.pow _).inv (pow_ne_zero _ hy)

lemma _root_.VerifiedRisch.At.unique {a : Mer z₀} {y z : ℂ} (hy : At a y) (hz : At a z) : y = z := by
  obtain ⟨f, hf, rfl, rfl⟩ := hy
  obtain ⟨g, hg, h, rfl⟩ := hz
  rw [Mer.mk_eq_mk] at h
  exact tendsto_nhds_unique ((hf.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' h) (hg.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)

/-- Two germs that differ by a constant factor and have the same value `≠ 0` are equal. -/
lemma _root_.VerifiedRisch.At.eq_of_div {a b : Mer z₀} {y : ℂ} (ha : At a y) (hb : At b y) (hy : y ≠ 0) (h : (a * b⁻¹)′ = 0) : a = b := by
  have h1 := (ha.mul (hb.inv hy)).const h
  rw [mul_inv_cancel₀ hy, map_one] at h1
  exact mul_inv_eq_one₀ (hb.ne_zero hy) |>.1 h1

lemma deriv_mul_inv {a b : Mer z₀} (hb : b ≠ 0) : (a * b⁻¹)′ = (a′ * b - a * b′) / b ^ 2 := by
  rw [← div_eq_mul_inv, Derivation.leibniz_div]; simp [smul_eq_mul]; field_simp

/-- **A formula has at most one germ.** -/
theorem IsGerm.unique {f : Cx} {g h : Mer z₀} (hg : IsGerm z₀ f g) (hh : IsGerm z₀ f h) : g = h := by
  induction hg generalizing h with
  | const | I | pi | var => cases hh; rfl
  | par _ h1 => cases hh with | par _ h2 => cases h1.symm.trans h2; rfl
  | add _ _ iha ihb => cases hh with | add ha hb => rw [iha ha, ihb hb]
  | mul _ _ iha ihb => cases hh with | mul ha hb => rw [iha ha, ihb hb]
  | div _ _ iha ihb => cases hh with | div ha hb => rw [iha ha, ihb hb]
  | neg _ ih => cases hh with | neg ha => rw [ih ha]
  | pow n _ ih => cases hh with | pow _ ha => rw [ih ha]
  | exp _ hz hg hd ih =>
    cases hh with
    | exp ha hz' hg' hd' =>
      obtain rfl := ih ha
      obtain rfl := At.unique hz hz'
      refine At.eq_of_div hg hg' (Complex.exp_ne_zero _) ?_
      rw [deriv_mul_inv (hg'.ne_zero (Complex.exp_ne_zero _)), hd, hd']; ring
  | log _ hz h0 hg hd ih =>
    cases hh with
    | log ha hz' h0' hg' hd' =>
      obtain rfl := ih ha
      obtain rfl := At.unique hz hz'
      have h1 := (hg.add hg'.neg).const (by rw [map_add, Derivation.map_neg, hd, hd', add_neg_cancel])
      rwa [add_neg_cancel, map_zero, add_neg_eq_zero] at h1
  | @root a u g z n _ hz h0 hn hg hd ih =>
    cases hh with
    | @root _ _ _ _ _ ha hz' h0' hn' hg' hd' =>
      obtain rfl := ih ha
      obtain rfl := At.unique hz hz'
      have hr : z ^ ((n : ℂ)⁻¹) ≠ 0 := by simp [Complex.cpow_eq_zero_iff, h0]
      refine At.eq_of_div hg hg' hr ?_
      have h1 : (g * h⁻¹) ^ n = 1 := by
        rw [mul_pow, inv_pow, hd, hd', mul_inv_cancel₀ (hz.ne_zero h0)]
      have h2 := congrArg (fun a : Mer z₀ ↦ a′) h1
      simp only [Derivation.leibniz_pow, Derivation.map_one_eq_zero, smul_eq_mul, nsmul_eq_mul] at h2
      have h3 : g * h⁻¹ ≠ 0 := mul_ne_zero (hg.ne_zero hr) (inv_ne_zero (hg'.ne_zero hr))
      rcases mul_eq_zero.1 h2 with h2 | h2
      · exact absurd h2 (by exact_mod_cast hn)
      · exact (mul_eq_zero.1 h2).resolve_left (pow_ne_zero _ h3)

/-! ### Constants and factors -/

lemma repeat_val (u : CExpr) (n : ℕ) : (n.repeat (CExpr.cmul u) (.num (1, 0))).val = u.val ^ n := by
  induction n with
  | zero => simp [Nat.repeat, CExpr.val, QI.toC_rat]
  | succ n ih => rw [Nat.repeat, CExpr.cmul_val, ih, pow_succ']

lemma root_val {u : CExpr} (h : u.val ≠ 0) (n : ℕ) : (u.expLogMul (1 / n, 0)).val = u.val ^ ((n : ℂ)⁻¹) := by
  rw [CExpr.expLogMul_val, QI.toC_rat, Complex.cpow_def_of_ne_zero h]; push_cast; rw [one_div]

section

variable (hS : RTB.Schanuel.Statement)
include hS

/-- `valueAt none` gives the value of a constant formula. -/
lemma valueConst_ok : ∀ {f : Cx} {c : CExpr}, valueAt none f = some c → IsGerm z₀ f (Mer.cst c.val)
  | .const q, c, h => by
    cases h
    have : ((CExpr.num (q, 0)).val) = (q : ℂ) := by rw [CExpr.val, QI.toC_rat]
    rw [this]; exact .const q
  | .I, c, h => by cases h; simpa using IsGerm.I (z₀ := z₀)
  | .pi, c, h => by cases h; simpa using IsGerm.pi (z₀ := z₀)
  | .add a b, c, h => by
    obtain ⟨u, hu, v, hv, rfl⟩ : ∃ u, valueAt none a = some u ∧ ∃ v, valueAt none b = some v ∧ CExpr.cadd u v = c := by
      simpa [valueAt, Option.bind_eq_some_iff] using h
    rw [CExpr.cadd_val, map_add]; exact (valueConst_ok hu).add (valueConst_ok hv)
  | .mul a b, c, h => by
    obtain ⟨u, hu, v, hv, rfl⟩ : ∃ u, valueAt none a = some u ∧ ∃ v, valueAt none b = some v ∧ CExpr.cmul u v = c := by
      simpa [valueAt, Option.bind_eq_some_iff] using h
    rw [CExpr.cmul_val, map_mul]; exact (valueConst_ok hu).mul (valueConst_ok hv)
  | .div a b, c, h => by
    obtain ⟨u, hu, v, hv, _, rfl⟩ : ∃ u, valueAt none a = some u ∧ ∃ v, valueAt none b = some v ∧ v.nz = true ∧ CExpr.cmul u (.cinv v) = c := by
      simpa [valueAt, Option.bind_eq_some_iff] using h
    rw [CExpr.cmul_val, CExpr.cinv_val, map_mul, map_inv₀]; exact (valueConst_ok hu).div (valueConst_ok hv)
  | .neg a, c, h => by
    obtain ⟨u, hu, rfl⟩ : ∃ u, valueAt none a = some u ∧ CExpr.cneg u = c := by simpa [valueAt, Option.bind_eq_some_iff] using h
    rw [CExpr.cneg_val, map_neg]; exact (valueConst_ok hu).neg
  | .pow a n, c, h => by
    obtain ⟨u, hu, rfl⟩ : ∃ u, valueAt none a = some u ∧ n.repeat (CExpr.cmul u) (.num (1, 0)) = c := by
      simpa [valueAt, Option.bind_eq_some_iff] using h
    rw [repeat_val, map_pow]; exact (valueConst_ok hu).pow n
  | .exp a, c, h => by
    obtain ⟨u, hu, rfl⟩ : ∃ u, valueAt none a = some u ∧ CExpr.cexp u = c := by simpa [valueAt, Option.bind_eq_some_iff] using h
    rw [CExpr.cexp_val]
    exact .exp (valueConst_ok hu) (.cst _) (.cst _) (by rw [cstOf_deriv', cstOf_deriv', zero_mul])
  | .log a, c, h => by
    obtain ⟨u, hu, h1, rfl⟩ : ∃ u, valueAt none a = some u ∧ u.nz = true ∧ CExpr.clog u = c := by
      simpa [valueAt, Option.bind_eq_some_iff] using h
    rw [CExpr.clog_val]
    exact .log (valueConst_ok hu) (.cst _) (CExpr.nz_spec hS h1) (.cst _) (by rw [cstOf_deriv', Differential.logDeriv, cstOf_deriv', zero_div])
  | .root a n, c, h => by
    obtain ⟨u, hu, ⟨h0, h1⟩, rfl⟩ : ∃ u, valueAt none a = some u ∧ (n ≠ 0 ∧ u.nz = true) ∧ CExpr.expLogMul u (1 / n, 0) = c := by
      simpa [valueAt, Option.bind_eq_some_iff] using h
    have h1 := CExpr.nz_spec hS h1
    rw [root_val h1]
    refine .root (valueConst_ok hu) (.cst _) h1 h0 (.cst _) ?_
    rw [← map_pow, Complex.cpow_nat_inv_pow _ h0]
  | .fn (.par i) a, c, h => .par a h
  | .var, _, h => by cases h
  | .fn f _, _, h => by cases f <;> first | exact .par _ h | cases h
where
  cstOf_deriv' (c : ℂ) : (Mer.cst c : Mer z₀)′ = 0 := Mer.deriv_algebraMap c

/-- `readConst` gives the value. -/
lemma readConst_ok {f : Cx} {c : CExpr} (h : readConst f = some c) : IsGerm z₀ f (Mer.cst c.val) := valueConst_ok hS h

end

lemma IsGerm.mul_inv {a b : Cx} {g : Mer z₀} (h : IsGerm z₀ (.mul a b) g) : ∃ u v, IsGerm z₀ a u ∧ IsGerm z₀ b v ∧ g = u * v := by
  cases h with | mul ha hb => exact ⟨_, _, ha, hb, rfl⟩

/-- The rational factor in front. -/
lemma split_ok (f : Cx) : ∀ {g : Mer z₀}, IsGerm z₀ f g → ∃ w, IsGerm z₀ (split f).2 w ∧ g = Mer.cst ((split f).1 : ℂ) * w := by
  induction f using split.induct with
  | case1 a ih =>
    intro g h
    cases h with | neg h =>
    obtain ⟨w, hw, rfl⟩ := ih h
    exact ⟨w, by simpa [split] using hw, by simp [split]⟩
  | case2 c a ih =>
    intro g h
    cases h with | mul hc h =>
    cases hc
    obtain ⟨w, hw, rfl⟩ := ih h
    exact ⟨w, by simpa [split] using hw, by simp [split, mul_assoc]⟩
  | case3 a c h ih =>
    intro g h
    cases h with | mul h hc =>
    cases hc
    obtain ⟨w, hw, rfl⟩ := ih h
    refine ⟨w, by simpa [split] using hw, by simp [split]; ring⟩
  | case4 a c ih =>
    intro g h
    cases h with | div h hc =>
    cases hc
    obtain ⟨w, hw, rfl⟩ := ih h
    refine ⟨w, by simpa [split] using hw, by simp [split]; field_simp⟩
  | case5 a b h1 h2 iha ihb =>
    intro g h
    cases h with | mul ha hb =>
    obtain ⟨u, hu, rfl⟩ := iha ha
    obtain ⟨v, hv, rfl⟩ := ihb hb
    refine ⟨u * v, by simpa [split] using hu.mul hv, by simp [split]; ring⟩
  | case6 =>
    intro g h
    cases h
    exact ⟨_, by simpa [split] using IsGerm.const (z₀ := z₀) 0, by simp [split]⟩
  | case7 c hc =>
    intro g h
    cases h
    exact ⟨_, by simpa [split, hc] using IsGerm.const (z₀ := z₀) 1, by simp [split, hc]⟩
  | case8 a =>
    intro g h
    refine ⟨g, ?_, ?_⟩ <;> rw [split] <;> simp_all

/-! ### The reader -/

section Reader

variable {α β : Type}

lemma bind_ok {m : ReadM α} {f : α → ReadM β} {st : State} {r : β × State} :
    (m >>= f).run st = .ok r ↔ ∃ p, m.run st = .ok p ∧ (f p.1).run p.2 = .ok r := by
  show (m.run st >>= fun p ↦ (f p.1).run p.2) = _ ↔ _
  cases m.run st <;> simp [bind, Except.bind]

lemma pure_ok {a : α} {st : State} {r : α × State} : (pure a : ReadM α).run st = .ok r ↔ (a, st) = r := by
  show Except.ok (a, st) = _ ↔ _; simp

lemma get_ok {st : State} {r : State × State} (h : (get : ReadM State).run st = .ok r) : r = (st, st) := by
  simpa [get, getThe, MonadStateOf.get, StateT.get, StateT.run, pure, Except.pure] using h.symm

lemma throw_ok {e : String} {st : State} {r : α × State} : ¬ (throw e : ReadM α).run st = .ok r := by
  show ¬ Except.error e = _; simp

/-- The factor that belongs to `v` in the exponents. -/
def Info.gcdOf (i : Info) (v : Cx) : ℚ := (i.exps.find? (·.1 = v)).elim 1 (·.2)

/-- What is known of the germ of a step. -/
def AtomOk (i : Info) : Atom → Mer z₀ → Prop
  | .exp v, g => ∃ (w : Mer z₀) (z : ℂ), IsGerm z₀ v w ∧ At w z ∧ At g (Complex.exp (i.gcdOf v * z)) ∧ g′ = Mer.cst (i.gcdOf v : ℂ) * w′ * g
  | .log u, g => IsGerm z₀ (.log u) g
  | .root a m, g => ∃ (u : Mer z₀) (z : ℂ), IsGerm z₀ a u ∧ At u z ∧ z ≠ 0 ∧ At g (z ^ ((m : ℂ)⁻¹)) ∧ g ^ m = u

/-- The steps so far have the germs `s`. -/
def StateOk (s : ℕ → Mer z₀) (st : State) : Prop := ∀ i a t, st.steps[i]? = some (a, t) → AtomOk st.info a (s i)

/-- `st'` has the steps of `st` and more. -/
def Ext (st st' : State) : Prop := st'.info = st.info ∧ st.steps.toList <+: st'.steps.toList

lemma Ext.refl (st : State) : Ext st st := ⟨rfl, List.prefix_rfl⟩

lemma Ext.trans {a b c : State} (h : Ext a b) (h' : Ext b c) : Ext a c := ⟨h'.1.trans h.1, h.2.trans h'.2⟩

/-- The steps of a state. -/
def State.list (st : State) : List (TStep CExpr) := st.steps.toList.map (·.2.step)

lemma Ext.list {a b : State} (h : Ext a b) : a.list <+: b.list := h.2.map _

lemma stepFor_ok {a : Atom} {t : Step} {st : State} {r : ℕ × State} (h : (stepFor a t).run st = .ok r) :
    Ext st r.2 ∧ ∀ {ts : List (TStep CExpr)} {s : ℕ → Mer z₀}, r.2.list <+: ts → StateOk s st → (ts[r.1]? = some t.step → AtomOk st.info a (s r.1)) →
      StateOk s r.2 ∧ AtomOk st.info a (s r.1) := by
  simp only [stepFor, bind_ok] at h
  obtain ⟨p, hp, h⟩ := h
  obtain rfl := get_ok hp
  dsimp only at h
  split at h
  · rename_i i hi
    cases (pure_ok.1 h)
    obtain ⟨hlt, h1, -⟩ := Array.findIdx?_eq_some_iff_getElem.1 hi
    refine ⟨.refl _, fun {ts s} _ hs _ ↦ ⟨hs, ?_⟩⟩
    have h1 : st.steps[i].1 = a := by simpa using h1
    exact h1 ▸ hs i _ _ (Array.getElem?_eq_getElem hlt)
  · obtain ⟨p, hp, h⟩ := bind_ok.1 h
    obtain rfl : ((), { st with steps := st.steps.push (a, t) }) = p := by
      simpa [set, StateT.set, StateT.run, pure, Except.pure] using hp
    cases (pure_ok.1 h)
    refine ⟨⟨rfl, by simp⟩, fun {ts s} hts hs hnew ↦ ?_⟩
    have h1 : AtomOk st.info a (s st.steps.size) := by
      refine hnew ?_
      obtain ⟨l, rfl⟩ := hts
      simp [State.list]
    refine ⟨fun i b u hi ↦ ?_, h1⟩
    rw [Array.getElem?_push] at hi
    split_ifs at hi with h2
    · cases hi; exact h2 ▸ h1
    · exact hs i b u hi

variable (hS : RTB.Schanuel.Statement) {x₀ : CExpr} {v : ℕ → CExpr} {s : ℕ → Mer x₀.val} {ts : List (TStep CExpr)}

local notation "V" => Ex.val (cstOf x₀.val) (germX x₀.val) s

/-- The germs `s` solve the equations of the steps, with the values `v` at `x₀`. -/
structure Solves (x₀ : CExpr) (v : ℕ → CExpr) (s : ℕ → Mer x₀.val) (ts : List (TStep CExpr)) : Prop where
  val : ∀ i, At (s i) (v i).val
  at_eq : ∀ (i : ℕ) (t : TStep CExpr), ts[i]? = some t → t.at x₀ v i = some (v i)
  holds : ∀ (i : ℕ) (t : TStep CExpr), ts[i]? = some t → t.Holds (cstOf x₀.val) (germX x₀.val) s i

include hS

/-- A step `exp u`. -/
lemma Solves.exp (h : Solves x₀ v s ts) {i : ℕ} {u : Ex CExpr} (hi : ts[i]? = some (.exp u)) :
    ∃ z, At (V u) z ∧ At (s i) (Complex.exp z) ∧ (s i)′ = (V u)′ * s i := by
  have h1 := h.at_eq i _ hi
  simp only [TStep.at] at h1
  split_ifs at h1 with h2
  rw [Ex.good, Bool.and_eq_true] at h2
  have h3 := Option.some.inj h1
  exact ⟨_, Ex.at_val hS h.val h2.2, by rw [← CExpr.cexp_val, h3]; exact h.val i, (h.holds i _ hi).2⟩

/-- A step `log u`. -/
lemma Solves.log (h : Solves x₀ v s ts) {i : ℕ} {u : Ex CExpr} (hi : ts[i]? = some (.log u)) :
    ∃ z, At (V u) z ∧ z ≠ 0 ∧ At (s i) (Complex.log z) ∧ (s i)′ = Differential.logDeriv (V u) := by
  have h1 := h.at_eq i _ hi
  simp only [TStep.at] at h1
  split_ifs at h1 with h2
  rw [Bool.and_eq_true, Ex.good, Bool.and_eq_true] at h2
  have h3 := Option.some.inj h1
  exact ⟨_, Ex.at_val hS h.val h2.1.2, CExpr.nz_spec hS h2.2, by rw [← CExpr.clog_val, h3]; exact h.val i, h.holds i _ hi⟩

/-- A step for `ᵐ√u`. -/
lemma Solves.root (h : Solves x₀ v s ts) {i m : ℕ} {u : Ex CExpr} (hm : m ≠ 0)
    (hi : ts[i]? = some (.root (.neg u :: (List.replicate (m - 1) (.rat 0) ++ [.rat 1])))) :
    ∃ z, At (V u) z ∧ z ≠ 0 ∧ At (s i) (z ^ ((m : ℂ)⁻¹)) ∧ s i ^ m = V u := by
  have hr : radical (.neg u :: (List.replicate (m - 1) (.rat 0) ++ [.rat 1])) = some (.neg u, m, .rat 1) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
    cases m with
    | zero => simp [radical]
    | succ m =>
      have h1 : (Ex.rat 0 :: (List.replicate m (Ex.rat 0) ++ [Ex.rat 1]) : List (Ex CExpr)).dropLast = List.replicate (m + 1) (.rat 0) := by
        rw [← List.cons_append, ← List.replicate_succ, List.dropLast_concat]
      simp [radical, List.replicate_succ, h1]
  have h1 := h.at_eq i _ hi
  simp only [TStep.at, hr] at h1
  split_ifs at h1 with h2
  simp only [Ex.good, Bool.and_eq_true] at h2
  have h3 := Option.some.inj h1
  obtain ⟨⟨⟨⟨-, h4⟩, -⟩, -⟩, h5⟩ := h2
  have h5 := CExpr.nz_spec hS h5
  have h6 : (CExpr.cneg (.cmul ((Ex.neg u).at x₀ v) (.cinv ((Ex.rat 1).at x₀ v)))).val = (u.at x₀ v).val := by
    simp [Ex.at, CExpr.val, QI.toC_rat]
  rw [h6] at h5
  refine ⟨_, Ex.at_val hS h.val (e := u) h4, h5, ?_, ?_⟩
  · have := h.val i
    rw [← h3, CExpr.cexp_val, CExpr.cmul_val, CExpr.clog_val, h6] at this
    rw [Complex.cpow_def_of_ne_zero h5]
    simpa [CExpr.val, QI.toC_rat] using this
  · have h7 := h.holds i _ hi
    rw [TStep.Holds, (radical_val hr _).2] at h7
    simp only [Ex.val, Rat.cast_one, one_mul] at h7
    linear_combination h7

omit hS in
lemma zpow_val (e : Ex CExpr) : ∀ k : ℤ, V (zpow e k) = V e ^ k
  | .ofNat n => by rw [zpow, pow_val]; simp
  | .negSucc n => by rw [zpow, Ex.val, pow_val, zpow_negSucc]

/-- A constant subformula. -/
lemma read_const_ok {f : Cx} {st : State} {r : Ex CExpr × State} (hr : (do return .const (← read.const f) : ReadM (Ex CExpr)).run st = .ok r) :
    Ext st r.2 ∧ (r.2.list <+: ts → StateOk s st → StateOk s r.2 ∧ IsGerm x₀.val f (V r.1)) := by
  obtain ⟨p, hp, hr⟩ := bind_ok.1 hr
  cases pure_ok.1 hr
  rw [read.const] at hp
  split at hp
  · rename_i c hc
    cases pure_ok.1 hp
    exact ⟨.refl _, fun _ h1 ↦ ⟨h1, readConst_ok hS hc⟩⟩
  · exact absurd hp throw_ok

/-- **`read` is right**: the expression has the germ of the formula as its value. -/
theorem read_ok (h : Solves x₀ v s ts) : ∀ (f : Cx) {st : State} {r : Ex CExpr × State}, (read f).run st = .ok r →
    Ext st r.2 ∧ (r.2.list <+: ts → StateOk s st → StateOk s r.2 ∧ IsGerm x₀.val f (V r.1))
  | .var, st, r, hr => by
    cases pure_ok.1 hr
    exact ⟨.refl _, fun _ h1 ↦ ⟨h1, .var⟩⟩
  | .const c, st, r, hr => by
    cases pure_ok.1 hr
    refine ⟨.refl _, fun _ h1 ↦ ⟨h1, ?_⟩⟩
    have := IsGerm.const (z₀ := x₀.val) c
    rwa [map_ratCast] at this
  | .I, st, r, hr => by
    cases pure_ok.1 hr
    exact ⟨.refl _, fun _ h1 ↦ ⟨h1, readConst_ok hS (f := .I) rfl⟩⟩
  | .pi, st, r, hr => by
    cases pure_ok.1 hr
    exact ⟨.refl _, fun _ h1 ↦ ⟨h1, readConst_ok hS (f := .pi) rfl⟩⟩
  | .add a b, st, r, hr => by
    obtain ⟨p, hp, hr⟩ := bind_ok.1 hr
    obtain ⟨q, hq, hr⟩ := bind_ok.1 hr
    cases pure_ok.1 hr
    obtain ⟨e1, k1⟩ := read_ok h a hp
    obtain ⟨e2, k2⟩ := read_ok h b hq
    refine ⟨e1.trans e2, fun ht h1 ↦ ?_⟩
    obtain ⟨h2, h3⟩ := k1 (e2.list.trans ht) h1
    obtain ⟨h4, h5⟩ := k2 ht h2
    exact ⟨h4, h3.add h5⟩
  | .mul a b, st, r, hr => by
    obtain ⟨p, hp, hr⟩ := bind_ok.1 hr
    obtain ⟨q, hq, hr⟩ := bind_ok.1 hr
    cases pure_ok.1 hr
    obtain ⟨e1, k1⟩ := read_ok h a hp
    obtain ⟨e2, k2⟩ := read_ok h b hq
    refine ⟨e1.trans e2, fun ht h1 ↦ ?_⟩
    obtain ⟨h2, h3⟩ := k1 (e2.list.trans ht) h1
    obtain ⟨h4, h5⟩ := k2 ht h2
    exact ⟨h4, h3.mul h5⟩
  | .div a b, st, r, hr => by
    obtain ⟨p, hp, hr⟩ := bind_ok.1 hr
    obtain ⟨q, hq, hr⟩ := bind_ok.1 hr
    cases pure_ok.1 hr
    obtain ⟨e1, k1⟩ := read_ok h a hp
    obtain ⟨e2, k2⟩ := read_ok h b hq
    refine ⟨e1.trans e2, fun ht h1 ↦ ?_⟩
    obtain ⟨h2, h3⟩ := k1 (e2.list.trans ht) h1
    obtain ⟨h4, h5⟩ := k2 ht h2
    exact ⟨h4, h3.div h5⟩
  | .neg a, st, r, hr => by
    obtain ⟨p, hp, hr⟩ := bind_ok.1 hr
    cases pure_ok.1 hr
    obtain ⟨e1, k1⟩ := read_ok h a hp
    exact ⟨e1, fun ht h1 ↦ ⟨(k1 ht h1).1, (k1 ht h1).2.neg⟩⟩
  | .pow a n, st, r, hr => by
    obtain ⟨p, hp, hr⟩ := bind_ok.1 hr
    cases pure_ok.1 hr
    obtain ⟨e1, k1⟩ := read_ok h a hp
    refine ⟨e1, fun ht h1 ↦ ⟨(k1 ht h1).1, ?_⟩⟩
    rw [pow_val]; exact (k1 ht h1).2.pow n
  | .exp a, st, r, hr => by
    rw [read] at hr
    split_ifs at hr with hv
    · exact read_const_ok hS hr
    obtain ⟨p, hp, hr⟩ := bind_ok.1 hr
    obtain ⟨e1, k1⟩ := read_ok h a hp
    rcases hsp : split a with ⟨q, w⟩
    rw [hsp] at hr
    obtain ⟨p', hp', hr⟩ := bind_ok.1 hr
    obtain rfl := get_ok hp'
    have hgd : (List.find? (fun x ↦ Decidable.decide (x.1 = w)) p.2.info.exps).elim 1 (fun x ↦ x.2) = p.2.info.gcdOf w := rfl
    dsimp only at hr
    rw [hgd] at hr
    set g := p.2.info.gcdOf w with hg
    split_ifs at hr with hc
    · obtain ⟨_, h1, -⟩ := bind_ok.1 hr
      exact absurd h1 throw_ok
    simp only [not_or, not_not] at hc
    obtain ⟨hq, hg0, hk⟩ := hc
    obtain ⟨j, hj, hr⟩ := bind_ok.1 hr
    cases pure_ok.1 hr
    obtain ⟨e2, k2⟩ := stepFor_ok hj (z₀ := x₀.val)
    refine ⟨e1.trans e2, fun ht h1 ↦ ?_⟩
    obtain ⟨h2, h3⟩ := k1 (e2.list.trans ht) h1
    obtain ⟨y, hy, hy'⟩ := split_ok a h3
    rw [hsp] at hy hy'
    dsimp only at hy hy'
    have hg' : ((g : ℚ) : ℂ) ≠ 0 := by exact_mod_cast hg0
    have hq' : ((q : ℚ) : ℂ) ≠ 0 := by exact_mod_cast hq
    obtain ⟨h4, y₁, z, b1, b2, b3, b4⟩ := k2 ht h2 fun hi ↦ by
      obtain ⟨z, a1, a2, a3⟩ := h.exp hS hi
      have h5 : V (.mul (.rat (g / q)) p.1) = Mer.cst (g : ℂ) * y := by
        rw [Ex.val, hy', Ex.val, ← map_ratCast (Mer.cst (z₀ := x₀.val)), ← mul_assoc, ← map_mul]
        congr 2
        push_cast
        field_simp
      rw [h5] at a1 a3
      refine ⟨y, (g : ℂ)⁻¹ * z, hy, ?_, ?_, ?_⟩
      · have := (At.cst (z₀ := x₀.val) (g : ℂ)⁻¹).mul a1
        rwa [← mul_assoc, ← map_mul, inv_mul_cancel₀ hg', map_one, one_mul] at this
      · rwa [mul_inv_cancel_left₀ hg']
      · rw [a3, Derivation.leibniz, show (Mer.cst (g : ℂ) : Mer x₀.val)′ = 0 from Mer.deriv_algebraMap _]
        simp [hg]
    obtain rfl := hy.unique b1
    refine ⟨h4, ?_⟩
    have hk' : ((q / g).num : ℂ) * g = q := by
      have : ((q / g).num : ℚ) = q / g := by
        conv_rhs => rw [← Rat.num_div_den (q / g), hk]
        simp
      have h6 : ((q / g).num : ℚ) * g = q := by rw [this]; field_simp
      exact_mod_cast h6
    have hs := b3.ne_zero (Complex.exp_ne_zero _)
    have h7 := b3.zpow (Complex.exp_ne_zero _) (q / g).num
    rw [← Complex.exp_int_mul, ← mul_assoc, hk'] at h7
    have h8 : At (V p.1) (q * z) := hy' ▸ (At.cst _).mul b2
    rw [zpow_val]
    refine .exp h3 h8 h7 ?_
    rw [Derivation.leibniz_zpow, Ex.val, b4, hy', Derivation.leibniz, show (Mer.cst (q : ℂ) : Mer x₀.val)′ = 0 from Mer.deriv_algebraMap _, ← hk',
      map_mul, map_intCast, zpow_sub_one₀ hs]
    simp only [smul_eq_mul, zsmul_eq_mul, mul_zero, add_zero]
    field_simp
    rw [hg, mul_comm]
  | .log a, st, r, hr => by
    rw [read] at hr
    split_ifs at hr with hv
    · exact read_const_ok hS hr
    obtain ⟨p, hp, hr⟩ := bind_ok.1 hr
    obtain ⟨q, hq, hr⟩ := bind_ok.1 hr
    cases pure_ok.1 hr
    obtain ⟨e1, k1⟩ := read_ok h a hp
    obtain ⟨e2, k2⟩ := stepFor_ok hq (z₀ := x₀.val)
    refine ⟨e1.trans e2, fun ht h1 ↦ ?_⟩
    obtain ⟨h2, h3⟩ := k1 (e2.list.trans ht) h1
    refine k2 ht h2 fun hi ↦ ?_
    obtain ⟨z, a1, a2, a3, a4⟩ := h.log hS hi
    exact .log h3 a1 a2 a3 a4
  | .root a n, st, r, hr => by
    rw [read] at hr
    dsimp only at hr
    by_cases hn : n = 0
    · rw [ite_eq_left hn] at hr
      obtain ⟨_, h1, -⟩ := bind_ok.1 hr
      exact absurd h1 throw_ok
    rw [ite_eq_right hn] at hr
    split_ifs at hr with hv
    · exact read_const_ok hS hr
    obtain ⟨p, hp, hr⟩ := bind_ok.1 hr
    obtain ⟨e1, k1⟩ := read_ok h a hp
    obtain ⟨p', hp', hr⟩ := bind_ok.1 hr
    obtain rfl := get_ok hp'
    dsimp only at hr
    generalize (List.find? (fun x ↦ Decidable.decide (x.1 = a)) p.2.info.roots).elim n (fun x ↦ x.2) = m at hr
    split_ifs at hr with hc
    · obtain ⟨_, h1, -⟩ := bind_ok.1 hr
      exact absurd h1 throw_ok
    simp only [not_or, not_not] at hc
    obtain ⟨hm, hmn⟩ := hc
    obtain ⟨j, hj, hr⟩ := bind_ok.1 hr
    cases pure_ok.1 hr
    obtain ⟨e2, k2⟩ := stepFor_ok hj (z₀ := x₀.val)
    refine ⟨e1.trans e2, fun ht h1 ↦ ?_⟩
    obtain ⟨h2, h3⟩ := k1 (e2.list.trans ht) h1
    obtain ⟨h4, u, z, b1, b2, b3, b4, b5⟩ := k2 ht h2 fun hi ↦ by
      obtain ⟨z, a1, a2, a3, a4⟩ := h.root hS hm hi
      exact ⟨_, z, h3, a1, a2, a3, a4⟩
    obtain rfl := h3.unique b1
    refine ⟨h4, ?_⟩
    obtain ⟨k, rfl⟩ := Nat.dvd_of_mod_eq_zero hmn
    have hk : k ≠ 0 := by rintro rfl; exact hm (mul_zero _)
    rw [Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hn), pow_val]
    refine .root h3 b2 b3 hn ?_ (by rw [Ex.val, ← pow_mul, mul_comm, b5])
    have := b4.pow k
    rwa [← Complex.cpow_nat_mul, show (k : ℂ) * ((n * k : ℕ) : ℂ)⁻¹ = (n : ℂ)⁻¹ by
      have : (k : ℂ) ≠ 0 := by exact_mod_cast hk
      push_cast; field_simp] at this
  | .fn f a, st, r, hr => by
    cases f <;> first | exact absurd hr throw_ok | exact read_const_ok hS hr

end Reader

/-! ### Not elementary -/

/-- **`f` has no elementary antiderivative near `b`**: with the principal values of its logarithms and roots at `b`, `f` is analytic there, and not the
derivative of an elementary function, also not of one with logarithms whose arguments have zeros or poles at `b`. That `f` has a value at `b` matters: a
pole with a residue is no derivative of a meromorphic function at all. -/
def NotElemAt (f : Cx) (b : ℂ) : Prop := ∃ g : Mer b, IsGerm b f g ∧ (∃ y, At g y) ∧ ¬ LogForm b g

/-- **No elementary antiderivative**: the germ of the integrand at `x₀` is not the derivative of a germ of an elementary function. -/
theorem not_elem_of_tower (hS : RTB.Schanuel.Statement) {f : Cx} {l : Array Step} {e : Ex CExpr} (hr : steps f = .ok (l, e)) {x₀ : CExpr}
    {B : BState CExpr} (hB : towerAt x₀ (l.toList.map Step.step) [e] = .ok B) {a : B.T.α} (ha : B.code e = some a) (hn : B.T.P.integrate a = .nonElem)
    (he : ∀ vs, stepVals x₀ [] (l.toList.map Step.step) = some vs → e.reg x₀ (valFn vs) = true) : NotElemAt f x₀.val := by
  obtain ⟨vs, s, h1, h2, h3, K, _, _, _, R, ρ, h4, ⟨y, h5⟩, h6, h7⟩ := towerAt_decide hS hB ha
  obtain ⟨r, hr1, hr'⟩ : ∃ r, (read f).run { info := ({} : Info).collect f } = .ok r ∧ (r.2.steps.map (·.2), r.1) = (l, e) := by
    rw [steps] at hr
    cases h : (read f).run { info := ({} : Info).collect f } with
    | error w => rw [h] at hr; cases hr
    | ok r => rw [h] at hr; exact ⟨r, rfl, Except.ok.inj hr⟩
  cases hr'
  have h8 : Solves x₀ (valFn vs) s ((r.2.steps.map (·.2)).toList.map Step.step) := ⟨h2, fun i t ht ↦ stepVals_at h1 ht, h3⟩
  have h9 := ((read_ok hS h8 f hr1).2 (by simp [State.list, Function.comp_def]) (by simp [StateOk])).2
  refine ⟨_, h9, ⟨_, Ex.at_val hS h8.val (he _ h1)⟩, fun hF ↦ ?_⟩
  let := ρ.toAlgebra
  have : DifferentialAlgebra K (Mer x₀.val) := ⟨h4⟩
  exact h7.1 (hasElementaryIntegral_of_logForm ⟨y, h5⟩ (h6 ▸ hF)) hn

/-- **"Not elementary" is right**: when `decideHere` says so without the mark, `f` has no elementary antiderivative near the point `p`. Schanuel's conjecture
is assumed for the constants. -/
theorem decideHere_notElem (hS : RTB.Schanuel.Statement) {f v : Cx} {p : QI} (h : decideHere f = .notElem true p v) : v = .var ∧ NotElemAt f p.toC := by
  unfold decideHere at h
  split at h
  · cases h
  rename_i l e hr
  have key : ∀ (b : Bool) (ps : List QI), decideAt l e b ps = .notElem true p v → v = .var ∧ NotElemAt f p.toC := by
    intro b ps
    induction ps with
    | nil => intro h; rw [decideAt] at h; cases h
    | cons q ps ih =>
      intro h
      rw [decideAt] at h
      split_ifs at h with h4
      · exact ih h
      split at h <;> try cases h
      · split at h
        · cases h
        · exact ih h
      rename_i B hB
      split at h
      · cases h
      rename_i a ha
      split at h
      · rename_i hn
        injection h with h1 h2 h3
        subst h2
        refine ⟨h3.symm, not_elem_of_tower hS hr hB ha hn fun vs hv ↦ ?_⟩
        subst h1
        simpa [hasValue, hv] using h4
      · split at h <;> cases h
  split at h
  · split at h
    · cases h
    · exact key _ _ h
  · exact key _ _ h

end VerifiedRisch.Formula
