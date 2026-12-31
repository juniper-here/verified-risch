import AntiderivCheck.RealForm.Short
import AntiderivCheck.RealForm.Table

/-!
# The shortest spelling keeps the value

The steps of `Short.lean` on one fraction: another pair of functions, another argument, sums over multiples of the argument. The result of `shortest`
has the value of the fraction, up to an additive constant for a summand.
-/

namespace AntiderivCheck.RealForm.Short

open Expr St

set_option linter.unusedSectionVars false
variable [ParVal]

variable {s t : St} {f g : Frac} {y z : ℝ → ℝ}

theorem look_spec {α : Type} {f : (ℕ → Expr) → M α} {Q : α → St → Prop} (h : T s (f s.atom) Q) : T s (look >>= f) Q :=
  T.bind (Q := fun a t => a = s.atom ∧ t = s) (get_spec (T.pure ⟨rfl, rfl⟩)) fun a t _ _ h1 => by obtain ⟨rfl, rfl⟩ := h1; exact h

/-- A run on the side. -/
theorem try_spec {α : Type} {m : M α} {Q : α → St → Prop} (h : T s m Q) :
    T s (try_ m) fun r t => t = s ∧ ∀ a u, r = some (a, u) → Le s u ∧ Ok u ∧ Q a u := by
  intro r t e ok
  unfold try_ at e
  split at e
  · next p hp =>
    cases e
    refine ⟨Le.refl _, ok, rfl, fun a u e => ?_⟩
    cases e
    exact h _ _ hp ok
  · cases e; exact ⟨Le.refl _, ok, rfl, fun a u e => by cases e⟩

/-- The table as before, with the assumptions. -/
theorem scratch_spec {α : Type} {m : M α} {Q : α → St → Prop} (h : T s m Q) (hQ : ∀ a t u, t.need ⊆ u.need → Q a t → Q a u) :
    T s (scratch m) Q := by
  intro a t e ok
  unfold scratch at e
  split at e
  · next b u hu =>
    cases e
    obtain ⟨h1, h2, h3⟩ := h _ _ hu ok
    have := ok.more (t := { s with need := u.need }) rfl rfl h1.need h2.near
    exact ⟨this.1, this.2, hQ _ u _ (List.Subset.refl _) h3⟩
  · cases e

theorem push_spec {e : Expr} {rel : Option (ℕ × Poly × Poly)} (h : RelFor s e rel) :
    T s (push e rel) fun i t => i < t.atoms.size ∧ t.atom i = e ∧ s.atoms.size ≤ i := by
  refine T.ok fun ok => get_spec ?_
  obtain ⟨h1, h2, h3, h4⟩ := push_ok h ok
  refine T.bind (T.set (Q := fun _ u => u = _) h1 (fun _ => h2) rfl) fun _ u _ _ hu => ?_
  subst hu
  exact T.pure ⟨h4, h3, le_rfl⟩

/-! ## Substitution -/

/-- Horner's scheme from the highest coefficient. -/
theorem powSum_concat (v : ℕ → ℝ) (y : ℝ) (l : List Poly) (c : Poly) (z : ℝ) :
    z * y ^ (l ++ [c]).length + powSum v y (l ++ [c]) = (z * y + Poly.eval v c) * y ^ l.length + powSum v y l := by
  rw [powSum_append, List.length_append, List.length_singleton, pow_succ]; ring

/-- The replaced atoms keep their values. -/
def Same (s : St) (σ : List (ℕ × Frac)) : Prop := ∀ p ∈ σ, p.1 < s.atoms.size ∧ Fr s p.2 fun x => eval (s.atom p.1) x

theorem Same.mono {σ : List (ℕ × Frac)} (h : Same s σ) (hl : Le s t) : Same t σ := fun p hp =>
  ⟨(h p hp).1.trans_le (by simpa using hl.atoms.length_le), ((h p hp).2.mono hl).congr fun x _ => by rw [hl.atom (h p hp).1]⟩

theorem subst_spec : ∀ (σ : List (ℕ × Frac)) (s : St) (p : Poly), Same s σ →
    T s (subst σ p) fun r t => ∃ z, Fr t r z ∧ ∀ u x, Le t u → u.Needs x → z x = Poly.eval (u.V x) p
  | [], s, p, _ => by
    unfold subst
    refine get_spec ?_
    split_ifs with h
    · exact T.pure ⟨fun x => Poly.eval (s.V x) p, Fr.poly fun t x hl _ => inTable_eval h hl x, fun u x hl _ => (inTable_eval h hl x).symm⟩
    · exact T.throw
  | (i, f) :: σ, s, p, h => by
    unfold subst
    refine (T.foldlM (I := fun b l t => Same t ((i, f) :: σ) ∧ ∃ z, Fr t b z ∧ ∀ u x, Le t u → u.Needs x →
      z x * u.V x i ^ l.length + powSum (u.V x) (u.V x i) l.reverse = Poly.eval (u.V x) p) _ _ s ⟨h, fun _ => 0, Fr.zero, ?_⟩ ?_).mono
      fun r t _ _ hr => ?_
    · intro u x _ _
      rw [List.reverse_reverse, coeffs_spec i p]; ring
    · rintro b c l t ⟨hs, z, hb, hz⟩
      obtain ⟨h1, h2⟩ := hs _ List.mem_cons_self
      refine T.bind (fmul_spec hb h2) fun a t1 hl1 _ ha => T.bind (subst_spec σ t1 c fun q hq => (hs.mono hl1) q (List.mem_cons_of_mem _ hq))
        fun d t2 hl2 _ ⟨w, hd, hw⟩ => (fadd_spec (ha.mono hl2) hd).mono fun r t3 hl3 _ hr => ?_
      have hl := (hl1.trans hl2).trans hl3
      refine ⟨hs.mono hl, _, hr, fun u x hu hx => ?_⟩
      have := hz u x (hl.trans hu) hx
      rw [List.reverse_cons, ← List.length_reverse, List.reverse_cons, powSum_concat] at this
      have e : u.V x i = eval (t.atom i) x := by rw [V, vals, (hl.trans hu).atom h1]
      rw [← this, hw u x (hl3.trans hu) hx, ← e, List.length_reverse]
    · obtain ⟨_, z, h1, h2⟩ := hr
      refine ⟨z, h1, fun u x hu hx => ?_⟩
      have := h2 u x hu hx
      simpa [powSum] using this

/-- **Substitution** of atoms by fractions with their values. -/
theorem substF_spec {σ : List (ℕ × Frac)} (h : Same s σ) (hg : Fr s g y) : T s (substF σ g) fun r t => Fr t r y := by
  refine T.bind (subst_spec σ s g.1 h) fun a t1 hl1 _ ⟨w, ha, hw⟩ => T.bind (subst_spec σ t1 g.2 (h.mono hl1)) fun b t2 hl2 _ ⟨w', hb, hw'⟩ =>
    (fdiv_spec (ha.mono hl2) hb).mono fun r t3 hl3 _ hr => hr.1.congr fun x hx => ?_
  rw [hw t3 x (hl2.trans hl3) hx, hw' t3 x hl3 hx]
  exact (hg t3 x ((hl1.trans hl2).trans hl3) hx).2

/-! ## Rational denominators, double arguments -/

theorem scaled_spec {r : ℚ} {b : Expr} (h : E s b y) : E s (scaled r b) fun x => r * y x := by
  intro x hx
  unfold scaled
  split_ifs with hr
  · simpa [hr] using h hx
  · exact Is.order ⟨⟨trivial, (h hx).1⟩, by rw [eval, (h hx).2]; rfl⟩

/-! ## Pairs of functions -/

/-- `sin` or `sinh`. -/
noncomputable def sn (hyp : Bool) (r : ℝ) : ℝ := if hyp then Real.sinh r else Real.sin r
/-- `cos` or `cosh`. -/
noncomputable def cn (hyp : Bool) (r : ℝ) : ℝ := if hyp then Real.cosh r else Real.cos r
/-- `cn² = 1 + sig sn²`. -/
def sig (hyp : Bool) : ℚ := if hyp then 1 else -1

theorem cn_sq (hyp : Bool) (r : ℝ) : cn hyp r ^ 2 = 1 + sig hyp * sn hyp r ^ 2 := by
  cases hyp
  · simp [cn, sn, sig, Real.cos_sq']; ring
  · simp [cn, sn, sig, Real.cosh_sq']

theorem is_sn {hyp : Bool} {b : Expr} {x r : ℝ} (h : Is x b r) : Is x (fn (if hyp then .sinh else .sin) b) (sn hyp r) := by
  cases hyp <;> exact ⟨⟨h.1, trivial⟩, by rw [eval, h.2]; rfl⟩
theorem is_cn {hyp : Bool} {b : Expr} {x r : ℝ} (h : Is x b r) : Is x (fn (if hyp then .cosh else .cos) b) (cn hyp r) := by
  cases hyp <;> exact ⟨⟨h.1, trivial⟩, by rw [eval, h.2]; rfl⟩

/-- The relation of the pair holds in every extension. -/
def SysOk (s : St) (S : Sys) : Prop := ∀ u x, Le s u → u.Needs x → u.V x S.v ^ 2 = Poly.eval (u.V x) S.r

theorem SysOk.mono {S : Sys} (h : SysOk s S) (hl : Le s t) : SysOk t S := fun u x hu hx => h u x (hl.trans hu) hx

/-- Two new atoms with `V² = r₀ + r₂ U²`. -/
theorem pair_aux {U V : Expr} {r0 r2 : ℚ} {γ : Type} {f : ℕ → ℕ → M γ} {Q : γ → St → Prop}
    (hr : ∀ x, s.Needs x → Good U x → Good V x → eval V x ^ 2 = r0 + r2 * eval U x ^ 2)
    (h : ∀ u v t, Le s t → Ok t → u < t.atoms.size → t.atom u = U → v < t.atoms.size → t.atom v = V → u ≠ v →
      (∀ x, t.Needs x → Good U x ∧ Good V x) →
      SysOk t ⟨u, v, PP.nz [(r2, Mono.mul (Mono.single u) (Mono.single u)), (r0, [])]⟩ → T t (f u v) Q) :
    T s (do let u ← push U; let v ← push V (some (2, PP.nz [(r2, Mono.mul (Mono.single u) (Mono.single u)), (r0, [])], PP.one)); f u v) Q := by
  have hv : ∀ (w : ℕ → ℝ) u, Poly.eval w (PP.nz [(r2, Mono.mul (Mono.single u) (Mono.single u)), (r0, [])]) = r0 + r2 * w u ^ 2 := fun w u => by
    rw [PP.eval_nz]; simp [Mono.eval_mul, Mono.eval_single, Mono.eval]; ring
  refine T.bind (push_spec RelFor.none) fun u t1 hl1 ok1 ⟨h1, h2, _⟩ => ?_
  have key : ∀ w x, Le t1 w → w.Needs x → Good U x → Good V x → eval V x ^ 2 =
      Poly.eval (w.V x) (PP.nz [(r2, Mono.mul (Mono.single u) (Mono.single u)), (r0, [])]) := fun w x hw hx hU hV => by
    rw [hv, hr x ((hl1.trans hw).needs hx) hU hV, St.V, vals, hw.atom h1, h2]
  have hU : ∀ x, t1.Needs x → Good U x := fun x hx => h2 ▸ ok1.good hx u
  refine T.bind (push_spec (fun q n d e w x hw hx hg => ?_)) fun v t2 hl2 ok2 ⟨h3, h4, h5⟩ => ?_
  · cases e
    rw [PP.eval_one, mul_one]
    exact ⟨key w x hw hx (hU x (hw.needs hx)) hg, one_ne_zero⟩
  · have hV : ∀ x, t2.Needs x → Good V x := fun x hx => h4 ▸ ok2.good hx v
    have h1' : u < t2.atoms.size := h1.trans_le (by simpa using hl2.atoms.length_le)
    refine h u v t2 (hl1.trans hl2) ok2 h1' ((hl2.atom h1).trans h2) h3 h4 (by omega) (fun x hx => ⟨hU x (hl2.needs hx), hV x hx⟩) fun w x hw hx => ?_
    have : w.V x v = eval V x := by rw [St.V, vals, hw.atom h3, h4]
    rw [this]
    exact key w x (hl2.trans hw) hx (hU x ((hl2.trans hw).needs hx)) (hV x (hw.needs hx))

/-- What `pair` gives: the relation, and `sin b` and `cos b`. -/
structure PairOk (hyp : Bool) (b : Expr) (β : ℝ → ℝ) (j : ℕ) (t : St) (r : Sys × Frac × Frac) : Prop where
  sys : SysOk t r.1
  sin : Fr t r.2.1 fun x => sn hyp (β x)
  cos : Fr t r.2.2 fun x => cn hyp (β x)
  tan : j = 2 → ∀ u x, Le t u → u.Needs x → cn hyp (β x) ≠ 0 ∧ u.V x r.1.u = sn hyp (β x) / cn hyp (β x)
  atoms : j = 0 → r.1.u ≠ r.1.v ∧ ∀ u x, Le t u → u.Needs x → u.V x r.1.u = sn hyp (β x) ∧ u.V x r.1.v = cn hyp (β x)
  poly : j < 2 → r.2.1.2 = PP.one ∧ r.2.2.2 = PP.one

theorem eval_div' (a b : Expr) (x : ℝ) : eval (div a b) x = eval a x / eval b x := rfl
theorem eval_const' (c : ℚ) (x : ℝ) : eval (const c) x = c := rfl

theorem pair_spec {hyp : Bool} {b : Expr} {β : ℝ → ℝ} (hb : E s b β) (j : ℕ) : T s (pair hyp b j) fun r t => PairOk hyp b β j t r := by
  have hS {x} (hx : s.Needs x) : Is x (fn (if hyp then .sinh else .sin) b) (sn hyp (β x)) := is_sn (hb hx)
  have hC {x} (hx : s.Needs x) : Is x (fn (if hyp then .cosh else .cos) b) (cn hyp (β x)) := is_cn (hb hx)
  have hq : (sig hyp : ℝ) * sig hyp = 1 := by cases hyp <;> simp [sig]
  have h1 := cn_sq hyp
  have atomFr : ∀ {t : St} {i : ℕ} {e : Expr}, i < t.atoms.size → t.atom i = e → Fr t (Frac.ofPoly (Poly.atom i)) fun x => eval e x :=
    fun h1 h2 => h2 ▸ Fr.atom h1
  have atomV : ∀ {t u : St} {i : ℕ} {e : Expr} {x : ℝ}, i < t.atoms.size → t.atom i = e → Le t u → u.V x i = eval e x :=
    fun h1 h2 hu => by rw [St.V, vals, hu.atom h1, h2]
  have hs : (if hyp then ((1 : ℤ) : ℚ) else -((1 : ℤ) : ℚ)) = sig hyp := by cases hyp <;> simp [sig]
  -- the last step where `sin b` and `cos b` are fractions
  have fin : ∀ {k : ℕ} {S : Sys} {t t1 t2 : St} {p q : Frac} {y z : ℝ → ℝ}, Le t t1 → Le t1 t2 → SysOk t S → Fr t1 p y → Fr t2 q z →
      (∀ x, t.Needs x → y x = sn hyp (β x) ∧ z x = cn hyp (β x)) →
      (k + 2 = 2 → ∀ u x, Le t u → u.Needs x → cn hyp (β x) ≠ 0 ∧ u.V x S.u = sn hyp (β x) / cn hyp (β x)) →
      T t2 (Pure.pure (S, p, q)) fun r t => PairOk hyp b β (k + 2) t r := fun l1 l2 hS hp hq he ht =>
    T.pure ⟨hS.mono (l1.trans l2), (hp.mono l2).congr fun x hx => (he x ((l1.trans l2).needs hx)).1, hq.congr fun x hx => (he x ((l1.trans l2).needs hx)).2,
      fun h u x hu hx => ht h u x ((l1.trans l2).trans hu) hx, by omega, by omega⟩
  unfold pair
  rcases j with _ | _ | _ | _ | _ | j <;> simp only [hs, zero_add, Nat.reduceAdd]
  · refine pair_aux (fun x hx _ _ => ?_) fun u v t hl ok hu hu' hv hv' huv hg hsys => T.bind (T.pure (Q := fun r t' => t' = t ∧ r = _) ⟨rfl, rfl⟩)
      fun r t' _ _ e => T.pure ?_
    · rw [(hS hx).2, (hC hx).2, h1]; simp
    · obtain ⟨rfl, rfl⟩ := e
      exact ⟨hsys, (atomFr hu hu').congr fun x hx => (hS (hl.needs hx)).2, (atomFr hv hv').congr fun x hx => (hC (hl.needs hx)).2, by simp,
        fun _ => ⟨huv, fun w x hw hx => ⟨by rw [atomV hu hu' hw, (hS ((hl.trans hw).needs hx)).2], by rw [atomV hv hv' hw, (hC ((hl.trans hw).needs hx)).2]⟩⟩,
        fun _ => ⟨rfl, rfl⟩⟩
  · refine pair_aux (fun x hx _ _ => ?_) fun u v t hl ok hu hu' hv hv' huv hg hsys => T.bind (T.pure (Q := fun r t' => t' = t ∧ r = _) ⟨rfl, rfl⟩)
      fun r t' _ _ e => T.pure ?_
    · rw [(hS hx).2, (hC hx).2, h1]; push_cast; linear_combination (sn hyp (β x) ^ 2) * -hq
    · obtain ⟨rfl, rfl⟩ := e
      exact ⟨hsys, (atomFr hv hv').congr fun x hx => (hS (hl.needs hx)).2, (atomFr hu hu').congr fun x hx => (hC (hl.needs hx)).2, by simp,
        by simp, fun _ => ⟨rfl, rfl⟩⟩
  · refine pair_aux (fun x hx hU hV => ?_) fun u v t hl _ hu hu' hv hv' _ hg hsys => ?_
    · have h0 := hV.2.2
      have h2 := h1 (β x)
      simp only [eval_div', eval_const', (hS hx).2, (hC hx).2] at h0 ⊢
      push_cast; field_simp; linear_combination -h2
    have h0 : ∀ {x}, t.Needs x → cn hyp (β x) ≠ 0 := fun hx => by have := (hg _ hx).2.2.2; rwa [(hC (hl.needs hx)).2] at this
    refine T.bind (fdiv_spec (atomFr hu hu') (atomFr hv hv')) fun _ _ l1 _ r1 => T.bind (finv_spec ((atomFr hv hv').mono l1)) fun _ t2 l2 _ r2 => T.bind (T.pure (Q := fun r t' => t' = t2 ∧ r = _) ⟨rfl, rfl⟩)
      fun _ _ _ _ e => ?_
    obtain ⟨rfl, rfl⟩ := e
    refine fin l1 l2 hsys r1.1 r2.1 (fun x hx => ?_) fun _ w x hw hx =>
        ⟨h0 (hw.needs hx), by rw [atomV hu hu' hw, eval_div', (hS ((hl.trans hw).needs hx)).2, (hC ((hl.trans hw).needs hx)).2]⟩
    have h2 := h0 hx
    simp only [eval_div', eval_const', (hS (hl.needs hx)).2, (hC (hl.needs hx)).2]; push_cast; constructor <;> field_simp
  · refine pair_aux (fun x hx hU hV => ?_) fun u v t hl _ hu hu' hv hv' _ hg hsys => ?_
    · have h0 := hV.2.2
      have h2 := h1 (β x)
      simp only [eval_div', eval_const', (hS hx).2, (hC hx).2] at h0 ⊢
      push_cast; field_simp; linear_combination -h2
    have h0 : ∀ {x}, t.Needs x → sn hyp (β x) ≠ 0 := fun hx => by have := (hg _ hx).2.2.2; rwa [(hS (hl.needs hx)).2] at this
    refine T.bind (finv_spec (atomFr hv hv')) fun _ _ l1 _ r1 => T.bind (fdiv_spec ((atomFr hu hu').mono l1) ((atomFr hv hv').mono l1)) fun _ t2 l2 _ r2 => T.bind (T.pure (Q := fun r t' => t' = t2 ∧ r = _) ⟨rfl, rfl⟩)
      fun _ _ _ _ e => ?_
    obtain ⟨rfl, rfl⟩ := e
    refine fin l1 l2 hsys r1.1 r2.1 (fun x hx => ?_) (by simp)
    have h2 := h0 hx
    simp only [eval_div', eval_const', (hS (hl.needs hx)).2, (hC (hl.needs hx)).2]; push_cast; constructor <;> field_simp
  · refine pair_aux (fun x hx hU hV => ?_) fun u v t hl _ hu hu' hv hv' _ hg hsys => ?_
    · have h0 := hU.2.2
      have h2 := h1 (β x)
      simp only [eval_div', eval_const', (hS hx).2, (hC hx).2] at h0 ⊢
      push_cast; field_simp; linear_combination -(sig hyp : ℝ) * h2 - (sn hyp (β x)) ^ 2 * hq
    have h0 : ∀ {x}, t.Needs x → cn hyp (β x) ≠ 0 := fun hx => by have := (hg _ hx).1.2.2; rwa [(hC (hl.needs hx)).2] at this
    refine T.bind (fdiv_spec (atomFr hv hv') (atomFr hu hu')) fun _ _ l1 _ r1 => T.bind (finv_spec ((atomFr hu hu').mono l1)) fun _ t2 l2 _ r2 => T.bind (T.pure (Q := fun r t' => t' = t2 ∧ r = _) ⟨rfl, rfl⟩)
      fun _ _ _ _ e => ?_
    obtain ⟨rfl, rfl⟩ := e
    refine fin l1 l2 hsys r1.1 r2.1 (fun x hx => ?_) (by simp)
    have h2 := h0 hx
    simp only [eval_div', eval_const', (hS (hl.needs hx)).2, (hC (hl.needs hx)).2]; push_cast; constructor <;> field_simp
  · refine pair_aux (fun x hx hU hV => ?_) fun u v t hl _ hu hu' hv hv' _ hg hsys => ?_
    · have h0 := hU.2.2
      have h2 := h1 (β x)
      simp only [eval_div', eval_const', (hS hx).2, (hC hx).2] at h0 ⊢
      push_cast; field_simp; linear_combination h2
    have h0 : ∀ {x}, t.Needs x → sn hyp (β x) ≠ 0 := fun hx => by have := (hg _ hx).1.2.2; rwa [(hS (hl.needs hx)).2] at this
    refine T.bind (finv_spec (atomFr hu hu')) fun _ _ l1 _ r1 => T.bind (fdiv_spec ((atomFr hv hv').mono l1) ((atomFr hu hu').mono l1)) fun _ t2 l2 _ r2 => T.bind (T.pure (Q := fun r t' => t' = t2 ∧ r = _) ⟨rfl, rfl⟩)
      fun _ _ _ _ e => ?_
    obtain ⟨rfl, rfl⟩ := e
    refine fin l1 l2 hsys r1.1 r2.1 (fun x hx => ?_) (by simp)
    have h2 := h0 hx
    simp only [eval_div', eval_const', (hS (hl.needs hx)).2, (hC (hl.needs hx)).2]; push_cast; constructor <;> field_simp

/-- `sin (2 u) = 2 sin u cos u`, `cos (2 u) = cos² u - sin² u`. -/
theorem sn_two (hyp : Bool) (r : ℝ) : sn hyp (2 * r) = 2 * (sn hyp r * cn hyp r) := by
  cases hyp
  · simp [sn, cn, Real.sin_two_mul, mul_assoc]
  · simp [sn, cn, Real.sinh_two_mul, mul_assoc]

theorem cn_two (hyp : Bool) (r : ℝ) : cn hyp (2 * r) = cn hyp r ^ 2 + sig hyp * sn hyp r ^ 2 := by
  cases hyp
  · simp [sn, cn, sig, Real.cos_two_mul']; ring
  · simp [sn, cn, sig, Real.cosh_two_mul]

theorem double_spec {hyp : Bool} {a b : Frac} {β : ℝ → ℝ} (ha : Fr s a fun x => sn hyp (β x)) (hb : Fr s b fun x => cn hyp (β x)) :
    T s (double hyp a b) fun r t => Fr t r.1 (fun x => sn hyp (2 * β x)) ∧ Fr t r.2 fun x => cn hyp (2 * β x) := by
  refine T.bind (fmul_spec ha hb) fun xy t1 l1 _ h1 => T.bind (fmul_spec (hb.mono l1) (hb.mono l1)) fun y2 t2 l2 _ h2 =>
    T.bind (fmul_spec (ha.mono (l1.trans l2)) (ha.mono (l1.trans l2))) fun x2 t3 l3 _ h3 => ?_
  have h4 := fun {t : St} (hl : Le t3 t) => ((h1.mono ((l2.trans l3).trans hl)).smul 2).congr (z := fun x => sn hyp (2 * β x)) fun x _ => by
    rw [sn_two]; push_cast; ring
  cases hyp
  · exact T.bind (fsub_spec (h2.mono l3) h3) fun _ _ l4 _ h => T.pure ⟨h4 l4, h.congr fun x _ => by rw [cn_two]; simp only [sig, Bool.false_eq_true, ite_false]; push_cast; ring⟩
  · exact T.bind (fadd_spec h3 (h2.mono l3)) fun _ _ l4 _ h => T.pure ⟨h4 l4, h.congr fun x _ => by rw [cn_two]; simp only [sig, ite_true]; push_cast; ring⟩

/-! ## Other arguments -/

/-- A sum of polynomials. -/
theorem eval_foldl_add {α : Type} (v : ℕ → ℝ) (f : α → Poly) : ∀ (l : List α) (a : Poly),
    Poly.eval v (l.foldl (fun a t => PP.add a (f t)) a) = Poly.eval v a + (l.map fun t => Poly.eval v (f t)).sum
  | [], a => by simp
  | t :: l, a => by rw [List.foldl_cons, eval_foldl_add v f l, PP.eval_add, List.map_cons, List.sum_cons, add_assoc]

/-- `c ^ (2 m) p (s / c)` for a polynomial `p` of degree at most `2 m`: `s²`, `c²`, `s c` have the values of `s2`, `c2`, `sc`. -/
theorem homog_aux {v : ℕ → ℝ} {s2 c2 sc : Poly} {S C : ℝ} (h1 : Poly.eval v s2 = S ^ 2) (h2 : Poly.eval v c2 = C ^ 2) (h3 : Poly.eval v sc = S * C)
    (hC : C ≠ 0) {l : List Poly} {m : ℕ} (hm : l.length ≤ 2 * m + 1) :
    Poly.eval v (l.zipIdx.foldl (fun acc ck =>
      let q := PP.mul (PP.pow s2 (ck.2 / 2)) (PP.pow c2 (m - (ck.2 + 1) / 2))
      PP.add acc (PP.mul ck.1 (if ck.2 % 2 = 1 then PP.mul q sc else q))) []) = C ^ (2 * m) * powSum v (S / C) l := by
  dsimp only
  rw [eval_foldl_add, Poly.eval_nil, zero_add, powSum, ← List.sum_map_mul_left]
  refine congrArg List.sum (List.map_congr_left fun ck hck => ?_)
  have h4 : ck.2 < l.length := by have := List.snd_lt_of_mem_zipIdx hck; simpa using this
  obtain ⟨c, k⟩ := ck
  dsimp only at h4 ⊢
  obtain ⟨j, hj | hj⟩ := Nat.even_or_odd' k
  · subst hj
    obtain ⟨d, rfl⟩ : ∃ d, m = j + d := ⟨m - j, by omega⟩
    simp only [show (2 * j % 2 = 1) = False by simp, ite_false, show 2 * j / 2 = j from Nat.mul_div_cancel_left j two_pos, show j + d - (2 * j + 1) / 2 = d by omega, PP.eval_mul,
      PP.eval_pow, h1, h2, div_pow, ← pow_mul]
    field_simp; ring
  · subst hj
    obtain ⟨d, rfl⟩ : ∃ d, m = j + 1 + d := ⟨m - (j + 1), by omega⟩
    simp only [show (2 * j + 1) % 2 = 1 by omega, ite_true, show (2 * j + 1) / 2 = j by omega, show j + 1 + d - (2 * j + 1 + 1) / 2 = d by omega, PP.eval_mul,
      PP.eval_pow, h1, h2, h3, div_pow, ← pow_mul]
    field_simp; ring

theorem homog_spec {hyp : Bool} {b : Expr} {β : ℝ → ℝ} (hb : E s b fun x => 2 * β x) {τ j : ℕ} (hj : j < 2)
    (ht : ∀ u x, Le s u → u.Needs x → cn hyp (β x) ≠ 0 ∧ u.V x τ = sn hyp (β x) / cn hyp (β x)) (hg : Fr s g y) :
    T s (homog hyp b τ j g) fun r t => SysOk t r.1 ∧ Fr t r.2 y := by
  refine T.bind (pair_spec hb j) fun ⟨S, a, c⟩ t hl _ hp => ?_
  dsimp only
  generalize hs2 : (if hyp then PP.smul (1 / 2) (PP.sub c.1 PP.one) else PP.smul (1 / 2) (PP.sub PP.one c.1)) = s2
  split_ifs with hd
  · refine T.bind (mkF_spec (y := y) fun u x hu hx => ?_) fun h u hu _ hh => T.pure ⟨hp.sys.mono hu, hh⟩
    obtain ⟨h0, h1⟩ := ht u x (hl.trans hu) hx
    obtain ⟨h2, h3⟩ := hg u x (hl.trans hu) hx
    have ha := hp.sin u x hu hx
    have hc := hp.cos u x hu hx
    rw [(hp.poly hj).1, PP.eval_one, div_one] at ha
    rw [(hp.poly hj).2, PP.eval_one, div_one] at hc
    have e := cn_sq hyp (β x)
    have hq : (sig hyp : ℝ) * sig hyp = 1 := by cases hyp <;> simp [sig]
    have e1 : Poly.eval (u.V x) s2 = sn hyp (β x) ^ 2 := by
      rw [← hs2]
      cases hyp <;> simp only [Bool.false_eq_true, ite_true, ite_false, PP.eval_smul, PP.eval_sub, PP.eval_one, hc.2, cn_two, e, sig] <;> push_cast <;> ring
    have e2 : Poly.eval (u.V x) (PP.smul (1 / 2) (PP.add c.1 PP.one)) = cn hyp (β x) ^ 2 := by
      simp only [PP.eval_smul, PP.eval_add, PP.eval_one, hc.2, cn_two]
      push_cast; linear_combination (-1 / 2 : ℝ) * e
    have e3 : Poly.eval (u.V x) (PP.smul (1 / 2) a.1) = sn hyp (β x) * cn hyp (β x) := by
      simp only [PP.eval_smul, ha.2, sn_two]; push_cast; ring
    have key := fun (p : Poly) (m : ℕ) (hp : (PP.coeffs τ p).length ≤ 2 * m + 1) => homog_aux e1 e2 e3 h0 (l := PP.coeffs τ p) hp
    have hn := key g.1 _ hd.1
    have hd := key g.2 _ hd.2
    rw [← h1, ← coeffs_spec] at hn hd
    dsimp only at hn hd ⊢
    rw [hn, hd]
    exact ⟨mul_ne_zero (pow_ne_zero _ h0) h2, by rw [mul_div_mul_left _ _ (pow_ne_zero _ h0), h3]⟩
  · exact T.throw

theorem eval_single_pow (v : ℕ → ℝ) (j n : ℕ) : Mono.eval v (List.replicate j 0 ++ [n]) = v j ^ n := by
  induction j generalizing v with
  | zero => simp [Mono.eval]
  | succ j ih => rw [List.replicate_succ, List.cons_append, Mono.eval, pow_zero, one_mul, ih]

theorem eval_map (v : ℕ → ℝ) (f : ℚ × Mono → ℚ × Mono) (p : Poly) (h : ∀ t ∈ p, (f t).1 * Mono.eval v (f t).2 = (t.1 * Mono.eval v t.2 : ℝ)) :
    Poly.eval v (p.map f) = Poly.eval v p := by
  rw [Poly.eval, Poly.eval, List.map_map]; exact congrArg List.sum (List.map_congr_left h)

/-- An atom has the value of its expression. -/
theorem V_eq {i : ℕ} {e : Expr} (hi : i < s.atoms.size) (he : s.atom i = e) (hl : Le s t) (x : ℝ) : t.V x i = eval e x := by
  rw [St.V, vals, hl.atom hi, he]

/-- The value of an argument in the table. -/
theorem E_arg {e : Expr} (h : ∀ x, s.Needs x → Good e x) : E s e fun x => eval e x := fun hx => ⟨h _ hx, rfl⟩

theorem maxExp_spec {i : ℕ} {a : Expr} (hi : i < s.atoms.size) (ha : s.atom i = exp a) (hg : Fr s g y) :
    T s (maxExp i a g) fun r t => (r.1 < t.atoms.size ∧ t.atom r.1 = exp r.2.1) ∧ Fr t r.2.2 y := by
  refine T.ok fun ok => ?_
  have hE : E s a fun x => eval a x := E_arg fun x hx => by have := ok.good hx i; rwa [ha] at this
  unfold maxExp
  dsimp only
  generalize (g.1 ++ g.2).foldl (fun k t => Nat.gcd k (t.2.getD i 0)) 0 = k
  split
  · exact T.pure ⟨⟨hi, ha⟩, hg⟩
  refine T.bind (push_spec RelFor.none) fun j t hl _ ⟨h1, h2, _⟩ => ?_
  split_ifs with h3
  · refine T.pure ⟨⟨h1, h2⟩, fun u x hu hx => ?_⟩
    have hv : u.V x j = u.V x i ^ k := by
      rw [V_eq h1 h2 hu, V_eq hi ha (hl.trans hu), eval, (scaled_spec (r := k) hE ((hl.trans hu).needs hx)).2, eval, ← Real.exp_nat_mul]; simp
    have key : ∀ p : Poly, (∀ t ∈ p, t.2.getD i 0 % k = 0) →
        Poly.eval (u.V x) (PP.nz (p.map fun t => (t.1, Mono.mul (t.2.set i 0) (List.replicate j 0 ++ [t.2.getD i 0 / k])))) = Poly.eval (u.V x) p := by
      intro p hp
      rw [PP.eval_nz]
      refine eval_map _ _ _ fun t ht => ?_
      rw [Mono.eval_mul, eval_single_pow, hv, ← pow_mul, Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero (hp t ht)), mono_set (u.V x) t.2 i]; ring
    simp only [List.all_append, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h3
    dsimp only
    rw [key g.1 h3.1, key g.2 h3.2]
    exact hg u x (hl.trans hu) hx
  · exact T.throw

theorem trig_term {v : ℕ → ℝ} {s2 c2 sc : Poly} {i j : ℕ} (hij : i ≠ j) (h1 : Poly.eval v s2 = v i ^ 2) (h2 : Poly.eval v c2 = v j ^ 2)
    (h3 : Poly.eval v sc = v i * v j) (p : Poly) (hp : ∀ t ∈ p, t.2.getD i 0 % 2 = t.2.getD j 0 % 2) :
    Poly.eval v (p.foldl (fun acc t =>
      PP.add acc (PP.mul [(t.1, Mono.trim ((t.2.set i 0).set j 0))] (if t.2.getD i 0 % 2 = 1 then
        PP.mul (PP.mul (PP.pow s2 (t.2.getD i 0 / 2)) (PP.pow c2 (t.2.getD j 0 / 2))) sc else
        PP.mul (PP.pow s2 (t.2.getD i 0 / 2)) (PP.pow c2 (t.2.getD j 0 / 2))))) []) = Poly.eval v p := by
  rw [eval_foldl_add, Poly.eval_nil, zero_add, Poly.eval]
  refine congrArg List.sum (List.map_congr_left fun t ht => ?_)
  have h4 := hp t ht
  rw [mono_set v t.2 i, mono_set v (t.2.set i 0) j, show (t.2.set i 0).getD j 0 = t.2.getD j 0 by simp [List.getD, List.getElem?_set_ne hij]]
  simp only [PP.eval_mul, Poly.eval_cons, Poly.eval_nil, add_zero, Mono.eval_trim]
  generalize Mono.eval v ((t.2.set i 0).set j 0) = r
  generalize t.2.getD i 0 = m at h4 ⊢
  generalize t.2.getD j 0 = n at h4 ⊢
  split_ifs with h5
  · obtain ⟨a, rfl⟩ : ∃ a, m = 2 * a + 1 := ⟨m / 2, by omega⟩
    obtain ⟨b, rfl⟩ : ∃ b, n = 2 * b + 1 := ⟨n / 2, by omega⟩
    simp only [show (2 * a + 1) / 2 = a by omega, show (2 * b + 1) / 2 = b by omega, PP.eval_mul, PP.eval_pow, h1, h2, h3, ← pow_mul]; ring
  · obtain ⟨a, rfl⟩ : ∃ a, m = 2 * a := ⟨m / 2, by omega⟩
    obtain ⟨b, rfl⟩ : ∃ b, n = 2 * b := ⟨n / 2, by omega⟩
    simp only [show 2 * a / 2 = a by omega, show 2 * b / 2 = b by omega, PP.eval_mul, PP.eval_pow, h1, h2, ← pow_mul]; ring

/-- `sin a` and `cos a` in the table. -/
def TrigAt (t : St) (i j : ℕ) (a : Expr) : Prop := i < t.atoms.size ∧ t.atom i = fn .sin a ∧ j < t.atoms.size ∧ t.atom j = fn .cos a

theorem relFor_cos {b : Expr} {i : ℕ} (hi : i < s.atoms.size) (he : s.atom i = fn .sin b) : RelFor s (fn .cos b) (cosRel i) := by
  intro q n d e u x hu hx _
  cases e
  rw [PP.eval_sub, PP.eval_mul, Poly.eval_atom, PP.eval_one, V_eq hi he hu]
  exact ⟨by rw [mul_one]; exact (Real.cos_sq' _).trans (by rw [pow_two]; rfl), one_ne_zero⟩

theorem maxTrig_spec : ∀ (n : ℕ) (s : St) (i j : ℕ) (a : Expr) (g : Frac), TrigAt s i j a → Fr s g y →
    T s (maxTrig n i j a g) fun r t => TrigAt t r.1 r.2.1 r.2.2.1 ∧ Fr t r.2.2.2 y
  | 0, s, i, j, a, g, h, hg => T.pure ⟨h, hg⟩
  | n + 1, s, i, j, a, g, h, hg => by
    refine T.ok fun ok => ?_
    obtain ⟨hi, hi', hj, hj'⟩ := h
    have hE : E s a fun x => eval a x := E_arg fun x hx => by have := ok.good hx i; rw [hi'] at this; exact this.1
    unfold maxTrig
    dsimp only
    split
    · next e e' _ _ =>
      split
      · exact T.pure ⟨⟨hi, hi', hj, hj'⟩, hg⟩
      next h0 =>
      push Not at h0
      have hb : E s (scaled 2 a) fun x => 2 * eval a x := fun hx => by simpa using scaled_spec (r := 2) hE hx
      refine T.bind (push_spec RelFor.none) fun i' t1 l1 _ ⟨h1, h1', _⟩ => T.bind (push_spec (relFor_cos h1 h1')) fun j' t2 l2 _ ⟨h2, h2', _⟩ => ?_
      have h3 : TrigAt t2 i' j' (scaled 2 a) := ⟨h1.trans_le (by simpa using l2.atoms.length_le), (l2.atom h1).trans h1', h2, h2'⟩
      -- the common factor of numerator and denominator
      refine T.bind (assumeNe_spec _) fun _ t3 l3 _ h4 => ?_
      split_ifs with h5
      swap
      · exact T.throw
      simp only [sameParity, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h5
      have hl := (l1.trans l2).trans l3
      refine T.bind (mkF_spec (y := y) fun u x hu hx => ?_) fun f t4 l4 _ hf => maxTrig_spec n t4 i' j' _ f
        ⟨h3.1.trans_le (by simpa using (l3.trans l4).atoms.length_le), ((l3.trans l4).atom h3.1).trans h3.2.1,
          h3.2.2.1.trans_le (by simpa using (l3.trans l4).atoms.length_le), ((l3.trans l4).atom h3.2.2.1).trans h3.2.2.2⟩ hf
      have e0 : eval (scaled 2 a) x = 2 * eval a x := (hb ((hl.trans hu).needs hx)).2
      have e1 : u.V x i = Real.sin (eval a x) := V_eq hi hi' (hl.trans hu) x
      have e2 : u.V x j = Real.cos (eval a x) := V_eq hj hj' (hl.trans hu) x
      have e3 : u.V x i' = 2 * u.V x i * u.V x j := by
        rw [V_eq h1 h1' ((l2.trans l3).trans hu), e1, e2, ← Real.sin_two_mul, ← e0]; rfl
      have e4 : u.V x j' = 2 * u.V x j ^ 2 - 1 := by
        rw [V_eq h2 h2' (l3.trans hu), e2, ← Real.cos_two_mul, ← e0]; rfl
      have e5 : u.V x i ^ 2 + u.V x j ^ 2 = 1 := by rw [e1, e2]; exact Real.sin_sq_add_cos_sq _
      have key := trig_term (v := u.V x) h0.2 (s2 := PP.smul (1 / 2) (PP.sub PP.one (Poly.atom j'))) (c2 := PP.smul (1 / 2) (PP.add PP.one (Poly.atom j')))
        (sc := PP.smul (1 / 2) (Poly.atom i')) (by simp only [PP.eval_smul, PP.eval_sub, PP.eval_one, Poly.eval_atom, e4]; push_cast; linear_combination -e5)
        (by simp only [PP.eval_smul, PP.eval_add, PP.eval_one, Poly.eval_atom, e4]; push_cast; ring)
        (by simp only [PP.eval_smul, Poly.eval_atom, e3]; push_cast; ring)
      have h6 : ∀ p, Poly.eval (u.V x) (timesAtom e i p) = Poly.eval (u.V x) p * if e = 1 then u.V x i else 1 := fun p => by
        unfold timesAtom
        split_ifs
        · rw [PP.eval_mul, Poly.eval_atom]
        · rw [mul_one]
      have h7 := h4 u x hu hx
      rw [h6, PP.eval_one, one_mul] at h7
      obtain ⟨h8, h9⟩ := hg u x (hl.trans hu) hx
      dsimp only
      rw [key _ h5.1, key _ h5.2, h6, h6]
      exact ⟨mul_ne_zero h8 h7, by rw [mul_div_mul_right _ _ h7, h9]⟩
    · exact T.pure ⟨⟨hi, hi', hj, hj'⟩, hg⟩

/-! ## Multiples of the argument -/

/-- `sin (k r)` or `cos (k r)`. -/
noncomputable def harm (hyp : Bool) (r : ℝ) (k : ℤ × Bool) : ℝ := if k.2 then sn hyp (k.1 * r) else cn hyp (k.1 * r)

noncomputable def Harm.val (hyp : Bool) (v : ℕ → ℝ) (r : ℝ) (h : Harm) : ℝ := (h.map fun t => Poly.eval v t.2 * harm hyp r t.1).sum

variable {hyp : Bool} {v : ℕ → ℝ} {r : ℝ}

theorem Harm.val_put (t : (ℤ × Bool) × Poly) : ∀ h : Harm, (h.put t).val hyp v r = Poly.eval v t.2 * harm hyp r t.1 + h.val hyp v r
  | [] => by simp [Harm.put, Harm.val]
  | u :: h => by
    unfold Harm.put
    split_ifs with e
    · simp only [Harm.val, List.map_cons, List.sum_cons, PP.eval_add, e]; ring
    · have := Harm.val_put t h
      simp only [Harm.val, List.map_cons, List.sum_cons] at this ⊢
      rw [this]; ring

theorem Harm.val_foldl {f : Harm → (ℤ × Bool) × Poly → Harm} {c : ℝ}
    (h : ∀ a t, (f a t).val hyp v r = a.val hyp v r + c * (Poly.eval v t.2 * harm hyp r t.1)) :
    ∀ (l a : Harm), Harm.val hyp v r (l.foldl f a) = a.val hyp v r + c * l.val hyp v r
  | [], a => by simp [Harm.val]
  | t :: l, a => by
    rw [List.foldl_cons, Harm.val_foldl h l, h]
    simp only [Harm.val, List.map_cons, List.sum_cons]; ring

theorem Harm.val_mulC (h : Harm) : h.mulC.val hyp v r = cn hyp r * h.val hyp v r := by
  unfold Harm.mulC
  rw [Harm.val_foldl (c := cn hyp r) fun a t => ?_, show Harm.val hyp v r [] = 0 by simp [Harm.val], zero_add]
  obtain ⟨⟨k, b⟩, p⟩ := t
  rw [Harm.val_put, Harm.val_put, PP.eval_smul]
  have : harm hyp r (k + 1, b) + harm hyp r (k - 1, b) = 2 * cn hyp r * harm hyp r (k, b) := by
    cases hyp <;> cases b <;>
      simp only [harm, sn, cn, ite_true, Bool.false_eq_true, ite_false, Int.cast_add, Int.cast_sub, Int.cast_one, add_mul, sub_mul, one_mul,
        Real.sin_add, Real.sin_sub, Real.cos_add, Real.cos_sub, Real.sinh_add, Real.sinh_sub, Real.cosh_add, Real.cosh_sub] <;> ring
  push_cast; linear_combination (Poly.eval v p / 2) * this

theorem Harm.val_mulS (h : Harm) : (h.mulS hyp).val hyp v r = sn hyp r * h.val hyp v r := by
  unfold Harm.mulS
  rw [Harm.val_foldl (c := sn hyp r) fun a t => ?_, show Harm.val hyp v r [] = 0 by simp [Harm.val], zero_add]
  obtain ⟨⟨k, b⟩, p⟩ := t
  dsimp only
  rw [Harm.val_put, Harm.val_put, PP.eval_smul, PP.eval_smul]
  have : ((if b && !hyp then -1 / 2 else 1 / 2 : ℚ) : ℝ) * (harm hyp r (k + 1, !b) - harm hyp r (k - 1, !b)) = sn hyp r * harm hyp r (k, b) := by
    cases hyp <;> cases b <;>
      simp only [harm, sn, cn, ite_true, Bool.false_eq_true, ite_false, Int.cast_add, Int.cast_sub, Int.cast_one, add_mul, sub_mul, one_mul,
        Bool.not_true, Bool.not_false, Bool.and_true, Bool.and_false,
        Real.sin_add, Real.sin_sub, Real.cos_add, Real.cos_sub, Real.sinh_add, Real.sinh_sub, Real.cosh_add, Real.cosh_sub] <;> push_cast <;> ring
  push_cast at this ⊢; linear_combination (Poly.eval v p) * this

theorem Harm.val_repeat {f : Harm → Harm} {c : ℝ} (h : ∀ a, (f a).val hyp v r = c * a.val hyp v r) (a : Harm) :
    ∀ n : ℕ, (Nat.repeat f n a).val hyp v r = c ^ n * a.val hyp v r
  | 0 => by simp [Nat.repeat]
  | n + 1 => by rw [Nat.repeat, h, Harm.val_repeat h a n, pow_succ]; ring

theorem Harm.val_flip (t : (ℤ × Bool) × Poly) : Poly.eval v (Harm.flip t).2 * harm hyp r (Harm.flip t).1 = Poly.eval v t.2 * harm hyp r t.1 := by
  obtain ⟨⟨k, b⟩, p⟩ := t
  unfold Harm.flip
  split_ifs with h1 h2
  all_goals first
    | rfl
    | cases hyp <;> simp_all [harm, sn, cn, PP.eval_neg]

theorem fourier_spec {b : Expr} {β : ℝ → ℝ} (hb : E s b β) {i j : ℕ} {p : Poly}
    (hv : ∀ x, s.Needs x → s.V x i = sn hyp (β x) ∧ s.V x j = cn hyp (β x)) :
    T s (fourier hyp b i j p) fun e t => E t e fun x => Poly.eval (s.V x) p := by
  refine T.ok fun ok => ?_
  unfold fourier
  dsimp only
  by_cases hij : i = j
  · rw [ite_eq_left hij]; exact T.bind (Q := fun _ _ => False) T.throw fun _ _ _ _ h => h.elim
  rw [ite_eq_right hij]
  refine look_spec (T.pure ?_)
  intro x hx
  dsimp only
  obtain ⟨h1, h2⟩ := hv x hx
  have hg := ok.good hx
  -- one term
  have key : ∀ t : ℚ × Mono, Harm.val hyp (s.V x) (β x) (Nat.repeat Harm.mulC (t.2.getD j 0)
      (Nat.repeat (Harm.mulS hyp) (t.2.getD i 0) [((0, false), [(t.1, Mono.trim ((t.2.set i 0).set j 0))])])) = t.1 * Mono.eval (s.V x) t.2 := by
    intro t
    rw [Harm.val_repeat Harm.val_mulC, Harm.val_repeat Harm.val_mulS, mono_set _ t.2 i, mono_set _ (t.2.set i 0) j,
      show (t.2.set i 0).getD j 0 = t.2.getD j 0 by simp [List.getD, List.getElem?_set_ne hij], h1, h2]
    have : harm hyp (β x) (0, false) = 1 := by cases hyp <;> simp [harm, cn]
    simp only [Harm.val, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, this, Poly.eval_cons, Poly.eval_nil, Mono.eval_trim]; ring
  have hsum : ∀ (l : Poly) (f : ℚ × Mono → Harm), (∀ t, (f t).val hyp (s.V x) (β x) = t.1 * Mono.eval (s.V x) t.2) →
      Harm.val hyp (s.V x) (β x) (l.flatMap f) = Poly.eval (s.V x) l := fun l f hf => by
    induction l with
    | nil => simp [Harm.val]
    | cons t l ih =>
      have := hf t
      simp only [Harm.val] at this ih ⊢
      rw [List.flatMap_cons, List.map_append, List.sum_append, ih, this, Poly.eval_cons]
  rw [← hsum p _ key, ← one_mul (Harm.val _ _ _ (p.flatMap _)), ← zero_add (1 * _), ← show Harm.val hyp (s.V x) (β x) [] = 0 by simp [Harm.val],
    ← Harm.val_foldl (f := fun a t => Harm.put (Harm.flip t) a) (c := 1) (fun a t => by rw [Harm.val_put, Harm.val_flip]; ring)]
  generalize (p.flatMap _).foldl (fun a t => Harm.put (Harm.flip t) a) [] = l
  have hf : ∀ (l : Harm) (e : Expr) (y : ℝ), Is x e y → Is x (l.foldl (fun e t => if t.2 = [] then e else sadd e (smulE (polyE (s.atom) t.2) (
      if t.1.1 = 0 then const (if t.1.2 then 0 else 1) else
        fn (if t.1.2 then (if hyp then .sinh else .sin) else if hyp then .cosh else .cos) (scaled t.1.1 b)))) e) (y + Harm.val hyp (s.V x) (β x) l) := by
    intro l
    induction l with
    | nil => intro e y h; simpa [Harm.val] using h
    | cons t l ih =>
      intro e y h
      obtain ⟨⟨k, c⟩, q⟩ := t
      have e1 : Harm.val hyp (s.V x) (β x) (((k, c), q) :: l) = Poly.eval (s.V x) q * harm hyp (β x) (k, c) + Harm.val hyp (s.V x) (β x) l := by
        simp [Harm.val]
      rw [List.foldl_cons, e1, ← add_assoc]
      apply ih
      dsimp only
      by_cases h3 : q = []
      · simpa [h3] using h
      rw [ite_eq_right h3]
      refine h.sadd ((is_polyE hg q).smulE ?_)
      by_cases h4 : k = 0
      · rw [ite_eq_left h4, h4]
        convert Is.const x _ using 1
        cases hyp <;> cases c <;> simp [harm, sn, cn]
      · rw [ite_eq_right h4]
        have h5 := scaled_spec (r := k) hb hx
        cases c
        · simpa [harm] using is_cn (hyp := hyp) h5
        · simpa [harm] using is_sn (hyp := hyp) h5
  simpa using hf l (const 0) 0 (by simpa using Is.const x 0)

/-! ## The functions to be rewritten -/

/-- What `startGen` gives: the fraction again from any fractions with the values of `sin b` and `cos b`. -/
def GenOk (hyp : Bool) (t : St) (G : Gen) (y : ℝ → ℝ) : Prop := ∃ β : ℝ → ℝ, E t G.1 β ∧ Fr t G.2.1 y ∧
  ∀ u a c, Le t u → Fr u a (fun x => sn hyp (β x)) → Fr u c (fun x => cn hyp (β x)) → T u (G.2.2 a c) fun f w => Fr w f y

theorem startGen_spec {hyp : Bool} {a : Expr} (hg : Fr s g y) : T s (startGen hyp a g) fun G t => GenOk hyp t G y := by
  refine get_spec ?_
  split
  · exact T.throw
  next i hi =>
  obtain ⟨h1, h2⟩ := idx_atom hi
  cases hyp
  · simp only [Bool.false_eq_true, ite_false] at h2 ⊢
    refine T.bind (atomIdx_spec (relFor_cos h1 h2)) fun j t1 l1 _ ⟨h3, h4⟩ => T.bind (maxTrig_spec 3 t1 i j a g
      ⟨h1.trans_le (by simpa using l1.atoms.length_le), (l1.atom h1).trans h2, h3, h4⟩ (hg.mono l1)) fun ⟨i, j, b, g⟩ t2 l2 ok ⟨⟨h5, h6, h7, h8⟩, h9⟩ => T.pure ?_
    dsimp only at h5 h6 h7 h8 h9
    refine ⟨fun x => eval b x, E_arg fun x hx => by have := ok.good hx i; rw [h6] at this; exact this.1, h9, fun u p q hu hp hq =>
      substF_spec (fun r hr => ?_) (h9.mono hu)⟩
    have hs : t2.atoms.size ≤ u.atoms.size := by simpa using hu.atoms.length_le
    rcases List.mem_cons.1 hr with rfl | hr
    · exact ⟨h5.trans_le hs, hp.congr fun x _ => by dsimp only; rw [hu.atom h5, h6]; rfl⟩
    · obtain rfl := List.mem_singleton.1 hr
      exact ⟨h7.trans_le hs, hq.congr fun x _ => by dsimp only; rw [hu.atom h7, h8]; rfl⟩
  · simp only [ite_true] at h2 ⊢
    refine T.bind (maxExp_spec h1 h2 hg) fun ⟨i, b, g⟩ t2 l2 ok ⟨⟨h5, h6⟩, h9⟩ => T.pure ?_
    dsimp only at h5 h6 h9
    refine ⟨fun x => eval b x, E_arg fun x hx => by have := ok.good hx i; rwa [h6] at this, h9, fun u p q hu hp hq =>
      T.bind (fadd_spec hp hq) fun f w hw _ hf => substF_spec (fun r hr => ?_) (h9.mono (hu.trans hw))⟩
    have hs : t2.atoms.size ≤ w.atoms.size := by simpa using (hu.trans hw).atoms.length_le
    obtain rfl := List.mem_singleton.1 hr
    exact ⟨h5.trans_le hs, hf.congr fun x _ => by dsimp only; rw [(hu.trans hw).atom h5, h6]; simp [sn, cn, eval]⟩

/-! ## All spellings of a fraction -/

/-- A list of terms has the value `y`, up to a constant for a summand. -/
def Upto (use : Use) (t : St) (l : List Order.Term) (y : ℝ → ℝ) : Prop :=
  ∃ k : ℝ, (use ≠ .summand → k = 0) ∧ ∀ x, t.Needs x → Order.Sums x l (y x + k)

theorem Upto.mono {use : Use} {l : List Order.Term} (h : Upto use s l y) (hn : s.need ⊆ t.need) : Upto use t l y :=
  have ⟨k, h1, h2⟩ := h; ⟨k, h1, fun x hx => h2 x fun n hn' => hx n (hn hn')⟩

theorem Upto.of {use : Use} {l : List Order.Term} (h : ∀ x, s.Needs x → Order.Sums x l (y x)) : Upto use s l y :=
  ⟨0, fun _ => rfl, fun x hx => by rw [add_zero]; exact h x hx⟩

/-- Constant terms are left out. -/
theorem Upto.free {l : List Order.Term} (h : Upto .summand s l y) :
    Upto .summand s (l.filter fun t => (t.num ++ t.den).any (·.1.hasVar)) y := by
  obtain ⟨k, _, h⟩ := h
  have key : ∀ (l : List Order.Term), ∃ k : ℝ, ∀ x, (l.map (Order.Term.val x)).sum =
      ((l.filter fun t => (t.num ++ t.den).any (·.1.hasVar)).map (Order.Term.val x)).sum + k := by
    intro l
    induction l with
    | nil => exact ⟨0, fun x => by simp⟩
    | cons t l ih =>
      obtain ⟨k, hk⟩ := ih
      by_cases ht : (t.num ++ t.den).any (·.1.hasVar) = true
      · exact ⟨k, fun x => by rw [List.filter_cons, ite_eq_left ht]; simp [hk, add_assoc]⟩
      · refine ⟨t.val 0 + k, fun x => ?_⟩
        rw [List.filter_cons, ite_eq_right ht, List.map_cons, List.sum_cons, hk]
        have h0 : ∀ e ∈ t.num ++ t.den, eval e.1 x = eval e.1 0 := fun e he => (eval_const_expr (by
          by_contra h; exact ht (List.any_eq_true.2 ⟨e, he, by simpa using h⟩)) x 0).1
        have h1 : ∀ l : List (Expr × ℕ), (∀ e ∈ l, eval e.1 x = eval e.1 0) → Order.nval x l = Order.nval 0 l := fun l hl => by
          unfold Order.nval; exact congrArg List.prod (List.map_congr_left fun e he => by rw [hl e he])
        rw [Order.Term.val, Order.Term.val, h1 t.num fun e he => h0 e (List.mem_append_left _ he), h1 t.den fun e he => h0 e (List.mem_append_right _ he)]
        ring
  obtain ⟨c, hc⟩ := key l
  refine ⟨k - c, fun h => absurd rfl h, fun x hx => ⟨fun t ht => (h x hx).1 t (List.mem_of_mem_filter ht), ?_⟩⟩
  have := (h x hx).2
  rw [hc x] at this; linarith

/-- The atoms that occur decide the value. -/
theorem eval_congr_vars {p : Poly} {v w : ℕ → ℝ} (h : ∀ i ∈ PP.vars p, v i = w i) : Poly.eval v p = Poly.eval w p := by
  have hn : ∀ (p : Poly) (n : ℕ), n ≤ p.foldl (fun a t => max a t.2.length) n ∧ ∀ t ∈ p, t.2.length ≤ p.foldl (fun a t => max a t.2.length) n := by
    intro p
    induction p with
    | nil => intro n; simp
    | cons t p ih =>
      intro n
      obtain ⟨h1, h2⟩ := ih (max n t.2.length)
      refine ⟨(le_max_left _ _).trans h1, fun u hu => ?_⟩
      rcases List.mem_cons.1 hu with rfl | hu
      · exact (le_max_right _ _).trans h1
      · exact h2 u hu
  have hv : ∀ t ∈ p, ∀ i, t.2.getD i 0 ≠ 0 → v i = w i := fun t ht i hi => h i <| by
    unfold PP.vars
    refine List.mem_filter.2 ⟨List.mem_range.2 (lt_of_lt_of_le (not_le.1 fun hl => hi ?_) ((hn p 0).2 t ht)), ?_⟩
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hl]; rfl
    · exact List.any_eq_true.2 ⟨t, ht, by simpa using hi⟩
  have key : ∀ (m : Mono) (v w : ℕ → ℝ), (∀ i, m.getD i 0 ≠ 0 → v i = w i) → Mono.eval v m = Mono.eval w m := by
    intro m
    induction m with
    | nil => intros; rfl
    | cons k m ih =>
      intro v w e
      rw [Mono.eval, Mono.eval, ih _ _ fun i hi => e (i + 1) hi]
      by_cases hk : k = 0
      · simp [hk]
      · rw [e 0 hk]
  rw [Poly.eval, Poly.eval, List.map_congr_left fun t ht => by rw [key t.2 v w (hv t ht)]]

/-- `i` is a square root of a constant. -/
def RootAt (s : St) (i : ℕ) : Prop := ∃ c, s.atom i = root (const c) 2

theorem RootAt.mono {i : ℕ} (h : RootAt s i) (hl : Le s t) : RootAt t i := have ⟨c, h⟩ := h; ⟨c, by rw [hl.atom_ne (by rw [h]; simp), h]⟩

theorem RootAt.ne (ok : Ok s) {i : ℕ} (h : RootAt s i) {u : St} {x : ℝ} (hu : Le s u) (hx : u.Needs x) : u.V x i ≠ 0 := by
  obtain ⟨c, hc⟩ := h
  have h1 := ok.good (hu.needs hx) i
  rw [hc] at h1
  rw [St.V, vals, hu.atom_ne (by rw [hc]; simp), hc]
  exact (Real.rpow_pos_of_pos h1.2.1 _).ne'

theorem timesRoot_spec {i : ℕ} (hi : RootAt s i) (hg : Fr s g y) : T s (timesRoot i g) fun f t => Fr t f y := by
  refine T.ok fun ok => get_spec ?_
  dsimp only
  split
  · exact T.bind (Q := fun _ _ => False) T.throw fun _ _ _ _ h => h.elim
  next h0 =>
  simp only [Bool.not_eq_true', Bool.not_eq_false, Bool.and_eq_true] at h0
  have h1 : ∀ p, inTable s p = true → Fr s (p, PP.one) fun x => Poly.eval (s.V x) p := fun p hp u x hu _ => by
    simp [PP.eval_one, inTable_eval hp hu]
  refine T.bind (mkF_spec (h1 _ h0.1)) fun n t1 l1 _ hn => T.bind (mkF_spec ((h1 _ h0.2).mono l1)) fun d t2 l2 _ hd => ?_
  have hc : (PP.content d.1 * if negLead d then -1 else 1) ≠ 0 := mul_ne_zero (PP.content_pos _).ne' (by split_ifs <;> norm_num)
  generalize (PP.content d.1 * if negLead d then -1 else 1) = c at hc ⊢
  split_ifs with h2
  · refine T.pure fun u x hu hx => ?_
    obtain ⟨_, h3⟩ := hn u x (l2.trans hu) hx
    obtain ⟨_, h4⟩ := hd u x hu hx
    rw [h2.1, PP.eval_one, div_one] at h3
    rw [h2.2, PP.eval_one, div_one] at h4
    have hl := (l1.trans l2).trans hu
    have h5 := RootAt.ne ok hi (Le.refl s) (hl.needs hx)
    obtain ⟨h6, h7⟩ := hg s x (Le.refl s) (hl.needs hx)
    have hc : ((1 / c : ℚ) : ℝ) ≠ 0 := Rat.cast_ne_zero.2 (one_div_ne_zero hc)
    simp only [PP.eval_smul, h3, h4, PP.eval_mul, Poly.eval_atom]
    exact ⟨mul_ne_zero hc (mul_ne_zero h6 h5), by rw [mul_div_mul_left _ _ hc, mul_div_mul_right _ _ h5, h7]⟩
  · exact T.throw

theorem rootWays_spec (hg : Fr s g y) : T s (rootWays g) fun l t => ∀ h ∈ l, Fr t h y := by
  refine look_spec ?_
  dsimp only
  split_ifs
  · exact T.pure fun h hh => by rw [List.mem_singleton.1 hh]; exact hg
  refine (T.foldlM (I := fun alt is t => (∀ h ∈ alt, Fr t h y) ∧ ∀ i ∈ is, RootAt t i) _ _ s ⟨fun h hh => by rw [List.mem_singleton.1 hh]; exact hg,
    fun i hi => ?_⟩ ?_).mono fun _ _ _ _ h => h.1
  · have := (List.mem_filter.1 (List.mem_of_mem_take hi)).2
    split at this
    · next c h => exact ⟨c, h⟩
    · cases this
  · rintro alt i is t ⟨h1, h2⟩
    refine (T.foldlM (I := fun acc hs u => Le t u ∧ (∀ h ∈ acc, Fr u h y) ∧ ∀ h ∈ hs, Fr u h y) alt alt t ⟨Le.refl t, h1, h1⟩ ?_).mono
      fun acc u hu _ h => ⟨h.2.1, fun j hj => (h2 j (List.mem_cons_of_mem _ hj)).mono h.1⟩
    rintro acc h hs u ⟨hl, h3, h4⟩
    refine T.bind (try_spec (timesRoot_spec ((h2 i List.mem_cons_self).mono hl) (h4 h List.mem_cons_self))) fun r w _ _ ⟨e, hr⟩ => ?_
    subst e
    split
    · next f w _ =>
      obtain ⟨h5, h6, h7⟩ := hr f w rfl
      refine T.bind (T.set (Q := fun _ v => v = w) h5 (fun _ => h6) rfl) fun _ v _ _ e => T.pure ?_
      subst e
      refine ⟨hl.trans h5, fun q hq => ?_, fun q hq => (h4 q (List.mem_cons_of_mem _ hq)).mono h5⟩
      split_ifs at hq
      · exact (h3 q hq).mono h5
      · rcases List.mem_append.1 hq with hq | hq
        · exact (h3 q hq).mono h5
        · rw [List.mem_singleton.1 hq]; exact h7
    · exact T.pure ⟨hl, h3, fun q hq => h4 q (List.mem_cons_of_mem _ hq)⟩

theorem unfoldRoot_spec (ok : Ok s) (hg : Fr s g y) (h : unfoldRoot s.rels g = some f) : Fr s f y := by
  unfold unfoldRoot at h
  obtain ⟨⟨i, q, j⟩, h1, h⟩ := Option.bind_eq_some_iff.1 h
  cases h
  obtain ⟨a, _, h1⟩ := List.exists_of_findSome?_eq_some h1
  split at h1
  · next q' n d hr =>
    dsimp only at h1
    split_ifs at h1 with h2
    cases h1
    obtain ⟨h2, h3, _⟩ := h2
    refine Fr.mk fun u x hu hx => ?_
    have h4 := (ok.rel hu hx hr).1
    dsimp only at h4
    rw [h2, h3, PP.eval_one, mul_one, Poly.eval_atom] at h4
    have key : ∀ p : Poly, Poly.eval (u.V x) (PP.nz (p.map fun t => (t.1, Mono.trim (Mono.mul (t.2.set (PP.nvars n - 1) 0)
        (List.replicate i 0 ++ [q * t.2.getD (PP.nvars n - 1) 0]))))) = Poly.eval (u.V x) p := fun p => by
      rw [PP.eval_nz]
      refine eval_map _ _ _ fun t _ => ?_
      rw [Mono.eval_trim, Mono.eval_mul, eval_single_pow, pow_mul, h4, mono_set (u.V x) t.2 (PP.nvars n - 1)]; ring
    dsimp only
    rw [key, key]
    exact hg u x hu hx
  · cases h1

theorem waysOf_spec {S : Option Sys} (hS : ∀ S' ∈ S, SysOk s S') (hints : List Poly) (full : Bool) (hg : Fr s g y) :
    T s (waysOf S hints full g) fun l t => ∀ w ∈ l, ∀ x, t.Needs x → Order.Sums x w.2.2 (y x) := by
  unfold waysOf
  dsimp only
  split
  · next h0 =>
    refine T.pure fun w hw x hx => ?_
    rw [List.mem_singleton.1 hw, hg.num_zero h0 hx]
    exact Order.Sums.nil
  refine T.ok fun ok => look_spec ?_
  have h1 : ∀ w ∈ spell s.atom S hints full g, ∀ x, s.Needs x → Order.Sums x w.2.2 (y x) := fun w hw x hx => by
    obtain ⟨h2, h3⟩ := hg s x (Le.refl s) hx
    rw [← h3]
    exact is_spell (ok.good hx) (fun S' h' => hS S' h' s x (Le.refl s) hx) hints full h2 w hw
  split
  · exact T.pure h1
  next S' =>
  split_ifs
  · exact T.pure h1
  refine T.bind (try_spec (T.bind (finv_spec hg) fun f t hl _ h => (rational_spec S'.v h.1).mono fun f t' hl' _ h' =>
    And.intro h' fun x hx => h.2 x (hl'.needs hx))) fun r u _ _ ⟨e, hr⟩ => ?_
  subst e
  split
  · exact T.pure h1
  next h t _ =>
  obtain ⟨h2, h3, h4, h5⟩ := hr h t rfl
  refine T.bind (T.set (Q := fun _ v => v = t) h2 (fun _ => h3) rfl) fun _ v _ _ e => ?_
  subst e
  refine look_spec (T.pure ?_)
  intro w hw x hx
  rcases List.mem_append.1 hw with hw | hw
  · exact h1 w hw x (h2.needs hx)
  · obtain ⟨w, hw', rfl⟩ := List.mem_map.1 hw
    obtain ⟨h6, h7⟩ := h4 _ x (Le.refl _) hx
    have hS' : ∀ S'' ∈ some S', vals (St.atom _) x S''.v ^ 2 = Poly.eval (vals (St.atom _) x) S''.r := fun S'' h' => (hS S'' h').mono h2 _ x (Le.refl _) hx
    have h8 := is_oneFrac (g := h) (h3.good hx) hS' hints [] true h6 w hw'
    replace h8 : Order.Sums x w.2.2 (y x)⁻¹ := ⟨h8.1, h8.2.trans h7⟩
    have h9 := (Is.const x 1).div (Order.sumE_is h8) (inv_ne_zero (h5 x hx))
    rw [Rat.cast_one, one_div, inv_inv] at h9
    exact is_sp h9

theorem spellings_spec {S : Option Sys} (hS : ∀ S' ∈ S, SysOk s S') (hints : List Poly) (use : Use) (hg : Fr s g y) :
    T s (spellings S hints use g) fun r t => Upto use t r.1.2 y ∧ r.2 = g := by
  refine T.bind (rootWays_spec hg) fun alt t hl ok h1 => look_spec (get_spec ?_)
  dsimp only
  generalize hints ++ _ = hints
  have hS := fun S' h' => (hS S' h').mono hl
  have h2 : ∀ h ∈ alt ++ (alt.filterMap (unfoldRoot t.rels)).filter (!alt.contains ·), Fr t h y := fun h hh => by
    rcases List.mem_append.1 hh with hh | hh
    · exact h1 h hh
    · obtain ⟨a, ha, hh⟩ := List.mem_filterMap.1 (List.mem_of_mem_filter hh)
      exact unfoldRoot_spec ok (h1 a ha) hh
  generalize alt ++ (alt.filterMap (unfoldRoot t.rels)).filter (!alt.contains ·) = alt at h2 ⊢
  -- the fractions that are spelled out: `g`, less a constant
  have h3 : ∀ c ∈ (if use = .summand then alt.flatMap fun g => ((shifts t.atom g).filter fun c => (PP.vars c.2).all fun i => !(t.atom i).hasVar).map
      fun c => (c.1, PP.sub g.1 (PP.mul c.2 g.2), g.2) else alt.map (false, ·)), ∃ k : ℝ, (use ≠ .summand → k = 0) ∧ Fr t c.2 fun x => y x + k := by
    intro c hc
    split at hc
    · next hu =>
      obtain ⟨a, ha, hc⟩ := List.mem_flatMap.1 hc
      obtain ⟨c, hc', rfl⟩ := List.mem_map.1 hc
      have hv := (List.mem_filter.1 hc').2
      simp only [List.all_eq_true, Bool.not_eq_true'] at hv
      refine ⟨-Poly.eval (t.V 0) c.2, fun h => absurd hu h, fun u x hu hx => ?_⟩
      obtain ⟨h4, h5⟩ := h2 a ha u x hu hx
      have h6 : Poly.eval (u.V x) c.2 = Poly.eval (t.V 0) c.2 := eval_congr_vars fun i hi => by
        by_cases h7 : i < t.atoms.size
        · rw [St.V, St.V, vals, vals, hu.atom h7]; exact (eval_const_expr (hv i hi) x 0).1
        · have := hv i hi
          rw [St.atom, Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (not_lt.1 h7)] at this
          cases this
      refine ⟨h4, ?_⟩
      dsimp only
      rw [PP.eval_sub, PP.eval_mul, h6, sub_div, h5, mul_div_cancel_right₀ _ h4]; ring
    · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hc
      exact ⟨0, fun _ => rfl, (h2 a ha).congr fun x _ => (add_zero _).symm⟩
  generalize (if use = .summand then alt.flatMap fun g => ((shifts t.atom g).filter fun c => (PP.vars c.2).all fun i => !(t.atom i).hasVar).map
      fun c => (c.1, PP.sub g.1 (PP.mul c.2 g.2), g.2) else alt.map (false, ·)) = gs at h3 ⊢
  refine T.bind (T.foldlM (I := fun (l : List Way) gs u => Le t u ∧ (∀ w ∈ l, Upto use u w.2.2 y) ∧ ∀ c ∈ gs, c ∈ gs ∧ ∃ k : ℝ, (use ≠ .summand → k = 0) ∧
    Fr t c.2 fun x => y x + k) gs _ t ⟨Le.refl t, by simp, fun c hc => ⟨hc, h3 c hc⟩⟩ ?_) fun l u _ _ ⟨_, h4, _⟩ => ?_
  · rintro l c gs u ⟨hu, h4, h5⟩
    obtain ⟨_, k, hk, h6⟩ := h5 c List.mem_cons_self
    refine T.bind (waysOf_spec (fun S' h' => (hS S' h').mono hu) hints _ (h6.mono hu)) fun ws v hv _ h7 => T.pure
      ⟨hu.trans hv, fun w hw => ?_, fun d hd => ⟨hd, (h5 d (List.mem_cons_of_mem _ hd)).2⟩⟩
    rcases List.mem_append.1 hw with hw | hw
    · exact (h4 w hw).mono hv.need
    · obtain ⟨w, hw', rfl⟩ := List.mem_map.1 hw
      have h8 : Upto use v w.2.2 y := ⟨k, hk, h7 w hw'⟩
      dsimp only
      split_ifs with hs
      · subst hs
        unfold Sp.free
        dsimp only
        split_ifs
        · exact h8
        · exact h8.free
      · exact h8
  · have h5 : ∀ w ∈ (if use = .arg then l.filter (·.1 ≠ 4) else l), Upto use u w.2.2 y := fun w hw => by
      split_ifs at hw
      · exact h4 w (List.mem_of_mem_filter hw)
      · exact h4 w hw
    split
    · next s hs =>
      obtain ⟨w, hw, rfl⟩ := choose_mem hs
      exact T.pure ⟨h5 w hw, rfl⟩
    · exact T.throw

/-! ## The search -/

/-- A try: a spelling of the fraction, and the fraction in the new table. -/
def TryOk (use : Use) (y : ℝ → ℝ) (r : Sp × Frac) (t : St) : Prop := Upto use t r.1.2 y ∧ Fr t r.2 y

theorem tooLong_spec {α : Type} {c : Prop} [Decidable c] {m : M α} {e : String} {Q : α → St → Prop} (h : T s m Q) :
    T s (if c then (throw e : M PUnit) >>= fun _ => m else m) Q := by
  split
  · exact T.bind (Q := fun _ _ => False) T.throw fun _ _ _ _ h => h.elim
  · exact h

theorem half_spec {G : Gen} {β : ℝ → ℝ} (h : E s G.1 β) : E s (scaled (1 / 2) G.1) fun x => β x / 2 := fun hx => by
  convert scaled_spec (r := 1 / 2) h hx using 1; push_cast; ring

theorem byPair_spec {hyp : Bool} {G : Gen} (h : GenOk hyp s G y) (hints : List Poly) (use : Use) (lim : ℕ) (half : Bool) (j : ℕ) :
    T s (byPair hints use lim hyp half j G) (TryOk use y) := by
  obtain ⟨β, h1, h2, h3⟩ := h
  have key : ∀ (S : Sys) (a c : Frac) (t : St), Le s t → SysOk t S → Fr t a (fun x => sn hyp (β x)) → Fr t c (fun x => cn hyp (β x)) →
      T t (do let h ← rational S.v (← G.2.2 a c)
              if lim < h.1.length + h.2.length then throw "too long"
              spellings (some S) hints use h) (TryOk use y) := by
    intro S a c t hl hS ha hc
    refine T.bind (h3 t a c hl ha hc) fun f t1 l1 _ hf => T.bind (rational_spec S.v hf) fun f t2 l2 _ hf => tooLong_spec ?_
    refine (spellings_spec (fun S' h' => by cases h'; exact hS.mono (l1.trans l2)) hints use hf).mono fun r t3 l3 _ h => ⟨h.1, ?_⟩
    rw [h.2]; exact hf.mono l3
  unfold byPair
  cases half
  · refine T.bind (pair_spec h1 j) fun ⟨S, a, c⟩ t hl _ hp => key S a c t hl hp.sys hp.sin hp.cos
  · refine T.bind (pair_spec (half_spec h1) j) fun ⟨S, a, c⟩ t hl _ hp => T.bind (double_spec hp.sin hp.cos) fun ⟨a, c⟩ t1 l1 _ hd => ?_
    refine key S a c t1 (hl.trans l1) (hp.sys.mono l1) (hd.1.congr fun x _ => ?_) (hd.2.congr fun x _ => ?_) <;> congr 1 <;> ring

theorem byHalf_spec {hyp : Bool} {G : Gen} (h : GenOk hyp s G y) (hints : List Poly) (use : Use) (lim : ℕ) {k : ℕ} (hk : k < 2) :
    T s (byHalf hints use lim hyp k G) (TryOk use y) := by
  obtain ⟨β, h1, h2, h3⟩ := h
  refine T.bind (pair_spec (half_spec h1) 2) fun ⟨S, a, c⟩ t hl _ hp => T.bind (double_spec hp.sin hp.cos) fun ⟨a, c⟩ t1 l1 _ hd => ?_
  refine T.bind (h3 t1 a c (hl.trans l1) (hd.1.congr fun x _ => by congr 1; ring) (hd.2.congr fun x _ => by congr 1; ring))
    fun f t2 l2 _ hf => ?_
  refine T.bind (homog_spec (β := fun x => β x / 2) (fun hx => by
    convert h1 (((hl.trans l1).trans l2).needs hx) using 1; ring) hk (fun u x hu hx => hp.tan rfl u x ((l1.trans l2).trans hu) hx) hf)
    fun ⟨S, f⟩ t3 l3 _ hf => tooLong_spec ?_
  refine (spellings_spec (fun S' h' => by cases h'; exact hf.1) hints use hf.2).mono fun r t4 l4 _ h => ⟨h.1, ?_⟩
  rw [h.2]; exact hf.2.mono l4

theorem byMultiples_spec {hyp : Bool} {G : Gen} (h : GenOk hyp s G y) (use : Use) : T s (byMultiples use hyp G) (TryOk use y) := by
  obtain ⟨β, h1, h2, h3⟩ := h
  refine T.bind (pair_spec h1 0) fun ⟨S, a, c⟩ t hl_1 _ hp => T.bind (h3 t a c hl_1 hp.sin hp.cos) fun f t1 l1 _ hf =>
    T.bind (rational_spec S.v hf) fun f t2 l2 _ hf => ?_
  dsimp only
  split
  · exact T.bind (Q := fun _ _ => False) T.throw fun _ _ _ _ h => h.elim
  next h0 =>
  rw [not_not] at h0
  have hl := l1.trans l2
  refine T.bind (fourier_spec (h1.mono (hl_1.trans hl)) (hyp := hyp) fun x hx => (hp.atoms rfl).2 t2 x hl hx) fun e t3 l3 _ he => T.pure ⟨?_, hf.mono l3⟩
  have h4 : Upto use t3 (Order.sum (Order.terms e)).1 y := Upto.of fun x hx => by
    have := Order.sum_sums (Order.terms_sums (he hx))
    have h5 := (hf t2 x (Le.refl t2) (l3.needs hx)).2
    rw [h0, PP.eval_one, div_one] at h5
    exact ⟨this.1, this.2.trans h5⟩
  dsimp only
  split_ifs with hu
  · subst hu; exact h4.free
  · exact h4

theorem firstBest_spec {l : List (M (Sp × Frac))} {Q : Sp × Frac → St → Prop} (h : ∀ m ∈ l, T s m Q) :
    T s (firstBest l) fun r t => t = s ∧ ∀ a u, r = some (a, u) → Le s u ∧ Ok u ∧ Q a u := by
  unfold firstBest
  refine (T.foldlM (I := fun (r : Option ((Sp × Frac) × St)) l t => t = s ∧ (∀ m ∈ l, T s m Q) ∧ ∀ a u, r = some (a, u) → Le s u ∧ Ok u ∧ Q a u) l none s
    ⟨rfl, h, by simp⟩ ?_).mono fun r t _ _ h => ⟨h.1, h.2.2⟩
  rintro r m l t ⟨rfl, h1, h2⟩
  have h3 := fun m' hm => h1 m' (List.mem_cons_of_mem _ hm)
  refine T.bind (try_spec (h1 m List.mem_cons_self)) fun r' u _ _ ⟨e, h4⟩ => ?_
  subst e
  split
  · exact T.pure ⟨rfl, h3, h2⟩
  · refine T.pure ⟨rfl, h3, ?_⟩
    split
    · exact h4
    · exact h2

theorem mem_of_ite {α : Type} {c : Prop} [Decidable c] {l : List α} {a : α} (h : a ∈ if c then l else []) : a ∈ l := by
  split at h; exacts [h, by cases h]

theorem trials_spec {hyp : Bool} {G : Gen} (h : GenOk hyp s G y) (hints : List Poly) (use : Use) (lim : ℕ) :
    ∀ m ∈ trials hints use lim hyp G, T s m (TryOk use y) := by
  intro m hm
  unfold trials at hm
  dsimp only at hm
  obtain ⟨half, _, hm⟩ := List.mem_flatMap.1 hm
  obtain ⟨j, _, hm⟩ := List.mem_flatMap.1 hm
  rcases List.mem_append.1 hm with hm | hm
  · rw [List.mem_singleton.1 (mem_of_ite hm)]; exact byPair_spec h hints use lim half j
  · rcases List.mem_append.1 (mem_of_ite hm) with hm | hm
    · rcases List.mem_cons.1 (mem_of_ite hm) with rfl | hm
      · exact byHalf_spec h hints use lim (by norm_num)
      · rw [List.mem_singleton.1 hm]; exact byHalf_spec h hints use lim (by norm_num)
    · rw [List.mem_singleton.1 hm]; exact byMultiples_spec h use

theorem TryOk.mono {use : Use} {r : Sp × Frac} (h : TryOk use y r s) (hl : Le s t) : TryOk use y r t := ⟨h.1.mono hl.need, h.2.mono hl⟩

theorem rewriteGen_spec (hints : List Poly) (use : Use) {out : Sp × Frac} (h : TryOk use y out s) (a : Bool × Expr) :
    T s (rewriteGen hints use out a) (TryOk use y) := by
  unfold rewriteGen
  split_ifs
  · exact T.pure h
  refine T.bind (try_spec (Q := fun r t => ∀ p u, r.2 = some (p, u) → Le t u ∧ Ok u ∧ TryOk use y p u) (T.bind (startGen_spec h.2) fun G t _ _ hG =>
    T.bind (firstBest_spec (trials_spec hG hints use _)) fun r u _ _ hr => T.pure ?_)) fun r t _ _ ⟨e, hr⟩ => ?_
  · obtain ⟨rfl, hr⟩ := hr; exact hr
  subst e
  split
  · next big r s' u _ =>
    obtain ⟨h1, _, h3⟩ := hr _ _ rfl
    obtain ⟨h4, h5, h6⟩ := h3 _ _ rfl
    split_ifs
    · refine T.bind (T.set (Q := fun _ v => v = s') (h1.trans h4) (fun _ => h5) rfl) fun _ v _ _ e => T.pure ?_
      subst e; exact h6
    · exact T.pure h
  · exact T.pure h

theorem baseOf_spec (fs : List (Bool × Expr)) : ∀ S ∈ baseOf s fs, SysOk s S := by
  intro S hS
  unfold baseOf at hS
  split at hS
  · split at hS
    · next i j hi hj =>
      cases hS
      obtain ⟨h1, h2⟩ := idx_atom hi
      obtain ⟨h3, h4⟩ := idx_atom hj
      intro u x hu hx
      dsimp only
      rw [PP.eval_sub, PP.eval_mul, Poly.eval_atom, PP.eval_one, V_eq h1 h2 hu, V_eq h3 h4 hu, ← pow_two]
      exact Real.cos_sq' _
    · cases hS
  · cases hS

theorem shortestBy_spec (rev : Bool) (use : Use) (hints : List Poly) (hg : Fr s g y) :
    T s (shortestBy rev use hints g) fun r t => Upto use t r.2 y := by
  refine scratch_spec ?_ fun _ _ _ hn h => h.mono hn
  split
  · next h0 =>
    exact T.pure (Upto.of fun x hx => by rw [hg.num_zero h0 hx]; exact Order.Sums.nil)
  refine get_spec (look_spec ?_)
  dsimp only
  refine T.bind (spellings_spec (baseOf_spec _) hints use hg) fun r t hl _ h => T.bind (T.foldlM (I := fun r _ t => TryOk use y r t) _ r t ⟨h.1, h.2 ▸ hg.mono hl⟩
    fun r a _ t h => rewriteGen_spec hints use h a) fun r t _ _ h => T.pure h.1

/-- **The shortest spelling** of a fraction has its value wherever the assumptions of the run hold; for a summand up to an additive constant. -/
theorem shortest_spec (use : Use) (hints : List Poly) (hg : Fr s g y) : T s (shortest use hints g) fun r t => Upto use t r.2 y := by
  refine T.bind (shortestBy_spec false use hints hg) fun a t hl _ ha => look_spec ?_
  split_ifs
  · exact T.pure ha
  refine T.bind (shortestBy_spec true use hints (hg.mono hl)) fun b u hu _ hb => T.pure ?_
  split_ifs
  · exact hb
  · exact ha.mono hu.need

end AntiderivCheck.RealForm.Short
