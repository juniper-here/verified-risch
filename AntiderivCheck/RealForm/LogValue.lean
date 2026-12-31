import AntiderivCheck.RealForm.ShortValue

/-!
# Logs, arctangents and roots keep the value

The steps of `Short.lean` on a sum `∑ g · h` of products of functions. Up to a function that is constant around every point where the assumptions of the
run hold, the result of `assemble` has the value of the sum.
-/

namespace AntiderivCheck.RealForm.Short

open Expr St Topology Filter

set_option linter.unusedSectionVars false
variable [ParVal]

variable {s t : St} {f g : Frac} {y z : ℝ → ℝ}

/-! ## Reading -/

theorem eval_logNeg (x : ℝ) : eval logNeg x = 0 := by simp [logNeg, eval]

theorem dropNeg_spec (h : Fr s f y) : Fr s (dropNeg s f) y := by
  unfold dropNeg
  split
  · exact h
  next w hw =>
  obtain ⟨h1, h2⟩ := idx_atom hw
  intro u x hu hx
  have key : ∀ p : Poly, Poly.eval (u.V x) (if p.all fun t => t.2.getD w 0 = 0 then p else p.filter fun t => t.2.getD w 0 = 0) = Poly.eval (u.V x) p := by
    intro p
    split_ifs
    · rfl
    · rename_i h0
      clear h0
      induction p with
      | nil => rfl
      | cons t p ih =>
        rw [List.filter_cons]
        split_ifs with h0
        · rw [Poly.eval_cons, Poly.eval_cons, ih]
        · rw [ih, Poly.eval_cons, mono_set (u.V x) t.2 w, V_eq h1 h2 hu, eval_logNeg, zero_pow (by simpa using h0)]; ring
  dsimp only
  rw [key, key]
  exact h u x hu hx

theorem toE_spec (h : Fr s f y) : T s (toE f) fun e t => E t e y := by
  refine T.ok fun ok => get_spec (T.pure ?_)
  intro x hx
  obtain ⟨h1, h2⟩ := dropNeg_spec h s x (Le.refl s) hx
  rw [← h2]
  unfold fracE
  split_ifs with h3
  · rw [h3, PP.eval_one, div_one]; exact is_polyE (ok.good hx) _
  · exact (is_polyE (ok.good hx) _).div (is_polyE (ok.good hx) _) h1

theorem idx_prefix {A B : List Expr} (h : A <+: B) {a : Expr} {i : ℕ} (hi : idx A a = some i) : idx B a = some i := by
  induction A generalizing B i with
  | nil => cases hi
  | cons b A ih =>
    obtain ⟨l, rfl⟩ := h
    rw [List.cons_append]
    unfold idx at hi ⊢
    split_ifs at hi ⊢ with hb
    · exact hi
    · obtain ⟨j, hj, rfl⟩ := Option.map_eq_some_iff.1 hi
      rw [ih ⟨l, rfl⟩ hj]; rfl

theorem toRF_prefix {A B : List Expr} (h : A <+: B) : ∀ (e : Expr) {r : Poly × Poly}, toRF A e = some r → toRF B e = some r := by
  have ha : ∀ {a : Expr} {r : Poly × Poly}, atomRF A a = some r → atomRF B a = some r := fun {a r} hr => by
    obtain ⟨i, hi, rfl⟩ := Option.map_eq_some_iff.1 hr
    rw [atomRF, idx_prefix h hi]; rfl
  intro e
  induction e with
  | const c => exact fun h => h
  | var | exp _ _ | log _ _ | root _ _ _ | pi | fn _ _ _ => exact ha
  | add a b iha ihb | mul a b iha ihb | div a b iha ihb =>
    intro r hr
    obtain ⟨p, q, hp, hq, rfl⟩ := Option.map₂_eq_some_iff.1 hr
    simp only [toRF, iha hp, ihb hq]; rfl
  | neg a iha | pow a n iha =>
    intro r hr
    obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.1 hr
    simp only [toRF, iha hp]; rfl

theorem V_idx (s : St) (x : ℝ) {a : Expr} {i : ℕ} : idx s.atoms.toList a = some i → s.V x i = eval a x := fun h => by
  have h1 := getD_of_idx h var
  rw [St.V, vals, St.atom, ← h1]
  simp [Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD]

theorem E.good {e : Expr} (h : E s e y) {x : ℝ} (hx : s.Needs x) : Good e x := (h hx).1

/-- `e` has its own value where it is defined. -/
theorem fatom_self {e : Expr} (h : E s e y) : T s (fatom e) fun f t => Fr t f y :=
  (fatom_spec RelFor.none).mono fun _ _ hl _ hf => hf.congr fun _ hx => (h (hl.needs hx)).2

theorem root_pow {e : Expr} {q : ℕ} {x : ℝ} (h : Good (root e q) x) : eval (root e q) x ^ q = eval e x := by
  rw [eval, ← Real.rpow_natCast, ← Real.rpow_mul h.2.1.le, inv_mul_cancel₀ (Nat.cast_ne_zero.2 h.2.2.ne'), Real.rpow_one]

theorem idxFr {e : Expr} {i : ℕ} (hi : s.atoms.idxOf? e = some i) (h : E s e y) : Fr s (Frac.ofPoly (Poly.atom i)) y :=
  (Fr.atom (idx_atom hi).1).congr fun x hx => by rw [(idx_atom hi).2]; exact (h hx).2

theorem readE_spec : ∀ (e : Expr) (s : St) (y : ℝ → ℝ), E s e y → T s (readE e) fun f t => Fr t f y
  | const c, s, y, h => T.pure ((Fr.rat c).congr fun x hx => (h hx).2)
  | add a b, s, y, h => T.bind (readE_spec a s (eval a) fun hx => ⟨(h hx).1.1, rfl⟩) fun f t hl _ hf =>
      T.bind (readE_spec b t (eval b) fun hx => ⟨(h (hl.needs hx)).1.2, rfl⟩) fun g u hu _ hg =>
      (fadd_spec (hf.mono hu) hg).mono fun _ _ hv _ hr => hr.congr fun x hx => (h (((hl.trans hu).trans hv).needs hx)).2
  | mul a b, s, y, h => T.bind (readE_spec a s (eval a) fun hx => ⟨(h hx).1.1, rfl⟩) fun f t hl _ hf =>
      T.bind (readE_spec b t (eval b) fun hx => ⟨(h (hl.needs hx)).1.2, rfl⟩) fun g u hu _ hg =>
      (fmul_spec (hf.mono hu) hg).mono fun _ _ hv _ hr => hr.congr fun x hx => (h (((hl.trans hu).trans hv).needs hx)).2
  | div a b, s, y, h => T.bind (readE_spec a s (eval a) fun hx => ⟨(h hx).1.1, rfl⟩) fun f t hl _ hf =>
      T.bind (readE_spec b t (eval b) fun hx => ⟨(h (hl.needs hx)).1.2.1, rfl⟩) fun g u hu _ hg =>
      (fdiv_spec (hf.mono hu) hg).mono fun _ _ hv _ hr => hr.1.congr fun x hx => (h (((hl.trans hu).trans hv).needs hx)).2
  | neg a, s, y, h => T.bind (readE_spec a s (eval a) fun hx => ⟨(h hx).1, rfl⟩) fun f t hl _ hf =>
      T.pure (hf.neg.congr fun x hx => (h (hl.needs hx)).2)
  | pow a n, s, y, h => T.bind (readE_spec a s (eval a) fun hx => ⟨(h hx).1, rfl⟩) fun f t hl _ hf =>
      (fpow_spec hf n).mono fun _ _ hv _ hr => hr.congr fun x hx => (h ((hl.trans hv).needs hx)).2
  | root a q, s, y, h => by
    refine get_spec ?_
    split
    · next i hi => exact T.pure (idxFr hi h)
    refine T.bind (readE_spec a s (eval a) fun hx => ⟨(h hx).1.1, rfl⟩) fun r t hl _ hr => ?_
    split
    · next c hc =>
      split_ifs with h0
      · refine (rootRat_spec h0.1 h0.2).mono fun f u hu _ hf => hf.congr fun x hx => ?_
        rw [← hr.is_rat hc (hu.needs hx)]; exact (h ((hl.trans hu).needs hx)).2
      · exact T.throw
    · refine T.bind (toE_spec hr) fun e u hu _ he => ?_
      have h1 : ∀ {v : St} {x : ℝ}, Le u v → v.Needs x → Is x (root e q) (y x) := fun hv hx => by
        have h2 := h (((hl.trans hu).trans hv).needs hx)
        have h3 := he (hv.needs hx)
        exact ⟨⟨h3.1, by rw [h3.2]; exact h2.1.2.1, h2.1.2.2⟩, by rw [eval, h3.2]; exact h2.2⟩
      refine (fatom_spec (RelFor.of (hr.mono hu) fun x hx hg => ?_)).mono fun f v hv _ hf => hf.congr fun x hx => (h1 hv hx).2
      rw [root_pow hg, (he hx).2]
  | var, s, y, h | exp _, s, y, h | log _, s, y, h | Expr.pi, s, y, h | fn _ _, s, y, h => fatom_self h

theorem read_spec {e : Expr} (h : E s e y) : T s (read e) fun f t => Fr t f y := by
  refine get_spec ?_
  split
  · next r hr =>
    refine mkF_spec fun t x hl hx => ?_
    have h1 := h (hl.needs hx)
    have := eval_toRF_of e (V_idx t x) h1.1 (toRF_prefix hl.atoms e hr)
    rw [h1.2] at this
    exact ⟨this.1, this.2.symm⟩
  · exact readE_spec e s y h

/-! ## Signs of the arguments of logs -/

theorem firstOf_spec {α : Type} {Q : α → St → Prop} : ∀ (l : List (M α)) (s : St), (∀ m ∈ l, T s m Q) →
    T s (firstOf l) fun r t => ∀ a, r = some a → Q a t
  | [], s, _ => T.pure (by simp)
  | m :: l, s, h => by
    refine T.bind (try_spec (h m List.mem_cons_self)) fun r t _ _ ⟨e, hr⟩ => ?_
    subst e
    split
    · next a u _ =>
      obtain ⟨h1, h2, h3⟩ := hr a u rfl
      refine T.bind (T.set (Q := fun _ v => v = u) h1 (fun _ => h2) rfl) fun _ v _ _ e => T.pure ?_
      subst e
      intro b hb; cases hb; exact h3
    · exact firstOf_spec l _ fun m' hm => h m' (List.mem_cons_of_mem _ hm)

theorem lt_size {i : ℕ} (h : s.atom i ≠ var) : i < s.atoms.size :=
  not_le.1 fun hi => h (by rw [St.atom, Array.getD_eq_getD_getElem?, Array.getElem?_eq_none hi]; rfl)

theorem Same.cons {i : ℕ} {σ : List (ℕ × Frac)} (hi : i < s.atoms.size) (hf : Fr s f fun x => eval (s.atom i) x) (h : Same s σ) :
    Same s ((i, f) :: σ) := fun p hp => by
  rcases List.mem_cons.1 hp with rfl | hp
  exacts [⟨hi, hf⟩, h p hp]

theorem Same.nil : Same s [] := fun p hp => by cases hp

theorem flipLog_spec {w : ℕ} (hw : w < s.atoms.size ∧ s.atom w = logNeg) (i : ℕ) : T s (flipLog w i) fun r t => Same t [r] := by
  refine T.ok fun ok => look_spec ?_
  have hW : ∀ {t}, Le s t → Fr t (Frac.ofPoly (Poly.atom w)) fun _ => 0 := fun hl =>
    ((Fr.atom hw.1).congr fun x _ => by rw [hw.2, eval_logNeg]).mono hl
  split
  · next u hu =>
    have h1 : i < s.atoms.size := lt_size (by rw [hu]; simp)
    have h2 : ∀ x, s.Needs x → Good (log u) x := fun x hx => hu ▸ ok.good hx i
    refine T.bind (read_spec (E_arg fun x hx => (h2 x hx).1)) fun r t1 l1 _ hr => T.bind (toE_spec hr.neg) fun e t2 l2 _ he => ?_
    have h3 : E t2 (log e) fun x => Real.log (eval u x) := fun hx => by
      have := he hx
      exact ⟨⟨this.1, by rw [this.2]; exact neg_ne_zero.2 (h2 _ ((l1.trans l2).needs hx)).2⟩, by rw [eval, this.2, Real.log_neg_eq_log]⟩
    refine T.bind (fatom_self h3) fun a t3 l3 _ ha => T.bind (fsub_spec ha (hW ((l1.trans l2).trans l3))) fun b t4 l4 _ hb => T.pure ?_
    have hl := ((l1.trans l2).trans l3).trans l4
    exact Same.nil.cons (h1.trans_le (by simpa using hl.atoms.length_le)) (hb.congr fun x _ => by rw [hl.atom h1, hu, sub_zero]; rfl)
  · next u hu =>
    have h1 : i < s.atoms.size := lt_size (by rw [hu]; simp)
    have h2 : ∀ x, s.Needs x → Good u x := fun x hx => by have := ok.good hx i; rw [hu] at this; exact this.1
    have h3 : E s (log (sadd u (neg (root (sadd (pow u 2) (const 1)) 2)))) fun x => -Real.arsinh (eval u x) := fun {x} hx => by
      have hu := h2 x hx
      have e1 := (Is.pow ⟨hu, rfl⟩ 2).sadd (Is.const x 1)
      have h0 : 0 < eval u x ^ 2 + 1 := by positivity
      have e2 : Is x (root (sadd (pow u 2) (const 1)) 2) √(eval u x ^ 2 + 1) := by
        refine ⟨⟨e1.1, by rw [e1.2]; simpa using h0, two_pos⟩, ?_⟩
        rw [eval_root_two, e1.2]; simp
      have e3 := (show Is x u (eval u x) from ⟨hu, rfl⟩).sadd ( (⟨e2.1, by rw [eval, e2.2]⟩ : Is x (neg (root (sadd (pow u 2) (const 1)) 2)) (-√(eval u x ^ 2 + 1))))
      have h4 : eval u x < √(eval u x ^ 2 + 1) := by
        rcases le_or_gt (eval u x) 0 with h | h
        · exact h.trans_lt (Real.sqrt_pos.2 h0)
        · rw [← Real.sqrt_sq h.le]; exact Real.sqrt_lt_sqrt (sq_nonneg _) (by rw [Real.sq_sqrt (sq_nonneg _)]; linarith)
      refine ⟨⟨e3.1, by rw [e3.2]; linarith⟩, ?_⟩
      dsimp only
      rw [eval, e3.2, ← Real.arsinh_neg, Real.arsinh, ← Real.log_neg_eq_log]
      congr 1; ring_nf
    refine T.bind (fatom_self h3) fun a t3 l3 _ ha => T.bind (fsub_spec (hW l3) ha) fun b t4 l4 _ hb => T.pure ?_
    have hl := l3.trans l4
    exact Same.nil.cons (h1.trans_le (by simpa using hl.atoms.length_le)) (hb.congr fun x _ => by rw [hl.atom h1, hu]; simp [eval]; rfl)
  · exact T.throw

theorem peek_spec {α : Type} (m : M α) : T s (peek m) fun _ t => t = s := by
  intro r t e ok
  unfold peek at e
  split at e <;> (cases e; exact ⟨Le.refl _, ok, rfl⟩)

theorem Same.of {is : List ℕ} {σ : List (ℕ × Frac)} (h : List.Forall₂ (fun _ r => Same s [r]) is σ) : Same s σ := by
  induction h with
  | nil => exact Same.nil
  | cons h _ ih => exact Same.cons (h _ List.mem_cons_self).1 (h _ List.mem_cons_self).2 ih

theorem orient_spec (hf : Fr s f y) : T s (orient f) fun r t => Fr t r y := by
  refine get_spec ?_
  split
  · exact T.pure hf
  next w hw =>
  have hw := idx_atom hw
  dsimp only
  split_ifs
  · exact T.pure hf
  refine T.bind (peek_spec _) fun b t _ _ e => ?_
  subst e
  split_ifs
  · exact T.pure (dropNeg_spec hf)
  refine T.bind (firstOf_spec (Q := fun r t => Fr t r y) _ _ fun m hm => ?_) fun r t hl _ h => ?_
  · obtain ⟨l, _, hm⟩ := List.mem_filterMap.1 hm
    split_ifs at hm
    cases hm
    refine T.bind (T.mapM (P := fun _ r t => Same t [r]) (fun _ _ _ _ hl h => h.mono hl) l _ fun i _ u hu =>
      flipLog_spec ⟨hw.1.trans_le (by simpa using hu.atoms.length_le), (hu.atom hw.1).trans hw.2⟩ i) fun σ u hu _ hσ => ?_
    refine T.bind (substF_spec (Same.of hσ) (hf.mono hu)) fun g v hv _ hg => T.bind (peek_spec _) fun b w _ _ e => ?_
    subst e
    split_ifs
    · exact get_spec (T.pure (dropNeg_spec hg))
    · exact T.throw
  · split
    · exact T.pure (h _ rfl)
    · exact T.pure ((dropNeg_spec hf).mono hl)

theorem coFns_spec (hf : Fr s f y) : T s (coFns f) fun r t => Fr t r y := by
  refine get_spec ?_
  split
  · exact T.pure hf
  next p hp =>
  have hp := idx_atom hp
  dsimp only
  refine (T.foldlM (I := fun r is t => Le s t ∧ Fr t r y ∧ ∀ i ∈ is, i < s.atoms.size) _ f s ⟨Le.refl s, hf, fun i hi => ?_⟩ ?_).mono fun _ _ _ _ h => h.2.1
  · have := (List.mem_filter.1 hi).2
    refine lt_size fun h => ?_
    rw [St.atom] at h
    rw [h] at this
    cases this
  rintro r i is t ⟨hl, hr, his⟩
  have hi := his i List.mem_cons_self
  refine T.bind (push_spec RelFor.none) fun j u hu _ ⟨h1, h2, _⟩ => ?_
  have hlu := hl.trans hu
  refine T.bind (try_spec (substF_spec (Same.nil.cons (hi.trans_le (by simpa using hlu.atoms.length_le)) (Fr.poly fun v x hv _ => ?_)) (hr.mono hu)))
    fun g v _ _ ⟨e, hg⟩ => ?_
  · rw [PP.eval_nz, hlu.atom hi]
    simp only [Poly.eval_cons, Poly.eval_nil, Mono.eval_single, V_eq h1 h2 hv, V_eq hp.1 hp.2 (hlu.trans hv), eval]
    push_cast; rw [St.atom]; ring
  · subst e
    have his' := fun k hk => his k (List.mem_cons_of_mem _ hk)
    split
    · next g w _ =>
      obtain ⟨h3, h4, h5⟩ := hg g w rfl
      split_ifs
      · refine T.bind (T.set (Q := fun _ v => v = w) h3 (fun _ => h4) rfl) fun _ v _ _ e => T.pure ?_
        subst e
        exact ⟨hlu.trans h3, h5, his'⟩
      · exact T.pure ⟨hlu, hr.mono hu, his'⟩
    · exact T.pure ⟨hlu, hr.mono hu, his'⟩

/-! ## Up to a constant -/

/-- `k` is constant around every point where the assumptions hold. -/
def LC (s : St) (k : ℝ → ℝ) : Prop := ∀ x, s.Needs x → ∀ᶠ z in 𝓝 x, k z = k x

/-- `e` has the value `y`, up to a constant around every point. -/
def Near (s : St) (e : Expr) (y : ℝ → ℝ) : Prop := ∃ k, LC s k ∧ E s e fun x => y x + k x

variable {k k' : ℝ → ℝ} {a b e : Expr}

theorem LC.mono (h : LC s k) (hl : s.need ⊆ t.need) : LC t k := fun x hx => h x fun n hn => hx n (hl hn)
theorem LC.const (c : ℝ) : LC s fun _ => c := fun _ _ => Eventually.of_forall fun _ => rfl
theorem LC.add (h : LC s k) (h' : LC s k') : LC s fun x => k x + k' x := fun x hx => by
  filter_upwards [h x hx, h' x hx] with z h1 h2; rw [h1, h2]
theorem LC.mul (c : ℝ) (h : LC s k) : LC s fun x => c * k x := fun x hx => by filter_upwards [h x hx] with z h1; rw [h1]

/-- `sin D = 0` for a continuous `D`: then `D` is a multiple of `π`, the same around every point. -/
theorem LC.of_sin (ok : Ok s) (hc : ∀ x, s.Needs x → ContinuousAt k x) (h : ∀ x, s.Needs x → Real.sin (k x) = 0) : LC s k := by
  intro x hx
  have h1 := (Metric.continuousAt_iff.1 (hc x hx)) 1 one_pos
  obtain ⟨δ, hδ, h1⟩ := h1
  filter_upwards [Metric.ball_mem_nhds x hδ, ok.near hx] with z hz hz'
  obtain ⟨m, hm⟩ := Real.sin_eq_zero_iff.1 (h x hx)
  obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.1 (h z hz')
  have h2 := h1 hz
  rw [Real.dist_eq, ← hm, ← hn, ← sub_mul, abs_mul, abs_of_pos Real.pi_pos] at h2
  have h3 : |((n - m : ℤ) : ℝ)| < 1 := by
    push_cast
    by_contra h4
    nlinarith [Real.pi_gt_three, abs_nonneg ((n : ℝ) - m)]
  have h4 : n - m = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast h3)
  rw [← hm, ← hn, sub_eq_zero.1 h4]

theorem E.near (h : E s e y) : Near s e y := ⟨fun _ => 0, LC.const 0, fun hx => by simpa using h hx⟩
theorem Near.mono (h : Near s e y) (hl : Le s t) : Near t e y := have ⟨k, h1, h2⟩ := h; ⟨k, h1.mono hl.need, h2.mono hl⟩
theorem Near.congr (h : Near s e y) (he : ∀ x, s.Needs x → y x = z x) : Near s e z :=
  have ⟨k, h1, h2⟩ := h; ⟨k, h1, fun {x} hx => by have := h2 hx; dsimp only at this ⊢; rwa [he x hx] at this⟩

theorem Near.sadd (h : Near s a y) (h' : Near s b z) : Near s (sadd a b) fun x => y x + z x := by
  obtain ⟨k, h1, h2⟩ := h
  obtain ⟨k', h3, h4⟩ := h'
  exact ⟨_, h1.add h3, fun {x} hx => by
    have := (h2 hx).sadd (h4 hx)
    rwa [show y x + k x + (z x + k' x) = y x + z x + (k x + k' x) by ring] at this⟩

/-- Times a constant coefficient. -/
theorem Near.times {c : Sp} {κ : ℝ} (hc : ∀ x, s.Needs x → Order.Sums x c.2 κ) (h : Near s e y) : Near s (times c e) fun x => κ * y x := by
  obtain ⟨k, h1, h2⟩ := h
  exact ⟨_, h1.mul κ, fun {x} hx => by
    have := (Order.sumE_is (hc x hx)).smulE (h2 hx)
    rwa [mul_add] at this⟩

theorem Near.sp (h : Near s e y) : Near s (Order.sumE (sp e).2) y := have ⟨k, h1, h2⟩ := h; ⟨k, h1, fun hx => Order.sumE_is (is_sp (h2 hx))⟩

theorem Upto.near {use : Use} {l : List Order.Term} (h : Upto use s l y) : Near s (Order.sumE l) y :=
  have ⟨k, _, h2⟩ := h; ⟨fun _ => k, LC.const k, fun hx => Order.sumE_is (h2 _ hx)⟩

theorem Upto.sums {use : Use} {l : List Order.Term} (hu : use ≠ .summand) (h : Upto use s l y) {x : ℝ} (hx : s.Needs x) : Order.Sums x l (y x) := by
  obtain ⟨k, h1, h2⟩ := h
  have := h2 x hx
  rwa [h1 hu, add_zero] at this

theorem Upto.toE {use : Use} {l : List Order.Term} (hu : use ≠ .summand) (h : Upto use s l y) : E s (Order.sumE l) y :=
  fun hx => Order.sumE_is (h.sums hu hx)

theorem E.cont (ok : Ok s) (h : E s e y) {x : ℝ} (hx : s.Needs x) : ContinuousAt y x :=
  (St.continuousAt_eval (h hx).1).congr (by filter_upwards [ok.near hx] with z hz using (h hz).2)

/-! ## Logs -/

/-- `l` is `log |y|` up to one constant, which is `0` if `up` does not hold. -/
def IsLog (up : Bool) (s : St) (l : List Order.Term) (y : ℝ → ℝ) : Prop :=
  ∃ c : ℝ, (up = false → c = 0) ∧ ∀ x, s.Needs x → Order.Sums x l (Real.log (y x) + c)

theorem IsLog.mono {up : Bool} {l : List Order.Term} (h : IsLog up s l y) (hl : Le s t) : IsLog up t l y :=
  have ⟨c, h1, h2⟩ := h; ⟨c, h1, fun x hx => h2 x (hl.needs hx)⟩

theorem IsLog.near {up : Bool} {l : List Order.Term} (h : IsLog up s l y) : Near s (Order.sumE l) fun x => Real.log (y x) :=
  have ⟨c, _, h2⟩ := h; ⟨fun _ => c, LC.const c, fun hx => Order.sumE_is (h2 _ hx)⟩

theorem is_log {e : Expr} {x r : ℝ} (h : Is x e r) (h0 : r ≠ 0) : Is x (log e) (Real.log r) := ⟨⟨h.1, by rwa [h.2]⟩, by rw [eval, h.2]⟩

theorem is_neg {e : Expr} {x r : ℝ} (h : Is x e r) : Is x (neg e) (-r) := ⟨h.1, by rw [eval, h.2]⟩

theorem logOf_spec (up : Bool) (hints : List Poly) (hg : Fr s g y) (h0 : ∀ x, s.Needs x → y x ≠ 0) :
    T s (logOf up hints g) fun l t => IsLog up t l.2 y := by
  refine T.bind (shortest_spec .arg hints hg) fun l t hl _ h => T.pure ?_
  dsimp only
  have h1 : ∀ x, t.Needs x → (Order.single l.2).Is x (y x) := fun x hx => Order.single_is (h.sums (by simp) hx)
  generalize Order.single l.2 = m at h1 ⊢
  -- without the coefficient, if that is allowed
  have h2 : ∃ c : ℚ, (up = false → c = 1) ∧ ∀ x, t.Needs x → c ≠ 0 ∧ Order.Term.Is x (if up then { m with c := 1 } else m) (y x / c) := by
    cases up
    · exact ⟨1, fun _ => rfl, fun x hx => ⟨one_ne_zero, by simpa using h1 x hx⟩⟩
    · refine ⟨m.c, by simp, fun x hx => ?_⟩
      have h3 := h1 x hx
      have h4 : m.c ≠ 0 := fun h => h0 x (hl.needs hx) (by rw [← h3.2]; simp [Order.Term.val, h])
      refine ⟨h4, ?_⟩
      have := h3.scale (c := 1 / m.c) (c' := 1) (by field_simp)
      rw [show y x * ((1 / m.c : ℚ) : ℝ) = y x / m.c by push_cast; ring] at this
      simpa using this
  obtain ⟨c, hc, h2⟩ := h2
  generalize (if up then { m with c := 1 } else m) = m at h2 ⊢
  refine ⟨-Real.log c, fun h => by simp [hc h], fun x hx => is_sp ?_⟩
  obtain ⟨h3, h4⟩ := h2 x hx
  have h5 := h0 x (hl.needs hx)
  have h6 : y x / (c : ℝ) ≠ 0 := div_ne_zero h5 (Rat.cast_ne_zero.2 h3)
  have key : ∀ {m : Order.Term} {r : ℝ}, m.Is x r → Is x (Order.sumE (Order.sum [m]).1) r := fun {m r} hm =>
    Order.sumE_is (Order.sum_sums (by simpa using Order.Sums.nil.cons hm))
  rw [← sub_eq_add_neg, ← Real.log_div h5 (Rat.cast_ne_zero.2 h3)]
  split_ifs
  · exact is_log (key h4) h6
  · have hi : Order.Term.Is x ⟨1 / m.c, m.den, m.num⟩ (y x / c)⁻¹ := by
      have h7 := h4.2
      have h8 : Order.nval x m.num ≠ 0 := fun h => h6 (by rw [← h7]; simp [Order.Term.val, h])
      exact ⟨⟨h4.1.den, h4.1.num, h8⟩, by rw [← h7, Order.Term.val, Order.Term.val]; push_cast; field_simp⟩
    have := is_neg (is_log (key hi) (inv_ne_zero h6))
    rwa [Real.log_inv, neg_neg] at this

theorem artanhE_spec (hints : List Poly) (c : ℚ) {u : Frac} {w : ℝ → ℝ} (hu : Fr s u w) (h1 : ∀ x, s.Needs x → w x ^ 2 ≠ 1) :
    T s (artanhE hints c u) fun l t => ∀ x, t.Needs x → Order.Sums x l.2 (c * (Real.log ((1 + w x) / (1 - w x)) / 2)) :=
  T.bind (shortest_spec .arg hints hu) fun l t hl _ h => T.pure fun x hx => is_sp <| by
    have h2 := h.toE (by simp) hx
    have h3 : Is x (fn .artanh (Order.sumE l.2)) (Real.log ((1 + w x) / (1 - w x)) / 2) :=
      ⟨⟨h2.1, by rw [h2.2]; exact h1 x (hl.needs hx)⟩, by rw [eval, h2.2]; rfl⟩
    exact ⟨⟨trivial, h3.1⟩, by rw [eval, h3.2]; rfl⟩

/-- `(P - Q) / (P + Q)` and its inverse. -/
theorem artanh_quot {p q : ℝ} (hp : p ≠ 0) (hq : q ≠ 0) (h : p + q ≠ 0) :
    ((p - q) / (p + q)) ^ 2 ≠ 1 ∧ Real.log ((1 + (p - q) / (p + q)) / (1 - (p - q) / (p + q))) = Real.log (p / q) := by
  have h1 : 1 + (p - q) / (p + q) = 2 * p / (p + q) := by field_simp; ring
  have h2 : 1 - (p - q) / (p + q) = 2 * q / (p + q) := by field_simp; ring
  refine ⟨fun h3 => ?_, ?_⟩
  · have : (1 + (p - q) / (p + q)) * (1 - (p - q) / (p + q)) = 0 := by linear_combination -h3
    rw [h1, h2] at this
    exact mul_ne_zero (div_ne_zero (mul_ne_zero two_ne_zero hp) h) (div_ne_zero (mul_ne_zero two_ne_zero hq) h) this
  · rw [h1, h2]; congr 1; field_simp

theorem artanh_inv {w : ℝ} (h0 : w ≠ 0) (h1 : w ^ 2 ≠ 1) : w⁻¹ ^ 2 ≠ 1 ∧ Real.log ((1 + w⁻¹) / (1 - w⁻¹)) = Real.log ((1 + w) / (1 - w)) := by
  have h2 := Fn.one_sub_ne h1
  have h3 : w - 1 ≠ 0 := fun h => h2 (by linarith)
  refine ⟨fun h => h1 (by rw [inv_pow] at h; exact inv_eq_one.1 h), ?_⟩
  rw [show (1 + w⁻¹) / (1 - w⁻¹) = -((1 + w) / (1 - w)) by field_simp; ring, Real.log_neg_eq_log]

/-- All of `l` have the value `y`. -/
def Alls (s : St) (l : List Sp) (y : ℝ → ℝ) : Prop := ∀ a ∈ l, ∀ x, s.Needs x → Order.Sums x a.2 (y x)

theorem Alls.mono {l : List Sp} (h : Alls s l y) (hl : Le s t) : Alls t l y := fun a ha x hx => h a ha x (hl.needs hx)
theorem Alls.nil : Alls s [] y := fun _ h => by cases h
theorem Alls.cons {a : Sp} {l : List Sp} (h : ∀ x, s.Needs x → Order.Sums x a.2 (y x)) (h' : Alls s l y) : Alls s (a :: l) y := fun b hb => by
  rcases List.mem_cons.1 hb with rfl | hb
  exacts [h, h' b hb]
theorem Alls.append {l l' : List Sp} (h : Alls s l y) (h' : Alls s l' y) : Alls s (l ++ l') y := fun a ha =>
  (List.mem_append.1 ha).elim (h a) (h' a)
theorem Alls.congr {l : List Sp} (h : Alls s l y) (e : ∀ x, s.Needs x → y x = z x) : Alls s l z := fun a ha x hx => e x hx ▸ h a ha x hx

theorem foldl_mem {α : Type} {f : α → α → α} (hf : ∀ a b, f a b = a ∨ f a b = b) : ∀ (l : List α) (a : α), l.foldl f a ∈ a :: l
  | [], a => List.mem_cons_self
  | b :: l, a => by
    rw [List.foldl_cons]
    have := foldl_mem hf l (f a b)
    rcases List.mem_cons.1 this with h | h
    · rw [h]; rcases hf a b with h | h <;> simp [h]
    · simp [h]

theorem artanhOne_spec (up : Bool) (hints : List Poly) (c : ℚ) {P Q : Frac} {p q : ℝ → ℝ} (hP : Fr s P p) (hQ : Fr s Q q)
    (hp : ∀ x, s.Needs x → p x ≠ 0) (hq : ∀ x, s.Needs x → q x ≠ 0) :
    T s (artanhOne up hints c P Q) fun l t => Alls t l fun x => c * (Real.log (p x / q x) / 2) := by
  refine T.bind (fsub_spec hP hQ) fun a t1 l1 _ ha => T.bind (fadd_spec (hP.mono l1) (hQ.mono l1)) fun b t2 l2 _ hb =>
    T.bind (fdiv_spec (ha.mono l2) hb) fun u t3 l3 _ ⟨hu, h0⟩ => ?_
  split
  · exact T.pure Alls.nil
  have hl := (l1.trans l2).trans l3
  have key := fun x hx => artanh_quot (hp x (hl.needs hx)) (hq x (hl.needs hx)) (h0 x hx)
  refine T.bind (artanhE_spec hints c hu fun x hx => (key x hx).1) fun a t4 l4 _ ha => ?_
  have ha' : ∀ x, t4.Needs x → Order.Sums x a.2 (c * (Real.log (p x / q x) / 2)) := fun x hx => by
    rw [← (key x (l4.needs hx)).2]; exact ha x hx
  split_ifs
  · exact T.pure (Alls.cons ha' Alls.nil)
  refine T.bind (finv_spec (hu.mono l4)) fun v t5 l5 _ ⟨hv, h1⟩ => ?_
  have key' := fun x hx => artanh_inv (h1 x hx) (key x ((l4.trans l5).needs hx)).1
  refine T.bind (artanhE_spec hints c hv fun x hx => (key' x hx).1) fun b t6 l6 _ hb => T.pure ?_
  have ha' := fun x hx => ha' x ((l5.trans l6).needs hx)
  have hb' : ∀ x, t6.Needs x → Order.Sums x b.2 (c * (Real.log (p x / q x) / 2)) := fun x hx => by
    rw [← (key x (((l4.trans l5).trans l6).needs hx)).2, ← (key' x (l6.needs hx)).2]; exact hb x hx
  split_ifs
  · exact Alls.cons ha' Alls.nil
  · exact Alls.cons hb' Alls.nil
  · exact Alls.cons ha' (Alls.cons hb' Alls.nil)

theorem artanhOf_spec (up : Bool) (hints : List Poly) {P Q : Frac} {p q : ℝ → ℝ} (hP : Fr s P p) (hQ : Fr s Q q)
    (hp : ∀ x, s.Needs x → p x ≠ 0) (hq : ∀ x, s.Needs x → q x ≠ 0) :
    T s (artanhOf up hints P Q) fun l t => Alls t l fun x => Real.log (p x / q x) := by
  refine T.bind (artanhOne_spec up hints 2 hP hQ hp hq) fun a t1 l1 _ ha => T.bind (fmul_spec (hP.mono l1) (hP.mono l1)) fun b t2 l2 _ hb =>
    T.bind (fmul_spec (hQ.mono (l1.trans l2)) (hQ.mono (l1.trans l2))) fun c t3 l3 _ hc => ?_
  have hl := (l1.trans l2).trans l3
  refine T.bind (artanhOne_spec up hints 1 (hb.mono l3) hc (fun x hx => mul_self_ne_zero.2 (hp x (hl.needs hx)))
    fun x hx => mul_self_ne_zero.2 (hq x (hl.needs hx))) fun d t4 l4 _ hd => ?_
  have h : Alls t4 (a ++ d) fun x => Real.log (p x / q x) :=
    ((ha.mono ((l2.trans l3).trans l4)).congr fun x _ => by push_cast; ring).append
      (hd.congr fun x _ => by rw [mul_div_mul_comm, ← sq, Real.log_pow]; push_cast; ring)
  generalize a ++ d = l at h ⊢
  split
  · exact T.pure Alls.nil
  · refine T.pure (Alls.cons (h _ (foldl_mem (fun a b => ?_) _ _)) Alls.nil)
    split_ifs <;> simp

theorem pos_spec (h : E s e y) : T s (assume (.pos e)) fun _ t => ∀ x, t.Needs x → 0 < y x :=
  (T.need (n := .pos e) fun ok x hx hn => by
    filter_upwards [ok.near hx, (St.continuousAt_eval hn.1).eventually (lt_mem_nhds hn.2)] with z h1 h2 using ⟨(h h1).1, h2⟩).mono
    fun _ t hl _ hn x hx => by have := (hx _ hn).2; rwa [(h (hl.needs hx)).2] at this

theorem arsinh_log {a w N : ℝ} (hN : N < 0) (h : a * a - w * w = N) :
    (0 < w → Real.arsinh (a / √(-N)) = Real.log (a + w) + -Real.log √(-N)) ∧
      (w < 0 → -Real.arsinh (a / √(-N)) = Real.log (a + w) + -Real.log √(-N)) := by
  have hm : 0 < √(-N) := Real.sqrt_pos.2 (by linarith)
  have hs : √(-N) ^ 2 = -N := Real.sq_sqrt (by linarith)
  have hw : w ≠ 0 := fun h0 => by subst h0; nlinarith [mul_self_nonneg a]
  have key : ∀ {v : ℝ}, 0 < v → a * a - v * v = N → Real.arsinh (a / √(-N)) = Real.log ((a + v) / √(-N)) := fun {v} hv h => by
    rw [Real.arsinh]
    congr 1
    have : 1 + (a / √(-N)) ^ 2 = (v / √(-N)) ^ 2 := by field_simp; rw [hs]; linarith
    rw [this, Real.sqrt_sq (div_pos hv hm).le]; ring
  have h0 : a + w ≠ 0 := fun h1 => by
    have : a * a - w * w = 0 := by linear_combination (a - w) * h1
    linarith
  refine ⟨fun h1 => ?_, fun h1 => ?_⟩
  · rw [key h1 h, Real.log_div h0 hm.ne', sub_eq_add_neg]
  · have h2 : a - w ≠ 0 := fun h1 => by
      have : a * a - w * w = 0 := by linear_combination (a + w) * h1
      linarith
    rw [key (neg_pos.2 h1) (by linarith), Real.log_div (by rwa [← sub_eq_add_neg]) hm.ne']
    have h3 : (a + -w) * (a + w) = -√(-N) ^ 2 := by rw [hs]; linarith
    have h4 := congrArg Real.log h3
    rw [Real.log_mul (by rwa [← sub_eq_add_neg]) h0, Real.log_neg_eq_log, Real.log_pow] at h4
    push_cast at h4; linarith

theorem powSum_two (v : ℕ → ℝ) (y : ℝ) (a b : Poly) : powSum v y [a, b] = Poly.eval v a + Poly.eval v b * y := by
  have := powSum_append v y [a] b
  have h1 := powSum_append v y [] a
  simp only [List.nil_append, List.cons_append, List.length_nil, List.length_cons, pow_zero, mul_one, zero_add, pow_one] at this h1
  rw [this, h1]; simp [powSum]

theorem coef_spec {c : Poly} (hg : Fr s g y) (h : inTable s c = true) (hd : inTable s g.2 = true) :
    T s (mkF c g.2) fun f t => Fr t f fun x => Poly.eval (s.V x) c / Poly.eval (s.V x) g.2 :=
  mkF_spec fun u x hu hx => ⟨(hg u x hu hx).1, by rw [inTable_eval h hu x, inTable_eval hd hu x]⟩

theorem arsinhE_spec (hints : List Poly) {i : ℕ} (hi : ∃ a q, s.atom i = root a q) (hg : Fr s g y) :
    T s (arsinhE hints g i) fun l t => IsLog true t l.2 y := by
  refine T.bind (rational_spec i hg) fun G t l1 _ hG => ?_
  split
  swap
  · exact T.throw
  next c0 c1 hc =>
  refine get_spec (get_spec (get_spec ?_))
  split_ifs with h
  · exact T.throw
  simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, not_or, Bool.not_eq_false] at h
  obtain ⟨_, ⟨h0, h1⟩, h2⟩ := h
  obtain ⟨w, q, hi⟩ := hi
  have hi' : i < t.atoms.size := (lt_size (by rw [hi]; simp)).trans_le (by simpa using l1.atoms.length_le)
  have hw : t.atom i = root w q := by rw [← hi]; exact l1.atom (lt_size (by rw [hi]; simp))
  refine T.ok fun ok => T.bind (coef_spec hG h0 h2) fun a t2 l2 _ ha => T.bind (coef_spec (hG.mono l2) (by
    rw [inTable_iff] at h1 ⊢; exact fun m hm => (h1 m hm).trans (by simpa using l2.atoms.length_le)) (by
    rw [inTable_iff] at h2 ⊢; exact fun m hm => (h2 m hm).trans (by simpa using l2.atoms.length_le))) fun b t3 l3 _ hb => ?_
  replace hb := hb.congr fun x _ => by rw [inTable_eval h1 l2 x, inTable_eval h2 l2 x]
  have hv := (Fr.atom hi').mono (l2.trans l3)
  dsimp only
  refine T.bind (fmul_spec hb hv) fun bv t4 l4 _ hbv => T.bind (fmul_spec ((ha.mono l3).mono l4) ((ha.mono l3).mono l4)) fun aa t5 l5 _ haa =>
    T.bind (fmul_spec (hbv.mono l5) (hbv.mono l5)) fun ww t6 l6 _ hww => T.bind (fsub_spec (haa.mono l6) hww) fun N t7 l7 _ hN => ?_
  split
  · exact T.throw
  next N hr =>
  split_ifs with hneg
  · exact T.throw
  have l37 := ((l4.trans l5).trans l6).trans l7
  refine T.bind (sqrtRat_spec (c := -N) (by linarith)) fun m t8 l8 _ hm => T.bind (fdiv_spec (((ha.mono l3).mono l37).mono l8) hm) fun u t9 l9 _ ⟨hu, _⟩ =>
    T.bind (shortest_spec .arg hints hu) fun l t10 l10 _ hl => T.bind (toE_spec (hb.mono (((l37.trans l8).trans l9).trans l10))) fun e t11 l11 _ he =>
    get_spec ?_
  have l2e := ((((l2.trans l3).trans l37).trans l8).trans l9).trans (l10.trans l11)
  have hN' : (N : ℝ) < 0 := by exact_mod_cast not_le.1 hneg
  have hv0 : ∀ x, t.Needs x → 0 < eval (t.atom i) x := fun x hx => by
    have := ok.good hx i
    rw [hw] at this ⊢
    exact Real.rpow_pos_of_pos this.2.1 _
  have hy : ∀ x, t.Needs x → y x = Poly.eval (t.V x) c0 / Poly.eval (t.V x) G.2 + Poly.eval (t.V x) c1 / Poly.eval (t.V x) G.2 * eval (t.atom i) x := fun x hx => by
    have h3 := hG t x (Le.refl _) hx
    rw [← h3.2, coeffs_spec i G.1, hc, powSum_two, V_eq hi' rfl (Le.refl _) x]; ring
  have key := fun x (hx : t11.Needs x) => arsinh_log hN' (hN.is_rat hr (((l8.trans l9).trans (l10.trans l11)).needs hx))
  have hA : E t11 (Order.sumE l.2) _ := (E.mono (hl.toE (by simp)) l11)
  have he' : E t11 (if evalF (t11.pt.getD 0) e < 0 then neg e else e) fun x => (if evalF (t11.pt.getD 0) e < 0 then -1 else 1) * (Poly.eval (t.V x) c1 / Poly.eval (t.V x) G.2) := fun {x} hx => by
    split_ifs
    · dsimp only; rw [neg_one_mul]; exact is_neg (he hx)
    · dsimp only; rw [one_mul]; exact he hx
  refine T.bind (pos_spec he') fun _ t12 l12 _ hp => T.pure ⟨-Real.log √(-N), by simp, fun x hx => is_sp ?_⟩
  have h3 := hp x hx
  have h4 := hv0 x ((l2e.trans l12).needs hx)
  have h5 := key x (l12.needs hx)
  have h6 := hA (l12.needs hx)
  have h7 : Is x (fn .arsinh (Order.sumE l.2)) (Real.arsinh (Poly.eval (t.V x) c0 / Poly.eval (t.V x) G.2 / √(-N))) :=
    ⟨⟨h6.1, trivial⟩, by rw [eval, h6.2]; push_cast; rfl⟩
  rw [hy x ((l2e.trans l12).needs hx)]
  split_ifs at h3 ⊢
  · rw [← h5.2 (by nlinarith)]; exact is_neg h7
  · rw [← h5.1 (by nlinarith)]; exact h7

theorem arsinhOf_spec (hints : List Poly) {P Q : Frac} {p q : ℝ → ℝ} (hP : Fr s P p) (hQ : Fr s Q q) :
    T s (arsinhOf hints P Q) fun l t => ∀ a ∈ l, IsLog true t a.2 fun x => p x / q x := by
  refine T.bind (fdiv_spec hP hQ) fun G t hl _ ⟨hG, _⟩ => get_spec ?_
  split_ifs
  · exact T.pure (by simp)
  refine (T.foldlM (I := fun out is u => (∀ a ∈ out, IsLog true u a.2 fun x => p x / q x) ∧ Le t u ∧ ∀ i ∈ is, ∃ a q, t.atom i = root a q) _ [] t
    ⟨by simp, Le.refl _, fun i hi => ?_⟩ ?_).mono fun _ _ _ _ h => h.1
  · have := (List.mem_filter.1 hi).2
    split at this
    · next a q _ h => exact ⟨a, q, h⟩
    · cases this
  rintro out i is u ⟨ho, hu, his⟩
  obtain ⟨a, q', hi⟩ := his i List.mem_cons_self
  have his' := fun k hk => his k (List.mem_cons_of_mem _ hk)
  refine T.bind (try_spec (arsinhE_spec hints ⟨a, q', by rw [← hi]; exact hu.atom_ne (by rw [hi]; simp)⟩ (hG.mono hu))) fun r v _ _ ⟨e, hr⟩ => ?_
  subst e
  split
  · next e w _ =>
    obtain ⟨h3, h4, h5⟩ := hr e w rfl
    refine T.bind (T.set (Q := fun _ v => v = w) h3 (fun _ => h4) rfl) fun _ v _ _ e' => T.pure ?_
    subst e'
    refine ⟨fun b hb => ?_, hu.trans h3, his'⟩
    rcases List.mem_append.1 hb with hb | hb
    · exact (ho b hb).mono h3
    · rw [List.mem_singleton.1 hb]; exact h5
  · exact T.pure ⟨ho, hu, his'⟩

/-! ## Arctangents -/

/-- `(n, d) = ρ (sin A, cos A)` for a positive `ρ`. -/
def Polar (n d A : ℝ) : Prop := ∃ ρ > 0, n = ρ * Real.sin A ∧ d = ρ * Real.cos A

theorem Polar.add {n d A : ℝ} (h : Polar n d A) (a : ℝ) : Polar (n + a * d) (d - a * n) (A + Real.arctan a) := by
  obtain ⟨ρ, h0, rfl, rfl⟩ := h
  have hc := Real.cos_arctan_pos a
  have ht : a * Real.cos (Real.arctan a) = Real.sin (Real.arctan a) := by
    rw [← Real.tan_mul_cos hc.ne', Real.tan_arctan]
  refine ⟨ρ / Real.cos (Real.arctan a), div_pos h0 hc, ?_, ?_⟩
  · rw [Real.sin_add, ← ht]; field_simp
  · rw [Real.cos_add, ← ht]; field_simp

theorem Polar.sin {n d A : ℝ} (h : Polar n d A) (hd : d ≠ 0) : Real.sin (Real.arctan (n / d) - A) = 0 := by
  obtain ⟨ρ, h0, rfl, rfl⟩ := h
  have hc : Real.cos A ≠ 0 := right_ne_zero_of_mul hd
  have h1 := (Real.cos_arctan_pos (ρ * Real.sin A / (ρ * Real.cos A))).ne'
  rw [Real.sin_sub, ← Real.tan_mul_cos h1, Real.tan_arctan]; field_simp; ring

theorem Polar.cos {n d A : ℝ} (h : Polar n d A) (hn : n ≠ 0) : Real.cos (Real.arctan (d / n) + A) = 0 := by
  obtain ⟨ρ, h0, rfl, rfl⟩ := h
  have hc : Real.sin A ≠ 0 := right_ne_zero_of_mul hn
  have h1 := (Real.cos_arctan_pos (ρ * Real.cos A / (ρ * Real.sin A))).ne'
  rw [Real.cos_add, ← Real.tan_mul_cos h1, Real.tan_arctan]; field_simp; ring

theorem arctanOne_spec {n d : Frac} {N D A : ℝ → ℝ} (hn : Fr s n N) (hd : Fr s d D) {c : ℚ}
    (h : ∀ x, s.Needs x → D x ≠ 0 → Real.sin (c * Real.arctan (N x / D x) - A x + z x) = 0) (hA : ∀ x, s.Needs x → ContinuousAt A x) (r : ℝ)
    (hz : ∀ x, z x = r) : T s (arctanOne c n d) fun l t => ∀ a ∈ l, Near t (Order.sumE a.2) A := by
  unfold arctanOne
  split_ifs
  · exact T.pure (by simp)
  refine T.bind (fdiv_spec hn hd) fun f t l1 ok1 ⟨hf, h0⟩ => ?_
  split_ifs with hf0
  · have hz0 : ∀ x, t.Needs x → N x / D x = 0 := fun x hx => by have := (hf t x (Le.refl t) hx).2; rw [hf0] at this; simpa using this.symm
    have h1 : LC t fun x => 0 - A x + z x := LC.of_sin ok1 (fun x hx => (continuousAt_const.sub (hA x (l1.needs hx))).add
      (by rw [show z = fun _ => r from funext hz]; exact continuousAt_const)) fun x hx => by
        have := h x (l1.needs hx) (h0 x hx)
        rwa [hz0 x hx, Real.arctan_zero, mul_zero] at this
    refine T.pure fun a ha => ?_
    rw [List.mem_singleton.1 ha]
    exact Near.sp ⟨_, h1.add (LC.const (-r)), fun {x} _ => ⟨trivial, by simp [eval, hz]⟩⟩
  refine T.bind (shortest_spec .arg [] hf) fun l u l2 ok hl => T.pure ?_
  split_ifs
  swap
  · simp
  have he : E u (Order.sumE l.2) fun x => N x / D x := hl.toE (by simp)
  have h1 : E u (mul (const c) (fn .arctan (Order.sumE l.2))) fun x => c * Real.arctan (N x / D x) := fun {x} hx => by
    have := he hx
    exact ⟨⟨trivial, this.1, trivial⟩, by have := this.2; dsimp only at this ⊢; rw [← this]; rfl⟩
  have h2 : LC u fun x => c * Real.arctan (N x / D x) - A x + z x :=
    LC.of_sin ok (fun x hx => ((E.cont ok h1 hx).sub (hA x ((l1.trans l2).needs hx))).add (by rw [show z = fun _ => r from funext hz]; exact continuousAt_const))
      fun x hx => h x ((l1.trans l2).needs hx) (h0 x (l2.needs hx))
  intro a ha
  rw [List.mem_singleton.1 ha]
  refine Near.sp ⟨_, h2.add (LC.const (-r)), fun {x} hx => ?_⟩
  have := h1 hx
  dsimp only
  rwa [show A x + (c * Real.arctan (N x / D x) - A x + z x + -r) = c * Real.arctan (N x / D x) by rw [hz]; ring]

theorem arctanOf_spec {us : List Frac} {ys : List (ℝ → ℝ)} (h : List.Forall₂ (Fr s) us ys) (hc : ∀ y ∈ ys, ∀ x, s.Needs x → ContinuousAt y x) :
    T s (arctanOf us) fun l t => ∀ a ∈ l, Near t (Order.sumE a.2) fun x => (ys.map fun y => Real.arctan (y x)).sum := by
  set A : ℝ → ℝ := fun x => (ys.map fun y => Real.arctan (y x)).sum with hA
  have hAc : ∀ x, s.Needs x → ContinuousAt A x := fun x hx => by
    clear h
    induction ys with
    | nil => simp only [hA, List.map_nil, List.sum_nil]; exact continuousAt_const
    | cons y ys ih =>
      simp only [hA, List.map_cons, List.sum_cons]
      exact (Real.continuous_arctan.continuousAt.comp (hc y List.mem_cons_self x hx)).add (ih (fun y hy => hc y (List.mem_cons_of_mem _ hy)) rfl)
  refine T.bind (Q := fun nd t => ∃ N D : ℝ → ℝ, Fr t nd.1 N ∧ Fr t nd.2 D ∧ ∀ x, t.Needs x → Polar (N x) (D x) (A x)) ?_ ?_
  · refine (T.foldlM (I := fun nd us t => ∃ ys, List.Forall₂ (Fr t) us ys ∧ ∃ N D B : ℝ → ℝ, Fr t nd.1 N ∧ Fr t nd.2 D ∧
      (∀ x, t.Needs x → Polar (N x) (D x) (B x)) ∧ ∀ x, A x = B x + (ys.map fun y => Real.arctan (y x)).sum) us (fzero, fone) s
      ⟨ys, h, _, _, fun _ => 0, Fr.zero, Fr.one, fun x _ => ⟨1, one_pos, by simp, by simp⟩, fun x => by simp [hA]⟩ ?_).mono ?_
    · rintro ⟨n, d⟩ u us t ⟨ys, hy, N, D, B, hn, hd, hp, hB⟩
      cases hy with | cons hu hus =>
      next y ys =>
      refine T.bind (fmul_spec hu hd) fun a t1 l1 _ ha => T.bind (fadd_spec (hn.mono l1) ha) fun b t2 l2 _ hb =>
        T.bind (fmul_spec (hu.mono (l1.trans l2)) (hn.mono (l1.trans l2))) fun c t3 l3 _ hc => T.bind (fsub_spec (hd.mono ((l1.trans l2).trans l3)) hc) fun e t4 l4 _ he => T.pure ?_
      have hl := ((l1.trans l2).trans l3).trans l4
      exact ⟨ys, hus.imp fun _ _ h => h.mono hl, _, _, fun x => B x + Real.arctan (y x), hb.mono (l3.trans l4), he, fun x hx => (hp x (hl.needs hx)).add _,
        fun x => by rw [hB x, List.map_cons, List.sum_cons]; ring⟩
    · rintro nd t _ _ ⟨ys, hy, N, D, B, hn, hd, hp, hB⟩
      cases hy
      exact ⟨N, D, hn, hd, fun x hx => by rw [hB x]; simpa using hp x hx⟩
  · rintro ⟨n, d⟩ t l1 _ ⟨N, D, hn, hd, hp⟩
    dsimp only at hn hd
    refine T.bind (arctanOne_spec (A := A) (z := fun _ => 0) hn hd (fun x hx h0 => by have := (hp x hx).sin h0; simpa using this)
      (fun x hx => hAc x (l1.needs hx)) 0 fun _ => rfl) fun a u l2 _ ha =>
      T.bind (arctanOne_spec (A := A) (z := fun _ => Real.pi / 2) (hd.mono l2) (hn.mono l2) (fun x hx h0 => by
        have := (hp x (l2.needs hx)).cos h0
        rw [Real.sin_add_pi_div_two, ← this, ← Real.cos_neg]; congr 1; push_cast; ring)
      (fun x hx => hAc x ((l1.trans l2).needs hx)) _ fun _ => rfl) fun b v l3 _ hb => T.pure fun c hc => ?_
    exact (List.mem_append.1 hc).elim (fun h => (ha c h).mono l3) (hb c)


end AntiderivCheck.RealForm.Short
