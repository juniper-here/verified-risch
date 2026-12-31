import AntiderivCheck.RealForm.LogValue

/-!
# The value of the whole sum in the shortest spelling

`assemble_spec`: the sum of the terms, up to a constant around every point.
-/

namespace AntiderivCheck.RealForm.Short

open Expr St Filter Topology

set_option linter.unusedSectionVars false
variable [ParVal]

variable {s t u : St} {f g : Frac} {y z : ℝ → ℝ}

/-! ## Terms -/

/-- The value of a fraction in the table. -/
noncomputable def fv (s : St) (x : ℝ) (g : Frac) : ℝ := Poly.eval (s.V x) g.1 / Poly.eval (s.V x) g.2

theorem _root_.AntiderivCheck.RealForm.Fr.fv_eq (h : Fr s g y) (hl : Le s t) {x : ℝ} (hx : t.Needs x) : fv t x g = y x := (h t x hl hx).2
theorem _root_.AntiderivCheck.RealForm.Fr.self (h : Fr s g y) : Fr s g fun x => fv s x g := h.congr fun _ hx => (Fr.fv_eq h (Le.refl s) hx).symm
theorem _root_.AntiderivCheck.RealForm.Fr.val (h : Fr s g y) {x : ℝ} (hx : s.Needs x) : fv s x g = y x := h.fv_eq (Le.refl s) hx

/-- A constant has one value everywhere. -/
theorem isConst_spec (h : Fr s g y) (hc : isConst s.atom g = true) : ∃ κ, ∀ x, s.Needs x → y x = κ := by
  refine ⟨fv s 0 g, fun x hx => ?_⟩
  rw [← h.val hx]
  simp only [isConst, List.all_append, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at hc
  rw [fv, fv, eval_congr_vars (v := s.V x) (w := s.V 0) fun i hi => (eval_const_expr (hc.1 i hi) x 0).1, eval_congr_vars (v := s.V x) (w := s.V 0) fun i hi => (eval_const_expr (hc.2 i hi) x 0).1]

/-- The value of a coefficient times a product of functions. -/
noncomputable def iv (s : St) (x : ℝ) (gh : Frac × Mono) : ℝ := fv s x gh.1 * Mono.eval (s.V x) gh.2

noncomputable def isum (s : St) (x : ℝ) (l : List (Frac × Mono)) : ℝ := (l.map (iv s x)).sum

/-- A product of atoms of the table. -/
def Mo (s : St) (m : Mono) : Prop := ∀ t x, Le s t → t.Needs x → Mono.eval (t.V x) m = Mono.eval (s.V x) m

/-- A term over the table. -/
def It (s : St) (gh : Frac × Mono) : Prop := Fr s gh.1 (fun x => fv s x gh.1) ∧ Mo s gh.2

theorem Mo.mono {m : Mono} (h : Mo s m) (hl : Le s t) : Mo t m := fun u x hu hx => by rw [h u x (hl.trans hu) hx, h t x hl (hu.needs hx)]
theorem It.mono {gh : Frac × Mono} (h : It s gh) (hl : Le s t) : It t gh := ⟨(h.1.mono hl).self, h.2.mono hl⟩
theorem It.iv {gh : Frac × Mono} (h : It s gh) (hl : Le s t) {x : ℝ} (hx : t.Needs x) : iv t x gh = iv s x gh := by
  rw [Short.iv, Short.iv, h.1.fv_eq hl hx, h.2 t x hl hx]

/-- `l'` in the table `t` is `l` in the table `s`. -/
def Eqv (s : St) (l : List (Frac × Mono)) (t : St) (l' : List (Frac × Mono)) : Prop :=
  (∀ gh ∈ l', It t gh) ∧ ∀ x, t.Needs x → isum t x l' = isum s x l

theorem isum_mono {l : List (Frac × Mono)} (h : ∀ gh ∈ l, It s gh) (hl : Le s t) {x : ℝ} (hx : t.Needs x) : isum t x l = isum s x l := by
  rw [isum, isum]; exact congrArg _ (List.map_congr_left fun gh hg => (h gh hg).iv hl hx)

theorem Eqv.refl {l : List (Frac × Mono)} (h : ∀ gh ∈ l, It s gh) : Eqv s l s l := ⟨h, fun _ _ => rfl⟩
theorem Eqv.trans {l l' l'' : List (Frac × Mono)} (h : Eqv s l t l') (h' : Eqv t l' u l'') (hl : Le t u) : Eqv s l u l'' :=
  ⟨h'.1, fun x hx => (h'.2 x hx).trans (h.2 x (hl.needs hx))⟩
theorem Eqv.mono {l l' : List (Frac × Mono)} (h : Eqv s l t l') (hl : Le t u) : Eqv s l u l' :=
  ⟨fun gh hg => (h.1 gh hg).mono hl, fun x hx => (isum_mono h.1 hl hx).trans (h.2 x (hl.needs hx))⟩

theorem Mo.one : Mo s [] := fun _ _ _ _ => rfl
theorem Mo.mul {m m' : Mono} (h : Mo s m) (h' : Mo s m') : Mo s (Mono.mul m m') := fun t x hl hx => by
  rw [Mono.eval_mul, Mono.eval_mul, h t x hl hx, h' t x hl hx]
theorem Mo.pow {i : ℕ} (hi : i < s.atoms.size) (n : ℕ) : Mo s (List.replicate i 0 ++ [n]) := fun t x hl _ => by
  rw [eval_single_pow, eval_single_pow, V_eq hi rfl hl, V_eq hi rfl (Le.refl s)]

/-! ## New arguments -/

/-- `h` keeps the value of an expression. -/
def Keeps (s : St) (h : Expr → M Expr) : Prop := ∀ t e, Le s t → E t e (eval e) → T t (h e) fun e' u => E u e' (eval e)

theorem Keeps.mono {h : Expr → M Expr} (k : Keeps s h) (hl : Le s t) : Keeps t h := fun u e hu => k u e (hl.trans hu)

theorem fn_congr {f : Fn} {a b : Expr} {x : ℝ} (h : Good (fn f a) x) (hb : Is x b (eval a x)) : Is x (fn f b) (eval (fn f a) x) :=
  ⟨⟨hb.1, by rw [hb.2]; exact h.2⟩, by rw [eval, hb.2]; rfl⟩

theorem inArg_spec {h : Expr → M Expr} (k : Keeps s h) (e : Expr) (he : E s e (eval e)) : T s (inArg h e) fun e' t => E t e' (eval e) := by
  unfold inArg
  split
  · next u => exact T.bind (k s u (Le.refl s) fun hx => ⟨(he hx).1.1, rfl⟩) fun v t hl _ hv => T.pure fun {x} hx =>
      ⟨⟨(hv hx).1, by rw [(hv hx).2]; exact (he (hl.needs hx)).1.2⟩, by rw [eval, (hv hx).2]; rfl⟩
  · next b f u => exact T.bind (k s u (Le.refl s) fun hx => ⟨(he hx).1.2.1, rfl⟩) fun v t hl _ hv => T.pure fun {x} hx =>
      have := fn_congr (he (hl.needs hx)).1.2 (hv hx)
      ⟨⟨(he (hl.needs hx)).1.1, this.1⟩, by rw [eval, eval, eval, this.2]; rfl⟩
  · next f u => exact T.bind (k s u (Le.refl s) fun hx => ⟨(he hx).1.1, rfl⟩) fun v t hl _ hv => T.pure fun {x} hx => fn_congr (he (hl.needs hx)).1 (hv hx)
  · exact T.pure he

/-- The product over the entries of `l`. -/
noncomputable def prodAt (v : ℕ → ℝ) (l : List (ℕ × ℕ)) : ℝ := (l.map fun nk => v nk.2 ^ nk.1).prod

theorem eval_zipIdx (v : ℕ → ℝ) (m : Mono) : Mono.eval v m = prodAt v m.zipIdx := by
  have : ∀ (m : Mono) (k : ℕ), Mono.eval (fun i => v (i + k)) m = prodAt v (m.zipIdx k) := fun m => by
    induction m with
    | nil => intro k; simp [prodAt, Mono.eval]
    | cons n m ih =>
      intro k
      rw [List.zipIdx_cons, prodAt, List.map_cons, List.prod_cons, Mono.eval, ← prodAt, ← ih (k + 1)]
      simp [add_assoc, add_comm 1 k]
  simpa using this m 0

theorem tooLong_spec' {α : Type} {c : Prop} [Decidable c] {m : M α} {e : String} {Q : α → St → Prop} (h : ¬c → T s m Q) :
    T s (if c then (throw e : M PUnit) >>= fun _ => m else m) Q := by
  split_ifs with hc
  · exact T.bind (Q := fun _ _ => False) T.throw fun _ _ _ _ h => h.elim
  · exact h hc

theorem atomsTo_spec {h : Expr → M Expr} (k : Keeps s h) (m : Mono) :
    T s (atomsTo h m) fun m' t => Mo t m' ∧ ∀ x, t.Needs x → Mono.eval (t.V x) m' = Mono.eval (s.V x) m := by
  refine get_spec (tooLong_spec' fun hlen => ?_)
  refine (T.foldlM (I := fun m' l t => Le s t ∧ Mo t m' ∧ (∀ nk ∈ l, nk.2 < s.atoms.size) ∧ ∀ x, t.Needs x →
    Mono.eval (t.V x) m' * prodAt (s.V x) l = Mono.eval (s.V x) m) _ [] s ⟨Le.refl s, Mo.one, fun nk hk => ?_, fun x _ => ?_⟩ ?_).mono
    fun m' t _ _ h => ⟨h.2.1, fun x hx => by simpa [prodAt] using h.2.2.2 x hx⟩
  · have := List.snd_lt_of_mem_zipIdx hk; omega
  · rw [eval_zipIdx (s.V x) m]; simp [Mono.eval]
  rintro m' ⟨n, i⟩ l t ⟨hl, hm, hi, he⟩
  have hi' := fun nk hk => hi nk (List.mem_cons_of_mem _ hk)
  have hi := hi _ List.mem_cons_self
  dsimp only at hi ⊢
  have hv : ∀ x, prodAt (s.V x) ((n, i) :: l) = eval (s.atom i) x ^ n * prodAt (s.V x) l := fun x => by
    rw [prodAt, List.map_cons, List.prod_cons, V_eq hi rfl (Le.refl s)]; rfl
  split_ifs with h0
  · refine T.pure ⟨hl, hm, hi', fun x hx => ?_⟩
    rw [← he x hx, hv, h0, pow_zero, one_mul]
  refine T.ok fun ok => look_spec ?_
  have hs : s.atoms.size ≤ t.atoms.size := by simpa using hl.atoms.length_le
  refine T.bind (inArg_spec (k.mono hl) (t.atom i) fun hx => ⟨ok.good hx i, rfl⟩) fun e u l1 _ he' => ?_
  have tail : ∀ k v, Le u v → k < v.atoms.size → (∀ x, v.Needs x → eval (v.atom k) x = eval (t.atom i) x) →
      Le s v ∧ Mo v (Mono.mul m' (List.replicate k 0 ++ [n])) ∧ (∀ nk ∈ l, nk.2 < s.atoms.size) ∧ ∀ x, v.Needs x →
        Mono.eval (v.V x) (Mono.mul m' (List.replicate k 0 ++ [n])) * prodAt (s.V x) l = Mono.eval (s.V x) m := fun k v l2 hk hv' => by
    have l12 := l1.trans l2
    refine ⟨hl.trans l12, (hm.mono l12).mul (Mo.pow hk n), hi', fun x hx => ?_⟩
    rw [Mono.eval_mul, eval_single_pow, V_eq hk rfl (Le.refl v), hv' x hx, hm v x l12 hx, ← he x (l12.needs hx), hv, hl.atom hi, mul_assoc]
  split_ifs
  · exact T.pure (tail i u (Le.refl u) (hi.trans_le (hs.trans (by simpa using l1.atoms.length_le))) fun x _ => by rw [l1.atom (hi.trans_le hs)])
  · exact T.bind (push_spec RelFor.none) fun k v l2 _ h => T.pure (tail k v l2 h.1 fun x hx => by rw [h.2.1]; exact (he' (l2.needs hx)).2)

theorem forall₂_right {α β : Type} {R : α → β → Prop} {l : List α} {l' : List β} (h : List.Forall₂ R l l') : ∀ b ∈ l', ∃ a ∈ l, R a b := by
  induction h with
  | nil => simp
  | cons h _ ih =>
    intro b hb
    rcases List.mem_cons.1 hb with rfl | hb
    · exact ⟨_, List.mem_cons_self, h⟩
    · obtain ⟨a, ha, h⟩ := ih b hb; exact ⟨a, List.mem_cons_of_mem _ ha, h⟩

/-! ## Roots -/

theorem oneRoot_spec {i j w : ℕ} (hi : i < s.atoms.size) (hj : j < s.atoms.size) (hw : w < s.atoms.size)
    (h : ∀ x, s.Needs x → eval (s.atom j) x = eval (s.atom w) x / eval (s.atom i) x) (hg : Fr s g y) :
    T s (oneRoot i j w g) fun f t => Fr t f y := by
  refine T.bind (fdiv_spec (Fr.atom hw) (Fr.atom hi)) fun f t l1 _ ⟨hf, _⟩ => T.bind (substF_spec (Same.nil.cons (hj.trans_le (by simpa using l1.atoms.length_le))
    (hf.congr fun x hx => by rw [l1.atom hj, h x (l1.needs hx)])) (hg.mono l1)) fun g u l2 _ hg => ?_
  split_ifs
  · exact T.throw
  · exact T.pure hg

theorem oneArg_spec {i j w : ℕ} {p q : Expr} (hi : i < s.atoms.size) (hj : j < s.atoms.size) (hw : w < s.atoms.size)
    (h : ∀ x, s.Needs x → eval (s.atom j) x = eval (s.atom w) x / eval (s.atom i) x) : Keeps s (oneArg i j w p q) := fun t e hl he => by
  unfold oneArg
  split_ifs
  · have hs : s.atoms.size ≤ t.atoms.size := by simpa using hl.atoms.length_le
    refine T.bind (read_spec he) fun f t1 l1 _ hf => T.bind (oneRoot_spec (s := t1) ?_ ?_ ?_ ?_ hf) fun g u l2 _ hg => toE_spec hg
    · exact hi.trans_le (hs.trans (by simpa using l1.atoms.length_le))
    · exact hj.trans_le (hs.trans (by simpa using l1.atoms.length_le))
    · exact hw.trans_le (hs.trans (by simpa using l1.atoms.length_le))
    · intro x hx
      have l3 := hl.trans l1
      rw [l3.atom hi, l3.atom hj, l3.atom hw]; exact h x (l3.needs hx)
  · exact T.pure he

theorem mergeTwo_spec (rs : List Expr) {l : List (Frac × Mono)} (hl : ∀ gh ∈ l, It s gh) (p q : Expr) : T s (mergeTwo rs l p q) fun l' t => Eqv s l t l' := by
  refine T.ok fun ok => tooLong_spec (get_spec ?_)
  split
  swap
  · exact T.throw
  next i j hi hj =>
  obtain ⟨hi, ei⟩ := idx_atom hi
  obtain ⟨hj, ej⟩ := idx_atom hj
  have gp : ∀ x, s.Needs x → Good p x ∧ 0 < eval p x := fun x hx => by have := ok.good hx i; rw [ei] at this; exact ⟨this.1, this.2.1⟩
  have gq : ∀ x, s.Needs x → Good q x ∧ 0 < eval q x := fun x hx => by have := ok.good hx j; rw [ej] at this; exact ⟨this.1, this.2.1⟩
  refine T.bind (read_spec (E_arg fun x hx => (gp x hx).1)) fun P t1 l1 _ hP => T.bind (read_spec (E_arg fun x hx => (gq x (l1.needs hx)).1)) fun Q t2 l2 _ hQ =>
    T.bind (fmul_spec (hP.mono l2) hQ) fun PQ t3 l3 _ hPQ => T.bind (toE_spec hPQ) fun e0 t4 l4 _ _ => tooLong_spec (T.bind (toE_spec (hPQ.mono l4)) fun e t5 l5 _ he => ?_)
  have l45 := l4.trans l5
  have l05 := ((l1.trans l2).trans l3).trans l45
  have hr : ∀ {x}, t5.Needs x → Is x (root (order e) 2) √(eval p x * eval q x) := fun {x} hx => by
    have h1 := (he hx).order
    have h2 := mul_pos (gp x (l05.needs hx)).2 (gq x (l05.needs hx)).2
    exact ⟨⟨h1.1, by rw [h1.2]; exact h2, two_pos⟩, by rw [eval_root_two, h1.2]⟩
  refine T.bind (push_spec (RelFor.of (q := 2) (hPQ.mono l45) fun x hx _ => ?_)) fun w t6 l6 _ ⟨hw, ew, _⟩ => ?_
  · rw [(hr hx).2, Real.sq_sqrt (mul_pos (gp x (l05.needs hx)).2 (gq x (l05.needs hx)).2).le]
  have l06 := l05.trans l6
  have hs : s.atoms.size ≤ t6.atoms.size := by simpa using l06.atoms.length_le
  have key : ∀ x, t6.Needs x → eval (t6.atom j) x = eval (t6.atom w) x / eval (t6.atom i) x := fun x hx => by
    have h1 := (gp x (l06.needs hx)).2
    rw [l06.atom hi, l06.atom hj, ew, ei, ej, (hr (l6.needs hx)).2, eval_root_two, eval_root_two, Real.sqrt_mul h1.le]
    field_simp [(Real.sqrt_pos.2 h1).ne']
  have hi' := hi.trans_le hs
  have hj' := hj.trans_le hs
  refine (T.mapM (P := fun gh r t => Le t6 t ∧ It t r ∧ ∀ x, t.Needs x → iv t x r = iv s x gh)
    (fun gh r t u hu h => ⟨h.1.trans hu, h.2.1.mono hu, fun x hx => (h.2.1.iv hu hx).trans (h.2.2 x (hu.needs hx))⟩) l t6 fun gh hg t7 l7 => ?_).mono
      fun l' t _ _ h => ?_
  · have h0 := (hl gh hg).mono (l06.trans l7)
    refine T.bind (atomsTo_spec ((oneArg_spec hi' hj' hw key).mono l7) gh.2) fun h t8 l8 _ hh => ?_
    have l68 := l7.trans l8
    have hs' : t6.atoms.size ≤ t8.atoms.size := by simpa using l68.atoms.length_le
    refine T.bind (oneRoot_spec (hi'.trans_le hs') (hj'.trans_le hs') (hw.trans_le hs') (fun x hx => by
      rw [l68.atom hi', l68.atom hj', l68.atom hw]; exact key x (l68.needs hx)) ((hl gh hg).1.mono (l06.trans l68))) fun g t9 l9 _ hg' => T.pure ?_
    refine ⟨l68.trans l9, ⟨hg'.self, hh.1.mono l9⟩, fun x hx => ?_⟩
    rw [Short.iv, Short.iv, hg'.val hx, hh.1 t9 x l9 hx, hh.2 x (l9.needs hx), (hl gh hg).2 t7 x (l06.trans l7) ((l8.trans l9).needs hx)]
  · refine ⟨fun r hr => ?_, fun x hx => ?_⟩
    · obtain ⟨gh, _, h⟩ := forall₂_right h r hr
      exact h.2.1
    · induction h with
      | nil => rfl
      | cons h _ ih => 
        rw [isum, isum, List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, h.2.2 x hx]
        exact congrArg _ (ih fun gh hg => hl gh (List.mem_cons_of_mem _ hg))

theorem mergeRoots_spec : ∀ (n : ℕ) {s : St} {l : List (Frac × Mono)}, (∀ gh ∈ l, It s gh) → T s (mergeRoots n l) fun l' t => Eqv s l t l'
  | 0, _, _, hl => T.pure (Eqv.refl hl)
  | n + 1, s, l, hl => by
    refine look_spec (T.bind (firstOf_spec (Q := fun l' t => Eqv s l t l') _ _ fun m hm => ?_) fun r t l1 _ h => ?_)
    · obtain ⟨a, _, hm⟩ := List.mem_flatMap.1 hm
      obtain ⟨b, _, rfl⟩ := List.mem_map.1 hm
      exact mergeTwo_spec _ hl _ _
    · split
      · next l' => exact (mergeRoots_spec n (h l' rfl).1).mono fun _ _ l2 _ h' => (h l' rfl).trans h' l2
      · exact T.pure ((Eqv.refl hl).mono l1)

/-! ## Powers of logs -/

/-- The value of a single-log atom does not vanish in its argument. -/
theorem log_arg (ok : Ok s) {i : ℕ} {a : Expr} (h : s.atom i = log a) {x : ℝ} (hx : s.Needs x) : Good a x ∧ eval a x ≠ 0 := by
  have := ok.good hx i; rw [h] at this; exact this

theorem eval_single (v : ℕ → ℝ) (i : ℕ) : Mono.eval v (Mono.single i) = v i := by
  have := Poly.eval_atom i v
  simpa [Poly.atom] using this

theorem logArg_spec {s0 : St} (h0 : Le s0 s) (p : Poly) : T s (logArg s0.atom p) fun f t => ∃ P : ℝ → ℝ, Fr t f P ∧
    ∀ x, t.Needs x → P x ≠ 0 ∧ Real.log (P x) = (p.map fun m => |(m.1 : ℝ)| * Mono.eval (s0.V x) m.2).sum := by
  refine (T.foldlM (I := fun f l t => Le s0 t ∧ ∃ P : ℝ → ℝ, Fr t f P ∧ ∀ x, t.Needs x → P x ≠ 0 ∧
    Real.log (P x) + (l.map fun m => |(m.1 : ℝ)| * Mono.eval (s0.V x) m.2).sum = (p.map fun m => |(m.1 : ℝ)| * Mono.eval (s0.V x) m.2).sum) p fone s
    ⟨h0, _, Fr.one, fun x _ => ⟨one_ne_zero, by simp⟩⟩ ?_).mono fun f t _ _ ⟨_, P, h1, h2⟩ => ⟨P, h1, fun x hx => by simpa using h2 x hx⟩
  rintro f ⟨c, m⟩ l t ⟨hl, P, hP, h⟩
  dsimp only
  split
  swap
  · exact T.throw
  next a ha =>
  split_ifs with hm
  swap
  · exact T.throw
  obtain ⟨hm, hd⟩ := hm
  refine T.ok fun ok => ?_
  have hj : m.length - 1 < s0.atoms.size := lt_size (by rw [ha]; simp)
  have hu := fun x (hx : t.Needs x) => log_arg ok ((hl.atom hj).trans ha) hx
  refine T.bind (read_spec (E_arg fun x hx => (hu x hx).1)) fun u t1 l1 _ hu' => T.bind (fpow_spec hu' _) fun v t2 l2 _ hv =>
    (fmul_spec ((hP.mono l1).mono l2) hv).mono fun w t3 l3 _ hw => ⟨((hl.trans l1).trans l2).trans l3, _, hw, fun x hx => ?_⟩
  have hx' := ((l1.trans l2).trans l3).needs hx
  obtain ⟨h1, h2⟩ := h x hx'
  have h3 := pow_ne_zero c.num.natAbs (hu x hx').2
  refine ⟨mul_ne_zero h1 h3, ?_⟩
  have h4 : |(c : ℝ)| = (c.num.natAbs : ℕ) := by
    rw [Nat.cast_natAbs, Int.cast_abs]; congr 1; rw [← Rat.cast_intCast, Rat.coe_int_num_of_den_eq_one hd]
  have h5 : Mono.eval (s0.V x) m = Real.log (eval a x) := by rw [hm, eval_single]; exact V_eq hj ha (Le.refl s0) x
  rw [← h2, Real.log_mul h1 h3, Real.log_pow, List.map_cons, List.sum_cons, h4, h5]; ring

theorem eval_signs (v : ℕ → ℝ) (p : Poly) : Poly.eval v p = ((p.filter fun t => 0 < t.1).map fun m => |(m.1 : ℝ)| * Mono.eval v m.2).sum -
    ((p.filter fun t => !(0 < t.1)).map fun m => |(m.1 : ℝ)| * Mono.eval v m.2).sum := by
  induction p with
  | nil => simp
  | cons t p ih =>
    rw [Poly.eval_cons, ih]
    by_cases h : 0 < t.1
    · have : |(t.1 : ℝ)| = t.1 := abs_of_pos (Rat.cast_pos.2 h)
      simp [h, this]; ring
    · have : |(t.1 : ℝ)| = -t.1 := abs_of_nonpos (Rat.cast_nonpos.2 (not_lt.1 h))
      simp [h, this]; ring

theorem oneLog_spec {s0 : St} (h0 : Le s0 s) (even : Bool) (p : Poly) : T s (oneLog s0.atom even p) fun b t => ∃ σ : ℝ, (σ = 1 ∨ even = true ∧ σ = -1) ∧
    ∀ x, t.Needs x → Order.Sums x b.2 (σ * Poly.eval (s0.V x) p) := by
  refine T.bind (logArg_spec h0 _) fun P t1 l1 _ ⟨P', hP, h1⟩ => T.bind (logArg_spec (h0.trans l1) _) fun Q t2 l2 _ ⟨Q', hQ, h2⟩ => ?_
  have key : ∀ x, t2.Needs x → Real.log (P' x / Q' x) = Poly.eval (s0.V x) p := fun x hx => by
    rw [Real.log_div (h1 x (l2.needs hx)).1 (h2 x hx).1, (h1 x (l2.needs hx)).2, (h2 x hx).2]
    exact (eval_signs _ _).symm
  have hp0 : ∀ x, t2.Needs x → P' x ≠ 0 := fun x hx => (h1 x (l2.needs hx)).1
  have hq0 : ∀ x, t2.Needs x → Q' x ≠ 0 := fun x hx => (h2 x hx).1
  have hP := hP.mono l2
  refine T.bind (fdiv_spec hP hQ) fun R t3 l3 _ ⟨hR, _⟩ => T.bind (logOf_spec false [] hR fun x hx => div_ne_zero (hp0 x (l3.needs hx)) (hq0 x (l3.needs hx)))
    fun a t4 l4 _ ⟨ca, ha0, ha⟩ => ?_
  have l24 := l3.trans l4
  replace ha : ∀ x, t4.Needs x → Order.Sums x a.2 (Poly.eval (s0.V x) p) := fun x hx => by
    have := ha x hx; rwa [ha0 rfl, add_zero, key x (l24.needs hx)] at this
  refine T.bind (Q := fun (b : List Sp) t => ∀ e ∈ b, even = true ∧ ∀ x, t.Needs x → Order.Sums x e.2 (-1 * Poly.eval (s0.V x) p)) ?_ fun b t5 l5 _ hb => ?_
  · unfold flipped
    split_ifs with he
    · refine T.bind (fdiv_spec (hQ.mono l24) (hP.mono l24)) fun R t5 l5 _ ⟨hR, _⟩ => T.bind (logOf_spec false [] hR fun x hx =>
        div_ne_zero (hq0 x ((l24.trans l5).needs hx)) (hp0 x ((l24.trans l5).needs hx))) fun b t6 l6 _ ⟨cb, hb0, hb⟩ => T.pure fun e h => ?_
      rw [List.mem_singleton.1 h]
      refine ⟨he, fun x hx => ?_⟩
      have := hb x hx
      dsimp only at this
      rwa [hb0 rfl, add_zero, ← inv_div, Real.log_inv, key x ((l24.trans (l5.trans l6)).needs hx), neg_eq_neg_one_mul] at this
    · exact T.pure (by simp)
  have l25 := l24.trans l5
  refine T.bind (Q := fun b t => Alls t b fun x => Poly.eval (s0.V x) p) ?_ fun c t6 l6 _ hc => T.pure ?_
  · unfold artanhIf
    split_ifs
    · exact (artanhOf_spec false [] (hP.mono l25) (hQ.mono l25) (fun x hx => hp0 x (l25.needs hx)) fun x hx => hq0 x (l25.needs hx)).mono
        fun _ _ l6 _ h => h.congr fun x hx => key x ((l25.trans l6).needs hx)
    · exact T.pure Alls.nil
  have : ∀ e ∈ a :: (b ++ c), ∃ σ : ℝ, (σ = 1 ∨ even = true ∧ σ = -1) ∧ ∀ x, t6.Needs x → Order.Sums x e.2 (σ * Poly.eval (s0.V x) p) := fun e he => by
    rcases List.mem_cons.1 he with rfl | he
    · exact ⟨1, .inl rfl, fun x hx => by rw [one_mul]; exact ha x ((l5.trans l6).needs hx)⟩
    · rcases List.mem_append.1 he with he | he
      · exact ⟨-1, .inr ⟨(hb e he).1, rfl⟩, fun x hx => (hb e he).2 x (l6.needs hx)⟩
      · exact ⟨1, .inl rfl, fun x hx => by rw [one_mul]; exact hc e he x hx⟩
  exact this _ (foldl_mem (α := Sp) (fun a b => by split_ifs <;> simp) _ _)

theorem eval_filterMap (s : St) (x c : ℝ) {ts : List (Frac × Mono)} {rs : List (Option (ℚ × Mono))}
    (h : List.Forall₂ (fun gh r => ∀ q, r = some q → q.2 = gh.2 ∧ fv s x gh.1 = q.1 * c) ts rs) (hr : rs.all (·.isSome) = true) :
    isum s x ts = c * Poly.eval (s.V x) (rs.filterMap id) := by
  induction h with
  | nil => simp [isum]
  | cons h _ ih =>
    next a r ts rs _ =>
    rw [List.all_cons, Bool.and_eq_true] at hr
    obtain ⟨q, rfl⟩ := Option.isSome_iff_exists.1 hr.1
    obtain ⟨h1, h2⟩ := h q rfl
    rw [isum, List.map_cons, List.sum_cons, ← isum, ih hr.2, iv, h2, ← h1]
    simp; ring

theorem isum_append (s : St) (x : ℝ) (a b : List (Frac × Mono)) : isum s x (a ++ b) = isum s x a + isum s x b := by
  rw [isum, isum, isum, List.map_append, List.sum_append]

theorem isum_filter (s : St) (x : ℝ) (p : Frac × Mono → Bool) (l : List (Frac × Mono)) :
    isum s x l = isum s x (l.filter p) + isum s x (l.filter fun t => !p t) := by
  induction l with
  | nil => simp [isum]
  | cons a l ih =>
    rw [isum, List.map_cons, List.sum_cons, ← isum, ih]
    cases h : p a <;> simp [h, isum] <;> ring

theorem mergePower_spec {l : List (Frac × Mono)} (hl : ∀ gh ∈ l, It s gh) (k : ℕ) : T s (mergePower l k) fun l' t => Eqv s l t l' := by
  refine T.ok fun ok => look_spec ?_
  rw [List.partition_eq_filter_filter]
  dsimp only
  have hsum := fun x => isum_filter s x (fun gh => gh.2.sum = k && gh.2.zipIdx.all fun ei => ei.1 = 0 || isLog s.atom ei.2) l
  generalize hT : l.filter (fun gh => gh.2.sum = k && gh.2.zipIdx.all fun ei => ei.1 = 0 || isLog s.atom ei.2) = ts at hsum ⊢
  have hts : ∀ gh ∈ ts, It s gh := fun gh h => hl gh (List.mem_of_mem_filter (hT ▸ h))
  have same : ∀ {t}, Le s t → Eqv s l t l := fun hl' => (Eqv.refl hl).mono hl'
  split
  · exact T.pure (same (Le.refl s))
  · exact T.pure (same (Le.refl s))
  next c h0 ts' _ =>
  split_ifs
  · exact T.pure (same (Le.refl s))
  have hc := (hts (c, h0) List.mem_cons_self).1
  refine T.bind (T.mapM (P := fun gh (r : Option (ℚ × Mono)) t => ∀ q, r = some q → q.2 = gh.2 ∧ ∀ x, t.Needs x → fv s x gh.1 = q.1 * fv s x c)
    (by intro _ _ _ _ hu h q hq; exact ⟨(h q hq).1, fun x hx => (h q hq).2 x (hu.needs hx)⟩) _ s fun gh hg t l1 => ?_) fun rs t l1 _ hrs => ?_
  · refine T.bind (fdiv_spec ((hts gh hg).1.mono l1) (hc.mono l1)) fun f u l2 _ ⟨hf, h1⟩ => T.pure fun q hq => ?_
    obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.1 hq
    exact ⟨rfl, fun x hx => by have := hf.is_rat hr hx; rw [div_eq_iff (h1 x hx)] at this; exact this⟩
  split_ifs with hall
  · exact T.pure (same l1)
  split
  swap
  · exact T.pure (same l1)
  next p _ _ =>
  generalize PP.smul (1 / PP.content p) p = p
  split
  swap
  · exact T.pure (same l1)
  next d hd =>
  split_ifs with hk
  · exact T.pure (same l1)
  refine T.bind (try_spec (oneLog_spec l1 _ p)) fun r u _ _ ⟨e, hr⟩ => ?_
  subst e
  split
  · exact T.pure (same l1)
  next b w _ =>
  obtain ⟨h3, h4, σ, hσ, hb⟩ := hr b w rfl
  refine T.bind (T.set (Q := fun _ v => v = w) h3 (fun _ => h4) rfl) fun _ w _ _ e => ?_
  subst e
  have hm := fun x hx => Order.single_is (hb x hx)
  generalize Order.single b.2 = m at hm ⊢
  have l2 := l1.trans h3
  -- the log without its coefficient
  let V : ℝ → ℝ := fun x => Order.nval x m.num / Order.nval x m.den
  have hV : E w (Order.sumE [{ m with c := 1 }]) V := fun {x} hx => Order.sumE_is (by
    have h := hm x hx
    have h1 : Order.Term.Is x { m with c := 1 } (V x) := ⟨⟨h.1.num, h.1.den, h.1.ne⟩, by simp [Order.Term.val, V]⟩
    simpa using Order.Sums.nil.cons h1)
  have hV' : ∀ x, w.Needs x → (m.c * V x) ^ k = Poly.eval (s.V x) p ^ k := fun x hx => by
    have h := (hm x hx).2
    rw [Order.Term.val, mul_div_assoc] at h
    rw [show (m.c : ℝ) * V x = _ from h, mul_pow]
    rcases hσ with h | ⟨he, h⟩
    · rw [h, one_pow, one_mul]
    · rw [h, Even.neg_one_pow (Nat.even_iff.2 (by simpa using he)), one_mul]
  refine T.bind (push_spec RelFor.none) fun j v l3 _ ⟨hj, ej, _⟩ => T.pure ?_
  have l4 := l2.trans l3
  have hc' := (hc.mono l4).smul (d * m.c ^ k)
  have hnew : It v (Frac.smul (d * m.c ^ k) c, List.replicate j 0 ++ [k]) := ⟨hc'.self, Mo.pow hj k⟩
  have hrest : ∀ gh ∈ l.filter (fun gh => !(gh.2.sum = k && gh.2.zipIdx.all fun ei => ei.1 = 0 || isLog s.atom ei.2)), It s gh :=
    fun gh h => hl gh (List.mem_of_mem_filter h)
  refine ⟨fun gh h => ?_, fun x hx => ?_⟩
  · rcases List.mem_cons.1 h with rfl | h
    · exact hnew
    · exact (hrest gh h).mono l4
  rw [hsum x, isum, List.map_cons, List.sum_cons, ← isum]
  refine Eq.trans (congrArg (iv v x _ + ·) (isum_mono hrest l4 hx)) ?_
  congr 1
  have h1 : u.Needs x := (h3.trans l3).needs hx
  have h2 := eval_filterMap s x (fv s x c) (hrs.imp fun _ _ h q hq => ⟨(h q hq).1, (h q hq).2 x h1⟩) (by simpa only [Bool.not_eq_true', Bool.not_eq_false] using hall)
  rw [h2, ← PP.eval_nz, count_spec p (s.V x) k, not_not.1 hk, iv, hc'.val hx, eval_single_pow, V_eq hj ej (Le.refl v), ← hV' x (l3.needs hx), (hV (l3.needs hx)).2,
    AntiderivCheck.eval_rat? hd, mul_pow]
  push_cast; ring

theorem mergeLogs_spec {l : List (Frac × Mono)} (hl : ∀ gh ∈ l, It s gh) : T s (mergeLogs l) fun l' t => Eqv s l t l' :=
  (T.foldlM (I := fun (l' : List (Frac × Mono)) _ t => Le s t ∧ Eqv s l t l') [2, 3, 4] l s ⟨Le.refl s, Eqv.refl hl⟩ fun _ k _ _ ⟨h1, h⟩ =>
    (mergePower_spec h.1 k).mono fun _ _ l2 _ h' => ⟨h1.trans l2, h.trans h' l2⟩).mono fun _ _ _ _ h => h.2

/-! ## Arguments in the shortest spelling -/

theorem replace_is {σ : List (Expr × Expr)} {x : ℝ} (h : ∀ p ∈ σ, Good p.1 x → Is x p.2 (eval p.1 x)) :
    ∀ e : Expr, Good e x → Is x (replace σ e) (eval e x) := by
  have key : ∀ (e e' : Expr), Good e x → Is x e' (eval e x) → Is x ((σ.lookup e).getD e') (eval e x) := fun e e' he he' => by
    cases hl : σ.lookup e with
    | none => exact he'
    | some b =>
      have : ∀ l : List (Expr × Expr), l.lookup e = some b → (e, b) ∈ l := fun l => by
        induction l with
        | nil => intro h; cases h
        | cons p l ih =>
          intro h
          rw [List.lookup_cons] at h
          split at h
          · next h1 => cases h; rw [eq_of_beq h1]; exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (ih h)
      exact h _ (this σ hl) he
  intro e
  induction e with
  | const c => intro he; rw [replace]; exact key _ _ he ⟨he, rfl⟩
  | var => intro he; rw [replace]; exact key _ _ he ⟨he, rfl⟩
  | pi => intro he; rw [replace]; exact key _ _ he ⟨he, rfl⟩
  | add a b ha hb => intro he; rw [replace]; exact key _ _ he ⟨⟨(ha he.1).1, (hb he.2).1⟩, by rw [eval, eval, (ha he.1).2, (hb he.2).2]⟩
  | mul a b ha hb => intro he; rw [replace]; exact key _ _ he ⟨⟨(ha he.1).1, (hb he.2).1⟩, by rw [eval, eval, (ha he.1).2, (hb he.2).2]⟩
  | div a b ha hb => intro he; rw [replace]; exact key _ _ he ⟨⟨(ha he.1).1, (hb he.2.1).1, by rw [(hb he.2.1).2]; exact he.2.2⟩, by rw [eval, eval, (ha he.1).2, (hb he.2.1).2]⟩
  | neg a ha => intro he; rw [replace]; exact key _ _ he ⟨(ha he).1, by rw [eval, eval, (ha he).2]⟩
  | pow a n ha => intro he; rw [replace]; exact key _ _ he ⟨(ha he).1, by rw [eval, eval, (ha he).2]⟩
  | exp a ha => intro he; rw [replace]; exact key _ _ he ⟨(ha he).1, by rw [eval, eval, (ha he).2]⟩
  | log a ha => intro he; rw [replace]; exact key _ _ he ⟨⟨(ha he.1).1, by rw [(ha he.1).2]; exact he.2⟩, by rw [eval, eval, (ha he.1).2]⟩
  | fn f a ha => intro he; rw [replace]; exact key _ _ he (fn_congr he (ha he.1))
  | root a q ha => intro he; rw [replace]; exact key _ _ he ⟨⟨(ha he.1).1, by rw [(ha he.1).2]; exact he.2.1, he.2.2⟩, by rw [eval, eval, (ha he.1).2]⟩

theorem inner_good {x : ℝ} : ∀ e : Expr, Good e x → ∀ h ∈ inner e, Good h x := by
  intro e
  induction e with
  | add a b ha hb => intro he h hh; exact (List.mem_append.1 hh).elim (ha he.1 h) (hb he.2 h)
  | mul a b ha hb => intro he h hh; exact (List.mem_append.1 hh).elim (ha he.1 h) (hb he.2 h)
  | div a b ha hb => intro he h hh; exact (List.mem_append.1 hh).elim (ha he.1 h) (hb he.2.1 h)
  | neg a ha => intro he h hh; exact ha he h hh
  | pow a n ha => intro he h hh; exact ha he h hh
  | _ =>
    intro he h hh
    unfold inner at hh
    split at hh <;> simp_all

theorem respell_spec : ∀ (n : ℕ) (s : St) (e : Expr), E s e (eval e) → T s (respell n e) fun e' t => E t e' (eval e)
  | 0, s, e, he => T.pure he
  | n + 1, s, e, he => by
    have key : Keeps s (respellArg (respell n)) := fun t u l0 hu => by
      refine T.bind (T.mapM (P := fun h (r : Expr × Expr) t => r.1 = h ∧ E t r.2 (eval h)) (fun _ _ _ _ hl h => ⟨h.1, E.mono h.2 hl⟩) _ t fun h hh v l1 =>
        T.bind (respell_spec n v h fun {x} hx => ⟨inner_good u (hu (l1.needs hx)).1 h (by simpa using hh), rfl⟩) fun h' w _ _ hw => T.pure ⟨rfl, hw⟩) fun σ v l1 _ hσ => ?_
      dsimp only
      refine T.bind (Q := fun _ _ => True) ?_ fun _ w l2 _ _ => ?_
      · exact (T.foldlM (I := fun _ _ _ => True) _ () v trivial fun _ _ _ _ _ => T.bind (atomIdx_spec RelFor.none) fun _ _ _ _ _ => T.pure trivial).mono
          fun _ _ _ _ _ => trivial
      refine T.bind (read_spec (y := eval u) fun {x} hx => replace_is (fun p hp _ => ?_) u (hu ((l1.trans l2).needs hx)).1) fun f t1 l3 _ hf =>
        T.bind (shortest_spec .arg [] hf) fun l t2 _ _ hl => T.pure (hl.toE (by simp))
      obtain ⟨a, _, h1, h2⟩ := forall₂_right hσ p (List.mem_of_mem_filter hp)
      rw [h1]; exact h2 (l2.needs hx)
    exact inArg_spec key e he

theorem untan_spec (ok : Ok s) {u : Expr} (h : E s (fn .arctan u) (eval (fn .arctan u))) : Near s (untan (fn .arctan u)) fun x => Real.arctan (eval u x) := by
  have cont : ∀ {a : Expr}, (∀ x, s.Needs x → Good a x) → ∀ x, s.Needs x → ContinuousAt (eval a) x := fun ha x hx => St.continuousAt_eval (ha x hx)
  have hu : ∀ x, s.Needs x → Good u x := fun x hx => (h hx).1.1
  have polar : ∀ a : ℝ, Polar (Real.sin a) (Real.cos a) a := fun a => ⟨1, one_pos, by simp, by simp⟩
  have hc : ∀ x, s.Needs x → ContinuousAt (fun x => Real.arctan (eval u x)) x := fun x hx => Real.continuous_arctan.continuousAt.comp (cont hu x hx)
  unfold untan
  split
  · next a b e =>
    cases e
    split_ifs with hab
    · subst hab
      have ha : ∀ x, s.Needs x → Good a x := fun x hx => (hu x hx).1.1
      have h1 : LC s fun x => Real.arctan (eval (div (fn .sin a) (fn .cos a)) x) - eval a x :=
        LC.of_sin ok (fun x hx => (hc x hx).sub (cont ha x hx)) fun x hx => (polar (eval a x)).sin (hu x hx).2.2
      exact ⟨_, h1.mul (-1), fun {x} hx => ⟨ha x hx, by ring⟩⟩
    · exact E.near h
  · next a b e =>
    cases e
    split_ifs with hab
    · subst hab
      have ha : ∀ x, s.Needs x → Good a x := fun x hx => (hu x hx).1.1
      have h1 : LC s fun x => Real.arctan (eval (div (fn .cos a) (fn .sin a)) x) + eval a x + Real.pi / 2 :=
        LC.of_sin ok (fun x hx => ((hc x hx).add (cont ha x hx)).add continuousAt_const) fun x hx => by
          rw [Real.sin_add_pi_div_two]; exact (polar (eval a x)).cos (hu x hx).2.2
      exact ⟨_, (h1.mul (-1)).add (LC.const (Real.pi / 2)), fun {x} hx => ⟨ha x hx, by rw [eval]; ring⟩⟩
    · exact E.near h
  · exact E.near h

/-! ## Several terms as one polynomial -/

/-- Expressions with the sum `y`, up to constants. -/
def Nears (s : St) (es : List Expr) (y : ℝ → ℝ) : Prop := ∃ ys : List (ℝ → ℝ), List.Forall₂ (Near s) es ys ∧ ∀ x, s.Needs x → y x = (ys.map (· x)).sum

theorem Nears.nil : Nears s [] fun _ => 0 := ⟨[], .nil, by simp⟩
theorem Nears.cons {e : Expr} {es : List Expr} (h : Near s e y) (h' : Nears s es z) : Nears s (e :: es) fun x => y x + z x :=
  have ⟨ys, h1, h2⟩ := h'; ⟨y :: ys, .cons h h1, fun x hx => by dsimp only; rw [h2 x hx]; simp⟩
theorem Nears.congr {es : List Expr} (h : Nears s es y) (he : ∀ x, s.Needs x → y x = z x) : Nears s es z :=
  have ⟨ys, h1, h2⟩ := h; ⟨ys, h1, fun x hx => (he x hx).symm.trans (h2 x hx)⟩
theorem Nears.mono {es : List Expr} (h : Nears s es y) (hl : Le s t) : Nears t es y :=
  have ⟨ys, h1, h2⟩ := h; ⟨ys, h1.imp fun _ _ h => h.mono hl, fun x hx => h2 x (hl.needs hx)⟩
theorem Nears.append {es es' : List Expr} (h : Nears s es y) (h' : Nears s es' z) : Nears s (es ++ es') fun x => y x + z x := by
  obtain ⟨ys, h1, h2⟩ := h
  obtain ⟨zs, h3, h4⟩ := h'
  exact ⟨ys ++ zs, List.rel_append h1 h3, fun x hx => by dsimp only; rw [h2 x hx, h4 x hx, List.map_append, List.sum_append]⟩
theorem Nears.reverse {es : List Expr} (h : Nears s es y) : Nears s es.reverse y :=
  have ⟨ys, h1, h2⟩ := h; ⟨ys.reverse, List.rel_reverse h1, fun x hx => by rw [h2 x hx, List.map_reverse, List.sum_reverse]⟩

theorem Nears.foldl {es : List Expr} (h : Nears s es y) : ∀ {e : Expr}, Near s e z → Near s (es.foldl sadd e) fun x => z x + y x := by
  obtain ⟨ys, h1, h2⟩ := h
  intro e he
  refine Near.congr (y := fun x => z x + (ys.map (· x)).sum) ?_ fun x hx => by rw [h2 x hx]
  clear h2
  induction h1 generalizing e z with
  | nil => simpa using he
  | cons h _ ih => exact (ih (he.sadd h)).congr fun x _ => by simp; ring

theorem writeSum_spec {b a : Expr} (hb : ∀ x, s.Needs x → Good b x → Is x a (eval b x)) {ts : List (Frac × Mono)} (h : ∀ gh ∈ ts, It s gh) :
    T s (writeSum b a ts) fun r t => Near t (Order.sumE r.2) fun x => isum s x ts := by
  refine T.bind (Q := fun g t => Fr t g fun x => isum s x ts) ?_ fun g t l1 _ hg => T.bind (shortest_spec .summand [] hg) fun l u l2 _ ⟨k, _, hl⟩ => T.pure ?_
  · refine (T.foldlM (I := fun g l t => Le s t ∧ (∀ gh ∈ l, It s gh) ∧ ∃ y : ℝ → ℝ, Fr t g y ∧ ∀ x, t.Needs x → y x + isum s x l = isum s x ts) ts fzero s
      ⟨Le.refl s, h, _, Fr.zero, fun x _ => by simp⟩ ?_).mono fun g t _ _ ⟨_, _, y, h1, h2⟩ => h1.congr fun x hx => by simpa [isum] using h2 x hx
    rintro g gh l t ⟨hl, hi, y, hy, he⟩
    have h1 := hi gh List.mem_cons_self
    refine T.bind (fmul_spec (h1.1.mono hl) ((Fr.poly (p := [(1, gh.2)]) (y := fun x => Mono.eval (s.V x) gh.2) fun t x hl hx => by
      simp [h1.2 t x hl hx]).mono hl)) fun f u l1 _ hf => (fadd_spec (hy.mono l1) hf).mono fun g v l2 _ hg =>
        ⟨(hl.trans l1).trans l2, fun gh hg => hi gh (List.mem_cons_of_mem _ hg), _, hg, fun x hx => ?_⟩
    rw [← he x ((l1.trans l2).needs hx), isum, isum, List.map_cons, List.sum_cons, iv]; ring
  · refine Near.sp ⟨fun _ => k, LC.const k, fun {x} hx => ?_⟩
    have h1 := Order.sumE_is (hl x hx)
    have := replace_is (σ := [(b, a)]) (fun p hp hg => by rw [List.mem_singleton.1 hp] at hg ⊢; exact hb x ((l1.trans l2).needs hx) hg) _ h1.1
    rwa [h1.2] at this

theorem joinSome_spec {b a : Expr} (hb : ∀ x, s.Needs x → Good b x → Is x a (eval b x)) (keep : Frac × Mono → Bool) {l : List (Frac × Mono)}
    (h : ∀ gh ∈ l, It s gh) : T s (joinSome b a keep l) fun r t => ∀ l' e, r = some (l', e) →
      l' = l.filter (fun t => !keep t) ∧ Near t e fun x => isum s x (l.filter keep) := by
  unfold joinSome
  dsimp only
  split_ifs
  · exact T.pure (by simp)
  refine T.bind (peek_spec _) fun _ t _ _ e => ?_
  subst e
  refine T.bind (writeSum_spec hb fun gh hg => h gh (List.mem_of_mem_filter hg)) fun r u _ _ hr => T.pure ?_
  intro l' e he
  split_ifs at he
  cases he
  exact ⟨rfl, hr⟩

theorem together_spec {l : List (Frac × Mono)} (h : ∀ gh ∈ l, It s gh) : T s (together l) fun r t => (∀ gh ∈ r.1, It t gh) ∧
    ∃ y, Nears t r.2 y ∧ ∀ x, t.Needs x → isum s x l = isum t x r.1 + y x := by
  refine T.ok fun ok => look_spec ?_
  refine (T.foldlM (I := fun r _ t => Le s t ∧ (∀ gh ∈ r.1, It t gh) ∧ ∃ y, Nears t r.2 y ∧ ∀ x, t.Needs x → isum s x l = isum t x r.1 + y x) _ (l, []) s
    ⟨Le.refl s, h, _, Nears.nil, by simp⟩ ?_).mono fun _ _ _ _ h => h.2
  rintro ⟨l1, es⟩ i is t ⟨hl, hi, y, hy, he⟩
  dsimp only at hi hy he ⊢
  have same : ∀ {u}, Le t u → Le s u ∧ (∀ gh ∈ l1, It u gh) ∧ ∃ y, Nears u es y ∧ ∀ x, u.Needs x → isum s x l = isum u x l1 + y x := fun hu =>
    ⟨hl.trans hu, fun gh hg => (hi gh hg).mono hu, y, hy.mono hu, fun x hx => by rw [isum_mono hi hu hx]; exact he x (hu.needs hx)⟩
  have join : ∀ {u v l' e} {keep : Frac × Mono → Bool}, Le t u → Le u v → l' = l1.filter (fun t => !keep t) →
      Near v e (fun x => isum u x (l1.filter keep)) → Le s v ∧ (∀ gh ∈ l', It v gh) ∧ ∃ y, Nears v (e :: es) y ∧ ∀ x, v.Needs x → isum s x l = isum v x l' + y x :=
    fun {u v l' e keep} hu hv e1 e2 => by
      subst e1
      have hf : ∀ k : Frac × Mono → Bool, ∀ gh ∈ l1.filter k, It t gh := fun k gh hg => hi gh (List.mem_of_mem_filter hg)
      refine ⟨(hl.trans hu).trans hv, fun gh hg => (hf _ gh hg).mono (hu.trans hv), _, Nears.cons e2 (hy.mono (hu.trans hv)), fun x hx => ?_⟩
      rw [he x ((hu.trans hv).needs hx), isum_filter t x keep l1, isum_mono (hf _) (hu.trans hv) hx, isum_mono (hf _) hu (hv.needs hx)]; ring
  generalize (match l1.filter _ with | [t] => _ | _ => false : Bool) = pair
  split_ifs
  · exact T.pure (same (Le.refl t))
  refine T.bind (respell_spec 3 t (s.atom i) fun {x} hx => ⟨ok.good (hl.needs hx) i, rfl⟩) fun a u l2 _ ha => ?_
  refine T.bind (joinSome_spec (fun x hx _ => ha hx) _ fun gh hg => (hi gh hg).mono l2) fun r v l3 _ hr => ?_
  split
  · next l' e => obtain ⟨h1, h2⟩ := hr l' e rfl; exact T.pure (join l2 l3 h1 h2)
  refine T.bind (joinSome_spec (fun x hx _ => ha (l3.needs hx)) _ fun gh hg => (hi gh hg).mono (l2.trans l3)) fun r w l4 _ hr => ?_
  split
  · next l' e => obtain ⟨h1, h2⟩ := hr l' e rfl; exact T.pure (join (l2.trans l3) l4 h1 h2)
  · exact T.pure (same ((l2.trans l3).trans l4))

/-! ## Groups -/

theorem fv_neg (s : St) (x : ℝ) (g : Frac) : fv s x (Frac.neg g) = -fv s x g := by
  rw [fv, fv, Frac.neg]; simp [PP.eval_neg, neg_div]

/-- `∑ ± F u`. -/
noncomputable def gsum (F : Expr → ℝ) (us : List (Bool × Expr)) : ℝ := (us.map fun u => (if u.1 then 1 else -1) * F u.2).sum

noncomputable def Groups.val (s : St) (x : ℝ) (F : Expr → ℝ) (a : Groups) : ℝ := (a.map fun g => fv s x g.1 * gsum F g.2).sum

theorem Groups.put_val (s : St) (x : ℝ) (F : Expr → ℝ) (t : Frac × Expr) : ∀ {a b : Groups}, a.put? t = some b → b.val s x F = a.val s x F + fv s x t.1 * F t.2
  | [], b, h => by cases h
  | g :: a, b, h => by
    unfold Groups.put? at h
    split_ifs at h with h1 h2
    · cases h; simp only [Groups.val, gsum, List.map_cons, List.sum_cons, h1]; simp; ring
    · cases h; simp only [Groups.val, gsum, List.map_cons, List.sum_cons, h2, fv_neg]; simp; ring
    · obtain ⟨b', hb, rfl⟩ := Option.map_eq_some_iff.1 h
      have := Groups.put_val s x F t hb
      simp only [Groups.val, List.map_cons, List.sum_cons] at this ⊢
      rw [this]; ring

/-- What holds for all coefficients and arguments. -/
def Groups.All (P : Frac → Prop) (Q : Expr → Prop) (a : Groups) : Prop := ∀ g ∈ a, P g.1 ∧ ∀ u ∈ g.2, Q u.2

theorem Groups.put_all {P : Frac → Prop} {Q : Expr → Prop} {t : Frac × Expr} (h2 : Q t.2) : ∀ {a b : Groups}, a.All P Q → a.put? t = some b → b.All P Q
  | [], b, _, h => by cases h
  | g :: a, b, ha, h => by
    have hg := ha g List.mem_cons_self
    have ha' : Groups.All P Q a := fun g' hg' => ha g' (List.mem_cons_of_mem _ hg')
    have cons : ∀ {k : Frac × List (Bool × Expr)} {c : Groups}, (P k.1 ∧ ∀ u ∈ k.2, Q u.2) → Groups.All P Q c → Groups.All P Q (k :: c) := fun hk hc g' hg' => by
      rcases List.mem_cons.1 hg' with rfl | hg'
      exacts [hk, hc g' hg']
    have new : ∀ b : Bool, ∀ u ∈ (b, t.2) :: g.2, Q u.2 := fun b u hu => by
      rcases List.mem_cons.1 hu with rfl | hu
      exacts [h2, hg.2 u hu]
    unfold Groups.put? at h
    split_ifs at h with h1 h2'
    · cases h; exact cons ⟨hg.1, new _⟩ ha'
    · cases h; exact cons ⟨hg.1, new _⟩ ha'
    · obtain ⟨b', hb, rfl⟩ := Option.map_eq_some_iff.1 h
      exact cons hg (Groups.put_all h2 ha' hb)

theorem Groups.of_spec {P : Frac → Prop} {Q : Expr → Prop} (s : St) {l : List (Frac × Expr)} (h : ∀ t ∈ l, P t.1 ∧ Q t.2) :
    (Groups.of l).All P Q ∧ ∀ x F, (Groups.of l).val s x F = (l.map fun t => fv s x t.1 * F t.2).sum := by
  have : ∀ (l : List (Frac × Expr)) (a : Groups), a.All P Q → (∀ t ∈ l, P t.1 ∧ Q t.2) →
      (l.foldl (fun a t => (a.put? t).getD ((t.1, [(true, t.2)]) :: a)) a : Groups).All P Q ∧
        ∀ x F, (l.foldl (fun a t => (a.put? t).getD ((t.1, [(true, t.2)]) :: a)) a : Groups).val s x F = a.val s x F + (l.map fun t => fv s x t.1 * F t.2).sum := by
    intro l
    induction l with
    | nil => intro a ha _; exact ⟨ha, by simp⟩
    | cons t l ih =>
      intro a ha hl
      have ht := hl t List.mem_cons_self
      rw [List.foldl_cons]
      have h1 : ((a.put? t).getD ((t.1, [(true, t.2)]) :: a) : Groups).All P Q ∧
          ∀ x F, ((a.put? t).getD ((t.1, [(true, t.2)]) :: a) : Groups).val s x F = a.val s x F + fv s x t.1 * F t.2 := by
        cases hp : a.put? t with
        | some b => exact ⟨Groups.put_all ht.2 ha hp, fun x F => Groups.put_val s x F t hp⟩
        | none =>
          refine ⟨fun g hg => ?_, fun x F => by simp [Groups.val, gsum]; ring⟩
          rcases List.mem_cons.1 hg with rfl | hg
          · exact ⟨ht.1, fun u hu => by rw [List.mem_singleton.1 hu]; exact ht.2⟩
          · exact ha g hg
      obtain ⟨h2, h3⟩ := ih _ h1.1 fun t ht => hl t (List.mem_cons_of_mem _ ht)
      exact ⟨h2, fun x F => by rw [h3, h1.2, List.map_cons, List.sum_cons, add_assoc]⟩
  obtain ⟨h1, h2⟩ := this l [] (fun g hg => by cases hg) h
  exact ⟨h1, fun x F => by rw [Groups.of, h2]; simp [Groups.val]⟩

/-! ## Logs with one coefficient -/

/-- The argument of a log. -/
def LogArg (s : St) (u : Expr) : Prop := ∀ x, s.Needs x → Good u x ∧ eval u x ≠ 0

theorem LogArg.mono {u : Expr} (h : LogArg s u) (hl : Le s t) : LogArg t u := fun x hx => h x (hl.needs hx)

theorem prodOf_spec (b : Bool) {us : List (Bool × Expr)} (h : ∀ u ∈ us, LogArg s u.2) : T s (prodOf b us) fun f t => ∃ P : ℝ → ℝ, Fr t f P ∧
    ∀ x, t.Needs x → P x ≠ 0 ∧ Real.log (P x) = ((us.filter (·.1 = b)).map fun u => Real.log (eval u.2 x)).sum := by
  have h : ∀ u ∈ us.filter (·.1 = b), LogArg s u.2 := fun u hu => h u (List.mem_of_mem_filter hu)
  unfold prodOf
  generalize us.filter (·.1 = b) = vs at h ⊢
  refine (T.foldlM (I := fun f l t => Le s t ∧ (∀ u ∈ l, LogArg s u.2) ∧ ∃ P : ℝ → ℝ, Fr t f P ∧ ∀ x, t.Needs x → P x ≠ 0 ∧
    Real.log (P x) + (l.map fun u => Real.log (eval u.2 x)).sum = (vs.map fun u => Real.log (eval u.2 x)).sum) vs fone s
    ⟨Le.refl s, h, _, Fr.one, fun x _ => ⟨one_ne_zero, by simp⟩⟩ ?_).mono fun f t _ _ ⟨_, _, P, h1, h2⟩ => ⟨P, h1, fun x hx => by simpa using h2 x hx⟩
  rintro f u l t ⟨hl, hu, P, hP, h⟩
  have h1 := hu u List.mem_cons_self
  refine T.bind (read_spec (E_arg fun x hx => (h1 x (hl.needs hx)).1)) fun g v l1 _ hg => (fmul_spec (hP.mono l1) hg).mono fun f w l2 _ hf =>
    ⟨(hl.trans l1).trans l2, fun u hu' => hu u (List.mem_cons_of_mem _ hu'), _, hf, fun x hx => ?_⟩
  obtain ⟨h2, h3⟩ := h x ((l1.trans l2).needs hx)
  have h4 := (h1 x (((hl.trans l1).trans l2).needs hx)).2
  refine ⟨mul_ne_zero h2 h4, ?_⟩
  rw [← h3, Real.log_mul h2 h4, List.map_cons, List.sum_cons, add_assoc]

theorem gsum_split (F : Expr → ℝ) (us : List (Bool × Expr)) : gsum F us = ((us.filter (·.1 = true)).map fun u => F u.2).sum - ((us.filter (·.1 = false)).map fun u => F u.2).sum := by
  induction us with
  | nil => simp [gsum]
  | cons u us ih =>
    rw [gsum, List.map_cons, List.sum_cons, ← gsum, ih]
    obtain ⟨b, u⟩ := u
    cases b <;> simp <;> ring

/-- A coefficient that is constant if `up` holds. -/
def Coef (up : Bool) (s : St) (γ : ℝ → ℝ) : Prop := up = true → ∃ κ, ∀ x, s.Needs x → γ x = κ

variable {γ : ℝ → ℝ} {c : Sp}

theorem Coef.near {up : Bool} (h : Coef up s γ) (hc : ∀ x, s.Needs x → Order.Sums x c.2 (γ x)) {l : List Order.Term} {p : ℝ → ℝ} (hl : IsLog up s l p) :
    Near s (times c (Order.sumE l)) fun x => γ x * Real.log (p x) := by
  obtain ⟨d, h1, h2⟩ := hl
  cases up with
  | true =>
    obtain ⟨κ, hκ⟩ := h rfl
    refine ⟨fun _ => κ * d, LC.const _, fun {x} hx => ?_⟩
    have := (Order.sumE_is (hc x hx)).smulE (Order.sumE_is (h2 x hx))
    have e := hκ x hx
    rw [mul_add] at this
    show Is x _ (γ x * Real.log (p x) + κ * d)
    rw [← e]; exact this
  | false =>
    refine E.near fun {x} hx => ?_
    have := (Order.sumE_is (hc x hx)).smulE (Order.sumE_is (h2 x hx))
    rwa [h1 rfl, add_zero] at this

theorem Near.neg {e : Expr} (h : Near s e y) : Near s (Expr.neg e) fun x => -y x :=
  have ⟨k, h1, h2⟩ := h; ⟨_, h1.mul (-1), fun {x} hx => by have := is_neg (h2 hx); rwa [show -(y x + k x) = -y x + -1 * k x by ring] at this⟩

/-- A log that waits: the coefficient, hints and the argument. -/
def RestOk (t : St) (r : Rest) (y : ℝ → ℝ) : Prop := ∃ γ p : ℝ → ℝ, Fr t r.1 γ ∧ Fr t r.2.2 p ∧ (∀ x, t.Needs x → p x ≠ 0) ∧ ∀ x, t.Needs x → y x = γ x * Real.log (p x)

theorem RestOk.mono {r : Rest} (h : RestOk s r y) (hl : Le s t) : RestOk t r y :=
  have ⟨γ, p, h1, h2, h3, h4⟩ := h; ⟨γ, p, h1.mono hl, h2.mono hl, fun x hx => h3 x (hl.needs hx), fun x hx => h4 x (hl.needs hx)⟩

def LogOk (t : St) (r : Expr ⊕ Rest) (y : ℝ → ℝ) : Prop := match r with
  | .inl e => Near t e y
  | .inr r => RestOk t r y

theorem logGroup_spec {g : Frac} {us : List (Bool × Expr)} (hg : Fr s g γ) (hu : ∀ u ∈ us, LogArg s u.2) :
    T s (logGroup (g, us)) fun r t => LogOk t r fun x => γ x * gsum (fun u => Real.log (eval u x)) us := by
  unfold logGroup
  dsimp only
  refine T.bind (Q := fun _ _ => True) ?_ fun hints t0 l0 _ _ => ?_
  · exact (T.foldlM (I := fun _ l t => Le s t ∧ ∀ u ∈ l, LogArg s u.2) us [] s ⟨Le.refl s, hu⟩ fun h u l t ⟨hl, hu⟩ =>
      T.bind (read_spec (E_arg fun x hx => (hu u List.mem_cons_self x (hl.needs hx)).1)) fun _ _ l1 _ _ =>
        T.pure ⟨hl.trans l1, fun u hu' => hu u (List.mem_cons_of_mem _ hu')⟩).mono fun _ _ _ _ _ => trivial
  refine T.bind (prodOf_spec true fun u h => (hu u h).mono l0) fun P t1 l1 _ ⟨p, hP, hp⟩ => T.bind (prodOf_spec false fun u h => (hu u h).mono (l0.trans l1))
    fun Q t2 l2 _ ⟨q, hQ, hq⟩ => look_spec ?_
  have l02 := (l0.trans l1).trans l2
  have key : ∀ x, t2.Needs x → gsum (fun u => Real.log (eval u x)) us = Real.log (p x) - Real.log (q x) := fun x hx => by
    rw [gsum_split, (hp x (l2.needs hx)).2, (hq x hx).2]
  have hc : Coef (isConst t2.atom g) t2 γ := fun h => isConst_spec (hg.mono l02) h
  generalize isConst t2.atom g = up at hc ⊢
  refine T.bind (shortest_spec .coef [] (hg.mono l02)) fun c t3 l3 _ hc3 => ?_
  have hc' : ∀ {t}, Le t3 t → Coef up t γ ∧ ∀ x, t.Needs x → Order.Sums x c.2 (γ x) := fun hl =>
    ⟨fun h => have ⟨κ, h⟩ := hc h; ⟨κ, fun x hx => h x ((l3.trans hl).needs hx)⟩, fun x hx => hc3.sums (by simp) (hl.needs hx)⟩
  have hP3 := (hP.mono l2).mono l3
  have hQ3 := hQ.mono l3
  have hp3 : ∀ x, t3.Needs x → p x ≠ 0 := fun x hx => (hp x ((l2.trans l3).needs hx)).1
  have hq3 : ∀ x, t3.Needs x → q x ≠ 0 := fun x hx => (hq x (l3.needs hx)).1
  have l03 := l02.trans l3
  refine T.bind (Q := fun l t => ∀ a ∈ l, up = true ∧ IsLog true t a.2 fun x => p x / q x) ?_ fun sinh t4 l4 _ hs => ?_
  · unfold arsinhIf
    split_ifs with h
    · exact (arsinhOf_spec hints hP3 hQ3).mono fun _ _ _ _ h' a ha => ⟨h, h' a ha⟩
    · exact T.pure (by simp)
  have hY : ∀ x, t3.Needs x → γ x * Real.log (p x / q x) = γ x * gsum (fun u => Real.log (eval u x)) us := fun x hx => by
    rw [key x (l3.needs hx), Real.log_div (hp3 x hx) (hq3 x hx)]
  have hs' : ∀ a ∈ sinh.map fun a => sp (times c (Order.sumE a.2)), ∀ {t}, Le t4 t → Near t (Order.sumE a.2) fun x => γ x * gsum (fun u => Real.log (eval u x)) us := fun a ha t hl => by
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ha
    have h := hs b hb
    have h1 := hc' (l4.trans hl)
    rw [h.1] at h1
    exact ((h1.1.near h1.2 (h.2.mono hl)).congr fun x hx => hY x ((l4.trans hl).needs hx)).sp
  generalize (sinh.map fun a => sp (times c (Order.sumE a.2))) = sinh' at hs' ⊢
  split_ifs with hall
  · refine T.bind (logOf_spec up hints (hP3.mono l4) fun x hx => hp3 x (l4.needs hx)) fun one t5 l5 _ _ => ?_
    have hr : LogOk t5 (.inr (g, hints, P)) fun x => γ x * gsum (fun u => Real.log (eval u x)) us := by
      refine ⟨γ, p, hg.mono (l03.trans (l4.trans l5)), hP3.mono (l4.trans l5), fun x hx => hp3 x ((l4.trans l5).needs hx), fun x hx => ?_⟩
      have h0 : us.filter (fun u => u.1 = false) = [] := List.filter_eq_nil_iff.2 fun u hu => by
        have := List.all_eq_true.1 hall u hu; simp [this]
      have hx' := (l3.trans (l4.trans l5)).needs hx
      dsimp only; rw [key x hx', (hq x hx').2, h0]; simp
    split
    · next a ha =>
      refine T.pure ?_
      split_ifs
      · exact hs' a (best_mem ha) l5
      · exact hr
    · exact T.pure hr
  · refine T.bind (logOf_spec up hints (hP3.mono l4) fun x hx => hp3 x (l4.needs hx)) fun a t5 l5 _ ha =>
      T.bind (logOf_spec up hints (hQ3.mono (l4.trans l5)) fun x hx => hq3 x ((l4.trans l5).needs hx)) fun b t6 l6 _ hb =>
      T.bind (artanhOf_spec up hints (hP3.mono ((l4.trans l5).trans l6)) (hQ3.mono ((l4.trans l5).trans l6)) (fun x hx => hp3 x (((l4.trans l5).trans l6).needs hx))
        fun x hx => hq3 x (((l4.trans l5).trans l6).needs hx)) fun d t7 l7 _ hd => T.pure ?_
    have l37 := ((l4.trans l5).trans l6).trans l7
    have h1 := hc' l37
    have two : Near t7 (Order.sumE (sp (sadd (times c (Order.sumE a.2)) (Expr.neg (times c (Order.sumE b.2))))).2)
        fun x => γ x * gsum (fun u => Real.log (eval u x)) us :=
      (((h1.1.near h1.2 (ha.mono (l6.trans l7))).sadd (h1.1.near h1.2 (hb.mono l7)).neg).congr fun x hx => by rw [key x ((l3.trans l37).needs hx)]; ring).sp
    show Near t7 _ _
    generalize sp (sadd (times c (Order.sumE a.2)) (Expr.neg (times c (Order.sumE b.2)))) = w at two ⊢
    cases hbest : best _ with
    | none => exact two
    | some e =>
      have := best_mem hbest
      rcases List.mem_append.1 this with h | h
      · rcases List.mem_append.1 h with h | h
        · obtain ⟨e, he, rfl⟩ := List.mem_map.1 h
          have hl : IsLog up t7 e.2 fun x => p x / q x := ⟨0, fun _ => rfl, fun x hx => by rw [add_zero]; exact hd e he x hx⟩
          exact ((h1.1.near h1.2 hl).congr fun x hx => hY x (l37.needs hx)).sp
        · exact hs' e h ((l5.trans l6).trans l7)
      · rw [List.mem_singleton.1 h]; exact two

/-! ## Arctangents with one coefficient -/

/-- The argument of an arctangent. -/
def TanArg (s : St) (u : Expr) : Prop := ∀ x, s.Needs x → Good (fn .arctan u) x

theorem untan_near (ok : Ok s) {a : Expr} (h : E s a y) : Near s (untan a) y := by
  by_cases h1 : ∃ u, a = fn .arctan u
  · obtain ⟨u, rfl⟩ := h1
    exact (untan_spec ok fun hx => ⟨(h hx).1, rfl⟩).congr fun x hx => (h hx).2
  · rw [untan]
    · exact E.near h
    · intro a b e; exact h1 ⟨_, e⟩
    · intro a b e; exact h1 ⟨_, e⟩

theorem arctans_spec {us : List (Bool × Expr)} (h : ∀ u ∈ us, TanArg s u.2) :
    T s (arctans us) fun l t => ∀ a ∈ l, Near t (Order.sumE a.2) fun x => gsum (fun u => Real.arctan (eval u x)) us := by
  refine T.bind (T.mapM (P := fun (u : Bool × Expr) f t => Fr t f fun x => (if u.1 then 1 else -1) * eval u.2 x) (fun _ _ _ _ hl h => h.mono hl) us s fun u hu t l1 =>
    T.bind (read_spec (E_arg fun x hx => (h u hu x (l1.needs hx)).1)) fun f v l2 _ hf => T.pure ?_) fun fs t l1 _ hfs => ?_
  · split_ifs
    · simpa using hf
    · simpa using hf.neg
  refine (arctanOf_spec (ys := us.map fun u x => (if u.1 then 1 else -1) * eval u.2 x) (by rw [List.forall₂_map_right_iff]; exact hfs.flip) fun y hy x hx => ?_).mono fun l u l2 _ hl a ha =>
    (hl a ha).congr fun x _ => ?_
  · obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hy
    exact continuousAt_const.mul (St.continuousAt_eval (h u hu x (l1.needs hx)).1)
  · rw [gsum, List.map_map]
    refine congrArg _ (List.map_congr_left fun u _ => ?_)
    obtain ⟨b, u⟩ := u
    cases b <;> simp [Real.arctan_neg]

theorem Nears.of_forall₂ {α : Type} {F : α → ℝ → ℝ} {l : List α} {es : List Expr} (h : List.Forall₂ (fun a e => Near s e (F a)) l es) :
    Nears s es fun x => (l.map fun a => F a x).sum := ⟨l.map F, List.forall₂_map_right_iff.2 h.flip, fun x _ => by rw [List.map_map]; rfl⟩

theorem Nears.all {es : List Expr} (h : Nears s es y) : Near s (es.foldl sadd (const 0)) y :=
  (h.foldl (E.near (s := s) (e := const 0) (y := fun _ => 0) fun {x} _ => ⟨trivial, by simp [eval]⟩)).congr fun x _ => zero_add _

theorem Nears.times {κ : ℝ} (hc : ∀ x, s.Needs x → Order.Sums x c.2 κ) {es : List Expr} (h : Nears s es y) : Nears s (es.map (times c)) fun x => κ * y x := by
  obtain ⟨ys, h1, h2⟩ := h
  refine ⟨ys.map fun y x => κ * y x, ?_, fun x hx => by dsimp only; rw [h2 x hx, List.map_map, ← List.sum_map_mul_left]; rfl⟩
  rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
  exact h1.imp fun _ _ h => h.times hc

theorem tanSum_spec {g : Frac} {us : List (Bool × Expr)} (hg : Fr s g γ) {κ : ℝ} (hκ : ∀ x, s.Needs x → γ x = κ) (hu : ∀ u ∈ us, TanArg s u.2) :
    T s (tanSum (g, us)) fun e t => Near t e fun x => γ x * gsum (fun u => Real.arctan (eval u x)) us := by
  replace hg := hg.congr hκ
  unfold tanSum
  dsimp only
  refine T.bind (shortest_spec .coef [] hg) fun c t1 l1 _ hc => ?_
  replace hc := fun x hx => hc.sums (by simp) (x := x) hx
  refine T.bind (T.mapM (P := fun (u : Bool × Expr) e t => Near t e fun x => (if u.1 then 1 else -1) * Real.arctan (eval u.2 x)) (fun _ _ _ _ hl h => h.mono hl) us t1
    fun u hu' t l2 => T.bind (respell_spec 3 t (fn .arctan u.2) fun {x} hx => ⟨hu u hu' x ((l1.trans l2).needs hx), rfl⟩) fun a v l3 ok ha => T.pure ?_) fun each t2 l2 _ he => ?_
  · have h : Near v (untan a) fun x => Real.arctan (eval u.2 x) := untan_near ok ha
    split_ifs
    · simpa using h
    · simpa using h.neg
  have l12 := l1.trans l2
  have he := Nears.of_forall₂ he
  have hc2 := fun x hx => hc x (l2.needs hx)
  have all : Near t2 (Order.sumE (if us.length = 1 then sp (times c (Order.sumE (sp (each.foldl sadd (const 0))).2)) else
      sp (each.foldl (fun e a => sadd e (times c a)) (const 0))).2) fun x => κ * gsum (fun u => Real.arctan (eval u x)) us := by
    split_ifs
    · exact (he.all.sp.times hc2).sp
    · have := (he.times hc2).all.sp
      rwa [List.foldl_map] at this
  generalize (if us.length = 1 then sp (times c (Order.sumE (sp (each.foldl sadd (const 0))).2)) else
      sp (each.foldl (fun e a => sadd e (times c a)) (const 0))) = w at all ⊢
  refine T.bind (shortest_spec .coef [] ((hg.mono l12).smul (1 / 2))) fun half t3 l3 _ hh => ?_
  replace hh := fun x hx => hh.sums (by simp) (x := x) hx
  let Y : ℝ → ℝ := fun x => κ * gsum (fun u => Real.arctan (eval u x)) us
  refine T.bind (T.foldlM (I := fun l cs t => Le t3 t ∧ (∀ a ∈ l, Near t (Order.sumE a.2) Y) ∧ ∀ cu ∈ cs, (∀ u ∈ cu.2, TanArg s u.2) ∧
      ∃ k : ℝ, (∀ x, t3.Needs x → Order.Sums x cu.1.2 k) ∧ ∀ x, k * gsum (fun u => Real.arctan (eval u x)) cu.2 = Y x) [(c, us), (half, us ++ us)] [] t3 ⟨Le.refl t3, by simp, ?_⟩ ?_)
    fun l t4 l4 _ ⟨_, hl, _⟩ => T.pure ?_
  · intro cu h
    rcases List.mem_cons.1 h with rfl | h
    · exact ⟨hu, κ, fun x hx => hc2 x (l3.needs hx), fun x => rfl⟩
    · rw [List.mem_singleton.1 h]
      exact ⟨fun u h => (List.mem_append.1 h).elim (hu u) (hu u), _, hh, fun x => by simp only [Y, gsum, List.map_append, List.sum_append]; push_cast; ring⟩
  · rintro l ⟨c', us'⟩ cs t ⟨hl, h1, h2⟩
    obtain ⟨h3, k, h4, h5⟩ := h2 _ List.mem_cons_self
    have h2' := fun cu h => h2 cu (List.mem_cons_of_mem _ h)
    refine T.bind (try_spec (arctans_spec fun u hu x hx => h3 u hu x (((l12.trans l3).trans hl).needs hx))) fun r u _ _ ⟨e, hr⟩ => ?_
    subst e
    split
    · next m v _ =>
      obtain ⟨h6, h7, h8⟩ := hr m v rfl
      refine T.bind (T.set (Q := fun _ w => w = v) h6 (fun _ => h7) rfl) fun _ v _ _ e => T.pure ?_
      subst e
      refine ⟨hl.trans h6, fun a ha => ?_, h2'⟩
      rcases List.mem_append.1 ha with ha | ha
      · exact (h1 a ha).mono h6
      · obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ha
        exact (((h8 b hb).times fun x hx => h4 x ((hl.trans h6).needs hx)).congr fun x _ => h5 x).sp
    · exact T.pure ⟨hl, h1, h2'⟩
  · have l04 := (l12.trans l3).trans l4
    refine Near.congr (y := Y) ?_ fun x hx => by rw [hκ x (l04.needs hx)]
    have hw := all.mono (l3.trans l4)
    cases hb : best _ with
    | none => exact hw
    | some e =>
      rcases List.mem_append.1 (best_mem hb) with h | h
      · exact hl e h
      · rw [List.mem_singleton.1 h]; exact hw

theorem cos_arctan_add (u v : ℝ) : Real.cos (Real.arctan u + Real.arctan v) = (1 - u * v) * (Real.cos (Real.arctan u) * Real.cos (Real.arctan v)) := by
  have h (a : ℝ) : Real.sin (Real.arctan a) = a * Real.cos (Real.arctan a) := by
    rw [← Real.tan_mul_cos (Real.cos_arctan_pos a).ne', Real.tan_arctan]
  rw [Real.cos_add, h, h]; ring

theorem LC.of_cos (ok : Ok s) {k : ℝ → ℝ} (hc : ∀ x, s.Needs x → ContinuousAt k x) (h : ∀ x, s.Needs x → Real.cos (k x) = 0) : LC s k := by
  have := (LC.of_sin (k := fun x => k x + Real.pi / 2) ok (fun x hx => (hc x hx).add (continuousAt_const (y := Real.pi / 2))) fun x hx => by rw [Real.sin_add_pi_div_two]; exact h x hx).add
    (LC.const (-(Real.pi / 2)))
  simpa using this

/-- `± arctan u`. -/
noncomputable def tanVal (x : ℝ) (u : Bool × Expr) : ℝ := (if u.1 then 1 else -1) * Real.arctan (eval u.2 x)

theorem sameTan_spec {us : List (Bool × Expr)} (h : ∀ u ∈ us, TanArg s u.2) : T s (sameTan us) fun l t => (∀ u ∈ l, TanArg t u.2) ∧
    LC t fun x => gsum (fun u => Real.arctan (eval u x)) l - gsum (fun u => Real.arctan (eval u x)) us := by
  have mono {t u : St} {e : Expr} (hl : Le t u) (h : TanArg t e) : TanArg u e := fun x hx => h x (hl.needs hx)
  refine (T.foldlM (I := fun out rest t => Le s t ∧ (∀ u ∈ out, TanArg t u.2) ∧ (∀ u ∈ rest, TanArg t u.2) ∧
    LC t fun x => gsum (fun u => Real.arctan (eval u x)) out + gsum (fun u => Real.arctan (eval u x)) rest - gsum (fun u => Real.arctan (eval u x)) us) us [] s
      ⟨Le.refl s, by simp, h, by simpa [gsum] using LC.const 0⟩ ?_).mono fun l t _ _ ⟨_, h1, _, h2⟩ => ⟨h1, by simpa [gsum] using h2⟩
  rintro out v rest t ⟨hl, h1, h2, h3⟩
  have hv := h2 v List.mem_cons_self
  refine T.bind (firstOf_spec (Q := fun w t => TanArg t w.2 ∧ LC t fun x => tanVal x w - tanVal x v) _ _ fun m hm => ?_) fun r u l1 _ hr => T.pure ?_
  · obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hm
    have hu := h1 u hu
    refine T.bind (read_spec (E_arg fun x hx => (hu x hx).1)) fun a t1 l1 _ ha => T.bind (read_spec (E_arg fun x hx => (hv x (l1.needs hx)).1)) fun b t2 l2 _ hb =>
      T.bind (fmul_spec (ha.mono l2) hb) fun f t3 l3 ok3 hf => ?_
    have l4 := (l1.trans l2).trans l3
    have cont {e : Expr} (he : TanArg t e) : ∀ x, t3.Needs x → ContinuousAt (fun x => Real.arctan (eval e x)) x := fun x hx =>
      Real.continuous_arctan.continuousAt.comp (St.continuousAt_eval (he x (l4.needs hx)).1)
    split
    · next c hc =>
      have hval : ∀ x, t3.Needs x → eval u.2 x * eval v.2 x = c := fun x hx => hf.is_rat hc hx
      split_ifs with h4 h4
      · refine T.pure ⟨mono l4 hu, ?_⟩
        have := LC.of_cos (k := fun x => Real.arctan (eval u.2 x) + Real.arctan (eval v.2 x)) ok3 (fun x hx => (cont hu x hx).add (cont hv x hx)) fun x hx => by rw [cos_arctan_add, hval x hx, h4]; simp
        obtain ⟨b, v⟩ := v
        cases b
        · simpa [tanVal] using this
        · have := this.mul (-1); simp only [tanVal]; convert this using 2; simp; ring
      · refine T.pure ⟨mono l4 hu, ?_⟩
        have := LC.of_cos (k := fun x => Real.arctan (eval u.2 x) - Real.arctan (eval v.2 x)) ok3 (fun x hx => (cont hu x hx).sub (cont hv x hx)) fun x hx => by
          rw [sub_eq_add_neg, ← Real.arctan_neg, cos_arctan_add, mul_neg, hval x hx, h4]; simp
        obtain ⟨b, v⟩ := v
        cases b
        · have := this.mul (-1); simp only [tanVal]; convert this using 2; simp; ring
        · simpa [tanVal] using this
      · exact T.throw
    · exact T.throw
  · have key : TanArg u (r.getD v).2 ∧ LC u fun x => tanVal x (r.getD v) - tanVal x v := by
      cases r with
      | none => exact ⟨mono l1 hv, by simpa using LC.const 0⟩
      | some w => exact hr w rfl
    refine ⟨hl.trans l1, fun w hw => ?_, fun w hw => mono l1 (h2 w (List.mem_cons_of_mem _ hw)), ?_⟩
    · rcases List.mem_cons.1 hw with rfl | hw
      exacts [key.1, mono l1 (h1 w hw)]
    · convert (h3.mono l1.need).add key.2 using 2
      simp only [gsum, List.map_cons, List.sum_cons, tanVal]; ring

theorem tanGroup_spec {g : Frac} {us : List (Bool × Expr)} (hg : Fr s g γ) {κ : ℝ} (hκ : ∀ x, s.Needs x → γ x = κ) (hu : ∀ u ∈ us, TanArg s u.2) :
    T s (tanGroup (g, us)) fun e t => Near t e fun x => γ x * gsum (fun u => Real.arctan (eval u x)) us := by
  refine T.bind (sameTan_spec hu) fun l t l1 _ ⟨h1, h2⟩ => (tanSum_spec (hg.mono l1) (fun x hx => hκ x (l1.needs hx)) h1).mono fun e u l2 _ ⟨k, h3, h4⟩ =>
    ⟨_, h3.add ((h2.mono l2.need).mul κ), fun {x} hx => ?_⟩
  have := h4 hx
  dsimp only at this ⊢
  rw [hκ x ((l1.trans l2).needs hx)] at this ⊢
  convert this using 1; ring

/-! ## The remaining logs and the part without a function -/

theorem exp_half (a : ℝ) (n : ℕ) : Real.exp (a / 2) ^ (2 * n) = Real.exp a ^ n := by
  rw [pow_mul, ← Real.exp_nat_mul]; congr 2; push_cast; ring

theorem balance_spec {i : ℕ} {a : Expr} (hi : i < s.atoms.size) (ha : s.atom i = exp a) (m : ℤ) {P : Frac} (hP : Fr s P y) :
    T s (balance i a m P) fun f t => Fr t f fun x => y x * Real.exp (eval a x / 2) ^ (-m) := by
  refine T.ok fun ok => T.bind (atomIdx_spec RelFor.none) fun j t l1 _ ⟨hj, ej⟩ => ?_
  have hg : ∀ x, s.Needs x → Good a x := fun x hx => by have := ok.good hx i; rwa [ha] at this
  have hv : ∀ {u x}, Le t u → u.Needs x → u.V x j = Real.exp (eval a x / 2) := fun {u x} hu hx => by
    rw [V_eq hj ej hu, eval, (scaled_spec (r := 1 / 2) (b := a) (y := eval a) (fun {x} hx => ⟨hg x hx, rfl⟩) ((l1.trans hu).needs hx)).2]
    congr 1; push_cast; ring
  have hdbl : ∀ {u x}, Le t u → u.Needs x → ∀ p : Poly, Poly.eval (u.V x)
      (PP.nz (p.map fun t => (t.1, Mono.mul (t.2.set i 0) (List.replicate j 0 ++ [2 * t.2.getD i 0])))) = Poly.eval (u.V x) p := fun {u x} hu hx p => by
    rw [PP.eval_nz]
    refine eval_map _ _ _ fun t _ => ?_
    rw [Mono.eval_mul, eval_single_pow, hv hu hx, exp_half, mono_set (u.V x) t.2 i, V_eq hi ha (l1.trans hu), eval]; ring
  have hj' := (Fr.atom hj).congr (z := fun x => Real.exp (eval a x / 2)) fun x hx => by rw [← V_eq hj rfl (Le.refl t)]; exact hv (Le.refl t) hx
  refine T.bind (fzpow_spec hj' (-m)) fun q u l2 _ hq => fmul_spec (fun v x hv' hx => ?_) hq
  dsimp only
  rw [hdbl (l2.trans hv') hx, hdbl (l2.trans hv') hx]
  exact hP v x ((l1.trans l2).trans hv') hx

theorem balanced_spec {g P g0 : Frac} {p z : ℝ → ℝ} (hg : Fr s g γ) (hP : Fr s P p) (hp : ∀ x, s.Needs x → p x ≠ 0) (h0 : Fr s g0 z) :
    T s (balanced g P g0) fun r t => ∃ p' z' : ℝ → ℝ, Fr t r.1 p' ∧ Fr t r.2 z' ∧ (∀ x, t.Needs x → p' x ≠ 0) ∧
      ∀ x, t.Needs x → γ x * Real.log (p' x) + z' x = γ x * Real.log (p x) + z x := by
  refine T.ok fun ok => look_spec ?_
  split
  · exact T.pure ⟨p, z, hP, h0, hp, fun _ _ => rfl⟩
  next a _ =>
  refine get_spec ?_
  split
  · exact T.throw
  next i hi =>
  obtain ⟨hi, ea⟩ := idx_atom hi
  have ha : ∀ x, s.Needs x → Good a x := fun x hx => by have := ok.good hx i; rwa [ea] at this
  split
  · exact T.pure ⟨p, z, hP, h0, hp, fun _ _ => rfl⟩
  next m _ =>
  split_ifs
  · exact T.pure ⟨p, z, hP, h0, hp, fun _ _ => rfl⟩
  refine T.bind (balance_spec hi ea m hP) fun P' t1 l1 _ hP' => T.bind (read_spec (E_arg fun x hx => ha x (l1.needs hx))) fun A t2 l2 _ hA =>
    T.bind (fmul_spec ((hg.mono l1).mono l2) (hA.smul (m / 2))) fun B t3 l3 _ hB => T.bind (fadd_spec (h0.mono ((l1.trans l2).trans l3)) hB) fun C t4 l4 _ hC => T.pure ?_
  have l14 := (l2.trans l3).trans l4
  have hne : ∀ x, Real.exp (eval a x / 2) ^ (-m) ≠ 0 := fun x => zpow_ne_zero _ (Real.exp_ne_zero _)
  refine ⟨_, _, hP'.mono l14, hC, fun x hx => mul_ne_zero (hp x ((l1.trans l14).needs hx)) (hne x), fun x hx => ?_⟩
  rw [Real.log_mul (hp x ((l1.trans l14).needs hx)) (hne x), Real.log_zpow, Real.log_exp]; push_cast; ring

/-- Logs that wait, with the sum `y`. -/
def Rests (s : St) (rs : List Rest) (y : ℝ → ℝ) : Prop := ∃ ys : List (ℝ → ℝ), List.Forall₂ (RestOk s) rs ys ∧ ∀ x, s.Needs x → y x = (ys.map (· x)).sum

theorem Rests.mono {rs : List Rest} (h : Rests s rs y) (hl : Le s t) : Rests t rs y :=
  have ⟨ys, h1, h2⟩ := h; ⟨ys, h1.imp fun _ _ h => h.mono hl, fun x hx => h2 x (hl.needs hx)⟩
theorem Rests.reverse {rs : List Rest} (h : Rests s rs y) : Rests s rs.reverse y :=
  have ⟨ys, h1, h2⟩ := h; ⟨ys.reverse, List.rel_reverse h1, fun x hx => by rw [h2 x hx, List.map_reverse, List.sum_reverse]⟩

theorem sumRest_spec (sh : Bool) {rest : List Rest} (hr : Rests s rest y) {g0 : Frac} (h0 : Fr s g0 z) :
    T s (sumRest sh rest g0) fun r t => Near t r.2 fun x => y x + z x := by
  refine T.bind (Q := fun acc t => ∃ Y Z : ℝ → ℝ, Nears t acc.1 Y ∧ Fr t acc.2 Z ∧ ∀ x, t.Needs x → Y x + Z x = y x + z x) ?_ ?_
  · refine (T.foldlM (I := fun acc rs t => ∃ Y Z R : ℝ → ℝ, Nears t acc.1 Y ∧ Fr t acc.2 Z ∧ Rests t rs R ∧ ∀ x, t.Needs x → Y x + Z x + R x = y x + z x) rest ([], g0) s
      ⟨_, z, y, Nears.nil, h0, hr, fun x _ => by ring⟩ ?_).mono ?_
    · rintro ⟨es, g0⟩ ⟨g, hints, P⟩ rs t ⟨Y, Z, R, hY, hZ, ⟨ys, hys, hR⟩, he⟩
      cases hys with | cons hy hys =>
      next w ys =>
      obtain ⟨γ, p, hg, hP, hp, hw⟩ := hy
      dsimp only at hY hZ hg hP ⊢
      refine look_spec ?_
      have hc : Coef (isConst t.atom g) t γ := fun h => isConst_spec hg h
      generalize isConst t.atom g = up at hc ⊢
      refine T.bind (Q := fun (r : Frac × Frac) u => ∃ p' z' : ℝ → ℝ, Fr u r.1 p' ∧ Fr u r.2 z' ∧ (∀ x, u.Needs x → p' x ≠ 0) ∧
        ∀ x, u.Needs x → γ x * Real.log (p' x) + z' x = γ x * Real.log (p x) + Z x) ?_ ?_
      · unfold balancedIf
        split_ifs
        · exact balanced_spec hg hP hp hZ
        · exact T.pure ⟨p, Z, hP, hZ, hp, fun _ _ => rfl⟩
      rintro ⟨P', g0'⟩ t1 l1 _ ⟨p', z', hP', hz', hp', he'⟩
      refine T.bind (shortest_spec .coef [] (hg.mono l1)) fun c t2 l2 _ hc2 => T.bind (logOf_spec up hints (hP'.mono l2) fun x hx => hp' x (l2.needs hx))
        fun l t3 l3 _ hl => T.pure ?_
      have l13 := (l1.trans l2).trans l3
      have h1 : Near t3 (times c (Order.sumE l.2)) fun x => γ x * Real.log (p' x) :=
        Coef.near (fun h => have ⟨κ, h⟩ := hc h; ⟨κ, fun x hx => h x (l13.needs hx)⟩) (fun x hx => hc2.sums (by simp) (l3.needs hx)) hl
      refine ⟨_, z', fun x => (ys.map (· x)).sum, Nears.cons h1 (hY.mono l13), hz'.mono (l2.trans l3), ⟨ys, hys.imp fun _ _ h => h.mono l13, fun x _ => rfl⟩, fun x hx => ?_⟩
      have h2 := he' x ((l2.trans l3).needs hx)
      have h3 := he x (l13.needs hx)
      have h4 := hR x (l13.needs hx)
      rw [List.map_cons, List.sum_cons, hw x (l13.needs hx)] at h4
      rw [← h3, h4]; linarith
    · rintro acc t _ _ ⟨Y, Z, R, hY, hZ, ⟨ys, hys, hR⟩, he⟩
      cases hys
      exact ⟨Y, Z, hY, hZ, fun x hx => by rw [← he x hx, hR x hx]; simp⟩
  · rintro ⟨es, g0⟩ t _ _ ⟨Y, Z, hY, hZ, he⟩
    refine T.bind (shortest_spec .summand [] hZ) fun l u l1 _ hl => T.pure ?_
    exact ((hY.mono l1).foldl hl.near).congr fun x hx => by rw [← he x (l1.needs hx)]; ring

theorem restOf_spec {rest : List Rest} (hr : Rests s rest y) {g0 : Frac} (h0 : Fr s g0 z) : T s (restOf rest g0) fun e t => Near t e fun x => y x + z x := by
  refine T.bind (sumRest_spec false hr h0) fun a t l1 _ ha => T.bind (try_spec (sumRest_spec true (hr.mono l1) (h0.mono l1))) fun r u _ _ ⟨e, h⟩ => ?_
  subst e
  split
  · next b v _ =>
    obtain ⟨h1, h2, h3⟩ := h b v rfl
    split_ifs
    · exact T.bind (T.set (Q := fun _ w => w = v) h1 (fun _ => h2) rfl) fun _ _ _ _ e => T.pure (e ▸ h3)
    · exact T.pure ha
  · exact T.pure ha

/-! ## Everything else -/

theorem otherE_spec {gh : Frac × Mono} (h : It s gh) : T s (otherE gh) fun e t => Near t e fun x => iv s x gh := by
  refine T.ok fun ok => get_spec (tooLong_spec' fun hlen => T.bind (shortest_spec .coef [] h.1) fun c t l1 _ hc => ?_)
  refine T.bind (Q := fun e t => E t e fun x => Mono.eval (s.V x) gh.2) ?_ fun e u l2 _ he => T.pure (E.near fun {x} hx => ?_)
  · refine (T.foldlM (I := fun e l u => Le s u ∧ (∀ nk ∈ l, nk.2 < s.atoms.size) ∧ ∃ y : ℝ → ℝ, E u e y ∧ ∀ x, y x * prodAt (s.V x) l = Mono.eval (s.V x) gh.2)
      _ (const 1) t ⟨l1, fun nk hk => ?_, fun _ => 1, fun {x} _ => ⟨trivial, by simp [eval]⟩, fun x => ?_⟩ ?_).mono fun e u _ _ ⟨_, _, y, h1, h2⟩ => ?_
    · have := List.snd_lt_of_mem_zipIdx hk; omega
    · rw [one_mul, eval_zipIdx]
    · rintro e ⟨n, i⟩ l u ⟨hl, hi, y, hy, he⟩
      have hi' := fun nk hk => hi nk (List.mem_cons_of_mem _ hk)
      have hi := hi _ List.mem_cons_self
      dsimp only at hi ⊢
      have hv : ∀ x, prodAt (s.V x) ((n, i) :: l) = eval (s.atom i) x ^ n * prodAt (s.V x) l := fun x => by
        rw [prodAt, List.map_cons, List.prod_cons, V_eq hi rfl (Le.refl s)]; rfl
      by_cases h0 : n = 0
      · rw [ite_eq_left h0]; exact T.pure ⟨hl, hi', y, hy, fun x => by rw [← he x, hv, h0, pow_zero, one_mul]⟩
      rw [ite_eq_right h0]
      refine look_spec ?_
      rw [hl.atom hi]
      refine T.bind (respell_spec 3 u (s.atom i) fun {x} hx => ⟨ok.good (hl.needs hx) i, rfl⟩) fun a v l3 _ ha => T.pure ⟨hl.trans l3, hi', _, fun {x} hx =>
        (hy (l3.needs hx)).smulE (z := eval (s.atom i) x ^ n) ?_, fun x => by rw [← he x, hv]; ring⟩
      split_ifs with h1
      · rw [h1, pow_one]; exact ha hx
      · exact Is.pow (ha hx) n
    · intro hx
      have := h1 hx
      dsimp only
      rwa [← h2 _, prodAt, List.map_nil, List.prod_nil, mul_one]
  · exact (Order.sumE_is (hc.sums (by simp) (l2.needs hx))).smulE (he hx)

theorem roots_good {x : ℝ} : ∀ e : Expr, Good e x → ∀ r ∈ roots e, Good r x := by
  intro e
  induction e with
  | add a b ha hb => intro he h hh; exact (List.mem_append.1 hh).elim (ha he.1 h) (hb he.2 h)
  | mul a b ha hb => intro he h hh; exact (List.mem_append.1 hh).elim (ha he.1 h) (hb he.2 h)
  | div a b ha hb => intro he h hh; exact (List.mem_append.1 hh).elim (ha he.1 h) (hb he.2.1 h)
  | neg a ha => intro he h hh; exact ha he h hh
  | pow a n ha => intro he h hh; exact ha he h hh
  | exp a ha => intro he h hh; exact ha he h hh
  | log a ha => intro he h hh; exact ha he.1 h hh
  | fn f a ha => intro he h hh; exact ha he.1 h hh
  | root a q _ => intro he h hh; rw [List.mem_singleton.1 hh]; exact he
  | _ => intro he h hh; cases hh

theorem shortRad_spec {u : Expr} (h : E s u y) : T s (shortRad u) fun l t => ∀ x, t.Needs x → Order.Sums x l.2 (y x) := by
  refine T.bind (read_spec h) fun g t _ _ hg => look_spec ?_
  split_ifs
  · exact T.throw
  · exact (shortest_spec .arg [] hg).mono fun _ _ _ _ h x hx => h.sums (by simp) hx

theorem shortRoots_spec {e : Expr} (h : Near s e y) : T s (shortRoots e) fun e' t => Near t e' y := by
  obtain ⟨k, hk, h⟩ := h
  refine T.bind (T.foldlM (I := fun σ rs t => Le s t ∧ (∀ r ∈ rs, ∀ x, s.Needs x → Good r x) ∧ ∀ p ∈ σ, ∀ x, t.Needs x → Is x p.2 (eval p.1 x)) _ [] s
    ⟨Le.refl s, fun r hr x hx => roots_good e (h hx).1 r (by simpa using hr), by simp⟩ ?_) fun σ t _ _ ⟨hl, _, hσ⟩ => T.pure ⟨k, hk.mono hl.need, fun {x} hx => ?_⟩
  · rintro σ r rs t ⟨hl, hr, hσ⟩
    have hr' := fun a ha => hr a (List.mem_cons_of_mem _ ha)
    have hr := hr r List.mem_cons_self
    split
    swap
    · exact T.pure ⟨hl, hr', hσ⟩
    next u q =>
    refine T.bind (try_spec (shortRad_spec (E_arg fun x hx => (hr x (hl.needs hx)).1))) fun r u' _ _ ⟨e, h⟩ => ?_
    subst e
    split
    · next l v _ =>
      obtain ⟨h1, h2, h3⟩ := h l v rfl
      split_ifs
      · refine T.bind (T.set (Q := fun _ w => w = v) h1 (fun _ => h2) rfl) fun _ w _ _ e => T.pure ?_
        subst e
        refine ⟨hl.trans h1, hr', fun p hp x hx => ?_⟩
        rcases List.mem_cons.1 hp with rfl | hp
        · have h4 := Order.sumE_is (h3 x hx)
          have h5 := hr x ((hl.trans h1).needs hx)
          exact ⟨⟨h4.1, by rw [h4.2]; exact h5.2.1, h5.2.2⟩, by rw [eval, h4.2]; rfl⟩
        · exact hσ p hp x (h1.needs hx)
      · exact T.pure ⟨hl, hr', hσ⟩
    · exact T.pure ⟨hl, hr', hσ⟩
  · have h1 := h (hl.needs hx)
    have := replace_is (σ := σ) (fun p hp _ => hσ p hp x hx) e h1.1
    rwa [h1.2] at this

/-! ## All terms -/

/-- The terms with a log, an arctangent, no function and anything else. -/
def logsOf (at_ : ℕ → Expr) (l : List (Frac × Mono)) : List (Frac × Expr) := l.filterMap fun t => match kind at_ t with | .log u => some (t.1, u) | _ => none
def tansOf (at_ : ℕ → Expr) (l : List (Frac × Mono)) : List (Frac × Expr) := l.filterMap fun t => match kind at_ t with | .tan u => some (t.1, u) | _ => none
def othersOf (at_ : ℕ → Expr) (l : List (Frac × Mono)) : List (Frac × Mono) := l.filter fun t => match kind at_ t with | .other => true | _ => false

theorem kind_spec (t : Frac × Mono) : match kind s.atom t with
    | .log u => t.2 ≠ [] ∧ ∃ j, s.atom j = log u ∧ ∀ x, iv s x t = fv s x t.1 * Real.log (eval u x)
    | .tan u => t.2 ≠ [] ∧ isConst s.atom t.1 = true ∧ ∃ j, s.atom j = fn .arctan u ∧ ∀ x, iv s x t = fv s x t.1 * Real.arctan (eval u x)
    | .free => t.2 = []
    | .other => t.2 ≠ [] := by
  by_cases h1 : t.2 = []
  · rw [kind, ite_eq_left h1]; exact h1
  by_cases h2 : t.2 = Mono.single (t.2.length - 1)
  swap
  · rw [kind, ite_eq_right h1, ite_eq_left h2]; exact h1
  · rw [kind, ite_eq_right h1, ite_eq_right (not_not.2 h2)]
    have key : ∀ {e : Expr}, s.atom (t.2.length - 1) = e → e ≠ var → ∀ x, iv s x t = fv s x t.1 * eval e x := fun {e} he hv x => by
      have h3 : Mono.eval (s.V x) t.2 = s.V x (t.2.length - 1) := by conv_lhs => rw [h2, eval_single]
      rw [iv, h3, V_eq (lt_size (by rw [he]; exact hv)) he (Le.refl s) x]
    cases he : s.atom (t.2.length - 1) with
    | log u => exact ⟨h1, _, he, key he (by simp)⟩
    | fn f u =>
      cases f with
      | arctan =>
        dsimp only
        split_ifs with h3
        · exact ⟨h1, h3, _, he, key he (by simp)⟩
        · exact h1
      | _ => exact h1
    | _ => exact h1

theorem kinds_sum (x : ℝ) (l : List (Frac × Mono)) : isum s x l = ((logsOf s.atom l).map fun t => fv s x t.1 * Real.log (eval t.2 x)).sum +
    ((tansOf s.atom l).map fun t => fv s x t.1 * Real.arctan (eval t.2 x)).sum + isum s x (l.filter fun t => t.2 = []) + isum s x (othersOf s.atom l) := by
  induction l with
  | nil => simp [isum, logsOf, tansOf, othersOf]
  | cons t l ih =>
    have h := kind_spec (s := s) t
    rw [isum, List.map_cons, List.sum_cons, ← isum, ih]
    cases hk : kind s.atom t with
    | log u => rw [hk] at h; obtain ⟨h1, _, _, h2⟩ := h; simp [logsOf, tansOf, othersOf, hk, h1, h2]; ring
    | tan u => rw [hk] at h; obtain ⟨h1, _, _, _, h2⟩ := h; simp [logsOf, tansOf, othersOf, hk, h1, h2]; ring
    | free => rw [hk] at h; simp [logsOf, tansOf, othersOf, hk, h, isum]; ring
    | other => rw [hk] at h; simp [logsOf, tansOf, othersOf, hk, h, isum]; ring

theorem logs_split {gs : Groups} {rs : List (Expr ⊕ Rest)} {F : Frac × List (Bool × Expr) → ℝ → ℝ} (h : List.Forall₂ (fun g r => LogOk s r (F g)) gs rs) :
    ∃ Y R : ℝ → ℝ, Nears s (rs.filterMap fun r => r.elim some fun _ => none) Y ∧ Rests s (rs.filterMap fun r => r.elim (fun _ => none) some) R ∧
      ∀ x, s.Needs x → (gs.map fun g => F g x).sum = Y x + R x := by
  induction h with
  | nil => exact ⟨_, fun _ => 0, Nears.nil, ⟨[], .nil, by simp⟩, by simp⟩
  | cons h _ ih =>
    next g r gs rs _ =>
    obtain ⟨Y, R, h1, ⟨ys, h2, h3⟩, h4⟩ := ih
    cases r with
    | inl e => exact ⟨_, R, Nears.cons h h1, ⟨ys, h2, h3⟩, fun x hx => by rw [List.map_cons, List.sum_cons, h4 x hx, add_assoc]⟩
    | inr r => exact ⟨Y, fun x => F g x + R x, h1, ⟨F g :: ys, .cons h h2, fun x hx => by dsimp only; rw [h3 x hx]; simp⟩,
        fun x hx => by dsimp only; rw [List.map_cons, List.sum_cons, h4 x hx]; ring⟩

/-- **The whole sum**: up to a constant around every point, the result has the value of the terms. -/
theorem assemble_spec {l : List (Frac × Mono)} (h : ∀ gh ∈ l, It s gh) : T s (assemble l) fun e t => Near t e fun x => isum s x l := by
  refine T.bind (mergeRoots_spec 6 h) fun l1 t1 h01 _ e1 => T.bind (mergeLogs_spec e1.1) fun l2 t2 h12 _ e2 => T.bind (together_spec e2.1) fun r t h2 ok ⟨hr, J, hJ, eJ⟩ => ?_
  obtain ⟨l3, joint⟩ := r
  dsimp only at hr hJ eJ
  have h0t := (h01.trans h12).trans h2
  have total : ∀ x, t.Needs x → isum s x l = isum t x l3 + J x := fun x hx => by
    rw [← e1.2 x ((h12.trans h2).needs hx), ← e2.2 x (h2.needs hx)]; exact eJ x hx
  refine look_spec ?_
  have hk := fun t' => kind_spec (s := t) t'
  -- logs
  have hlogs : ∀ g ∈ logsOf t.atom l3, (∃ γ, Fr t g.1 γ) ∧ LogArg t g.2 := fun g hg => by
    obtain ⟨gh, h1, h2⟩ := List.mem_filterMap.1 hg
    have h3 := hk gh
    split at h2 <;> cases h2
    next u e => 
    rw [e] at h3
    obtain ⟨_, j, hj, _⟩ := h3
    exact ⟨⟨_, (hr gh h1).1⟩, fun x hx => log_arg ok hj hx⟩
  have htans : ∀ g ∈ tansOf t.atom l3, (∃ γ, Fr t g.1 γ ∧ ∃ κ, ∀ x, t.Needs x → γ x = κ) ∧ TanArg t g.2 := fun g hg => by
    obtain ⟨gh, h1, h2⟩ := List.mem_filterMap.1 hg
    have h3 := hk gh
    split at h2 <;> cases h2
    next u e => 
    rw [e] at h3
    obtain ⟨_, hc, j, hj, _⟩ := h3
    exact ⟨⟨_, (hr gh h1).1, isConst_spec (hr gh h1).1 hc⟩, fun x hx => hj ▸ ok.good hx j⟩
  obtain ⟨a1, v1⟩ := Groups.of_spec (P := fun g => ∃ γ, Fr t g γ) (Q := LogArg t) t hlogs
  obtain ⟨a2, v2⟩ := Groups.of_spec (P := fun g => ∃ γ, Fr t g γ ∧ ∃ κ, ∀ x, t.Needs x → γ x = κ) (Q := TanArg t) t htans
  refine T.bind (T.mapM (P := fun g r u => LogOk u r fun x => fv t x g.1 * gsum (fun u => Real.log (eval u x)) g.2) (fun g r u v hl h => by
    cases r with
    | inl e => exact Near.mono h hl
    | inr r => exact RestOk.mono h hl) (Groups.of (logsOf t.atom l3)) t fun g hg u hu => ?_) fun logs t3 l3' _ hlg => ?_
  · obtain ⟨⟨γ, h1⟩, h2⟩ := a1 g hg
    exact logGroup_spec (h1.self.mono hu) fun u hu' => (h2 u hu').mono hu
  refine T.bind (T.mapM (P := fun g e u => Near u e fun x => fv t x g.1 * gsum (fun u => Real.arctan (eval u x)) g.2) (by intro _ _ _ _ hl h; exact h.mono hl)
    (Groups.of (tansOf t.atom l3)) t3 fun g hg u hu => ?_) fun tans t4 l4' _ htn => ?_
  · obtain ⟨⟨γ, h1, κ, hκ⟩, h2⟩ := a2 g hg
    exact tanGroup_spec (h1.self.mono (l3'.trans hu)) (κ := κ) (fun x hx => (h1.val ((l3'.trans hu).needs hx)).trans (hκ x ((l3'.trans hu).needs hx)))
      fun u hu' x hx => h2 u hu' x ((l3'.trans hu).needs hx)
  have l04 := l3'.trans l4'
  refine T.bind (Q := fun g u => Fr u g fun x => isum t x (l3.filter fun t => t.2 = [])) ?_ fun g0 t5 l5 _ hg0 => ?_
  · refine (T.foldlM (I := fun g l u => Le t u ∧ (∀ gh ∈ l, Fr t gh.1 (fun x => fv t x gh.1) ∧ gh.2 = []) ∧ ∃ y : ℝ → ℝ, Fr u g y ∧
      ∀ x, y x + isum t x l = isum t x (l3.filter fun t => t.2 = [])) _ fzero t4 ⟨l04, fun gh hg => ?_, _, Fr.zero, fun x => zero_add _⟩ ?_).mono
        fun g u _ _ ⟨_, _, y, h1, h2⟩ => h1.congr fun x _ => by simpa [isum] using h2 x
    · obtain ⟨h1, h2⟩ := List.mem_filter.1 hg
      exact ⟨(hr gh h1).1, by simpa using h2⟩
    · rintro g gh l u ⟨hl, h1, y, hy, he⟩
      obtain ⟨h2, h3⟩ := h1 gh List.mem_cons_self
      refine (fadd_spec hy (h2.mono hl)).mono fun g v l' _ hg => ⟨hl.trans l', fun gh hg => h1 gh (List.mem_cons_of_mem _ hg), _, hg, fun x => ?_⟩
      rw [← he x, isum, isum, List.map_cons, List.sum_cons, iv, h3]; simp [Mono.eval]; ring
  obtain ⟨Y, R, hY, hR, hYR⟩ := logs_split hlg
  refine T.bind (restOf_spec ((hR.mono (l4'.trans l5)).reverse) hg0) fun b t6 l6 _ hb => ?_
  have l06 := (l04.trans l5).trans l6
  refine T.bind (T.mapM (P := fun gh e u => Near u e fun x => iv t x gh) (fun _ _ _ _ hl h => h.mono hl) (othersOf t.atom l3) t6 fun gh hg u hu => ?_) fun others t7 l7 _ ho => ?_
  · have h1 := hr gh (List.mem_of_mem_filter hg)
    exact (otherE_spec (h1.mono (l06.trans hu))).mono fun e v l8 _ he => he.congr fun x hx => h1.iv (l06.trans hu) (l8.needs hx)
  have l07 := l06.trans l7
  have l37 := ((l4'.trans l5).trans l6).trans l7
  have hT := (Nears.of_forall₂ htn).mono ((l5.trans l6).trans l7)
  have hO := Nears.of_forall₂ ho
  refine shortRoots_spec ?_
  refine ((hO.reverse.append (Nears.cons (hb.mono l7) ((hT.reverse.append (hY.mono l37).reverse).append (hJ.mono l07)))).all).congr fun x hx => ?_
  have h1 := hYR x (l37.needs hx)
  have h2 := v1 x fun u => Real.log (eval u x)
  have h3 := v2 x fun u => Real.arctan (eval u x)
  rw [Groups.val] at h2 h3
  rw [total x (l07.needs hx), kinds_sum x l3, ← h2, ← h3, h1, ← isum]; ring

end AntiderivCheck.RealForm.Short
