import AntiderivCheck.RealForm.SumValue
import AntiderivCheck.RealForm.Stage

/-!
# Writing an answer keeps its value

`assemble_spec`: from the real part `f` of an antiderivative as a fraction over the table of functions, the stage makes an expression with the value of `f`
up to a constant around every point where the assumptions of the run hold. So no step between the two can make a right answer wrong; the
derivative check of the stage is needed only for the real part itself.
-/

namespace AntiderivCheck.RealForm

open Expr St Short Filter Topology

set_option linter.unusedSectionVars false
variable [ParVal]

variable {s t : St} {f g : Frac} {y z : ℝ → ℝ}

/-! ## Lowest terms -/

/-- Some value. -/
def HasV (s : St) (f : Frac) : Prop := ∃ y, Fr s f y

theorem HasV.mono (h : HasV s f) (hl : Le s t) : HasV t f := have ⟨y, h⟩ := h; ⟨y, h.mono hl⟩

theorem mqF_spec (a : MQ) : T s (mqF a) fun f t => HasV t f := by
  refine (T.foldlM (I := fun f _ t => HasV t f) a fzero s ⟨_, Fr.zero⟩ fun f c l t ⟨y, h⟩ => ?_).mono fun _ _ _ _ h => h
  split_ifs with h0
  · exact T.throw
  · exact T.bind (sqrtRat_spec (by exact_mod_cast Nat.pos_of_ne_zero h0)) fun r u hl _ hr => (fadd_spec (h.mono hl) (hr.smul _)).mono fun _ _ _ _ h => ⟨_, h⟩

theorem upF_spec {i : ℕ} (hi : i < s.atoms.size) (p : UP) : T s (upF i p) fun f t => HasV t f := by
  refine (T.foldlM (I := fun f _ t => Le s t ∧ HasV t f) p.reverse fzero s ⟨Le.refl s, _, Fr.zero⟩ fun f c l t ⟨h0, y, h⟩ => ?_).mono fun _ _ _ _ h => h.2
  exact T.bind (fmul_spec h ((Fr.atom hi).mono h0)) fun g u hu _ hg => T.bind (mqF_spec c) fun q v hv _ ⟨_, hq⟩ =>
    (fadd_spec (hg.mono hv) hq).mono fun _ _ hw _ h => ⟨((h0.trans hu).trans hv).trans hw, _, h⟩

/-- A product of entries of the table. -/
theorem Mo.of_length {m : Mono} (h : m.length ≤ s.atoms.size) : Mo s m := fun t x hl _ => by
  rw [eval_zipIdx, eval_zipIdx, prodAt, prodAt]
  refine congrArg _ (List.map_congr_left fun nk hk => ?_)
  have := List.snd_lt_of_mem_zipIdx hk
  rw [V_eq (by omega) rfl hl, V_eq (s := s) (t := s) (by omega) rfl (Le.refl s)]

theorem lowF_spec (h : Fr s f y) : T s (lowF f) fun g t => HasV t g := by
  refine get_spec ?_
  dsimp only
  split
  · exact T.pure ⟨y, h⟩
  next i _ =>
  split_ifs with hi
  · exact T.throw
  simp only [Array.length_toList, not_or, not_le, not_lt] at hi
  split
  swap
  · exact T.pure ⟨y, h⟩
  split_ifs
  · exact T.pure ⟨y, h⟩
  have hm : Fr s ([(1, PP.monoContent f.1)], PP.one) fun x => Mono.eval (s.V x) (PP.monoContent f.1) := fun t x hl hx => by
    rw [PP.eval_one]; simp [Mo.of_length hi.2 t x hl hx]
  refine T.bind (mkF_spec hm) fun a t l1 _ ha => ?_
  have hs := l1.atoms.length_le
  simp only [Array.length_toList] at hs
  refine T.bind (upF_spec (hi.1.trans_le hs) _) fun b u l2 _ ⟨_, hb⟩ => T.bind (upF_spec ((hi.1.trans_le hs).trans_le (by simpa using l2.atoms.length_le)) _)
    fun c v l3 _ ⟨_, hc⟩ => T.bind (fdiv_spec (hb.mono l3) hc) fun d w l4 _ ⟨hd, _⟩ => (fmul_spec (ha.mono ((l2.trans l3).trans l4)) hd).mono fun _ _ _ _ h => ⟨_, h⟩

theorem lowest_spec (h : Fr s f y) : T s (lowest f) fun g t => Fr t g y := by
  refine T.bind (try_spec (Q := fun g t => Fr t g y) (T.bind (lowF_spec h) fun g t hl _ ⟨z, hz⟩ => T.bind (fsub_spec (h.mono hl) hz) fun d u hu _ hd => ?_)) fun r t _ _ ⟨e, hr⟩ => ?_
  · split_ifs with h0
    · exact T.pure ((hz.mono hu).congr fun x hx => (sub_eq_zero.1 (hd.num_zero h0 hx)).symm)
    · exact T.throw
  · subst e
    split
    · next g u _ =>
      obtain ⟨h1, h2, h3⟩ := hr g u rfl
      exact T.bind (T.set (Q := fun _ v => v = u) h1 (fun _ => h2) rfl) fun _ v _ _ e => T.pure (e ▸ h3)
    · exact T.pure h

/-! ## The terms -/

theorem monoPart_eval (v : ℕ → ℝ) (p : ℕ → Bool) (m : Mono) : Mono.eval v (monoPart p m) * Mono.eval v (monoPart (!p ·) m) = Mono.eval v m := by
  have key : ∀ (m : Mono) (v : ℕ → ℝ) (k : ℕ), Mono.eval v ((m.zipIdx k).map fun ei => if p ei.2 then ei.1 else 0) *
      Mono.eval v ((m.zipIdx k).map fun ei => if !p ei.2 then ei.1 else 0) = Mono.eval v m := by
    intro m
    induction m with
    | nil => intro v k; simp [Mono.eval]
    | cons n m ih =>
      intro v k
      simp only [List.zipIdx_cons, List.map_cons, Mono.eval]
      rw [← ih (fun i => v (i + 1)) (k + 1)]
      cases p k <;> simp <;> ring
  rw [monoPart, monoPart, Mono.eval_trim, Mono.eval_trim]; exact key m v 0

theorem monoPart_length (p : ℕ → Bool) (m : Mono) : (monoPart p m).length ≤ m.length := by
  have key : ∀ m : Mono, (Mono.trim m).length ≤ m.length := fun m => by
    induction m with
    | nil => simp [Mono.trim]
    | cons k m ih => unfold Mono.trim; dsimp only; split_ifs <;> simp [ih]
  exact (key _).trans (by simp)

theorem dropConst_spec {h : Mono} (hg : Fr s g y) : Fr s (dropConst s.atom h g) (fun x => fv s x (dropConst s.atom h g)) ∧
    ∃ κ, ∀ x, s.Needs x → y x * Mono.eval (s.V x) h = iv s x (dropConst s.atom h g, h) + κ := by
  unfold dropConst
  dsimp only
  split_ifs with hc
  swap
  · exact ⟨hg.self, 0, fun x hx => by rw [iv, hg.val hx, add_zero]⟩
  obtain ⟨h1, hc⟩ := hc
  -- a constant product: its atoms are in the table and have no `x`
  have key : ∀ m : Mono, isConst s.atom (Frac.ofPoly [(1, m)]) = true → ∀ t x, Le s t → Mono.eval (t.V x) m = Mono.eval (s.V 0) m := fun m hm t x hl => by
    have h2 : ∀ i ∈ PP.vars [((1 : ℚ), m)], (s.atom i).hasVar = false := by
      simp only [isConst, Frac.ofPoly, List.all_append, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at hm; exact hm.1
    have := eval_congr_vars (p := [((1 : ℚ), m)]) (v := t.V x) (w := s.V 0) fun i hi => by
      have h3 := h2 i hi
      have h4 : i < s.atoms.size := lt_size fun e => by rw [e] at h3; cases h3
      rw [V_eq h4 rfl hl, V_eq h4 rfl (Le.refl s)]; exact (eval_const_expr h3 x 0).1
    simpa using this
  -- the denominator
  have hden : ∀ t x, Le s t → Poly.eval (t.V x) g.2 = Poly.eval (s.V 0) g.2 := fun t x hl => eval_congr_vars fun i hi => by
    have h2 : ∀ i ∈ PP.vars g.2, (s.atom i).hasVar = false := by
      simp only [isConst, Frac.ofPoly, List.all_append, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at h1; exact h1.1
    have h3 := h2 i hi
    have h4 : i < s.atoms.size := lt_size fun e => by rw [e] at h3; cases h3
    rw [V_eq h4 rfl hl, V_eq h4 rfl (Le.refl s)]; exact (eval_const_expr h3 x 0).1
  -- the terms that are left out
  have split : ∀ (p : Poly) t x, Le s t → Poly.eval (t.V x) p = Poly.eval (t.V x) (p.filter fun t => !isConst s.atom (Frac.ofPoly [(1, t.2)])) +
      Poly.eval (s.V 0) (p.filter fun t => isConst s.atom (Frac.ofPoly [(1, t.2)])) := fun p t x hl => by
    induction p with
    | nil => simp
    | cons a p ih =>
      rw [Poly.eval_cons, ih]
      cases ha : isConst s.atom (Frac.ofPoly [(1, a.2)])
      · simp [ha, add_assoc]
      · simp [ha, key a.2 ha t x hl]; ring
  have hv : ∀ t x, Le s t → t.Needs x → Poly.eval (s.V 0) g.2 ≠ 0 ∧ y x = Poly.eval (t.V x) g.1 / Poly.eval (s.V 0) g.2 := fun t x hl hx => by
    have := hg t x hl hx; rw [hden t x hl] at this; exact ⟨this.1, this.2.symm⟩
  refine ⟨Fr.self (y := fun x => y x - Poly.eval (s.V 0) (g.1.filter fun t => isConst s.atom (Frac.ofPoly [(1, t.2)])) / Poly.eval (s.V 0) g.2) fun t x hl hx =>
      ⟨by rw [hden t x hl]; exact (hv t x hl hx).1, ?_⟩,
    Poly.eval (s.V 0) (g.1.filter fun t => isConst s.atom (Frac.ofPoly [(1, t.2)])) / Poly.eval (s.V 0) g.2 * Mono.eval (s.V 0) h, fun x hx => ?_⟩
  · dsimp only
    rw [hden t x hl, (hv t x hl hx).2, split g.1 t x hl]; ring
  · rw [iv, fv, hden s x (Le.refl s), (hv s x (Le.refl s) hx).2, split g.1 s x (Le.refl s), key h hc s x (Le.refl s)]; ring

/-- A sum over all keys. -/
theorem sum_keys {α β : Type} [DecidableEq α] (F : β → ℝ) (key : β → α) (l : List β) : ∀ L : List α, L.Nodup →
    (L.map fun h => ((l.filter fun b => key b = h).map F).sum).sum = ((l.filter fun b => key b ∈ L).map F).sum
  | [], _ => by simp
  | h :: L, hn => by
    rw [List.map_cons, List.sum_cons, sum_keys F key l L (List.nodup_cons.1 hn).2]
    clear sum_keys
    induction l with
    | nil => simp
    | cons b l ih =>
      have h1 := (List.nodup_cons.1 hn).1
      simp only [List.mem_cons, Bool.decide_or] at ih ⊢
      by_cases h2 : key b = h
      · subst h2; simp [h1]; linarith
      · by_cases h3 : key b ∈ L <;> simp [h2, h3] <;> linarith

theorem partsBy_spec (q : ℕ → Bool) (h : Fr s f y) (h1 : inTable s f.1 = true) (h2 : inTable s f.2 = true) : T s (partsBy q f) fun l t => (∀ gh ∈ l, It t gh) ∧ ∃ κ, ∀ x, t.Needs x → isum t x l = y x + κ := by
  unfold partsBy
  dsimp only
  set l := f.1.map fun t => (monoPart q t.2, t.1, monoPart (!q ·) t.2) with hl
  let F : Mono × ℚ × Mono → ℝ → ℝ := fun t x => t.2.1 * Mono.eval (s.V x) t.2.2
  have hlen : ∀ t ∈ l, t.1.length ≤ s.atoms.size ∧ t.2.2.length ≤ s.atoms.size := fun t ht => by
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 ht
    have := inTable_iff.1 h1 a ha
    exact ⟨(monoPart_length _ _).trans this, (monoPart_length (!q ·) _).trans this⟩
  -- the terms with one product
  let P : Mono → Poly := fun h => PP.nz (l.filterMap fun t => if t.1 = h then some t.2 else none)
  have hP : ∀ h, Fr s (P h, f.2) fun x => ((l.filter fun t => t.1 = h).map fun t => F t x).sum / Poly.eval (s.V x) f.2 := fun h' t x hu hx => by
    refine ⟨(h t x hu hx).1, ?_⟩
    dsimp only
    rw [inTable_eval h2 hu x, PP.eval_nz]
    congr 1
    clear_value l
    clear hl
    induction l with
    | nil => simp
    | cons a l ih =>
      have := ih fun t ht => hlen t (List.mem_cons_of_mem _ ht)
      by_cases e : a.1 = h'
      · simp [e, this, F, Mo.of_length (hlen a List.mem_cons_self).2 t x hu hx]
      · simp [e, this]
  have total : ∀ x, s.Needs x → (((l.map (·.1)).dedup).map fun h => ((l.filter fun t => t.1 = h).map fun t => F t x).sum / Poly.eval (s.V x) f.2 * Mono.eval (s.V x) h).sum = y x := fun x hx => by
    have h3 := sum_keys (fun t => F t x * Mono.eval (s.V x) t.1 / Poly.eval (s.V x) f.2) (·.1) l _ (List.nodup_dedup (l.map (·.1)))
    rw [List.filter_eq_self.2 (fun t ht => by simpa using ⟨_, _, ht⟩)] at h3
    rw [← (h s x (Le.refl s) hx).2]
    trans (l.map fun t => F t x * Mono.eval (s.V x) t.1 / Poly.eval (s.V x) f.2).sum
    · rw [← h3]
      refine congrArg _ (List.map_congr_left fun k _ => ?_)
      generalize hk : l.filter (fun t => t.1 = k) = lk
      have : ∀ t ∈ lk, t.1 = k := fun t ht => by rw [← hk] at ht; simpa using (List.mem_filter.1 ht).2
      clear hk
      induction lk with
      | nil => simp
      | cons a lk ih =>
        rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, ← ih fun t ht => this t (List.mem_cons_of_mem _ ht), this a List.mem_cons_self]; ring
    · rw [hl, List.map_map]
      generalize f.1 = p
      induction p with
      | nil => simp
      | cons a p ih =>
        rw [List.map_cons, List.sum_cons, ih, Poly.eval_cons, ← monoPart_eval (s.V x) q a.2]; simp only [F, Function.comp]; ring
  refine (T.foldlM (I := fun out hs t => Le s t ∧ (∀ gh ∈ out, It t gh) ∧ (∀ h ∈ hs, Mo s h) ∧ ∃ κ, ∀ x, t.Needs x →
    isum t x out + (hs.map fun h => ((l.filter fun t => t.1 = h).map fun t => F t x).sum / Poly.eval (s.V x) f.2 * Mono.eval (s.V x) h).sum = y x + κ) _ [] s
      ⟨Le.refl s, by simp, fun h' hh => ?_, 0, fun x hx => by rw [total x hx]; simp [isum]⟩ ?_).mono fun out t _ _ ⟨_, h1, _, κ, h2⟩ => ⟨h1, κ, fun x hx => by simpa using h2 x hx⟩
  · obtain ⟨t, ht, rfl⟩ := List.mem_map.1 (List.mem_dedup.1 hh)
    exact Mo.of_length (hlen t ht).1
  rintro out h' hs t ⟨h0, hi, hm, κ, hκ⟩
  have hm' := fun k hk => hm k (List.mem_cons_of_mem _ hk)
  have hm := hm h' List.mem_cons_self
  refine T.bind (mkF_spec ((hP h').mono h0)) fun g u l1 _ hg => T.bind (lowest_spec hg) fun g v l2 _ hg => look_spec ?_
  have h0v := h0.trans (l1.trans l2)
  obtain ⟨h3, c, hc⟩ := dropConst_spec (h := h') hg
  have hit : It v (dropConst v.atom h' g, h') := ⟨h3, hm.mono h0v⟩
  have hnew : ∀ x, v.Needs x → isum v x out + iv v x (dropConst v.atom h' g, h') + (hs.map fun h => ((l.filter fun t => t.1 = h).map fun t => F t x).sum /
      Poly.eval (s.V x) f.2 * Mono.eval (s.V x) h).sum = y x + (κ - c) := fun x hx => by
    have h4 := hκ x ((l1.trans l2).needs hx)
    have h5 := hc x hx
    rw [List.map_cons, List.sum_cons] at h4
    rw [hm v x h0v hx] at h5
    rw [isum_mono hi (l1.trans l2) hx]; linarith
  have hout : ∀ gh ∈ out, It v gh := fun gh hg => (hi gh hg).mono (l1.trans l2)
  split_ifs with hz
  · refine T.pure ⟨h0v, hout, hm', κ - c, fun x hx => ?_⟩
    have := hnew x hx
    rwa [iv, fv, hz, Poly.eval_nil, zero_div, zero_mul, add_zero] at this
  · refine T.pure ⟨h0v, fun gh hg => ?_, hm', κ - c, fun x hx => ?_⟩
    · rcases List.mem_append.1 hg with hg | hg
      · exact hout gh hg
      · rw [List.mem_singleton.1 hg]; exact hit
    · rw [isum_append]; simpa [isum] using hnew x hx

theorem parts_spec (h : Fr s f y) : T s (parts f) fun l t => (∀ gh ∈ l, It t gh) ∧ ∃ κ, ∀ x, t.Needs x → isum t x l = y x + κ := by
  refine get_spec (tooLong_spec' fun hin => ?_)
  simp only [Bool.not_eq_true', Bool.and_eq_false_iff, not_or, Bool.not_eq_false] at hin
  exact partsBy_spec _ h hin.1 hin.2

theorem is_fracF {at_ : ℕ → Expr} {x : ℝ} (h : ∀ i, Good (at_ i) x) (h0 : Poly.eval (vals at_ x) f.2 ≠ 0) :
    Is x (fracF at_ f) (Poly.eval (vals at_ x) f.1 / Poly.eval (vals at_ x) f.2) := by
  unfold fracF
  dsimp only
  generalize PP.content f.1 * (if (f.1.head?.map (·.1)).getD 1 < 0 then -1 else 1) = c
  generalize PP.monoContent f.1 = m
  have key : Is x (if c = 0 then polyE at_ f.1 else match PP.div? (PP.smul (1 / c) f.1) [(1, m)] with
    | some n => smulE (termE at_ (c, m)) (polyE at_ n)
    | none => polyE at_ f.1) (Poly.eval (vals at_ x) f.1) := by
    split_ifs with hc
    · exact is_polyE h _
    split
    · next n hn =>
      have h1 := PP.eval_div? hn (vals at_ x)
      have := (is_termE h (c, m)).smulE (is_polyE h n)
      convert this using 1
      rw [PP.eval_smul] at h1
      have hc : (c : ℝ) ≠ 0 := Rat.cast_ne_zero.2 hc
      push_cast at h1
      simp at h1
      field_simp at h1
      rw [h1]; ring
    · exact is_polyE h _
  by_cases h1 : f.2 = PP.one
  · rw [ite_eq_left h1, h1, PP.eval_one, div_one]; exact key
  · rw [ite_eq_right h1]; exact key.div (is_polyE h _) h0

theorem write_spec {l : List (Frac × Mono)} (h : ∀ gh ∈ l, It s gh) : T s (write l) fun e t => Near t e fun x => isum s x l := by
  refine get_spec ?_
  split_ifs
  · exact Short.assemble_spec h
  · refine T.ok fun ok => look_spec (T.pure (E.near fun {x} hx => ?_))
    have key : ∀ (l : List (Frac × Mono)), (∀ gh ∈ l, It s gh) → ∀ {e : Expr} {r : ℝ}, Is x e r → Is x (l.foldl (fun e t => sadd e
        (if t.2 = [] then fracF s.atom t.1 else smulE (fracF s.atom t.1) (termE s.atom (1, t.2)))) e) (r + isum s x l) := fun l => by
      induction l with
      | nil => intro _ e r he; simpa [isum] using he
      | cons a l ih =>
        intro h e r he
        have h1 := is_fracF (ok.good hx) ((h a List.mem_cons_self).1 s x (Le.refl s) hx).1
        have h2 : Is x (if a.2 = [] then fracF s.atom a.1 else smulE (fracF s.atom a.1) (termE s.atom (1, a.2))) (iv s x a) := by
          split_ifs with h3
          · rw [iv, h3, Mono.eval, mul_one]; exact h1
          · have := h1.smulE (is_termE (ok.good hx) (1, a.2))
            rwa [Rat.cast_one, one_mul] at this
        have := ih (fun gh hg => h gh (List.mem_cons_of_mem _ hg)) (he.sadd h2)
        rwa [add_assoc] at this
    have := key l h (Is.const x 0)
    rwa [Rat.cast_zero, zero_add] at this

theorem coFnsIf_spec (b : Bool) (h : Fr s f y) : T s (coFnsIf b f) fun f t => Fr t f y := by
  unfold coFnsIf
  split_ifs
  · exact coFns_spec h
  · exact T.pure h

/-- **Writing an answer** keeps its value, up to a constant around every point. -/
theorem assemble_spec (h : Fr s f y) : T s (assemble f) fun e t => Near t e y := by
  refine T.bind (orient_spec h) fun f t _ _ h => get_spec (T.bind (coFnsIf_spec _ h) fun f t _ _ h => T.bind (parts_spec h) fun l t _ ok ⟨hl, κ, hκ⟩ => ?_)
  refine (write_spec hl).mono fun e u hu _ ⟨k, h1, h2⟩ => ⟨_, h1.add (LC.const κ), fun {x} hx => ?_⟩
  have := h2 hx
  dsimp only at this ⊢
  rwa [hκ x (hu.needs hx), add_assoc, add_comm κ] at this

/-- Hence the answer has every derivative that `y` has. -/
theorem Near.hasDerivAt {e : Expr} (ok : Ok s) (h : Near s e y) {x d : ℝ} (hx : s.Needs x) (hy : HasDerivAt y d x) : HasDerivAt (eval e) d x := by
  obtain ⟨k, h1, h2⟩ := h
  refine (hy.add_const (k x)).congr_of_eventuallyEq ?_
  filter_upwards [ok.near hx, h1 x hx] with z hz hk
  have := (h2 hz).2
  dsimp only at this
  rw [this, hk]

end AntiderivCheck.RealForm
