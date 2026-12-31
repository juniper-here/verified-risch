import AntiderivCheck.RealForm.Value

/-!
# Steps on the table of atoms

Every operation of the stage reads and extends a table of atoms. A run also collects what it assumes (`Need`): that the atoms are defined and that
the polynomials by which it divides are not zero. The theorems say: at every real point where the assumptions hold, the result has the value that the
operation is meant to have. Nothing is said about the assumptions, except that they can be tested at a point.
-/

namespace AntiderivCheck.RealForm

open Expr Topology

set_option linter.unusedSectionVars false
variable [ParVal]

namespace Need

/-- The assumption holds at `x`. -/
def Holds (x : ℝ) : Need → Prop
  | good e => Good e x
  | ne A p => Poly.eval (vals (fun i => A.getD i var) x) p ≠ 0
  | pos e => Good e x ∧ 0 < eval e x

end Need

namespace St

/-- The assumptions hold at `x`. -/
def Needs (s : St) (x : ℝ) : Prop := ∀ n ∈ s.need, n.Holds x

def atom (s : St) (i : ℕ) : Expr := s.atoms.getD i var

/-- The values of the atoms. -/
noncomputable def V (s : St) (x : ℝ) : ℕ → ℝ := vals s.atom x

/-- `t` has the entries and assumptions of `s`. -/
structure Le (s t : St) : Prop where
  atoms : s.atoms.toList <+: t.atoms.toList
  rels : s.rels.toList <+: t.rels.toList
  need : s.need ⊆ t.need

theorem Le.refl (s : St) : Le s s := ⟨List.prefix_rfl, List.prefix_rfl, fun _ => id⟩
theorem Le.trans {s t u : St} (h : Le s t) (k : Le t u) : Le s u :=
  ⟨h.1.trans k.1, h.2.trans k.2, fun _ ha => k.3 (h.3 ha)⟩
theorem Le.needs {s t : St} (h : Le s t) {x : ℝ} (hx : t.Needs x) : s.Needs x := fun n hn => hx n (h.3 hn)

theorem getD_prefix {α : Type} {a b : Array α} (h : a.toList <+: b.toList) {i : ℕ} (hi : i < a.size) (d : α) : b.getD i d = a.getD i d := by
  obtain ⟨l, h⟩ := h
  have : b[i]? = a[i]? := by
    rw [← Array.getElem?_toList, ← Array.getElem?_toList, ← h, List.getElem?_append_left (by simpa using hi)]
  rw [Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?, this]

theorem Le.atom {s t : St} (h : Le s t) {i : ℕ} (hi : i < s.atoms.size) : t.atom i = s.atom i := getD_prefix h.1 hi _

/-- In every extension, the relations hold where the assumptions do. -/
structure Ok (s : St) : Prop where
  size : s.atoms.size = s.rels.size
  good : ∀ {x : ℝ}, s.Needs x → ∀ i, Good (s.atom i) x
  /-- The assumptions hold around a point where they hold. -/
  near : ∀ {x : ℝ}, s.Needs x → ∀ᶠ z in 𝓝 x, s.Needs z
  rel : ∀ {t : St}, Le s t → ∀ {x : ℝ}, t.Needs x → ∀ {i q : ℕ} {n d : Poly}, s.rels.getD i none = some (q, n, d) → RelOK (t.V x) (i, q, n, d)

/-- More assumptions. -/
theorem Ok.more {s t : St} (h : Ok s) (ha : t.atoms = s.atoms) (hr : t.rels = s.rels) (hn : s.need ⊆ t.need)
    (hc : ∀ {x : ℝ}, t.Needs x → ∀ᶠ z in 𝓝 x, t.Needs z) : Le s t ∧ Ok t := by
  have hl : Le s t := ⟨by rw [ha], by rw [hr], hn⟩
  refine ⟨hl, by rw [ha, hr]; exact h.size, fun hx i => ?_, hc, fun ht _ hx => ?_⟩
  · have := h.good (hl.needs hx) i
    rwa [atom, ← ha] at this
  · rw [hr]; exact fun hi => h.rel (hl.trans ht) hx hi

theorem Needs.cons {s : St} {n : Need} {x : ℝ} : St.Needs { s with need := n :: s.need } x ↔ n.Holds x ∧ s.Needs x := by simp [St.Needs]

theorem continuousAt_eval {e : Expr} {x : ℝ} (h : Good e x) : ContinuousAt (eval e) x := (hasDerivAt_D e x h).continuousAt

theorem continuousAt_poly {v : ℝ → ℕ → ℝ} {x : ℝ} (h : ∀ i, ContinuousAt (fun z => v z i) x) (p : Poly) :
    ContinuousAt (fun z => Poly.eval (v z) p) x := by
  have key : ∀ (m : Mono) (v : ℝ → ℕ → ℝ), (∀ i, ContinuousAt (fun z => v z i) x) → ContinuousAt (fun z => Mono.eval (v z) m) x := by
    intro m
    induction m with
    | nil => intro v _; exact continuousAt_const
    | cons k m ih => intro v h; exact ((h 0).pow k).mul (ih (fun z i => v z (i + 1)) fun i => h (i + 1))
  induction p with
  | nil => exact continuousAt_const
  | cons t p ih =>
    simp only [Poly.eval_cons]
    exact (continuousAt_const.mul (key t.2 v h)).add ih

end St

open St

/-! ## What a run does -/

/-- A run of `m` from `s` extends the table, and `Q` holds of its result. -/
def T {α : Type} (s : St) (m : M α) (Q : α → St → Prop) : Prop :=
  ∀ a t, m s = .ok (a, t) → Ok s → Le s t ∧ Ok t ∧ Q a t

namespace T
variable {α β : Type} {s : St}

theorem pure {a : α} {Q : α → St → Prop} (h : Q a s) : T s (Pure.pure a) Q := by
  intro b t e ok; cases e; exact ⟨Le.refl s, ok, h⟩

theorem throw {e : String} {Q : α → St → Prop} : T s (MonadExcept.throw e) Q := by intro b t h; cases h

theorem bind {m : M α} {f : α → M β} {Q : α → St → Prop} {R : β → St → Prop} (h : T s m Q)
    (k : ∀ a t, Le s t → Ok t → Q a t → T t (f a) R) : T s (m >>= f) R := by
  intro b u e ok
  change (m s >>= fun p => f p.1 p.2) = _ at e
  cases hm : m s with
  | error _ => rw [hm] at e; cases e
  | ok p =>
    rw [hm] at e
    obtain ⟨h1, h2, h3⟩ := h p.1 p.2 hm ok
    obtain ⟨h4, h5, h6⟩ := k _ _ h1 h2 h3 b u e h2
    exact ⟨h1.trans h4, h5, h6⟩

theorem mono {m : M α} {Q R : α → St → Prop} (h : T s m Q) (k : ∀ a t, Le s t → Ok t → Q a t → R a t) : T s m R :=
  fun a t e ok => have ⟨h1, h2, h3⟩ := h a t e ok; ⟨h1, h2, k a t h1 h2 h3⟩

theorem map {m : M α} {f : α → β} {Q : β → St → Prop} (h : T s m fun a t => Q (f a) t) : T s (f <$> m) Q := by
  rw [map_eq_pure_bind]; exact bind h fun a t _ _ h => pure h

theorem get {Q : St → St → Prop} (h : Q s s) : T s (MonadState.get : M St) Q := by
  intro b t e ok; cases e; exact ⟨Le.refl s, ok, h⟩

theorem set {t : St} {Q : PUnit → St → Prop} (h : Le s t) (k : Ok s → Ok t) (q : Q ⟨⟩ t) : T s (MonadStateOf.set t : M PUnit) Q := by
  intro b u e ok; cases e; exact ⟨h, k ok, q⟩

/-- The hypothesis on the state at the start. -/
theorem ok {m : M α} {Q : α → St → Prop} (h : Ok s → T s m Q) : T s m Q := fun a t e ok => h ok a t e ok

theorem foldlM {f : β → α → M β} {I : β → List α → St → Prop} :
    ∀ (l : List α) (b : β) (s : St), I b l s → (∀ b a l s, I b (a :: l) s → T s (f b a) fun b t => I b l t) →
      T s (l.foldlM f b) fun b t => I b [] t
  | [], b, s, h, _ => by rw [List.foldlM_nil]; exact pure h
  | a :: l, b, s, h, k => by
    rw [List.foldlM_cons]
    exact bind (k b a l s h) fun b t _ _ h => foldlM l b t h k

theorem mapM {f : α → M β} {P : α → β → St → Prop} (hm : ∀ a b s t, Le s t → P a b s → P a b t) :
    ∀ (l : List α) (s : St), (∀ a ∈ l, ∀ t, Le s t → T t (f a) (P a)) → T s (l.mapM f) fun bs t => List.Forall₂ (P · · t) l bs
  | [], s, _ => by rw [List.mapM_nil]; exact pure .nil
  | a :: l, s, h => by
    rw [List.mapM_cons]
    refine bind (h a List.mem_cons_self s (Le.refl s)) fun b t hl _ hb => ?_
    refine bind (mapM hm l t fun c hc u hu => h c (List.mem_cons_of_mem _ hc) u (hl.trans hu)) fun bs u hu _ hbs => ?_
    exact pure (.cons (hm _ _ _ _ hu hb) hbs)

end T

/-! ## Values of fractions -/

/-- In every extension, the fraction is defined and has the value `y x` where the assumptions hold. -/
def Fr (s : St) (f : Frac) (y : ℝ → ℝ) : Prop :=
  ∀ (t : St) (x : ℝ), Le s t → t.Needs x → Poly.eval (t.V x) f.2 ≠ 0 ∧ Poly.eval (t.V x) f.1 / Poly.eval (t.V x) f.2 = y x

/-- The expression is defined and has the value `y x` where the assumptions hold. -/
def E (s : St) (e : Expr) (y : ℝ → ℝ) : Prop := ∀ {x : ℝ}, s.Needs x → Is x e (y x)

theorem Fr.mono {s t : St} {f : Frac} {y : ℝ → ℝ} (h : Fr s f y) (hl : Le s t) : Fr t f y := fun _ _ hu hx => h _ _ (hl.trans hu) hx
theorem E.mono {s t : St} {e : Expr} {y : ℝ → ℝ} (h : E s e y) (hl : Le s t) : E t e y := fun hx => h (hl.needs hx)

theorem Fr.congr {s : St} {f : Frac} {y z : ℝ → ℝ} (h : Fr s f y) (e : ∀ x, s.Needs x → y x = z x) : Fr s f z :=
  fun _ _ hl hx => by rw [← e _ (hl.needs hx)]; exact h _ _ hl hx

section
variable {s t : St} {a b f : Frac} {y z : ℝ → ℝ}

theorem Fr.poly {p : Poly} (h : ∀ (t : St) (x : ℝ), Le s t → t.Needs x → Poly.eval (t.V x) p = y x) : Fr s (Frac.ofPoly p) y := by
  intro t x hl hx; simp [Frac.ofPoly, PP.eval_one, h t x hl hx]

theorem Fr.rat (c : ℚ) : Fr s (Frac.ofRat c) fun _ => c := Fr.poly fun _ _ _ _ => PP.eval_ofRat _ c
theorem Fr.zero : Fr s fzero fun _ => 0 := (Fr.rat 0).congr fun _ _ => Rat.cast_zero
theorem Fr.one : Fr s fone fun _ => 1 := (Fr.rat 1).congr fun _ _ => Rat.cast_one

theorem Fr.neg (h : Fr s a y) : Fr s (Frac.neg a) fun x => -y x := by
  intro t x hl hx
  obtain ⟨h1, h2⟩ := h t x hl hx
  exact ⟨h1, by simp only [← h2, Frac.neg, PP.eval_neg]; ring⟩

theorem Fr.smul (c : ℚ) (h : Fr s a y) : Fr s (Frac.smul c a) fun x => c * y x := by
  intro t x hl hx
  obtain ⟨h1, h2⟩ := h t x hl hx
  unfold Frac.smul
  split_ifs with h0
  · simp [h0, PP.eval_one]
  · exact ⟨h1, by simp only [← h2, PP.eval_smul]; ring⟩

/-- An entry of the table. -/
theorem Fr.atom {i : ℕ} (hi : i < s.atoms.size) : Fr s (Frac.ofPoly (Poly.atom i)) fun x => eval (s.atom i) x :=
  Fr.poly fun _ x hl _ => by rw [Poly.eval_atom]; simp only [V, vals, hl.atom hi]

theorem Fr.num_zero (h : Fr s a y) (h0 : a.1 = []) {x : ℝ} (hx : s.Needs x) : y x = 0 := by
  rw [← (h s x (Le.refl s) hx).2, h0]; simp

theorem Fr.eq_one (h : Fr s a y) (h1 : a.1 = PP.one) (h2 : a.2 = PP.one) {x : ℝ} (hx : s.Needs x) : y x = 1 := by
  rw [← (h s x (Le.refl s) hx).2, h1, h2]; simp [PP.eval_one]

theorem Fr.is_rat {c : ℚ} (h : Fr s a y) (hc : Frac.rat? a = some c) {x : ℝ} (hx : s.Needs x) : y x = c := by
  unfold Frac.rat? at hc
  split_ifs at hc with h1
  rw [← (h s x (Le.refl s) hx).2, h1, eval_rat? hc, PP.eval_one, div_one]

/-! ## Arithmetic -/

/-- **Relations.** With `redPoly rels p = (p', e)`: `p = p' / e`. -/
theorem redPoly_spec {rels : Array (Option (ℕ × Poly × Poly))} {v : ℕ → ℝ}
    (h : ∀ {i q n d}, rels.getD i none = some (q, n, d) → RelOK v (i, q, n, d)) (p : Poly) :
    Poly.eval v (redPoly rels p).1 = Poly.eval v (redPoly rels p).2 * Poly.eval v p ∧ Poly.eval v (redPoly rels p).2 ≠ 0 := by
  have : ∀ (k : ℕ) (p e : Poly), Poly.eval v e ≠ 0 → Poly.eval v (redPoly.go rels k p e).1 * Poly.eval v e =
      Poly.eval v (redPoly.go rels k p e).2 * Poly.eval v p ∧ Poly.eval v (redPoly.go rels k p e).2 ≠ 0 := by
    intro k
    induction k with
    | zero => intro p e he; exact ⟨mul_comm _ _, he⟩
    | succ k ih =>
      intro p e he
      unfold redPoly.go
      split
      · exact ⟨mul_comm _ _, he⟩
      · split
        · exact ⟨mul_comm _ _, he⟩
        · next i _ _ q n d hi =>
          obtain ⟨h1, h2⟩ := h hi
          have e1 : Poly.eval v (if d = PP.one then e else PP.mul e d) = Poly.eval v e * Poly.eval v d := by
            split_ifs with hd
            · rw [hd, PP.eval_one, mul_one]
            · rw [PP.eval_mul]
          obtain ⟨h3, h4⟩ := ih (rstep i q n d p) (if d = PP.one then e else PP.mul e d) (by rw [e1]; exact mul_ne_zero he h2)
          rw [e1, eval_rstep h1] at h3
          exact ⟨mul_right_cancel₀ h2 (by linarith), h4⟩
  have := this 60 p PP.one (by simp [PP.eval_one])
  rwa [PP.eval_one, mul_one] at this

/-- For `Frac.mk` and `relF`: a common factor and the relations. -/
theorem frac_mul {v : ℕ → ℝ} {n d e : Poly} {r : ℝ} (h : Poly.eval v d ≠ 0 ∧ Poly.eval v n / Poly.eval v d = r) (he : Poly.eval v e ≠ 0) :
    Poly.eval v (PP.mul d e) ≠ 0 ∧ Poly.eval v (PP.mul n e) / Poly.eval v (PP.mul d e) = r := by
  rw [PP.eval_mul, PP.eval_mul]
  exact ⟨mul_ne_zero h.1 he, by rw [mul_div_mul_right _ _ he, h.2]⟩

theorem St.Ok.redPoly (h : Ok s) (hl : Le s t) {x : ℝ} (hx : t.Needs x) (p : Poly) :
    Poly.eval (t.V x) (redPoly s.rels p).1 = Poly.eval (t.V x) (redPoly s.rels p).2 * Poly.eval (t.V x) p ∧
      Poly.eval (t.V x) (redPoly s.rels p).2 ≠ 0 := redPoly_spec (fun hi => h.rel hl hx hi) p

/-- Numerator and denominator reduced with the relations. -/
theorem Fr.red (ok : Ok s) {n d : Poly} (h : Fr s (n, d) y) :
    Fr s (PP.mul (redPoly s.rels n).1 (redPoly s.rels d).2, PP.mul (redPoly s.rels d).1 (redPoly s.rels n).2) y := by
  intro t x hl hx
  obtain ⟨h1, h2⟩ := h t x hl hx
  obtain ⟨n1, n2⟩ := ok.redPoly hl hx n
  obtain ⟨d1, d2⟩ := ok.redPoly hl hx d
  simp only [PP.eval_mul, n1, d1] at *
  refine ⟨mul_ne_zero (mul_ne_zero d2 h1) n2, ?_⟩
  rw [← h2]; field_simp

theorem Fr.mk {n d : Poly} (h : Fr s (n, d) y) : Fr s (Frac.mk n d) y := fun t x hl hx =>
  have ⟨h1, h2⟩ := h t x hl hx
  have ⟨h3, h4⟩ := Frac.mk_spec (n := n) h1
  ⟨h3, h4.trans h2⟩

/-- An atom of `s` other than `x` is the same in every extension. -/
theorem St.Le.atom_ne (hl : Le s t) {i : ℕ} (h : s.atom i ≠ var) : t.atom i = s.atom i :=
  hl.atom <| not_le.1 fun hi => h (by simp [St.atom, hi])

/-- A product of square roots of constants is not zero. -/
theorem sqrt_mono_ne (ok : Ok s) (hl : Le s t) {x : ℝ} (hx : t.Needs x) {m : Mono}
    (h : ∀ ei ∈ m.zipIdx, ei.1 ≠ 0 → ∃ c, s.atom ei.2 = root (const c) 2) : Mono.eval (t.V x) m ≠ 0 := by
  have := mono_eval_eq (t.V x) m 0
  simp only [add_zero] at this
  rw [this]
  refine List.prod_ne_zero fun h0 => ?_
  obtain ⟨ei, he, h0⟩ := List.mem_map.1 h0
  by_cases h1 : ei.1 = 0
  · simp [h1] at h0
  · obtain ⟨c, hc⟩ := h ei he h1
    have hg := ok.good (hl.needs hx) ei.2
    rw [hc] at hg
    have h2 : 0 < t.V x ei.2 := by
      rw [V, vals, hl.atom_ne (by rw [hc]; simp), hc]
      exact Real.rpow_pos_of_pos hg.2.1 _
    exact (pow_pos h2 _).ne' h0

theorem mkF_spec {n d : Poly} (h : Fr s (n, d) y) : T s (mkF n d) fun f t => Fr t f y := by
  refine T.ok fun ok => ?_
  unfold mkF
  refine T.bind (T.get (Q := fun a t => a = s ∧ t = s) ⟨rfl, rfl⟩) fun a t _ _ h1 => ?_
  obtain ⟨rfl, rfl⟩ := h1
  have h1 := h.red ok
  have key : Fr t (if (redPoly t.rels n).2 = PP.one ∧ (redPoly t.rels d).2 = PP.one then Frac.mk (redPoly t.rels n).1 (redPoly t.rels d).1 else
      Frac.mk (PP.mul (redPoly t.rels n).1 (redPoly t.rels d).2) (PP.mul (redPoly t.rels d).1 (redPoly t.rels n).2)) y := by
    split_ifs with h2
    · refine Fr.mk fun u x hl hx => ?_
      have := h1 u x hl hx
      simpa only [h2.1, h2.2, PP.eval_mul, PP.eval_one, mul_one] using this
    · exact h1.mk
  dsimp only
  generalize (if (redPoly t.rels n).2 = PP.one ∧ (redPoly t.rels d).2 = PP.one then Frac.mk (redPoly t.rels n).1 (redPoly t.rels d).1 else
      Frac.mk (PP.mul (redPoly t.rels n).1 (redPoly t.rels d).2) (PP.mul (redPoly t.rels d).1 (redPoly t.rels n).2)) = f at key ⊢
  split
  · exact T.bind (Q := fun _ _ => False) T.throw fun _ _ _ _ h => h.elim
  split_ifs with h3
  · exact T.pure key
  · refine T.pure (Fr.mk (Fr.red ok (n := PP.mul f.1 _) (d := PP.mul f.2 _) fun u x hl hx => frac_mul (key u x hl hx) ?_))
    simp only [Poly.eval_cons, Poly.eval_nil, add_zero, Rat.cast_one, one_mul, Mono.eval_trim]
    refine sqrt_mono_ne ok hl hx fun ei he h0 => ?_
    obtain ⟨k, i⟩ := ei
    have h4 := List.mk_mem_zipIdx_iff_getElem?.1 he
    simp only [List.getElem?_map, List.getElem?_zipIdx, Option.map_map, Option.map_eq_some_iff] at h4
    obtain ⟨j, _, h4⟩ := h4
    simp only [Function.comp_def, zero_add] at h4
    split_ifs at h4
    · split at h4
      · next c h5 => exact ⟨c, h5⟩
      · exact absurd h4.symm h0
    · exact absurd h4.symm h0

theorem split2_spec (a b : Poly) (v : ℕ → ℝ) : Poly.eval v a = Poly.eval v (split2 a b).1 * Poly.eval v (split2 a b).2.2 ∧
    Poly.eval v b = Poly.eval v (split2 a b).2.1 * Poly.eval v (split2 a b).2.2 := by
  unfold split2
  dsimp only
  split_ifs
  · simp [PP.eval_one]
  · split
    · next h1 h2 => exact ⟨PP.eval_div? h1 v, PP.eval_div? h2 v⟩
    · simp [PP.eval_one]

attribute [local irreducible] split2

theorem relF_spec {n d : Poly} (h : Fr s (n, d) y) : T s (relF n d) fun f t => Fr t f y := by
  refine T.ok fun ok => ?_
  unfold relF
  refine T.bind (T.get (Q := fun a t => a = s ∧ t = s) ⟨rfl, rfl⟩) fun a t _ _ h1 => ?_
  obtain ⟨rfl, rfl⟩ := h1
  have h1 := h.red ok
  dsimp only
  split_ifs with h2 h3 h4 h5
  · refine T.pure fun u x hl hx => ?_
    obtain ⟨h5, h6⟩ := h u x hl hx
    refine ⟨by simp [PP.eval_one], ?_⟩
    rw [← h6, h3]; simp
  · exact T.throw
  all_goals first
    | exact T.throw
    | exact mkF_spec h1
    | skip
  all_goals
    refine T.pure fun u x hl hx => ?_
    obtain ⟨h5, h6⟩ := h u x hl hx
    have hc : ∀ r : ℚ, r ≠ 0 → ((1 / (PP.content d * r) : ℚ) : ℝ) ≠ 0 := fun r hr =>
      Rat.cast_ne_zero.2 (one_div_ne_zero (mul_ne_zero (PP.content_pos d).ne' hr))
    simp only [PP.eval_smul]
    exact ⟨mul_ne_zero (hc _ (by norm_num)) h5, by rw [mul_div_mul_left _ _ (hc _ (by norm_num)), h6]⟩

theorem T.need {n : Need} (h : Ok s → ∀ x, s.Needs x → n.Holds x → ∀ᶠ z in 𝓝 x, n.Holds z) : T s (assume n) fun _ t => n ∈ t.need := by
  intro _ t e ok
  cases e
  have := ok.more (t := { s with need := n :: s.need }) rfl rfl (fun _ => List.mem_cons_of_mem _) fun {x} hx => by
    obtain ⟨h1, h2⟩ := St.Needs.cons.1 hx
    filter_upwards [h ok x h2 h1, ok.near h2] with z h3 h4 using St.Needs.cons.2 ⟨h3, h4⟩
  exact ⟨this.1, this.2, List.mem_cons_self⟩

theorem T.need_ne (p : Poly) : T s (assume (.ne s.atoms p)) fun _ t => Need.ne s.atoms p ∈ t.need :=
  T.need fun ok _ hx h => (continuousAt_poly (fun i => St.continuousAt_eval (ok.good hx i)) p).eventually_ne h

/-- Only the atoms below `n` matter. -/
theorem eval_congr {n : ℕ} {p : Poly} (h : ∀ t ∈ p, t.2.length ≤ n) {v w : ℕ → ℝ} (e : ∀ i < n, v i = w i) : Poly.eval v p = Poly.eval w p := by
  have key : ∀ (m : Mono) (n : ℕ) (v w : ℕ → ℝ), m.length ≤ n → (∀ i < n, v i = w i) → Mono.eval v m = Mono.eval w m := by
    intro m
    induction m with
    | nil => intros; rfl
    | cons k m ih =>
      intro n v w hm e
      cases n with
      | zero => simp at hm
      | succ n =>
        simp only [Mono.eval, e 0 (Nat.succ_pos n)]
        rw [ih n _ _ (by simpa using hm) fun i hi => e (i + 1) (Nat.succ_lt_succ hi)]
  rw [Poly.eval, Poly.eval, List.map_congr_left fun t ht => by rw [key t.2 n v w (h t ht) e]]

theorem inTable_iff {p : Poly} : inTable s p = true ↔ ∀ t ∈ p, t.2.length ≤ s.atoms.size := by simp [inTable]

/-- A polynomial in the atoms of the table has one value in all extensions. -/
theorem inTable_eval {p : Poly} (h : inTable s p = true) (hl : Le s t) (x : ℝ) : Poly.eval (t.V x) p = Poly.eval (s.V x) p :=
  eval_congr (inTable_iff.1 h) fun i hi => by rw [V, V, vals, vals, hl.atom hi]

theorem get_spec {α : Type} {f : St → M α} {Q : α → St → Prop} (h : T s (f s) Q) : T s (MonadState.get >>= f) Q :=
  T.bind (T.get (Q := fun a t => a = s ∧ t = s) ⟨rfl, rfl⟩) fun a t _ _ h1 => by obtain ⟨rfl, rfl⟩ := h1; exact h

theorem assumeNe_spec (p : Poly) : T s (assumeNe p) fun _ t => ∀ u x, Le t u → u.Needs x → Poly.eval (u.V x) p ≠ 0 := by
  refine get_spec ?_
  split_ifs with h
  · refine fun a t e ok => have ⟨h1, h2, h3⟩ := T.need_ne p a t e ok; ⟨h1, h2, fun u x hu hx => ?_⟩
    rw [inTable_eval h (h1.trans hu)]
    exact hx _ (hu.need h3)
  · exact T.throw

/-- Numerator and denominator times `c`. -/
theorem mkF_mul_spec {g : Frac} {c : Poly} (hg : Fr s g y) (hc : ∀ u x, Le s u → u.Needs x → Poly.eval (u.V x) c ≠ 0) :
    T s (mkF (PP.mul g.1 c) (PP.mul g.2 c)) fun f t => Fr t f y :=
  mkF_spec fun u x hu hx => frac_mul (hg u x hu hx) (hc u x hu hx)

theorem rational_spec {g : Frac} (v : ℕ) (hg : Fr s g y) : T s (rational v g) fun f t => Fr t f y := by
  unfold rational
  split
  · exact T.bind (assumeNe_spec _) fun _ t hl _ h => mkF_mul_spec (hg.mono hl) h
  · exact T.pure hg

theorem slim_spec (ha : Fr s a y) : T s (slim a) fun f t => Fr t f y := by
  unfold slim
  split_ifs
  · exact T.pure ha
  · exact get_spec <| T.bind (T.foldlM (I := fun g _ t => Fr t g y ∧ Fr t a y) _ _ _ ⟨ha, ha⟩ fun g i l t h =>
      (rational_spec i h.1).mono fun f u hu _ h' => ⟨h', h.2.mono hu⟩) fun g t _ _ h => T.pure (by split_ifs; exacts [h.1, h.2])

theorem fadd_spec (ha : Fr s a y) (hb : Fr s b z) : T s (fadd a b) fun f t => Fr t f fun x => y x + z x := by
  unfold fadd
  split_ifs with h1 h2 h3 h4
  · exact T.pure (hb.congr fun x hx => by rw [ha.num_zero h1 hx, zero_add])
  · exact T.pure (ha.congr fun x hx => by rw [hb.num_zero h2 hx, add_zero])
  · refine T.pure fun t x hl hx => ?_
    have ha := ha t x hl hx
    have hb := hb t x hl hx
    rw [h4] at ha
    rw [← h3, h4] at hb
    simp only [PP.eval_one, div_one, PP.eval_add] at ha hb ⊢
    exact ⟨one_ne_zero, by rw [ha.2, hb.2]⟩
  · refine mkF_spec fun t x hl hx => ?_
    have ha := ha t x hl hx
    have hb := hb t x hl hx
    rw [← h3] at hb
    exact ⟨ha.1, by simp only [PP.eval_add]; rw [add_div, ha.2, hb.2]⟩
  · refine T.bind (relF_spec (y := fun x => y x + z x) fun t x hl hx => ?_) fun _ _ _ _ h => slim_spec h
    obtain ⟨a1, a2⟩ := ha t x hl hx
    obtain ⟨b1, b2⟩ := hb t x hl hx
    dsimp only
    obtain ⟨e1, e2⟩ := split2_spec a.2 b.2 (t.V x)
    generalize split2 a.2 b.2 = r at e1 e2 ⊢
    obtain ⟨e3, e4⟩ := split2_spec (PP.add (PP.mul a.1 r.2.1) (PP.mul b.1 r.1)) r.2.2 (t.V x)
    generalize split2 (PP.add (PP.mul a.1 r.2.1) (PP.mul b.1 r.1)) r.2.2 = q at e3 e4 ⊢
    simp only [PP.eval_add, PP.eval_mul] at e3 ⊢
    rw [← a2, ← b2]
    rw [e1] at a1 ⊢
    rw [e2] at b1 ⊢
    rw [e4] at a1 b1 ⊢
    simp only [ne_eq, mul_eq_zero, not_or] at a1 b1
    obtain ⟨a3, a4, a5⟩ := a1
    obtain ⟨b3, b4, b5⟩ := b1
    refine ⟨mul_ne_zero (mul_ne_zero a3 b3) a4, ?_⟩
    field_simp
    linarith

theorem fsub_spec (ha : Fr s a y) (hb : Fr s b z) : T s (fsub a b) fun f t => Fr t f fun x => y x - z x :=
  (fadd_spec ha hb.neg).mono fun _ _ _ _ h => h.congr fun _ _ => (sub_eq_add_neg _ _).symm

theorem fmul_spec (ha : Fr s a y) (hb : Fr s b z) : T s (fmul a b) fun f t => Fr t f fun x => y x * z x := by
  unfold fmul
  split_ifs with h1 h2 h3
  · refine T.pure (Fr.zero.congr fun x hx => ?_)
    rcases h1 with h1 | h1
    · rw [ha.num_zero h1 hx, zero_mul]
    · rw [hb.num_zero h1 hx, mul_zero]
  · exact T.pure (hb.congr fun x hx => by rw [ha.eq_one h2.1 h2.2 hx, one_mul])
  · exact T.pure (ha.congr fun x hx => by rw [hb.eq_one h3.1 h3.2 hx, mul_one])
  · refine T.bind (relF_spec (y := fun x => y x * z x) fun t x hl hx => ?_) fun _ _ _ _ h => slim_spec h
    obtain ⟨a1, a2⟩ := ha t x hl hx
    obtain ⟨b1, b2⟩ := hb t x hl hx
    dsimp only
    obtain ⟨e1, e2⟩ := split2_spec a.1 b.2 (t.V x)
    obtain ⟨e3, e4⟩ := split2_spec b.1 a.2 (t.V x)
    rw [← a2, ← b2]
    simp only [PP.eval_mul]
    rw [e1, e3]
    rw [e4] at a1 ⊢
    rw [e2] at b1 ⊢
    obtain ⟨a3, a4⟩ := mul_ne_zero_iff.1 a1
    obtain ⟨b3, b4⟩ := mul_ne_zero_iff.1 b1
    exact ⟨mul_ne_zero a3 b3, by field_simp⟩

/-- An inverse is taken only where the value is not zero: that is one of the assumptions. -/
theorem finv_spec (ha : Fr s a y) : T s (finv a) fun f t => Fr t f (fun x => (y x)⁻¹) ∧ ∀ x, t.Needs x → y x ≠ 0 := by
  unfold finv
  split
  · exact T.bind (Q := fun _ _ => False) T.throw fun _ _ _ _ h => h.elim
  refine T.bind (T.get (Q := fun a t => a = s ∧ t = s) ⟨rfl, rfl⟩) fun b u _ _ h1 => ?_
  obtain ⟨rfl, rfl⟩ := h1
  refine T.bind (T.need_ne _) fun _ u hl _ hn => ?_
  have key : ∀ x, u.Needs x → y x ≠ 0 := fun x hx => by
    have h1 := ha _ x (Le.refl _) (hl.needs hx)
    rw [← h1.2]
    exact div_ne_zero (hx _ hn) h1.1
  refine (relF_spec (y := fun x => (y x)⁻¹) fun t x hl2 hx => ?_).mono fun f t hl2 _ h => ⟨h, fun x hx => key x (hl2.needs hx)⟩
  obtain ⟨a1, a2⟩ := ha t x (hl.trans hl2) hx
  have h3 := key x (hl2.needs hx)
  dsimp only
  rw [← a2] at h3 ⊢
  exact ⟨fun h => h3 (by rw [h, zero_div]), (inv_div _ _).symm⟩

theorem fdiv_spec (ha : Fr s a y) (hb : Fr s b z) :
    T s (fdiv a b) fun f t => Fr t f (fun x => y x / z x) ∧ ∀ x, t.Needs x → z x ≠ 0 :=
  T.bind (finv_spec hb) fun _ _ hl _ h => (fmul_spec (ha.mono hl) h.1).mono fun _ _ hl2 _ h1 =>
    ⟨h1.congr fun _ _ => (div_eq_mul_inv _ _).symm, fun x hx => h.2 x (hl2.needs hx)⟩

theorem fpow_spec (ha : Fr s a y) : ∀ n : ℕ, T s (fpow a n) fun f t => Fr t f fun x => y x ^ n
  | 0 => T.pure ((Fr.rat 1).congr fun x _ => by simp)
  | 1 => T.pure (ha.congr fun x _ => (pow_one _).symm)
  | n + 2 => T.bind (fpow_spec ha (n + 1)) fun _ _ hl _ h => (fmul_spec h (ha.mono hl)).mono fun _ _ _ _ h => h.congr fun x _ => (pow_succ _ _).symm

theorem fzpow_spec (ha : Fr s a y) (n : ℤ) : T s (fzpow a n) fun f t => Fr t f fun x => y x ^ n := by
  refine T.bind (fpow_spec ha n.natAbs) fun p t hl _ h => ?_
  split_ifs with hn
  · refine T.pure (h.congr fun x _ => ?_)
    rw [← zpow_natCast, Int.natAbs_of_nonneg hn]
  · refine (finv_spec h).mono fun f u _ _ h => h.1.congr fun x _ => ?_
    rw [← zpow_natCast, Int.ofNat_natAbs_of_nonpos (not_le.1 hn).le, zpow_neg, inv_inv]

/-! ## New entries -/

/-- The relation of a new entry `e`: `e ^ q = n / d` wherever `e` is defined. -/
def RelFor (s : St) (e : Expr) (rel : Option (ℕ × Poly × Poly)) : Prop :=
  ∀ q n d, rel = some (q, n, d) → ∀ (t : St) (x : ℝ), Le s t → t.Needs x → Good e x →
    eval e x ^ q * Poly.eval (t.V x) d = Poly.eval (t.V x) n ∧ Poly.eval (t.V x) d ≠ 0

theorem RelFor.none {e : Expr} : RelFor s e none := fun _ _ _ h => by cases h

theorem RelFor.of {e : Expr} {q : ℕ} {f : Frac} (hf : Fr s f y) (h : ∀ x, s.Needs x → Good e x → eval e x ^ q = y x) :
    RelFor s e (some (q, f.1, f.2)) := by
  intro q n d e t x hl hx hg
  cases e
  obtain ⟨h1, h2⟩ := hf t x hl hx
  refine ⟨?_, h1⟩
  rw [h x (hl.needs hx) hg, ← h2]; field_simp

theorem push_ok {e : Expr} {rel : Option (ℕ × Poly × Poly)} (h : RelFor s e rel) (ok : Ok s) :
    let t : St := { s with atoms := s.atoms.push e, rels := s.rels.push rel, need := .good e :: s.need }
    Le s t ∧ Ok t ∧ t.atom s.atoms.size = e ∧ s.atoms.size < t.atoms.size := by
  intro t
  have hl : Le s t := ⟨by simp [t], by simp [t], fun _ => List.mem_cons_of_mem _⟩
  have he : t.atom s.atoms.size = e := by simp [t, St.atom, Array.getD_eq_getD_getElem?]
  refine ⟨hl, ⟨by simp [t, ok.size], fun {x} hx i => ?_, fun {x} hx => ?_, fun {u} hu {x} hx {i q n d} hr => ?_⟩, he, by simp [t]⟩
  · have h0 (h1 : s.atoms.size < i) : t.atom i = var := by
      rw [St.atom, Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (by simp [t]; omega)]; rfl
    rcases lt_trichotomy i s.atoms.size with h1 | h1 | h1
    · rw [hl.atom h1]; exact ok.good (hl.needs hx) i
    · subst h1; rw [he]; exact hx (.good e) List.mem_cons_self
    · rw [h0 h1]; trivial
  · obtain ⟨h1, h2⟩ := St.Needs.cons.1 hx
    filter_upwards [eventually_good e h1, ok.near h2] with z h3 h4 using St.Needs.cons.2 ⟨h3, h4⟩
  · rcases lt_trichotomy i s.rels.size with h1 | h1 | h1
    · rw [getD_prefix hl.rels h1] at hr
      exact ok.rel (hl.trans hu) hx hr
    · subst h1
      have h2 : rel = some (q, n, d) := by simpa [t, Array.getD_eq_getD_getElem?] using hr
      have h3 := h q n d h2 u x (hl.trans hu) hx (hx _ (hu.need List.mem_cons_self))
      have h4 : u.V x s.rels.size = eval e x := by
        rw [V, vals, ← ok.size, hu.atom (by simp [t]), he]
      exact ⟨by rw [h4]; exact h3.1, h3.2⟩
    · rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (by simp [t]; omega)] at hr; cases hr

theorem idx_atom {e : Expr} {i : ℕ} (h : s.atoms.idxOf? e = some i) : i < s.atoms.size ∧ s.atom i = e := by
  rw [Array.idxOf?, Option.map_eq_some_iff] at h
  obtain ⟨j, h, rfl⟩ := h
  have := (Array.finIdxOf?_eq_some_iff.1 h).1
  exact ⟨j.2, by simpa [St.atom, Array.getD_eq_getD_getElem?] using this⟩

theorem atomIdx_spec {e : Expr} {rel : Option (ℕ × Poly × Poly)} (h : RelFor s e rel) :
    T s (atomIdx e rel) fun i t => i < t.atoms.size ∧ t.atom i = e := by
  refine T.ok fun ok => ?_
  unfold atomIdx
  refine T.bind (T.get (Q := fun a t => a = s ∧ t = s) ⟨rfl, rfl⟩) fun a t _ _ h1 => ?_
  obtain ⟨rfl, rfl⟩ := h1
  split
  · next i hi =>
    exact T.pure (idx_atom hi)
  · obtain ⟨h1, h2, h3, h4⟩ := push_ok h ok
    refine T.bind (T.set (Q := fun _ u => u = _) h1 (fun _ => h2) rfl) fun _ u _ _ hu => ?_
    subst hu
    exact T.pure ⟨h4, h3⟩

theorem fatom_spec {e : Expr} {rel : Option (ℕ × Poly × Poly)} (h : RelFor s e rel) :
    T s (fatom e rel) fun f t => Fr t f fun x => eval e x :=
  T.bind (atomIdx_spec h) fun _ _ _ _ h => T.pure (by have := Fr.atom h.1; rwa [h.2] at this)

/-! ## Roots of rationals -/

attribute [local irreducible] MQ.powFree MQ.factorOver

theorem rootConst_spec {c : ℚ} {q : ℕ} : T s (fatom (root (const c) q) (some (q, PP.ofRat c, PP.one))) fun f t =>
    Fr t f fun _ => (c : ℝ) ^ ((q : ℝ)⁻¹) :=
  fatom_spec (RelFor.of (Fr.rat c) fun x _ hg => by
    rw [eval, ← Real.rpow_natCast, ← Real.rpow_mul hg.2.1.le, inv_mul_cancel₀ (Nat.cast_ne_zero.2 hg.2.2.ne'), Real.rpow_one]; rfl)

theorem natAbs_eq {c : ℚ} (hc : 0 < c) : ((c.num.natAbs : ℕ) : ℝ) / (c.den : ℝ) = c := by
  have h1 : ((c.num.natAbs : ℕ) : ℤ) = c.num := Int.natAbs_of_nonneg (Rat.num_pos.2 hc).le
  have h2 : ((c.num.natAbs : ℕ) : ℝ) = (c.num : ℝ) := by rw [← Int.cast_natCast, h1]
  rw [h2, ← Rat.cast_def]

theorem root_aux {c : ℚ} (hc : 0 < c) {q s r : ℕ} (hq : 0 < q) (h : s ^ q * r = c.num.natAbs * c.den ^ (q - 1)) :
    ((s : ℝ) / c.den) * (r : ℝ) ^ ((q : ℝ)⁻¹) = (c : ℝ) ^ ((q : ℝ)⁻¹) := by
  have hd : (0 : ℝ) < c.den := Nat.cast_pos.2 c.den_pos
  have h1 : ((s : ℝ) / c.den) ^ q * r = c := by
    rw [← natAbs_eq hc, div_pow, div_mul_eq_mul_div, ← Nat.cast_pow, ← Nat.cast_mul, h]
    push_cast
    rw [← Nat.sub_add_cancel hq, pow_succ, Nat.add_sub_cancel]; field_simp
  rw [← h1, Real.mul_rpow (by positivity) (by positivity), Real.pow_rpow_inv_natCast (by positivity) hq.ne']

theorem sqrtRat_spec {c : ℚ} (hc : 0 < c) : T s (sqrtRat c) fun f t => Fr t f fun _ => √(c : ℝ) := by
  unfold sqrtRat
  refine T.bind (T.get (Q := fun a t => a = s ∧ t = s) ⟨rfl, rfl⟩) fun a t _ _ h1 => ?_
  obtain ⟨rfl, rfl⟩ := h1
  have h := MQ.powFree_spec 2 (c.num.natAbs * c.den)
  generalize MQ.powFree 2 (c.num.natAbs * c.den) = r at h ⊢
  have h2 := MQ.prod_factorOver t.base r.2
  generalize MQ.factorOver t.base r.2 = l at h2 ⊢
  have hr : r.2 ≠ 0 := fun h0 => by
    rw [h0, mul_zero, eq_comm, Nat.mul_eq_zero] at h
    exact h.elim (Int.natAbs_ne_zero.2 (Rat.num_pos.2 hc).ne') c.den_nz
  have h0 : ∀ p ∈ l, 0 < p := fun p hp => Nat.pos_of_ne_zero fun h => hr (by rw [← h2]; exact List.prod_eq_zero (h ▸ hp))
  have h3 : ((r.1 : ℝ) / c.den) * √(r.2 : ℝ) = √(c : ℝ) := by
    have := root_aux hc two_pos (s := r.1) (r := r.2) (by simpa using h)
    simpa [Real.sqrt_eq_rpow] using this
  refine (T.foldlM (I := fun f l t => (∀ p ∈ l, 0 < p) ∧ Fr t f fun _ => √(c : ℝ) / √((l.prod : ℕ) : ℝ)) l _ t ⟨h0, ?_⟩ ?_).mono fun f t _ _ h => ?_
  · refine (Fr.rat _).congr fun x _ => ?_
    have : √(r.2 : ℝ) ≠ 0 := (Real.sqrt_pos.2 (Nat.cast_pos.2 (Nat.pos_of_ne_zero hr))).ne'
    rw [← h3, h2]; push_cast; field_simp
  · intro f p l t ⟨h1, h2⟩
    refine T.bind rootConst_spec fun g u hl _ hg => (fmul_spec (h2.mono hl) hg).mono fun f v _ _ hf => ⟨fun q hq => h1 q (List.mem_cons_of_mem _ hq),
      hf.congr fun x _ => ?_⟩
    have h3 : √(p : ℝ) ≠ 0 := (Real.sqrt_pos.2 (Nat.cast_pos.2 (h1 p List.mem_cons_self))).ne'
    rw [List.prod_cons, Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg p), Rat.cast_natCast, ← one_div, Nat.cast_ofNat, ← Real.sqrt_eq_rpow]
    by_cases h4 : √((l.prod : ℕ) : ℝ) = 0
    · rw [h4]; simp
    · field_simp
  · exact h.2.congr fun x _ => by simp

theorem rootRat_spec {c : ℚ} (hc : 0 < c) {q : ℕ} (hq : 0 < q) : T s (rootRat c q) fun f t => Fr t f fun _ => (c : ℝ) ^ ((q : ℝ)⁻¹) := by
  unfold rootRat
  split
  · next h1 => exact T.pure (Fr.one.congr fun x _ => by simp [h1])
  split
  · next h2 =>
    refine (sqrtRat_spec hc).mono fun f t _ _ h => h.congr fun x _ => ?_
    rw [h2, Real.sqrt_eq_rpow]; simp
  have h := MQ.powFree_spec q (c.num.natAbs * c.den ^ (q - 1))
  dsimp only
  generalize MQ.powFree q (c.num.natAbs * c.den ^ (q - 1)) = r at h ⊢
  have h3 := root_aux hc hq (s := r.1) (r := r.2) h
  split_ifs with h4
  · refine T.pure ((Fr.rat _).congr fun x _ => ?_)
    rw [← h3, h4]; push_cast; simp
  · refine T.bind (rootConst_spec) fun f t _ _ h => ?_
    refine (fmul_spec (Fr.rat _) h).mono fun f t _ _ h => h.congr fun x _ => ?_
    rw [← h3]; push_cast; rfl

/-! ## Polynomials in one atom -/

theorem mono_set (v : ℕ → ℝ) (m : Mono) (i : ℕ) : Mono.eval v m = v i ^ m.getD i 0 * Mono.eval v (m.set i 0) := by
  induction m generalizing i v with
  | nil => simp
  | cons k m ih =>
    cases i with
    | zero => simp [Mono.eval]
    | succ i => simp only [List.getD_cons_succ, List.set_cons_succ, Mono.eval, ih (fun i => v (i + 1)) i]; ring

/-- `∑ cₖ yᵏ`. -/
noncomputable def powSum (v : ℕ → ℝ) (y : ℝ) (l : List Poly) : ℝ := (l.zipIdx.map fun ck => Poly.eval v ck.1 * y ^ ck.2).sum

theorem powSum_append (v : ℕ → ℝ) (y : ℝ) (l : List Poly) (c : Poly) : powSum v y (l ++ [c]) = powSum v y l + Poly.eval v c * y ^ l.length := by
  simp [powSum, List.zipIdx_append]

/-- **Collecting** in one atom. -/
theorem coeffs_spec (i : ℕ) (p : Poly) (v : ℕ → ℝ) : Poly.eval v p = powSum v (v i) (PP.coeffs i p) := by
  have h0 : ∀ (p : Poly) (d : ℕ), d ≤ p.foldl (fun a t => max a (t.2.getD i 0)) d ∧ ∀ t ∈ p, t.2.getD i 0 ≤ p.foldl (fun a t => max a (t.2.getD i 0)) d := by
    intro p
    induction p with
    | nil => intro d; simp
    | cons t p ih =>
      intro d
      obtain ⟨h1, h2⟩ := ih (max d (t.2.getD i 0))
      refine ⟨(le_max_left _ _).trans h1, fun u hu => ?_⟩
      rcases List.mem_cons.1 hu with rfl | hu
      · exact (le_max_right _ _).trans h1
      · exact h2 u hu
  have h1 := (h0 p 0).2
  unfold PP.coeffs powSum
  dsimp only
  generalize p.foldl (fun a t => max a (t.2.getD i 0)) 0 = d at h1
  have h2 : ((List.range (d + 1)).map fun k => PP.nz (p.filterMap fun t => if t.2.getD i 0 = k then some (t.1, t.2.set i 0) else none)).zipIdx =
      (List.range (d + 1)).map fun k => (PP.nz (p.filterMap fun t => if t.2.getD i 0 = k then some (t.1, t.2.set i 0) else none), k) := by
    apply List.ext_getElem <;> simp
  have h3 : ∀ (n : ℕ) (f : ℕ → ℝ), ((List.range n).map f).sum = ∑ k ∈ Finset.range n, f k := fun n f => rfl
  rw [h2, List.map_map, h3]
  simp only [Function.comp_def, PP.eval_nz]
  clear h2 h0
  induction p with
  | nil => simp
  | cons t p ih =>
    have h4 : ∀ k, Poly.eval v ((t :: p).filterMap fun t => if t.2.getD i 0 = k then some (t.1, t.2.set i 0) else none) * v i ^ k =
        (if t.2.getD i 0 = k then t.1 * Mono.eval v t.2 else 0) +
          Poly.eval v (p.filterMap fun t => if t.2.getD i 0 = k then some (t.1, t.2.set i 0) else none) * v i ^ k := by
      intro k
      rw [List.filterMap_cons]
      split_ifs with h
      · rw [Poly.eval_cons, mono_set v t.2 i, h]; ring
      · rw [zero_add]
    rw [Finset.sum_congr rfl fun k _ => h4 k, Finset.sum_add_distrib, ← ih fun u hu => h1 u (List.mem_cons_of_mem _ hu),
      Finset.sum_ite_eq, if_pos (Finset.mem_range.2 (Nat.lt_succ_of_le (h1 t List.mem_cons_self))), Poly.eval_cons]

end

end AntiderivCheck.RealForm
