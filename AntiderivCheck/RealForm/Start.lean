import AntiderivCheck.RealForm.StageValue

/-!
# The start of a run

`assemble_spec` is about a run that starts from a table in which the relations hold (`St.Ok`), with a fraction that is defined there. The steps
before it, from the empty table through the real and imaginary parts (`ev`), keep the relations (`Keep`), and `settle` sees to the fraction.
`written` puts the whole way together. That the fraction *is* the real part is not said here: the derivative check covers it.
-/

namespace AntiderivCheck.RealForm

open Expr St Short Topology

set_option linter.unusedSectionVars false
variable [ParVal]

variable {s t : St} {f g : Frac} {y z : ℝ → ℝ} {α β : Type}

/-- The empty table. -/
theorem St.Ok.start (ha : s.atoms = #[var]) (hr : s.rels = #[none]) (hn : s.need = []) : Ok s where
  size := by rw [ha, hr]; rfl
  good _ i := by
    rw [St.atom, ha]
    rcases i with _ | i
    · trivial
    · rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (by simp)]; trivial
  near _ := Filter.Eventually.of_forall fun _ n h => by rw [hn] at h; cases h
  rel _ _ _ i q n d h := by
    rw [hr] at h
    rcases i with _ | i
    · cases h
    · rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (by simp)] at h; cases h

theorem T.ite {c : Prop} [Decidable c] {a b : M α} {Q : α → St → Prop} (h : c → T s a Q) (h' : ¬c → T s b Q) : T s (if c then a else b) Q := by
  split_ifs with hc
  exacts [h hc, h' hc]

/-- A loop. -/
theorem T.forIn {k : α → β → M (ForInStep β)} {I : β → St → Prop} : ∀ (l : List α) (b : β) (s : St), I b s →
    (∀ a ∈ l, ∀ b t, Le s t → I b t → T t (k a b) fun r u => I r.value u) → T s (forIn l b k) I
  | [], b, s, h, _ => by rw [List.forIn_nil]; exact T.pure h
  | a :: l, b, s, h, h' => by
    rw [List.forIn_cons]
    refine T.bind (h' a List.mem_cons_self b s (Le.refl s) h) fun r t hl _ hr => ?_
    cases r with
    | done b => exact T.pure hr
    | yield b => exact T.forIn l b t hr fun a ha b u hu => h' a (List.mem_cons_of_mem _ ha) b u (hl.trans hu)

/-! ## Steps that keep the relations -/

/-- A run of `m` extends the table, and the relations still hold. -/
def Keep (m : M α) : Prop := ∀ s, T s m fun _ _ => True

theorem T.keep {m : M α} {Q : α → St → Prop} (h : T s m Q) : T s m fun _ _ => True := h.mono fun _ _ _ _ _ => trivial

namespace Keep

theorem pure (a : α) : Keep (Pure.pure a : M α) := fun _ => T.pure trivial
theorem throw (e : String) : Keep (MonadExcept.throw e : M α) := fun _ => T.throw
theorem get : Keep (MonadState.get : M St) := fun _ => T.get trivial
theorem bind {m : M α} {k : α → M β} (h : Keep m) (h' : ∀ a, Keep (k a)) : Keep (m >>= k) := fun s => T.bind (h s) fun a t _ _ _ => h' a t

theorem forIn {k : α → β → M (ForInStep β)} (h : ∀ a b, Keep (k a b)) (l : List α) (b : β) : Keep (forIn l b k) := fun s =>
  T.forIn (I := fun _ _ => True) l b s trivial fun a _ b t _ _ => h a b t

theorem forInRange {k : ℕ → β → M (ForInStep β)} (h : ∀ a b, Keep (k a b)) (r : Std.Legacy.Range) (b : β) : Keep (ForIn.forIn r b k) := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']; exact forIn h _ b

theorem foldlM {k : β → α → M β} (h : ∀ b a, Keep (k b a)) : ∀ (l : List α) (b : β), Keep (l.foldlM k b)
  | [], b => by rw [List.foldlM_nil]; exact pure b
  | a :: l, b => by rw [List.foldlM_cons]; exact bind (h b a) fun b => foldlM h l b

/-- A change of the other fields. -/
theorem set {u : St} (ha : u.atoms = s.atoms) (hr : u.rels = s.rels) (hn : u.need = s.need) : T s (MonadStateOf.set u : M PUnit) fun _ _ => True := by
  refine T.ok fun ok => ?_
  have h := ok.more (t := u) ha hr (by rw [hn]) fun {x} hx => by
    have e : ∀ z, u.Needs z ↔ s.Needs z := fun z => by rw [St.Needs, St.Needs, hn]
    simpa only [e] using ok.near ((e x).1 hx)
  exact T.set h.1 (fun _ => h.2) trivial

end Keep

/-- `get` first. -/
theorem keep_get {k : St → M α} (h : ∀ s, T s (k s) fun _ _ => True) : Keep (MonadState.get >>= k) := fun s => get_spec (h s)

/-- Runs that change nothing. -/
theorem mkF_same (n d : Poly) : T s (mkF n d) fun _ t => t = s := by
  intro f t e ok
  unfold mkF at e
  simp only [bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, pure, Except.bind, Except.pure] at e
  have : t = s := by
    split at e
    · cases e
    · split_ifs at e <;> cases e <;> rfl
  subst this
  exact ⟨Le.refl _, ok, rfl⟩

theorem keep_mkF (n d : Poly) : Keep (mkF n d) := fun _ => (mkF_same n d).keep
theorem keep_toE (f : Frac) : Keep (toE f) := .bind .get fun _ => .pure _
theorem keep_atom (e : Expr) : Keep (fatom e) := fun _ => (fatom_spec RelFor.none).keep
theorem keep_idx (e : Expr) : Keep (atomIdx e) := fun _ => (atomIdx_spec RelFor.none).keep

theorem keep_relF (n d : Poly) : Keep (relF n d) := by
  unfold relF
  refine .bind .get fun s => ?_
  dsimp only
  split_ifs <;> first | exact .pure _ | exact .throw _ | exact keep_mkF _ _

theorem keep_slim (a : Frac) : Keep (slim a) := by
  have h (v : ℕ) (g : Frac) : Keep (rational v g) := by
    unfold rational
    split
    · exact .bind (fun _ => (assumeNe_spec _).keep) fun _ => keep_mkF _ _
    · exact .pure _
  unfold slim
  split_ifs
  · exact .pure _
  · exact .bind .get fun _ => .bind (.foldlM (fun _ _ => h _ _) _ _) fun _ => .pure _

theorem keep_add (a b : Frac) : Keep (fadd a b) := by
  unfold fadd
  split_ifs <;> first | exact .pure _ | exact keep_mkF _ _ | exact .bind (keep_relF _ _) fun _ => keep_slim _
theorem keep_sub (a b : Frac) : Keep (fsub a b) := keep_add _ _
theorem keep_mul (a b : Frac) : Keep (fmul a b) := by
  unfold fmul
  split_ifs <;> first | exact .pure _ | exact .bind (keep_relF _ _) fun _ => keep_slim _
theorem keep_inv (a : Frac) : Keep (finv a) := by
  unfold finv
  dsimp only
  split
  · exact .bind (.throw _) fun _ => keep_get fun s => T.bind (T.need_ne _) fun _ t _ _ _ => keep_relF _ _ t
  · exact keep_get fun s => T.bind (T.need_ne _) fun _ t _ _ _ => keep_relF _ _ t
theorem keep_div (a b : Frac) : Keep (fdiv a b) := .bind (keep_inv b) fun _ => keep_mul _ _
theorem keep_pow (a : Frac) : ∀ n, Keep (fpow a n)
  | 0 => .pure _
  | 1 => .pure _
  | n + 2 => .bind (keep_pow a (n + 1)) fun _ => keep_mul _ _
theorem keep_zpow (a : Frac) (n : ℤ) : Keep (fzpow a n) := .bind (keep_pow a _) fun _ => by split_ifs <;> first | exact .pure _ | exact keep_inv _

/-! ## New entries with a relation -/

theorem settle_spec (f : Frac) : T s (settle f) fun g t => g = f ∧ ∃ y, Fr t f y := by
  have key : ∀ {t : St}, inTable s f.1 = true → Le s t → inTable t f.2 = true → (∀ u x, Le t u → u.Needs x → Poly.eval (u.V x) f.2 ≠ 0) →
      ∃ y, Fr t f y := fun {t} h1 hl h2 h3 =>
    ⟨fun x => Poly.eval (t.V x) f.1 / Poly.eval (t.V x) f.2, fun u x hu hx => ⟨h3 u x hu hx, by
      dsimp only; rw [inTable_eval h1 (hl.trans hu), inTable_eval h2 hu, inTable_eval h1 hl]⟩⟩
  refine get_spec ?_
  by_cases h1 : inTable s f.1 = true
  swap; · rw [Bool.not_eq_true] at h1; simp only [h1]; exact T.bind (Q := fun _ _ => False) T.throw fun _ _ _ _ h => h.elim
  simp only [h1, Bool.not_true, Bool.false_eq_true, ite_false]
  by_cases h2 : f.2 = PP.one
  · rw [ite_eq_right (not_not.2 h2)]
    exact T.pure ⟨rfl, key h1 (Le.refl s) (by rw [h2]; simp [inTable, PP.one]) fun u x _ _ => by rw [h2, PP.eval_one]; exact one_ne_zero⟩
  · rw [ite_eq_left h2]
    refine T.bind (Q := fun _ t => ∃ y, Fr t f y) (get_spec ?_) fun _ t _ _ h => T.pure ⟨rfl, h⟩
    split_ifs with h3
    · refine fun b u e ok => ?_
      obtain ⟨h4, h5, h6⟩ := T.need_ne f.2 b u e ok
      refine ⟨h4, h5, key h1 h4 (inTable_iff.2 fun p hp => (inTable_iff.1 h3 p hp).trans (by simpa using h4.atoms.length_le)) fun v x hv hx => ?_⟩
      rw [inTable_eval h3 (h4.trans hv)]
      exact hx _ (hv.need h6)
    · exact T.throw

theorem keep_root (f : Frac) (q : ℕ) : Keep (rootAtom f q) := fun s => by
  refine T.bind (settle_spec f) fun g t _ _ ⟨e, y, hf⟩ => ?_
  subst e
  exact T.bind (toE_spec hf) fun e u hl _ he => (fatom_spec (RelFor.of (hf.mono hl) fun x hx hg => by rw [root_pow hg, (he hx).2])).keep

/-- The root of an expression `p` that is taken to be positive, from the fraction `r` for `p` over the table. -/
theorem declared_spec {p : Expr} {r : Poly × Poly} (h : toRF s.atoms.toList p = some r) (hl : Le s t) (q : ℕ) :
    T t (mkF r.1 r.2) fun g u => u = t ∧ (g.2 = PP.one → RelFor t (root p q) (some (q, g.1, PP.one))) := by
  refine fun g u e ok => ?_
  have e0 := (mkF_same r.1 r.2 g u e ok).2.2
  subst e0
  refine ⟨Le.refl _, ok, rfl, fun h1 a n d e' v x hv hx hg => ?_⟩
  cases e'
  -- the same run with the assumption that `p` is defined
  let t' : St := { u with need := .good p :: u.need }
  have hrun : mkF r.1 r.2 t' = .ok (g, t') := by
    unfold mkF at e ⊢
    simp only [bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, pure, Except.bind, Except.pure] at e ⊢
    dsimp only [t']
    split at e
    · cases e
    · next hd =>
      rw [ite_eq_right hd]
      split_ifs at e ⊢ <;> cases e <;> rfl
  have ok' : Ok t' := (ok.more (t := t') rfl rfl (fun _ => List.mem_cons_of_mem _) fun {x} hx => by
    obtain ⟨h1, h2⟩ := St.Needs.cons.1 hx
    filter_upwards [eventually_good p h1, ok.near h2] with z h3 h4 using St.Needs.cons.2 ⟨h3, h4⟩).2
  have hr : Fr t' (r.1, r.2) (eval p) := fun w z hw hz =>
    have := eval_toRF_of p (V_idx w z) (hz _ (hw.need List.mem_cons_self)) (toRF_prefix (hl.atoms.trans hw.atoms) p h)
    ⟨this.1, this.2.symm⟩
  have hF := (mkF_spec hr g t' hrun ok').2.2 { v with need := .good p :: v.need } x
    ⟨hv.atoms, hv.rels, List.cons_subset_cons _ hv.need⟩ (St.Needs.cons.2 ⟨hg.1, hx⟩)
  have e1 : ({ v with need := .good p :: v.need } : St).V x = v.V x := rfl
  rw [e1, h1, PP.eval_one, div_one] at hF
  exact ⟨by rw [PP.eval_one, mul_one, root_pow hg, hF.2], by rw [PP.eval_one]; exact one_ne_zero⟩

theorem keep_rootRat {c : ℚ} (hc : 0 < c) {q : ℕ} (hq : q ≠ 0) : Keep (rootRat c q) := fun _ => (rootRat_spec hc (Nat.pos_of_ne_zero hq)).keep
theorem keep_sqrtRat {c : ℚ} (hc : 0 < c) : Keep (sqrtRat c) := fun _ => (sqrtRat_spec hc).keep

theorem keep_fracRootAux : ∀ (n : ℕ) (f : Frac) (q : ℕ), Keep (fracRootAux n f q)
  | 0, f, q => keep_root f q
  | n + 1, f, q => by
    unfold fracRootAux
    dsimp only
    by_cases h1 : q = 1
    · rw [ite_eq_left h1]; exact .pure _
    rw [ite_eq_right h1]
    by_cases h2 : q = 0
    · rw [ite_eq_left h2]; exact fun _ => T.bind (Q := fun _ _ => False) T.throw fun _ _ _ _ h => h.elim
    rw [ite_eq_right h2]
    by_cases h3 : f.1 = []
    · rw [ite_eq_left h3]; exact .pure _
    rw [ite_eq_right h3]
    split
    · next c hc =>
      split_ifs with h4
      · exact keep_rootRat h4 h2
      · exact .throw _
    refine keep_get fun s => ?_
    refine T.bind (keep_rootRat (div_pos (PP.content_pos _) (PP.content_pos _)) h2 s) fun r t l1 _ _ => ?_
    refine T.bind (keep_mkF _ _ t) fun _ t l2 _ _ => T.bind (keep_mul _ _ t) fun out t l3 _ _ => ?_
    have hl := (l1.trans l2).trans l3
    refine T.ite (fun _ => T.pure trivial) fun _ => ?_
    refine T.bind (Q := fun _ _ => True) ?_ fun r u _ _ _ => ?_
    · refine T.mono (T.forIn (I := fun _ _ => True) _ _ _ trivial fun p _ b u l4 _ => ?_) fun _ _ _ _ _ => trivial
      split
      · next rp hrp =>
        refine T.bind (declared_spec hrp (hl.trans l4) q) fun g v _ _ ⟨e, hg⟩ => ?_
        subst e
        refine T.ite (fun h5 => T.ite (fun _ => ?_) fun _ => T.pure trivial) fun _ => T.pure trivial
        · refine T.bind (fatom_spec (hg h5.1)).keep fun _ v _ _ _ => ?_
          exact T.keep (Q := fun _ _ => True) (Keep.bind (keep_mkF _ _) (fun _ => .bind (keep_zpow _ _) fun _ => .bind (keep_mul _ _) fun _ =>
            .bind (keep_fracRootAux n _ q) fun _ => .bind (keep_mul _ _) fun _ => .pure _) v)
      · exact T.pure trivial
    · split
      · exact T.pure trivial
      · refine Keep.bind (keep_toE _) (fun e => ?_) u
        split
        · exact .bind (keep_atom _) fun _ => keep_mul _ _
        · exact .bind (keep_root _ _) fun _ => keep_mul _ _

theorem keep_fracRoot (f : Frac) (q : ℕ) : Keep (fracRoot f q) := keep_fracRootAux 12 f q

/-! ## Real and imaginary parts -/

theorem Keep.ite {c : Prop} [Decidable c] {a b : M α} (h : c → Keep a) (h' : ¬c → Keep b) : Keep (if c then a else b) := fun s =>
  .ite (fun hc => h hc s) fun hc => h' hc s

/-- `have j := v; b` at the head of a program: a join point `j` is proved once, and then only that is known of it. -/
elab "keep_have" : tactic => do
  let g ← Lean.Elab.Tactic.getMainGoal
  let gs ← g.withContext do
    let t ← Lean.instantiateMVars (← g.getType)
    let .app k (.letE n ty v b _) := t | throwError "no `have`"
    let (j, g) ← (← g.replaceTargetDefEq (.letE n ty v (.app k b) false)).intro n
    let p ← g.withContext do Lean.Meta.forallTelescope ty fun xs r => do
      if r.getAppFn.constName? != some ``M then pure none
      else some <$> do Lean.Meta.mkForallFVars xs (← Lean.Meta.mkAppM ``Keep #[(Lean.mkAppN (.fvar j) xs)])
    match p with
    | none => pure [← g.clearValue j]
    | some p =>
      let h ← Lean.Meta.mkFreshExprSyntheticOpaqueMVar (← Lean.Core.betaReduce (p.replaceFVar (.fvar j) v))
      let (_, g) ← (← g.assert `hj p h).intro1P
      pure [h.mvarId!, ← g.clearValue j]
  Lean.Elab.Tactic.replaceMainGoal (← gs.mapM fun g => do pure (← g.intros).2)

/-- Goes through a program whose steps all keep the relations. -/
macro "keep" : tactic => `(tactic| repeat' with_reducible_and_instances first
  | keep_have
  | exact .pure _ | exact .throw _ | exact .get | exact keep_mkF _ _ | exact keep_toE _ | exact keep_atom _ | exact keep_idx _
  | exact keep_add _ _ | exact keep_sub _ _ | exact keep_mul _ _ | exact keep_inv _ | exact keep_div _ _ | exact keep_pow _ _
  | exact keep_zpow _ _ | exact keep_root _ _ | exact keep_fracRoot _ _ | exact keep_sqrtRat (by norm_num)
  | refine .bind ?_ fun _ => ?_ | refine .ite (fun _ => ?_) fun _ => ?_ | refine .forIn (fun _ _ => ?_) _ _
  | refine .forInRange (fun _ _ => ?_) _ _ | refine .foldlM (fun _ _ => ?_) _ _
  | apply_assumption -exfalso -symm | split)

theorem keep_logPoly (p : Poly) : Keep (logPoly p) := by unfold logPoly; keep
theorem keep_logFrac (f : Frac) : Keep (logFrac f) := .bind (keep_logPoly _) fun _ => .bind (keep_logPoly _) fun _ => keep_sub _ _
theorem keep_mqF (a : MQ) : Keep (mqF a) := .foldlM (fun f t => by
  split_ifs with h
  · exact .throw _
  · exact .bind (keep_sqrtRat (by exact_mod_cast Nat.pos_of_ne_zero h)) fun _ => keep_add _ _) _ _
theorem keep_upF (i : ℕ) (p : UP) : Keep (upF i p) := .foldlM (fun _ c => .bind (keep_mul _ _) fun _ => .bind (keep_mqF c) fun _ => keep_add _ _) _ _
theorem keep_oddFn (g : Fn) (f : Frac) : Keep (oddFn g f) := by unfold oddFn; keep

theorem keep_argF (P Q D : Poly) : Keep (argF P Q D) := by
  have h1 := keep_oddFn
  have h2 := keep_upF
  unfold argF
  keep
theorem keep_logReal (f : Frac) : Keep (logReal f) := by
  have h1 := keep_oddFn
  have h2 := keep_logFrac
  have h3 {c : ℚ} (h : 0 < c) := keep_rootRat h two_ne_zero
  unfold logReal
  keep

theorem keep_argOf (f : Frac) : Keep (argOf f) := by
  unfold argOf
  refine .bind (keep_toE _) fun _ => ?_
  keep_have
  refine keep_get fun s => ?_
  split
  · exact T.pure trivial
  · exact T.ite (fun _ => T.pure trivial) fun _ => T.bind (Keep.set rfl rfl rfl) fun _ _ _ _ _ => T.pure trivial
theorem keep_absBase (a : Expr) : Keep (absBase a) := by
  unfold absBase
  refine keep_get fun s => ?_
  split
  · exact T.throw
  · refine T.bind (mkF_same _ _) fun b t _ _ e => ?_
    subst e
    exact T.ite (fun _ => T.pure trivial) fun _ => T.ite (fun _ => T.pure trivial) fun _ => T.ite
      (fun _ => T.bind (Keep.set rfl rfl rfl) fun _ _ _ _ _ => T.pure trivial) fun _ => T.bind (Keep.set rfl rfl rfl) fun _ _ _ _ _ => T.pure trivial
theorem keep_expReal (f : Frac) : Keep (expReal f) := by
  have h1 := keep_argOf
  have h2 := keep_absBase
  unfold expReal
  keep
theorem keep_scOf (b : Expr) : Keep (scOf b) := by
  have h (b : Expr) : Keep (scOf.atom b) := fun s => by
    unfold scOf.atom
    exact T.bind (atomIdx_spec RelFor.none) fun i t _ _ ⟨h1, h2⟩ => T.bind (fatom_spec (relFor_cos h1 h2)).keep fun _ _ _ _ _ => T.pure trivial
  unfold scOf
  keep
theorem keep_sinCos (f : Frac) : Keep (sinCos f) := by
  have h1 := keep_argOf
  have h2 := keep_scOf
  unfold sinCos
  keep

theorem keep_cadd (a b : C) : Keep (cadd a b) := by unfold cadd; keep
theorem keep_cmul (a b : C) : Keep (cmul a b) := by unfold cmul; keep
theorem keep_cinv (a : C) : Keep (cinv a) := by unfold cinv; keep
theorem keep_cpow (a : C) : ∀ n, Keep (cpow a n)
  | 0 => .pure _
  | 1 => .pure _
  | n + 2 => .bind (keep_cpow a (n + 1)) fun _ => keep_cmul _ _
theorem keep_clog (a : C) : Keep (clog a) := by
  have h1 := keep_logReal
  have h2 := keep_logFrac
  have h3 := keep_argF
  unfold clog
  keep

theorem keep_ev (a : CExpr) : Keep (ev a) := by
  have h1 := keep_cadd
  have h2 := keep_cmul
  have h3 := keep_cinv
  have h4 := keep_cpow
  have h5 := keep_clog
  have h6 := keep_expReal
  have h7 := keep_sinCos
  have h8 {c : ℚ} {q : ℕ} (h : c < 0 ∧ q = 2) := keep_rootRat (neg_pos.2 h.1) two_ne_zero
  fun_induction ev a <;> keep

theorem keep_valueOf (f : Expr) (A : CExpr) : Keep (valueOf f A) := .bind (fun s _ t e ok => by
  split at e <;> cases e
  · next s' _ => exact Keep.set (s := s) (u := { s with pos := s'.pos }) rfl rfl rfl _ _ rfl ok
  · exact ⟨Le.refl _, ok, trivial⟩) fun _ => keep_ev A

/-! ## The whole way -/

/-- What a run gives, with the run itself. -/
theorem T.run {m : M α} {Q : α → St → Prop} (h : T s m Q) : T s m fun a t => m s = .ok (a, t) ∧ Q a t := fun a t e ok =>
  have ⟨h1, h2, h3⟩ := h a t e ok; ⟨h1, h2, e, h3⟩

/-- **From the start to the printed expression**: where `written` gives `F`, the real part `v.1` (and with `both` the imaginary part
`v.2`) has a value wherever the conditions that the run collects hold, and `F` is that value up to a locally constant function. -/
theorem written_spec (f : Expr) (A : CExpr) (both : Bool) :
    T s (written f A both) fun F t => ∃ v u, valueOf f A s = .ok (v, u) ∧ ∃ y, Fr t v.1 y ∧ (Near t F y ∨
      both = true ∧ ∃ z, Fr t v.2 z ∧ ∃ a b, F = sadd a (smulE (root (const (-1)) 2) b) ∧ Near t a y ∧ Near t b z) := by
  refine T.bind (keep_valueOf f A s).run fun v u _ _ ⟨h0, _⟩ => T.bind (settle_spec _) fun g t _ _ ⟨e, y, hy⟩ => ?_
  subst e
  refine T.ite (fun _ => (assemble_spec hy).mono fun F t' hl _ h => ⟨v, u, h0, y, hy.mono hl, .inl h⟩) fun hb => ?_
  have hb : both = true := by revert hb; cases both <;> simp
  refine T.bind (settle_spec _) fun g t1 l1 _ ⟨e, z, hz⟩ => ?_
  subst e
  have key {a : Expr} {t2 : St} (l2 : Le t1 t2) (ha : Near t2 a y) :
      T t2 (do pure (sadd a (smulE (root (const (-1)) 2) (← assemble v.2)))) fun F t =>
      ∃ v u, valueOf f A s = .ok (v, u) ∧ ∃ y, Fr t v.1 y ∧ (Near t F y ∨
        both = true ∧ ∃ z, Fr t v.2 z ∧ ∃ a b, F = sadd a (smulE (root (const (-1)) 2) b) ∧ Near t a y ∧ Near t b z) :=
    T.bind (assemble_spec (hz.mono l2)) fun b t3 l3 _ hb' => T.pure
      ⟨v, u, h0, y, ((hy.mono l1).mono l2).mono l3, .inr ⟨hb, z, (hz.mono l2).mono l3, a, b, rfl, ha.mono l3, hb'⟩⟩
  refine T.ite (fun h => T.bind (Q := fun a t => Near t a y) (T.pure (E.near fun {x} hx => ?_)) fun _ _ l2 _ => key l2) fun _ =>
    T.bind (assemble_spec (hy.mono l1)) fun _ _ l2 _ => key l2
  rw [(hy.mono l1).num_zero h hx]; simpa using Is.const x 0

/-- `written_spec` for a run that ends: where the collected conditions hold and the real part `y` has a derivative, `F` has the same one. -/
theorem written_hasDerivAt (ha : s.atoms = #[var]) (hr : s.rels = #[none]) (hn : s.need = []) {f F : Expr} {A : CExpr}
    (h : written f A false s = .ok (F, t)) :
    ∃ v u, valueOf f A s = .ok (v, u) ∧ ∃ y, Fr t v.1 y ∧ ∀ x d, t.Needs x → HasDerivAt y d x → HasDerivAt (eval F) d x := by
  obtain ⟨_, ok, v, u, h0, y, hy, h1 | ⟨h1, _⟩⟩ := written_spec f A false F t h (.start ha hr hn)
  · exact ⟨v, u, h0, y, hy, fun x d hx hd => Near.hasDerivAt ok h1 hx hd⟩
  · cases h1

end AntiderivCheck.RealForm
