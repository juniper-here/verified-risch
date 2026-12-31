import AntiderivCheck.RealForm.Align

/-!
# Answers that carry their proof, and untrusted rewriting of them

`Answer f` is an expression with the proof that its derivative is `f`, and with points around which this holds
(`Answer.near`). `Answer.replace` and `Answer.whole` take an expression from any source: if the derivative check accepts it, it
is shorter, and it still holds around one of these points, it is used; otherwise the answer stays.
-/

namespace AntiderivCheck

open Expr RealForm Topology

set_option linter.unusedSectionVars false
variable [ParVal]

/-- An antiderivative of `f`: `F′ = f` where `F` and `f` are good, the expressions in `pos` (the choices of root branches) are
positive, and the summands `dom` of earlier forms of the answer are good. All of this holds at the points `pts`, of which there
is at least one. -/
structure Answer (f : Expr) where
  F : Expr
  pos : List Expr
  dom : List Expr
  pts : List ℚ
  correct : ∀ [ParVal], ∀ x : ℝ, PosOK { pos := pos } x → (∀ e ∈ dom, Good e x) → Good F x → Good f x →
    HasDerivAt (fun y => eval F y) (eval f x) x
  valid : ∀ x₀ ∈ pts, validAt pos (F :: f :: dom) x₀ = true
  pts_ne : pts ≠ []

namespace Answer

/-- **What an answer means**: `F′ = f` on a neighbourhood of each of its points. -/
theorem near {f : Expr} (a : Answer f) {x₀ : ℚ} (h : x₀ ∈ a.pts) :
    ∀ᶠ y in 𝓝 (x₀ : ℝ), HasDerivAt (fun z => eval a.F z) (eval f y) y :=
  (eventually_validAt (a.valid x₀ h)).mono fun y hy =>
    a.correct y hy.2 (fun e he => hy.1 e (by simp [he])) (hy.1 _ (by simp)) (hy.1 _ (by simp))

/-- An answer from a proof of correctness, if it holds around one of the points `l`. -/
def mk? {f : Expr} (l : List ℚ) (F : Expr) (pos dom : List Expr)
    (h : ∀ [ParVal], ∀ x : ℝ, PosOK { pos := pos } x → (∀ e ∈ dom, Good e x) → Good F x → Good f x →
      HasDerivAt (fun y => eval F y) (eval f x) x) : Option (Answer f) :=
  if hl : l.filter (validAt pos (F :: f :: dom)) = [] then none else
    some ⟨F, pos, dom, l.filter (validAt pos (F :: f :: dom)), h, fun _ hx => (List.mem_filter.1 hx).2, hl⟩

/-- The answer of the real-form stage for `A`, if the bounds find a point where it holds. -/
def ofAligned (f : Expr) (A : CExpr) (fuel : ℕ) (c : Conv) : Except String (Answer f) :=
  match h : realForm f A fuel c with
  | .error e => .error e
  | .ok r =>
    if hr : r.ok = true then
      match mk? r.pts r.F r.cfg.pos [] fun _ hP _ hF hf => hasDerivAt_of_realForm h hr hP hF hf with
      | some a => .ok a
      | none => .error "no real point found"
    else .error "unchecked"

/-- The answer of the real-form stage, through the logs and roots of `f`; then also with the inverse functions of `f` in one piece. -/
def ofRealForm (f : Expr) (A : CExpr) (fuel : ℕ := 12) (c : Conv := {}) : Except String (Answer f) :=
  let a := align f A c.pts
  match ofAligned f a.1 fuel { c with pts := a.2 } with
  | .ok r => .ok r
  | .error e =>
    let b := align f A c.pts true
    if b.1 = a.1 then .error e else ofAligned f b.1 fuel { c with pts := b.2 }

def print {f : Expr} (a : Answer f) (c : Conv := {}) : String := printWith a.F a.pos c

/-! ## Replacing one summand -/

/-- The summands of an expression. -/
def terms : Expr → List Expr
  | add a b => terms a ++ terms b
  | e => [e]

theorem good_plus {a b : Expr} {x : ℝ} : Good (plus a b) x ↔ Good a x ∧ Good b x := by
  unfold plus; split_ifs with h h <;> simp [Good, h]

/-- Replace the first summand equal to `t` by `s`. -/
def replaceTerm (t s : Expr) : Expr → Option Expr
  | add a b => if add a b = t then some s else match replaceTerm t s a with
    | some a' => some (plus a' b)
    | none => (replaceTerm t s b).map (plus a)
  | e => if e = t then some s else none

theorem replaceTerm_spec {t s : Expr} : ∀ {F G : Expr}, replaceTerm t s F = some G →
    (∀ y, eval G y = eval F y - eval t y + eval s y) ∧ ∀ x, Good G x → Good s x ∧ (Good t x → Good F x) := by
  have leaf : ∀ {F G : Expr}, (if F = t then some s else none) = some G →
      (∀ y, eval G y = eval F y - eval t y + eval s y) ∧ ∀ x, Good G x → Good s x ∧ (Good t x → Good F x) := by
    intro F G h
    split_ifs at h with h1
    cases h; subst h1
    exact ⟨fun y => by ring, fun x hx => ⟨hx, id⟩⟩
  intro F
  induction F with
  | add a b iha ihb =>
    intro G h
    unfold replaceTerm at h
    split_ifs at h with h1
    · cases h; subst h1
      exact ⟨fun y => by ring, fun x hx => ⟨hx, id⟩⟩
    · split at h
      · next a' ha =>
        cases h
        obtain ⟨e, g⟩ := iha ha
        refine ⟨fun y => by simp only [eval_plus, eval, e]; ring, fun x hx => ?_⟩
        rw [good_plus] at hx
        exact ⟨(g x hx.1).1, fun ht => ⟨(g x hx.1).2 ht, hx.2⟩⟩
      · obtain ⟨b', hb, rfl⟩ := Option.map_eq_some_iff.1 h
        obtain ⟨e, g⟩ := ihb hb
        refine ⟨fun y => by simp only [eval_plus, eval, e]; ring, fun x hx => ?_⟩
        rw [good_plus] at hx
        exact ⟨(g x hx.2).1, fun ht => ⟨hx.1, (g x hx.2).2 ht⟩⟩
  | _ => intro G h; exact leaf h

/-! ## The choices of root branches for a suggestion -/

/-- More positive expressions, for the radicands of a suggestion `s` for an antiderivative of `f`. They hold at a sample point
where the ones in `pos` hold too. -/
def morePos (pos : List Expr) (f s : Expr) : List Expr :=
  let A := CExpr.complexify (pos.foldl (fun e p => add e (root p 2)) s)
  (posBasis samplePts (commonArgs f A []) f A []).1.filter (· ∉ pos)

/-- Is `s′ = f`, with the positivity assumptions `pos` and some more? The settings that passed. -/
def accept (pos : List Expr) (f s : Expr) (fuel : ℕ) :
    Option { g : Cfg // checkWith g s f fuel = true ∧ pos ⊆ g.pos } :=
  match settings f s fuel pos with
  | some ⟨g, h, e⟩ => some ⟨g, h, by rw [e]⟩
  | none =>
    let more := morePos pos f s
    if more = [] then none else match settings f s fuel (pos ++ more) with
      | some ⟨g, h, e⟩ => some ⟨g, h, by rw [e]; exact List.subset_append_left _ _⟩
      | none => none

theorem posOK_subset {l m : List Expr} {x : ℝ} (hs : l ⊆ m) (h : PosOK { pos := m } x) : PosOK { pos := l } x :=
  fun e he => h e (hs he)

/-! ## Taking suggestions -/

/-- What is minimised: the length of the printed expression. -/
def size (e : Expr) : ℕ := (toStr e).length

/-- Use `s` in place of the summand `t` if it is shorter, `s′ = t′` passes the check, and the answer still holds around one of
its points. -/
def replace {f : Expr} (a : Answer f) (t s : Expr) (fuel : ℕ := 12) : Answer f :=
  if size t ≤ size s then a else
  match h : replaceTerm t s a.F, accept a.pos (D t) s fuel with
  | some G, some ⟨g', hc, hs⟩ => (mk? a.pts G g'.pos (t :: a.dom) (by
      intro _ x hP hd hG hf
      obtain ⟨e, g⟩ := replaceTerm_spec h
      have ht : Good t x := hd t List.mem_cons_self
      have h1 := a.correct x (posOK_subset hs hP) (fun e he => hd e (List.mem_cons_of_mem _ he)) ((g x hG).2 ht) hf
      have h2 := hasDerivAt_of_checkWith hc hP (g x hG).1 (good_D t x ht)
      have h3 := (h1.sub (hasDerivAt_D t x ht)).add h2
      simp only [sub_add_cancel] at h3
      exact h3.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => by simp [e y]))).getD a
  | _, _ => a

/-- Use `s` in place of the whole answer if it is shorter, `s′ = f` passes the check, and it holds around one of the points. -/
def whole {f : Expr} (a : Answer f) (s : Expr) (fuel : ℕ := 12) : Answer f :=
  if size a.F ≤ size s then a else
  match accept a.pos f s fuel with
  | some ⟨g, hc, _⟩ => (mk? a.pts s g.pos [] fun _ hP _ hF hf => hasDerivAt_of_checkWith hc hP hF hf).getD a
  | none => a

/-- The shortest accepted one of several suggestions, each in the order of all printed forms; only those with `keep` count. `step` puts a suggestion in place of
a summand (`replace`) or of the whole answer (`whole`). -/
def best {f : Expr} (a : Answer f) (step : Expr → Answer f) (l : List Expr) (keep : Answer f → Bool := fun _ => true) : Answer f :=
  go ((l.map order).mergeSort fun s s' => size s ≤ size s')
where
  go : List Expr → Answer f
    | [] => a
    | s :: l => let b := step s; if b.F = a.F || !keep b then go l else b

end Answer

end AntiderivCheck
