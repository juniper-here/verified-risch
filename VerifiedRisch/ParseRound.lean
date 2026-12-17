import VerifiedRisch.ParseDef

/-!
# Reading the printout returns the formula

`parseToks_toks`: `parseToks e.toks = some e`. The proof is by induction on the formula: the
statement `Good e` is that the atom parser, with enough fuel (`need e`), reads `e.toks` and stops
right after, whatever follows. The levels above `atom` (`power`, `unary`, `term`, `expr`) pass an
atom through when the next token is not one of their operators.
-/

namespace VerifiedRisch.Parse

open Tok

/-- The fuel that reading a formula needs. -/
def Syn.need : Syn → ℕ
  | .num _ | .var | .cst _ => 1
  | .neg a | .app _ a => a.need + 7
  | .add a b | .sub a b | .mul a b | .div a b | .pow a b => max a.need b.need + 7

/-- The first token of the rest is none of `ops`. -/
def Free (ops : List Tok) (r : List Tok) : Prop := ∀ t, r.head? = some t → t ∉ ops

lemma free_nil (ops : List Tok) : Free ops [] := fun t h ↦ by simp at h

lemma free_cons {ops : List Tok} {t : Tok} (r : List Tok) (h : t ∉ ops) : Free ops (t :: r) :=
  fun u hu ↦ by simp only [List.head?_cons, Option.some.injEq] at hu; exact hu ▸ h

/-- The atom parser reads the printout of `e` and stops, with enough fuel. -/
def Good (e : Syn) : Prop :=
  ∀ (F : ℕ) (r : List Tok), e.need ≤ F → parseAtom F (e.toks ++ r) = some (e, r)

lemma Free.mono {ops ops' : List Tok} {r : List Tok} (h : Free ops r)
    (hs : ∀ t ∈ ops', t ∈ ops) : Free ops' r := fun t ht hm ↦ h t ht (hs t hm)

lemma termLoop_stop {F : ℕ} {x : Syn} {r : List Tok} (hF : 1 ≤ F) (hr : Free [times, slash] r) :
    termLoop F x r = some (x, r) := by
  obtain ⟨g, rfl⟩ : ∃ g, F = g + 1 := ⟨F - 1, by omega⟩
  cases r with
  | nil => rfl
  | cons t r =>
    have := hr t rfl
    cases t <;> simp_all [termLoop]

lemma exprLoop_stop {F : ℕ} {x : Syn} {r : List Tok} (hF : 1 ≤ F) (hr : Free [plus, minus] r) :
    exprLoop F x r = some (x, r) := by
  obtain ⟨g, rfl⟩ : ∃ g, F = g + 1 := ⟨F - 1, by omega⟩
  cases r with
  | nil => rfl
  | cons t r =>
    have := hr t rfl
    cases t <;> simp_all [exprLoop]

section Levels

variable {a : Syn} (Ga : Good a)

include Ga

lemma power_good {F : ℕ} {r : List Tok} (hF : a.need + 1 ≤ F) (hr : Free [caret] r) :
    parsePower F (a.toks ++ r) = some (a, r) := by
  obtain ⟨g, rfl⟩ : ∃ g, F = g + 1 := ⟨F - 1, by omega⟩
  rw [parsePower, Ga g r (by omega)]
  cases r with
  | nil => rfl
  | cons t r =>
    have := hr t rfl
    cases t <;> simp_all

lemma unary_good {F : ℕ} {r : List Tok} (hF : a.need + 2 ≤ F) (hr : Free [caret] r) :
    parseUnary F (a.toks ++ r) = some (a, r) := by
  obtain ⟨g, rfl⟩ : ∃ g, F = g + 1 := ⟨F - 1, by omega⟩
  have h := power_good Ga (F := g) (r := r) (by omega) hr
  cases a <;> simp_all [parseUnary, Syn.toks]

lemma term_good {F : ℕ} {r : List Tok} (hF : a.need + 3 ≤ F) (hr : Free [caret, times, slash] r) :
    parseTerm F (a.toks ++ r) = some (a, r) := by
  obtain ⟨g, rfl⟩ : ∃ g, F = g + 1 := ⟨F - 1, by omega⟩
  rw [parseTerm, unary_good Ga (by omega) (hr.mono (by decide))]
  exact termLoop_stop (by omega) (hr.mono (by decide))

lemma expr_good {F : ℕ} {r : List Tok} (hF : a.need + 4 ≤ F)
    (hr : Free [caret, times, slash, plus, minus] r) :
    parseExpr F (a.toks ++ r) = some (a, r) := by
  obtain ⟨g, rfl⟩ : ∃ g, F = g + 1 := ⟨F - 1, by omega⟩
  rw [parseExpr, term_good Ga (by omega) (hr.mono (by decide))]
  exact exprLoop_stop (by omega) (hr.mono (by decide))

end Levels

lemma toks_ne_minus (a : Syn) (r : List Tok) : ∀ ts, a.toks ++ r ≠ minus :: ts := by
  intro ts; cases a <;> simp [Syn.toks]

lemma unary_pass {f : ℕ} {x : List Tok} (h : ∀ ts, x ≠ minus :: ts) :
    parseUnary (f + 1) x = parsePower f x := by
  cases x with
  | nil => rfl
  | cons t x => cases t <;> first | rfl | exact absurd rfl (h x)

section Binary

variable {a b : Syn} (Ga : Good a) (Gb : Good b) {r : List Tok}

include Ga Gb

lemma expr_add {F : ℕ} (hF : max a.need b.need + 6 ≤ F) :
    parseExpr F (a.toks ++ plus :: (b.toks ++ rp :: r)) = some (.add a b, rp :: r) := by
  obtain ⟨g, rfl⟩ : ∃ g, F = g + 1 := ⟨F - 1, by omega⟩
  obtain ⟨h, rfl⟩ : ∃ h, g = h + 1 := ⟨g - 1, by omega⟩
  rw [parseExpr, term_good Ga (by omega) (free_cons _ (by decide))]
  simp only [Option.bind_eq_bind, Option.bind_some, exprLoop]
  rw [term_good Gb (by omega) (free_cons _ (by decide))]
  exact exprLoop_stop (by omega) (free_cons _ (by decide))

lemma expr_sub {F : ℕ} (hF : max a.need b.need + 6 ≤ F) :
    parseExpr F (a.toks ++ minus :: (b.toks ++ rp :: r)) = some (.sub a b, rp :: r) := by
  obtain ⟨g, rfl⟩ : ∃ g, F = g + 1 := ⟨F - 1, by omega⟩
  obtain ⟨h, rfl⟩ : ∃ h, g = h + 1 := ⟨g - 1, by omega⟩
  rw [parseExpr, term_good Ga (by omega) (free_cons _ (by decide))]
  simp only [Option.bind_eq_bind, Option.bind_some, exprLoop]
  rw [term_good Gb (by omega) (free_cons _ (by decide))]
  exact exprLoop_stop (by omega) (free_cons _ (by decide))

lemma expr_mul {F : ℕ} (hF : max a.need b.need + 6 ≤ F) :
    parseExpr F (a.toks ++ times :: (b.toks ++ rp :: r)) = some (.mul a b, rp :: r) := by
  obtain ⟨g, rfl⟩ : ∃ g, F = g + 1 := ⟨F - 1, by omega⟩
  obtain ⟨h, rfl⟩ : ∃ h, g = h + 1 := ⟨g - 1, by omega⟩
  obtain ⟨i, rfl⟩ : ∃ i, h = i + 1 := ⟨h - 1, by omega⟩
  rw [parseExpr, parseTerm, unary_good Ga (by omega) (free_cons _ (by decide))]
  simp only [Option.bind_eq_bind, Option.bind_some, termLoop]
  rw [unary_good Gb (by omega) (free_cons _ (by decide))]
  simp only [Option.bind_some]
  rw [termLoop_stop (by omega) (free_cons _ (by decide))]
  exact exprLoop_stop (by omega) (free_cons _ (by decide))

lemma expr_div {F : ℕ} (hF : max a.need b.need + 6 ≤ F) :
    parseExpr F (a.toks ++ slash :: (b.toks ++ rp :: r)) = some (.div a b, rp :: r) := by
  obtain ⟨g, rfl⟩ : ∃ g, F = g + 1 := ⟨F - 1, by omega⟩
  obtain ⟨h, rfl⟩ : ∃ h, g = h + 1 := ⟨g - 1, by omega⟩
  obtain ⟨i, rfl⟩ : ∃ i, h = i + 1 := ⟨h - 1, by omega⟩
  rw [parseExpr, parseTerm, unary_good Ga (by omega) (free_cons _ (by decide))]
  simp only [Option.bind_eq_bind, Option.bind_some, termLoop]
  rw [unary_good Gb (by omega) (free_cons _ (by decide))]
  simp only [Option.bind_some]
  rw [termLoop_stop (by omega) (free_cons _ (by decide))]
  exact exprLoop_stop (by omega) (free_cons _ (by decide))

lemma expr_pow {F : ℕ} (hF : max a.need b.need + 6 ≤ F) :
    parseExpr F (a.toks ++ caret :: (b.toks ++ rp :: r)) = some (.pow a b, rp :: r) := by
  obtain ⟨g, rfl⟩ : ∃ g, F = g + 1 := ⟨F - 1, by omega⟩
  obtain ⟨h, rfl⟩ : ∃ h, g = h + 1 := ⟨g - 1, by omega⟩
  obtain ⟨i, rfl⟩ : ∃ i, h = i + 1 := ⟨h - 1, by omega⟩
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  rw [parseExpr, parseTerm, unary_pass (toks_ne_minus _ _), parsePower, Ga j _ (by omega)]
  simp only [Option.bind_eq_bind, Option.bind_some]
  rw [unary_good Gb (by omega) (free_cons _ (by decide))]
  simp only [Option.bind_some]
  rw [termLoop_stop (by omega) (free_cons _ (by decide))]
  exact exprLoop_stop (by omega) (free_cons _ (by decide))

end Binary

lemma expr_neg {a : Syn} (Ga : Good a) {r : List Tok} {F : ℕ} (hF : a.need + 5 ≤ F) :
    parseExpr F (minus :: (a.toks ++ rp :: r)) = some (.neg a, rp :: r) := by
  obtain ⟨g, rfl⟩ : ∃ g, F = g + 1 := ⟨F - 1, by omega⟩
  obtain ⟨h, rfl⟩ : ∃ h, g = h + 1 := ⟨g - 1, by omega⟩
  obtain ⟨i, rfl⟩ : ∃ i, h = i + 1 := ⟨h - 1, by omega⟩
  rw [parseExpr, parseTerm, parseUnary, unary_good Ga (by omega) (free_cons _ (by decide))]
  simp only [Option.bind_eq_bind, Option.bind_some]
  rw [termLoop_stop (by omega) (free_cons _ (by decide))]
  exact exprLoop_stop (by omega) (free_cons _ (by decide))

/-- **Every formula is read back by the atom parser.** -/
theorem good_all (e : Syn) : Good e := by
  induction e with
  | num n =>
    intro F r hF
    obtain ⟨g, rfl⟩ : ∃ g, F = g + 1 := ⟨F - 1, by simp [Syn.need] at hF; omega⟩
    simp [parseAtom, Syn.toks]
  | var =>
    intro F r hF
    obtain ⟨g, rfl⟩ : ∃ g, F = g + 1 := ⟨F - 1, by simp [Syn.need] at hF; omega⟩
    simp [parseAtom, Syn.toks]
  | cst c =>
    intro F r hF
    obtain ⟨g, rfl⟩ : ∃ g, F = g + 1 := ⟨F - 1, by simp [Syn.need] at hF; omega⟩
    simp [parseAtom, Syn.toks]
  | neg a ih =>
    intro F r hF
    simp only [Syn.need] at hF
    obtain ⟨g, rfl⟩ : ∃ g, F = g + 1 := ⟨F - 1, by omega⟩
    have := expr_neg ih (r := r) (F := g) (by omega)
    simp [parseAtom, Syn.toks, this]
  | app f a ih =>
    intro F r hF
    simp only [Syn.need] at hF
    obtain ⟨g, rfl⟩ : ∃ g, F = g + 1 := ⟨F - 1, by omega⟩
    have := expr_good ih (F := g) (r := rp :: r) (by omega) (free_cons _ (by decide))
    simp [parseAtom, Syn.toks, this]
  | add a b iha ihb =>
    intro F r hF
    simp only [Syn.need] at hF
    obtain ⟨g, rfl⟩ : ∃ g, F = g + 1 := ⟨F - 1, by omega⟩
    have := expr_add iha ihb (r := r) (F := g) (by omega)
    simp [parseAtom, Syn.toks, this]
  | sub a b iha ihb =>
    intro F r hF
    simp only [Syn.need] at hF
    obtain ⟨g, rfl⟩ : ∃ g, F = g + 1 := ⟨F - 1, by omega⟩
    have := expr_sub iha ihb (r := r) (F := g) (by omega)
    simp [parseAtom, Syn.toks, this]
  | mul a b iha ihb =>
    intro F r hF
    simp only [Syn.need] at hF
    obtain ⟨g, rfl⟩ : ∃ g, F = g + 1 := ⟨F - 1, by omega⟩
    have := expr_mul iha ihb (r := r) (F := g) (by omega)
    simp [parseAtom, Syn.toks, this]
  | div a b iha ihb =>
    intro F r hF
    simp only [Syn.need] at hF
    obtain ⟨g, rfl⟩ : ∃ g, F = g + 1 := ⟨F - 1, by omega⟩
    have := expr_div iha ihb (r := r) (F := g) (by omega)
    simp [parseAtom, Syn.toks, this]
  | pow a b iha ihb =>
    intro F r hF
    simp only [Syn.need] at hF
    obtain ⟨g, rfl⟩ : ∃ g, F = g + 1 := ⟨F - 1, by omega⟩
    have := expr_pow iha ihb (r := r) (F := g) (by omega)
    simp [parseAtom, Syn.toks, this]

lemma need_le (e : Syn) : e.need ≤ 7 * e.toks.length := by
  induction e <;> simp [Syn.need, Syn.toks] <;> omega

/-- **Reading the printout returns the formula.** -/
theorem parseToks_toks (e : Syn) : parseToks e.toks = some e := by
  have h := expr_good (good_all e) (F := 7 * e.toks.length + 7) (r := []) (by
    have := need_le e; omega) (free_nil _)
  rw [List.append_nil] at h
  simp [parseToks, h]

end VerifiedRisch.Parse
