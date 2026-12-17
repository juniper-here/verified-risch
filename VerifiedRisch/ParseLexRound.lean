import VerifiedRisch.ParseLex

/-!
# Reading the characters of a token list returns it

`render ts` writes every token followed by a space; `lex_render : lex (render ts) = some ts`, for
every token list.
-/

namespace VerifiedRisch.Parse

open Tok

/-- A token with a space after it. -/
def Tok.render (t : Tok) : List Char := t.chars ++ [' ']

/-- The characters of a token list. -/
def render (ts : List Tok) : List Char := ts.flatMap Tok.render

lemma takeWhile_append_stop (p : Char → Bool) (l r : List Char) (y : Char)
    (hl : ∀ x ∈ l, p x = true) (hy : p y = false) :
    (l ++ y :: r).takeWhile p = l ∧ (l ++ y :: r).dropWhile p = y :: r := by
  induction l with
  | nil => simp [hy]
  | cons x l ih =>
    have hx := hl x (by simp)
    obtain ⟨h1, h2⟩ := ih (fun z hz ↦ hl z (List.mem_cons_of_mem _ hz))
    simp [hx, h1, h2]

lemma lex_space (r : List Char) : lex (' ' :: r) = lex r := by
  simp [lex]

lemma word_chars (t : Tok) (h : (∃ c, t = .cst c) ∨ (∃ f, t = .fn f) ∨ t = .var) :
    ∃ c cs, t.chars = c :: cs ∧ c.isLower = true ∧ c.isDigit = false ∧
      ∀ x ∈ cs, x.isLower = true := by
  rcases h with ⟨c, rfl⟩ | ⟨f, rfl⟩ | rfl
  · cases c <;> exact ⟨_, _, rfl, by decide, by decide, by decide⟩
  · cases f <;> exact ⟨_, _, rfl, by decide, by decide, by decide⟩
  · exact ⟨_, _, rfl, by decide, by decide, by decide⟩

lemma lex_word (t : Tok) (h : (∃ c, t = .cst c) ∨ (∃ f, t = .fn f) ∨ t = .var) (r : List Char) :
    lex (t.render ++ r) = (lex r).map (t :: ·) := by
  obtain ⟨c, cs, hc, hl, hd, hcs⟩ := word_chars t h
  have hw := wordTok_chars t h
  rw [hc] at hw
  have hne : c ≠ ' ' := by rintro rfl; revert hl; decide
  obtain ⟨e1, e2⟩ := takeWhile_append_stop Char.isLower cs r ' ' hcs (by decide)
  have : t.render ++ r = c :: (cs ++ ' ' :: r) := by simp [Tok.render, hc]
  rw [this, lex.eq_def]
  simp only [hne, hd, hl, Bool.false_eq_true, ↓reduceIte]
  rw [e1, e2, hw, lex_space]

lemma lex_sym (t : Tok) (h : t = plus ∨ t = minus ∨ t = times ∨ t = slash ∨ t = caret ∨ t = lp ∨
    t = rp) (r : List Char) : lex (t.render ++ r) = (lex r).map (t :: ·) := by
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [Tok.render, Tok.chars, lex]

lemma lex_num (n : ℕ) (r : List Char) :
    lex ((Tok.num n).render ++ r) = (lex r).map (Tok.num n :: ·) := by
  obtain ⟨c, cs, hc⟩ : ∃ c cs, numChars n = c :: cs := by
    cases h : numChars n with
    | nil => exact absurd h (numChars_ne_nil n)
    | cons c cs => exact ⟨c, cs, rfl⟩
  have hdig := numChars_digits n
  rw [hc] at hdig
  have hcd : c.isDigit = true := hdig c (by simp)
  have hne : c ≠ ' ' := by rintro rfl; revert hcd; decide
  obtain ⟨e1, e2⟩ := takeWhile_append_stop Char.isDigit cs r ' '
    (fun x hx ↦ hdig x (List.mem_cons_of_mem _ hx)) (by decide)
  have : (Tok.num n).render ++ r = c :: (cs ++ ' ' :: r) := by simp [Tok.render, Tok.chars, hc]
  rw [this, lex.eq_def]
  simp only [hne, hcd, ↓reduceIte]
  rw [e1, e2, ← hc, valOf_numChars, lex_space]

/-- **Reading the characters of a token list returns it.** -/
theorem lex_render (ts : List Tok) : lex (render ts) = some ts := by
  induction ts with
  | nil => simp [render, lex]
  | cons t ts ih =>
    have h : render (t :: ts) = t.render ++ render ts := by simp [render]
    rw [h]
    cases t with
    | num n => rw [lex_num, ih]; rfl
    | var => rw [lex_word _ (by simp), ih]; rfl
    | cst c => rw [lex_word _ (by simp), ih]; rfl
    | fn f => rw [lex_word _ (by simp), ih]; rfl
    | plus => rw [lex_sym _ (by simp), ih]; rfl
    | minus => rw [lex_sym _ (by simp), ih]; rfl
    | times => rw [lex_sym _ (by simp), ih]; rfl
    | slash => rw [lex_sym _ (by simp), ih]; rfl
    | caret => rw [lex_sym _ (by simp), ih]; rfl
    | lp => rw [lex_sym _ (by simp), ih]; rfl
    | rp => rw [lex_sym _ (by simp), ih]; rfl

end VerifiedRisch.Parse
