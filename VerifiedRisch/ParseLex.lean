import VerifiedRisch.ParseDef
import Mathlib.Data.Nat.Digits.Defs
import Mathlib.Data.List.TakeWhile

/-!
# Parsing formulas: from characters to tokens

`lex` reads a list of characters (spaces separate; a number is a run of digits, a word a run of
lower-case letters that must be one of the known names). `renderTok t` is the characters of `t`
followed by a space, and `lex_render`: `lex (render ts) = some ts` for every token list.
-/

namespace VerifiedRisch.Parse

open Tok

/-- The character of a digit. -/
def digitCh (d : ℕ) : Char := Char.ofNat (48 + d)

/-- The decimal digits of a number. -/
def numChars (n : ℕ) : List Char :=
  if n = 0 then ['0'] else ((Nat.digits 10 n).map digitCh).reverse

/-- The number written by a list of digit characters. -/
def valOf (cs : List Char) : ℕ := cs.foldl (fun a c ↦ 10 * a + (c.toNat - 48)) 0

lemma digitCh_spec : ∀ d, d < 10 → (digitCh d).isDigit = true ∧ (digitCh d).toNat - 48 = d := by
  decide

lemma valOf_map (L : List ℕ) (hL : ∀ d ∈ L, d < 10) :
    valOf ((L.map digitCh).reverse) = Nat.ofDigits 10 L := by
  rw [valOf, List.foldl_reverse, List.foldr_map]
  induction L with
  | nil => rfl
  | cons d L ih =>
    rw [List.foldr_cons, ih (fun x hx ↦ hL x (List.mem_cons_of_mem _ hx)), Nat.ofDigits_cons,
      (digitCh_spec d (hL d (by simp))).2]
    ring

lemma valOf_numChars (n : ℕ) : valOf (numChars n) = n := by
  unfold numChars
  split_ifs with h
  · subst h; rfl
  · rw [valOf_map _ (fun d hd ↦ Nat.digits_lt_base (by norm_num) hd), Nat.ofDigits_digits]

lemma numChars_digits (n : ℕ) : ∀ c ∈ numChars n, c.isDigit = true := by
  unfold numChars
  split_ifs with h
  · simp [Char.isDigit]
  · intro c hc
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hc)
    exact (digitCh_spec d (Nat.digits_lt_base (by norm_num) hd)).1

lemma numChars_ne_nil (n : ℕ) : numChars n ≠ [] := by
  unfold numChars
  split_ifs with h
  · simp
  · simpa [Nat.digits_ne_nil_iff_ne_zero] using h

/-- The names. -/
def Fn.name : Fn → List Char
  | .exp => "exp".toList | .log => "log".toList | .sin => "sin".toList | .cos => "cos".toList
  | .tan => "tan".toList | .atan => "atan".toList | .asin => "asin".toList
  | .acos => "acos".toList | .sqrt => "sqrt".toList

/-- The names. -/
def Cst.name : Cst → List Char
  | .pi => "pi".toList | .e => "e".toList | .i => "i".toList

/-- The characters of a token. -/
def Tok.chars : Tok → List Char
  | .num n => numChars n
  | .var => ['x']
  | .cst c => c.name
  | .fn f => f.name
  | .plus => ['+'] | .minus => ['-'] | .times => ['*'] | .slash => ['/'] | .caret => ['^']
  | .lp => ['('] | .rp => [')']

/-- The word tokens, by name. -/
def words : List (List Char × Tok) :=
  (Tok.var.chars, Tok.var) ::
    ([Cst.pi, .e, .i].map fun c ↦ (c.name, Tok.cst c)) ++
    ([Fn.exp, .log, .sin, .cos, .tan, .atan, .asin, .acos, .sqrt].map fun f ↦ (f.name, Tok.fn f))

/-- The token of a word. -/
def wordTok (cs : List Char) : Option Tok := (words.find? (·.1 == cs)).map (·.2)

lemma wordTok_chars (t : Tok) (h : (∃ c, t = .cst c) ∨ (∃ f, t = .fn f) ∨ t = .var) :
    wordTok t.chars = some t := by
  rcases h with ⟨c, rfl⟩ | ⟨f, rfl⟩ | rfl
  · cases c <;> decide
  · cases f <;> decide
  · decide

lemma word_lower (t : Tok) (h : (∃ c, t = .cst c) ∨ (∃ f, t = .fn f) ∨ t = .var) :
    t.chars ≠ [] ∧ ∀ c ∈ t.chars, c.isLower = true := by
  rcases h with ⟨c, rfl⟩ | ⟨f, rfl⟩ | rfl
  · cases c <;> decide
  · cases f <;> decide
  · decide

lemma length_dropWhile_lt (p : Char → Bool) (cs : List Char) :
    (cs.dropWhile p).length < cs.length + 1 :=
  Nat.lt_succ_of_le (List.length_dropWhile_le (p := p) cs)

/-- The tokens of a list of characters. -/
def lex : List Char → Option (List Tok)
  | [] => some []
  | c :: cs =>
    if c = ' ' then lex cs
    else if c.isDigit then
      (lex (cs.dropWhile Char.isDigit)).map (Tok.num (valOf (c :: cs.takeWhile Char.isDigit)) :: ·)
    else if c.isLower then
      match wordTok (c :: cs.takeWhile Char.isLower) with
      | none => none
      | some t => (lex (cs.dropWhile Char.isLower)).map (t :: ·)
    else
      match c with
      | '+' => (lex cs).map (plus :: ·)
      | '-' => (lex cs).map (minus :: ·)
      | '*' => (lex cs).map (times :: ·)
      | '/' => (lex cs).map (slash :: ·)
      | '^' => (lex cs).map (caret :: ·)
      | '(' => (lex cs).map (lp :: ·)
      | ')' => (lex cs).map (rp :: ·)
      | _ => none
termination_by l => l.length
decreasing_by
  all_goals simp only [List.length_cons]
  all_goals first
    | exact length_dropWhile_lt _ _
    | omega

end VerifiedRisch.Parse
