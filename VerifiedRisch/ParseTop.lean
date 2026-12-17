import VerifiedRisch.ParseRound
import VerifiedRisch.ParseLexRound

/-!
# Parsing formulas: strings

`parse s` reads a string; `Syn.print e` writes a formula with every operation parenthesised and
a space after every token. `parse_print`: `parse (print e) = some e` for every formula. The
examples check the precedence and associativity on typical input.
-/

namespace VerifiedRisch.Parse

open Tok

/-- **The parser.** -/
def parse (s : String) : Option Syn := (lex s.toList).bind parseToks

/-- The printout of a formula. -/
def Syn.print (e : Syn) : String := String.ofList (render e.toks)

/-- **Reading the printout of a formula returns it.** -/
theorem parse_print (e : Syn) : parse e.print = some e := by
  simp [parse, Syn.print, lex_render, parseToks_toks]

/-! ### Examples (precedence and associativity) -/

example : parseToks [Tok.num 1, plus, Tok.num 2, times, Tok.num 3] =
    some (.add (.num 1) (.mul (.num 2) (.num 3))) := by decide

example : parseToks [Tok.var, minus, Tok.var, minus, Tok.num 1] =
    some (.sub (.sub .var .var) (.num 1)) := by decide

example : parseToks [Tok.num 2, caret, Tok.num 3, caret, Tok.num 2] =
    some (.pow (.num 2) (.pow (.num 3) (.num 2))) := by decide

example : parseToks [minus, Tok.var, caret, Tok.num 2] =
    some (.neg (.pow .var (.num 2))) := by decide

example : parseToks [Tok.num 1, slash, Tok.num 2, slash, Tok.num 3] =
    some (.div (.div (.num 1) (.num 2)) (.num 3)) := by decide

example : parseToks [fn .sin, lp, Tok.var, plus, Tok.num 1, rp, times, Tok.var] =
    some (.mul (.app .sin (.add .var (.num 1))) .var) := by decide

example : parseToks [Tok.num 1, plus] = none := by decide

example : parseToks [lp, Tok.num 1, rp, rp] = none := by decide

example : lex "2*x^3 + exp(pi)".toList =
    some [Tok.num 2, times, Tok.var, caret, Tok.num 3, plus, fn .exp, lp, Tok.cst .pi, rp] := by
  decide +kernel

example : parse "sin(x)/(1 - x)^2" = some
    (.div (.app .sin .var) (.pow (.sub (.num 1) .var) (.num 2))) := by decide +kernel

example : parse "2 x" = none := by decide +kernel

example : parse "foo(x)" = none := by decide +kernel

end VerifiedRisch.Parse
