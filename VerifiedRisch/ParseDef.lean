import Mathlib.Data.Nat.Digits.Defs

/-!
# Parsing formulas: the syntax, the tokens, the parser

The input language of the front end, with the usual precedence (`^` binds tighter than unary
minus, which binds tighter than `*` and `/`, then `+` and `-`; `^` associates to the right,
the others to the left):

```
expr  := term (('+' | '-') term)*        unary := '-' unary | power
term  := unary (('*' | '/') unary)*      power := atom ('^' unary)?
atom  := number | x | pi | e | i | fn '(' expr ')' | '(' expr ')'
```

`Syn` is the syntax tree (before any rewriting into exp and log), `Syn.toks` prints it with every
operation parenthesised, `parseToks` reads a token list. `ParseRound` proves that reading the
printout returns the tree; `ParseLex` does the same for characters. No link to real functions yet
(milestone 3).
-/

namespace VerifiedRisch.Parse

/-- The named functions. -/
inductive Fn | exp | log | sin | cos | tan | atan | asin | acos | sqrt
  deriving DecidableEq, Repr

/-- The named constants. -/
inductive Cst | pi | e | i
  deriving DecidableEq, Repr

/-- Formulas in the variable `x`. -/
inductive Syn
  | num (n : ℕ)
  | var
  | cst (c : Cst)
  | neg (a : Syn)
  | add (a b : Syn)
  | sub (a b : Syn)
  | mul (a b : Syn)
  | div (a b : Syn)
  | pow (a b : Syn)
  | app (f : Fn) (a : Syn)
  deriving DecidableEq, Repr

/-- Tokens. -/
inductive Tok
  | num (n : ℕ)
  | var
  | cst (c : Cst)
  | fn (f : Fn)
  | plus | minus | times | slash | caret | lp | rp
  deriving DecidableEq, Repr

open Tok in
/-- The fully parenthesised token list of a formula. -/
def Syn.toks : Syn → List Tok
  | .num n => [Tok.num n]
  | .var => [Tok.var]
  | .cst c => [Tok.cst c]
  | .neg a => [lp, minus] ++ a.toks ++ [rp]
  | .add a b => [lp] ++ a.toks ++ [plus] ++ b.toks ++ [rp]
  | .sub a b => [lp] ++ a.toks ++ [minus] ++ b.toks ++ [rp]
  | .mul a b => [lp] ++ a.toks ++ [times] ++ b.toks ++ [rp]
  | .div a b => [lp] ++ a.toks ++ [slash] ++ b.toks ++ [rp]
  | .pow a b => [lp] ++ a.toks ++ [caret] ++ b.toks ++ [rp]
  | .app f a => [fn f, lp] ++ a.toks ++ [rp]

open Tok

mutual
/-- `expr`. The first argument is the fuel: every call uses one unit. -/
def parseExpr : ℕ → List Tok → Option (Syn × List Tok)
  | 0, _ => none
  | f + 1, ts => do
    let (a, ts) ← parseTerm f ts
    exprLoop f a ts

/-- The rest of `expr`: `(('+' | '-') term)*`, folded to the left. -/
def exprLoop : ℕ → Syn → List Tok → Option (Syn × List Tok)
  | 0, _, _ => none
  | f + 1, a, ts =>
    match ts with
    | plus :: ts => do
      let (b, ts) ← parseTerm f ts
      exprLoop f (.add a b) ts
    | minus :: ts => do
      let (b, ts) ← parseTerm f ts
      exprLoop f (.sub a b) ts
    | _ => some (a, ts)

/-- `term`. -/
def parseTerm : ℕ → List Tok → Option (Syn × List Tok)
  | 0, _ => none
  | f + 1, ts => do
    let (a, ts) ← parseUnary f ts
    termLoop f a ts

/-- The rest of `term`: `(('*' | '/') unary)*`. -/
def termLoop : ℕ → Syn → List Tok → Option (Syn × List Tok)
  | 0, _, _ => none
  | f + 1, a, ts =>
    match ts with
    | times :: ts => do
      let (b, ts) ← parseUnary f ts
      termLoop f (.mul a b) ts
    | slash :: ts => do
      let (b, ts) ← parseUnary f ts
      termLoop f (.div a b) ts
    | _ => some (a, ts)

/-- `unary`. -/
def parseUnary : ℕ → List Tok → Option (Syn × List Tok)
  | 0, _ => none
  | f + 1, ts =>
    match ts with
    | minus :: ts => do
      let (a, ts) ← parseUnary f ts
      some (.neg a, ts)
    | _ => parsePower f ts

/-- `power`. -/
def parsePower : ℕ → List Tok → Option (Syn × List Tok)
  | 0, _ => none
  | f + 1, ts => do
    let (a, ts) ← parseAtom f ts
    match ts with
    | caret :: ts => do
      let (b, ts) ← parseUnary f ts
      some (.pow a b, ts)
    | _ => some (a, ts)

/-- `atom`. -/
def parseAtom : ℕ → List Tok → Option (Syn × List Tok)
  | 0, _ => none
  | f + 1, ts =>
    match ts with
    | Tok.num n :: ts => some (.num n, ts)
    | Tok.var :: ts => some (.var, ts)
    | Tok.cst c :: ts => some (.cst c, ts)
    | fn g :: lp :: ts => do
      let (a, ts) ← parseExpr f ts
      match ts with
      | rp :: ts => some (.app g a, ts)
      | _ => none
    | lp :: ts => do
      let (a, ts) ← parseExpr f ts
      match ts with
      | rp :: ts => some (a, ts)
      | _ => none
    | _ => none
end

/-- Reads a whole token list. -/
def parseToks (ts : List Tok) : Option Syn :=
  match parseExpr (7 * ts.length + 7) ts with
  | some (a, []) => some a
  | _ => none

end VerifiedRisch.Parse
