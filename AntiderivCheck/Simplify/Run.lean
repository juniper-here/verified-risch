import AntiderivCheck.RealForm.AnswerC
import AntiderivCheck.RealForm.Exact
import AntiderivCheck.Simplify.Fricas

/-!
# Simplification of an answer by an outside program

`simplify` asks a suggester for shorter forms of the summands of an answer, of the whole answer, or both. Its type,
`Answer f → BaseIO (Answer f)`, is the guarantee: whatever the suggester says, the result is an antiderivative of `f` around at
least one point, and `BaseIO` has no errors. Each question and each check has a time limit; when it is reached, or the suggestion
is refused, the form at hand stays.

What the type does not say, and the tests check: the time limits, and that programs are stopped. A question or a check that runs
out of time is left behind, not stopped: Lean cannot stop a pure computation. It goes on in its own thread, and `main` waits for
it unless the program ends with `IO.Process.exit`. Running out of memory or threads ends the program.
-/

namespace AntiderivCheck.Simplify

open Expr RealForm

/-- Where suggestions come from. Nothing is assumed about it. -/
abbrev Suggester := Expr → BaseIO (List Expr)

/-- The result of a task if there is one within `ms` milliseconds. -/
def await {α : Type} (ms : ℕ) (t : Task α) : BaseIO (Option α) := poll (ms / 2 + 1)
where
  poll : ℕ → BaseIO (Option α)
    | 0 => pure none
    | n + 1 => do
      if ← IO.hasFinished t then pure (some t.get) else
        IO.sleep 2
        poll n

/-- The setting offered to the user. -/
structure Setting where
  /-- Simplify each summand. -/
  term : Bool := true
  /-- Simplify the answer as a whole, after its summands. -/
  whole : Bool := false
  /-- For real printing: where the answer is proved at every real point of `f` (`Answer.exact`), only suggestions with that proof count. -/
  exact : Bool := false
  /-- Time limit for each question and for each check, in milliseconds. -/
  ms : ℕ := 5000
  fuel : ℕ := 12

variable {f : Expr}

/-- One question and its check, both within the time limit. -/
def ask (c : Setting) (sug : Suggester) (e : Expr) (use : List Expr → Answer f) (a : Answer f) : BaseIO (Answer f) := do
  let l ← await c.ms (← (sug e).asTask .dedicated)
  match l with
  | none | some [] => pure a
  | some l => return (← await c.ms (Task.spawn (fun _ => use l) .dedicated)).getD a

/-- **Guaranteed simplification.** -/
def simplify (c : Setting) (sug : Suggester) (a : Answer f) : BaseIO (Answer f) := do
  let keep : Answer f → Bool := if c.exact && a.exact c.fuel then (·.exact c.fuel) else fun _ => true
  let a ← if c.term then (Answer.terms a.F).foldlM (fun a t => ask c sug t (fun l => a.best (a.replace t · c.fuel) l keep) a) a else pure a
  if c.whole then ask c sug a.F (fun l => a.best (a.whole · c.fuel) l keep) a else pure a

/-- **Guaranteed simplification in the symbolic reading.** The simplified form counts only if it is an answer in that reading too. -/
def simplifyC (c : Setting) (sug : Suggester) (r : AnswerC f) : BaseIO (AnswerC f) := do
  match r.real with
  | none => pure r
  | some ⟨_, a⟩ =>
    let a ← simplify c sug a
    return ((← await c.ms (Task.spawn (fun _ => AnswerC.ofAnswer? f r.im a c.fuel) .dedicated)).join).getD r

/-! ## Outside programs -/

/-- At most `n` bytes of the output of a program, added to `out` as they come (`read` waits until it has all it asked for). -/
def collect (h : IO.FS.Stream) (out : IO.Ref ByteArray) : ℕ → IO Unit
  | 0 => pure ()
  | n + 1 => do
    let b ← h.read 1
    if b.isEmpty then pure () else
      out.modify (· ++ b)
      collect h out n

/-- Wait for a program that was told to stop, at most about `2 n` milliseconds. -/
def gone {c : IO.Process.StdioConfig} (child : IO.Process.Child c) : ℕ → IO Unit
  | 0 => pure ()
  | n + 1 => do
    if (← child.tryWait).isNone then
      IO.sleep 2
      gone child n

/-- Run a program on `input`; what it has written after at most `ms` milliseconds. It is stopped then, with the processes that
it has started in its group. Its input stays open, so `input` should end with a command to quit. -/
def runProgram (cmd : String) (args : Array String) (input : String) (ms : ℕ) : BaseIO String := do
  let r ← (do
    let out ← IO.mkRef ByteArray.empty
    let child ← IO.Process.spawn { cmd, args, stdin := .piped, stdout := .piped, stderr := .null, setsid := true }
    let _ ← IO.asTask (prio := .dedicated) (do child.stdin.putStr input; child.stdin.flush)
    let _ ← await ms (← IO.asTask (prio := .dedicated) (collect (IO.FS.Stream.ofHandle child.stdout) out 1000000))
    try child.kill catch _ => pure ()
    gone child 500
    pure ((String.fromUTF8? (← out.get)).getD "") : IO String).toBaseIO
  match r with
  | .ok s => pure s
  | .error _ => pure ""

/-- FriCAS as a suggester. The program gets a bit less than the time of a question, so that partial output is used. -/
def fricas (c : Setting := {}) (ops : List String := operations) : Suggester := fun e =>
  return answers (← runProgram "fricas" #["-nosman"] (session ops e) (c.ms * 9 / 10))

end AntiderivCheck.Simplify
