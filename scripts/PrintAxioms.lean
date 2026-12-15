import VerifiedRisch
import VerifiedRisch.Examples
import AntiderivCheck
import Lean

/-!
Prints `#print axioms`-style output for every theorem declared in a `VerifiedRisch.*` or `AntiderivCheck.*` module,
and fails if any theorem depends on an axiom outside the allowed list.

Allowed for general theorems: `propext`, `Classical.choice`, `Quot.sound`.
`native_decide` is allowed only in modules under `VerifiedRisch.Examples`, and such theorems are
labelled `[native_decide]`. Depending on the Lean version it shows up as `Lean.ofReduceBool` or as an
auxiliary axiom `<theorem>._native.native_decide.ax_*` that the theorem itself, or another
theorem of an example module (a shared lemma proved by `native_decide`), generated.
-/

open Lean Meta Elab Command

def allowedAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

run_cmd do
  let env ← getEnv
  let mut bad : Array String := #[]
  let mut count := 0
  for (n, ci) in env.constants.toList do
    let some idx := env.getModuleIdxFor? n | continue
    let mod := env.header.moduleNames[idx.toNat]!
    unless (`VerifiedRisch).isPrefixOf mod || (`AntiderivCheck).isPrefixOf mod do continue
    unless ci matches .thmInfo _ do continue
    if n.isInternal then continue
    count := count + 1
    let axs ← liftCoreM <| collectAxioms n
    let isExample := (`VerifiedRisch.Examples).isPrefixOf mod
    let inExample (a : Name) : Bool := match env.getModuleIdxFor? a with
      | some i => (`VerifiedRisch.Examples).isPrefixOf env.header.moduleNames[i.toNat]!
      | none => false
    let isNative (a : Name) : Bool :=
      a == ``Lean.ofReduceBool ||
        ((n.isPrefixOf a || inExample a) && a.components.contains `native_decide)
    let extra := axs.filter fun a =>
      !(allowedAxioms.contains a || (isExample && isNative a))
    let tag := if axs.any isNative then " [native_decide]" else ""
    logInfo m!"{n}{tag}: {axs.toList}"
    if !extra.isEmpty then
      bad := bad.push s!"{n}: {extra.toList}"
  logInfo m!"checked {count} theorems"
  unless bad.isEmpty do
    throwError m!"disallowed axioms:\n{String.intercalate "\n" bad.toList}"
