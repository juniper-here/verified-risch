import VerifiedRisch
import VerifiedRisch.Examples
import AntiderivCheck
import Lean

/-!
Checks, declaration by declaration, that nothing our library uses from its pinned dependencies
(RischTragerBronstein, CompPoly) is `partial`, `unsafe`, `opaque`, an axiom, or has its compiled
code replaced by `@[implemented_by]` or `@[extern]`.

Starting from every declaration in a `VerifiedRisch.*` or `AntiderivCheck.*` module, it follows the
constants that each type and each definition's value mentions, through our own modules and the
dependencies' modules. Proofs are not followed: what a proof mentions changes no computation, and
the axioms they use are checked by `scripts/PrintAxioms.lean`. The compiler's `_unsafe_rec`
helpers, which Lean makes for every recursive definition, and the `native_decide` axioms of the
labelled examples are skipped; a real `partial` definition is still caught, since it is `opaque` with
`@[implemented_by]`. Lean core, Batteries and Mathlib are not followed: they cannot
mention the dependencies. With this, every function our theorems are about passes Lean's termination
check, and `#eval` runs the code that the theorems are about.

`scripts/dep_scan.py` checks our own source files line by line; this script replaces its line-by-line
check of the dependencies, which also flagged code that our library imports but never uses.
-/

open Lean Elab Command

def ourPrefixes : List Name := [`VerifiedRisch, `AntiderivCheck]
def depPrefixes : List Name := [`RischTragerBronstein, `CompPoly]

run_cmd do
  let env ← getEnv
  let modOf (n : Name) : Option Name :=
    (env.getModuleIdxFor? n).map fun i ↦ env.header.moduleNames[i.toNat]!
  let inPkgs (ps : List Name) (n : Name) : Bool :=
    match modOf n with
    | some m => ps.any (·.isPrefixOf m)
    | none => false
  let mut todo : Array Name := #[]
  for h : i in [0:env.header.moduleNames.size] do
    if ourPrefixes.any (·.isPrefixOf env.header.moduleNames[i]) then
      todo := todo ++ env.header.moduleData[i]!.constNames
  let roots := todo.size
  let mut seen : NameSet := {}
  let mut bad : Array String := #[]
  let mut depCount := 0
  while 0 < todo.size do
    let n := todo.back!
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    if n.components.getLast? == some `_unsafe_rec then continue
    let some ci := env.find? n | continue
    if ci matches .axiomInfo _ && n.components.contains `native_decide &&
        inPkgs [`VerifiedRisch.Examples] n then continue
    let ours := inPkgs ourPrefixes n
    let dep := inPkgs depPrefixes n
    unless ours || dep do continue
    if dep then depCount := depCount + 1
    let mut why : Array String := #[]
    if ci.isUnsafe then why := why.push "unsafe"
    if ci.isPartial then why := why.push "partial"
    if (Compiler.getImplementedBy? env n).isSome then why := why.push "implemented_by"
    if isExtern env n then why := why.push "extern"
    if ci matches .opaqueInfo _ then why := why.push "opaque"
    if ci matches .axiomInfo _ then why := why.push "axiom"
    unless why.isEmpty do
      bad := bad.push s!"{n} ({(modOf n).getD .anonymous}): {why.toList}"
    let mut next := ci.type.getUsedConstants
    unless ci matches .thmInfo _ do
      if let some v := ci.value? (allowOpaque := true) then next := next ++ v.getUsedConstants
    if let .inductInfo ii := ci then next := next ++ ii.ctors.toArray
    for c in next do
      unless seen.contains c do todo := todo.push c
  logInfo m!"followed {roots} declarations of ours into {depCount} dependency declarations"
  unless bad.isEmpty do
    throwError m!"used dependency code that is partial, unsafe, opaque, an axiom, or replaced at \
      run time:\n{"\n".intercalate bad.toList}"
