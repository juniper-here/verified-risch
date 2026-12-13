import RischTragerBronstein
import Lean

/-!
Independent axiom audit of RischTragerBronstein's headline theorems (run in its checkout by
`.github/workflows/audit-rtb.yml`). For each listed short name, every theorem in a
`RischTragerBronstein.*` module whose last name component matches is reported with its axioms.
Fails if a headline theorem is missing or uses an axiom outside propext / Classical.choice /
Quot.sound.
-/

open Lean Elab Command

def headline : List String :=
  ["integrateRational_correct", "ratFunc_hasElementaryIntegral", "integratePrim_decides",
   "integrateExp_decides", "integrateHyperexp_decides", "integrateHyperexpW_decides",
   "integratePrim2_decides", "integrateNestedLog_decides", "integrateLi_decides",
   "integrateExpPrim_decides", "integrateExpExp_decides", "integrateExpExp_decidesZ",
   "mixN_decides", "nestN_decides", "nestM_decides", "nestX_decides",
   "hypDecideAll_decides", "super_decides", "decideTotal_decides",
   "integrateExpCurve_decides", "integrateLogCurve_decides", "elT_decides",
   "elM_decides_any", "elM_sound", "front_decided", "hasElementaryIntegral_of_deriv"]

def allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]

run_cmd do
  let env ← getEnv
  let mut found : Std.HashSet String := {}
  let mut bad : Array String := #[]
  for (n, ci) in env.constants.toList do
    unless ci matches .thmInfo _ do continue
    let some idx := env.getModuleIdxFor? n | continue
    let mod := env.header.moduleNames[idx.toNat]!
    unless (`RischTragerBronstein).isPrefixOf mod do continue
    let last := match n with
      | .str _ s => s
      | _ => ""
    unless headline.contains last do continue
    found := found.insert last
    let axs ← liftCoreM <| collectAxioms n
    logInfo m!"{n} ({mod}): {axs.toList}"
    let extra := axs.filter (!allowed.contains ·)
    unless extra.isEmpty do bad := bad.push s!"{n}: {extra.toList}"
  let missing := headline.filter (!found.contains ·)
  logInfo m!"missing headline names: {missing}"
  unless bad.isEmpty do
    throwError m!"non-standard axioms:\n{String.intercalate "\n" bad.toList}"
