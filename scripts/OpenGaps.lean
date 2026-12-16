import VerifiedRisch
import AntiderivCheck
import Lean

/-!
Lists every declaration of a `VerifiedRisch.*` or `AntiderivCheck.*` module whose type mentions
`VerifiedRisch.OpenGap`, with the names of its open gaps, and fails if a name is not listed in
`scripts/open_gaps.txt` (one line per gap: the name, a colon, what it assumes).
-/

open Lean Meta Elab Command

run_cmd do
  let env ← getEnv
  let listed ← do
    let txt ← IO.FS.readFile "scripts/open_gaps.txt"
    pure <| (txt.splitOn "\n").filterMap fun l ↦
      if l.startsWith "#" || l.trimAscii.isEmpty then none else some (l.splitOn ":").head!.trimAscii.toString
  let mut unknown : Array String := #[]
  let mut count := 0
  for h : idx in [0:env.header.moduleNames.size] do
    let mod := env.header.moduleNames[idx]
    unless (`VerifiedRisch).isPrefixOf mod || (`AntiderivCheck).isPrefixOf mod do continue
    for n in env.header.moduleData[idx]!.constNames do
      let some ci := env.find? n | continue
      if n.isInternal || n == ``VerifiedRisch.OpenGap || n == ``VerifiedRisch.OpenGap.out then
        continue
      let ty := ci.type
      unless ty.getUsedConstants.contains ``VerifiedRisch.OpenGap do continue
      let names ← IO.mkRef (#[] : Array String)
      ty.forEach fun e ↦ match e with
        | .app (.app (.const ``VerifiedRisch.OpenGap _) (.lit (.strVal s))) _ =>
          names.modify fun a ↦ if a.contains s then a else a.push s
        | _ => pure ()
      let ns ← names.get
      count := count + 1
      logInfo m!"{n}: open gaps {ns.toList}"
      for s in ns do
        unless listed.contains s do unknown := unknown.push s!"{n}: {s}"
      if ns.isEmpty then unknown := unknown.push s!"{n}: an open gap without a literal name"
  logInfo m!"{count} declarations assume open gaps; listed gaps: {listed}"
  unless unknown.isEmpty do
    throwError m!"open gaps not listed in scripts/open_gaps.txt:\n{String.intercalate "\n" unknown.toList}"
