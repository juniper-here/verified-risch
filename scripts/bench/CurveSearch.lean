import VerifiedRisch.Milestone
import VerifiedRisch.CurveWitK

/-!
# Timing the curve search (a benchmark, not part of the library)

Run with `lake env lean scripts/bench/CurveSearch.lean`. Integration on a curve
(`curveIntegrate`) tries certificate codes `0, 1, 2, …` in order (`decideEnumKW`). `profile`
times that loop on `∫ 1` on `y² = x`; the last two lines print `log₂` of the code of a
certificate of the smallest plausible shape, and of an empty one.

Measured 2026-12-15: about 100,000 codes per second; no code below 100,000 answers; the empty
certificate's code is about 2^23 and the smallest plausible one about 2^7696. The time goes into
how far the enumeration must count, not into checking one certificate.
-/


open VerifiedRisch CPoly Polynomial CurveBar CurveNF Curves

private def f1 : CPoly ℚ := [0, 1]
private instance : Fact (Irreducible (toPoly f1)) := ⟨Kron.irredQ_sound f1 (by decide +kernel)⟩

private def Csq : Curves.CurveProb (NFC.NF f1) :=
  { Fc := [[0, -1], [], [1]], n := 2, k := 1, A := [], D := [1], pts := [], inf := ⟨1, [], 0⟩ }

private def P0 : Curves.CurveProb (NFC.NF f1) := probOf f1 Csq [(OX f1).one]

/-- Time the enumeration over codes `[lo, hi)`: decodes, decoded certificates, runs that answer. -/
def profile (lo hi : ℕ) : IO Unit := do
  let t0 ← IO.monoMsNow
  let mut dec := 0
  let mut ans := 0
  let mut slow := 0
  let mut slowK := 0
  for k in [lo:hi] do
    let s ← IO.monoMsNow
    match Encodable.decode (α := CertK) k with
    | none => pure ()
    | some c =>
      dec := dec + 1
      match CertK.runW f1 P0 c with
      | some _ => ans := ans + 1
      | none => pure ()
    let e ← IO.monoMsNow
    if e - s > slow then
      slow := e - s
      slowK := k
  let t1 ← IO.monoMsNow
  IO.println s!"codes {lo}..{hi}: {t1 - t0} ms, decoded {dec}, answered {ans}, slowest {slow} ms at {slowK}"


#eval profile 0 100000
#eval profile 1000000000 1000100000

private def M1 : IrrQ := ⟨[0, 1], by decide +kernel⟩
private instance : Fact (Irreducible (toPoly M1.1)) := ⟨Kron.irredQ_sound _ M1.2⟩
/-- A certificate of the smallest shape this curve could need: one finite branch point, a
branch at infinity, no logs, no torsion data. -/
private def cand : CertK :=
  ⟨M1, (0, ([(0, ⟨2, [[0, 1], [0, -1]], 4⟩)], ⟨2, [[0, 1], [0, -1]], 4⟩, [], [], none))⟩
#eval (Nat.log2 (Encodable.encode cand))
#eval (Nat.log2 (Encodable.encode (⟨M1, (0, ([], ⟨0, [], 0⟩, [], [], none))⟩ : CertK)))
