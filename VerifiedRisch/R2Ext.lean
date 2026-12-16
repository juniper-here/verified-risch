import VerifiedRisch.R2Moeb
import VerifiedRisch.NfField
import VerifiedRisch.NfConv
import VerifiedRisch.RootsFast
import RischTragerBronstein.Algebraic.NFSplit

/-!
# Residues outside `ℚ`: the curve integrator over a splitting field (milestone 2): the code

The log part needs every root of the residue polynomial `R(Z)` (Trager). When some are not
rational, the integrator runs again over a number field `ℚ[γ]/(M)` in which `R` splits:

* `missing Mi R`: the squarefree part of `R` over `ℚ[γ]/(M)`, divided by `Z − ρ` for each of its
  roots there (`rootsNk`: RTB-style guessed roots, then the norm method; proved complete);
* `splitQ R k Mi`: adjoin a root of what is missing (RTB's `NFC.extStep`) until nothing is,
  at most `k` times. Each step keeps the roots already found (the old field embeds in the new one)
  and adds one, so `deg R` steps suffice;
* `curveIntQ`: `R` from the remainder after Hermite reduction over `ℚ`, then `curveInt` and its
  check `curveCheckS` over the field from `splitQ`.

No proofs yet. RTB's `NFC.splitLoop` is a proved but noncomputable version of `splitQ`.
-/

namespace VerifiedRisch.R2

open CPoly Ech

/-- An irreducible `M ∈ ℚ[X]`, with the check that says so. -/
abbrev Irr : Type := {M : CPoly ℚ // Kron.irredQ M = true}

instance (Mi : Irr) : Fact (Irreducible (toPoly Mi.1)) := ⟨Kron.irredQ_sound _ Mi.2⟩

/-- `ℚ` itself, as `ℚ[γ]/(γ)`. -/
def irrX : Irr := ⟨[0, 1], NFC.irredQ_X⟩

/-- The field operations of `ℚ[γ]/(M)` (constants: the derivation is zero). -/
abbrev nfO (Mi : Irr) : COps (NFK.NF Mi.1) := COps.ofDecidableField (NFK.NF Mi.1)

/-- `ℚ → ℚ[γ]/(M)`. -/
def embQ (Mi : Irr) (q : ℚ) : NFK.NF Mi.1 := (q : NFK.NF Mi.1)

/-- An element over `ℚ`, over `ℚ[γ]/(M)`. -/
def elQ (Mi : Irr) (f : El ℚ) : El (NFK.NF Mi.1) :=
  (f.1.map (embQ Mi), f.2.map (·.map (embQ Mi)))

/-- The squarefree part `P / gcd(P, P′)`. -/
def sqfP (Mi : Irr) (P : GPoly (NFK.NF Mi.1)) : GPoly (NFK.NF Mi.1) :=
  let O := nfO Mi
  let P := GPoly.trim O P
  GPoly.div O P (GPoly.gcd O P (GPoly.derivX O P))

/-- **Roots in `ℚ[γ]/(M)`**: guessed roots, then the norm method for the rest (`Puis.rootsF`,
proved sound, and complete on squarefree polynomials), on the squarefree part. -/
def rootsNk (Mi : Irr) (P : GPoly (NFK.NF Mi.1)) : List (NFK.NF Mi.1) :=
  ((Puis.rootsF Mi.1 ((sqfP Mi P).map (nfkToNfc Mi.1))).getD []).map (nfcToNfk Mi.1)

/-- **What `R` is missing over `ℚ[γ]/(M)`**: its squarefree part without the factors `Z − ρ`
for its roots `ρ` there. -/
def missing (Mi : Irr) (R : List ℚ) : GPoly (NFK.NF Mi.1) :=
  let O := nfO Mi
  let s := sqfP Mi (R.map (embQ Mi))
  GPoly.trim O (((rootsNk Mi s).dedup).foldl (fun h ρ ↦ GPoly.div O h [-ρ, 1]) s)

/-- **A field where `R` splits**: adjoin a root of what is missing, at most `k` times. -/
def splitQ (R : List ℚ) : ℕ → Irr → Option Irr
  | 0, _ => none
  | k + 1, Mi =>
    let g := missing Mi R
    if g.length ≤ 1 then some Mi else
    match NFC.extStep Mi.1 (g.map (nfkToNfc Mi.1)) with
    | some ⟨M', h⟩ => splitQ R k ⟨M', h⟩
    | none => none

/-- **The curve integrator over `ℚ`, residues anywhere**: the field `ℚ[γ]/(M)` where the residue
polynomial splits, the answer there (`curveInt`) and its check by differentiation
(`curveCheckS`, sound by `curveCheckS_sound`). -/
def curveIntQ (n : ℕ) (fs : Row ℚ) (a : ℚ) (B : ℕ) (f : El ℚ) :
    Option (Σ Mi : Irr,
      (El (NFK.NF Mi.1) × List (NFK.NF Mi.1 × El (NFK.NF Mi.1))) × Bool) :=
  (curveRes (COps.ofDecidableField ℚ) n fs a f).bind fun R ↦
    (splitQ R (R.length + 1) irrX).bind fun Mi ↦
      let fs' := fs.map (·.map (embQ Mi))
      let f' := elQ Mi f
      (curveInt (nfO Mi) n (Nf.nfRatNull Mi.1) (rootsNk Mi) fs' (embQ Mi a) B f').map
        fun r ↦ ⟨Mi, r, curveCheckS (nfO Mi) n fs' f' r⟩

end VerifiedRisch.R2
