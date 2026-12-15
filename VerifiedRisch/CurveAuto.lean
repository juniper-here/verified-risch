import VerifiedRisch.CurveWitK
import VerifiedRisch.RdeSearch
import VerifiedRisch.RootsMult
import RischTragerBronstein.Torsion.Front

/-!
# Building curve certificates directly (not yet proved complete)

`autoCertK f P0`: a certificate for the curve problem `P0` over `K = ℚ[θ]/(f)`, computed instead
of searched for. It works over number fields `ℚ[γ]/(M)` holding a root `r` of `f`, starting from
`K` itself (`r = θ`), and runs RTB's automatic pipeline on the base change `θ ↦ r`: branch
certificates by Newton polygons (`autoCurveProb`), the integral basis (`autoGlobal`), and for
each coordinate of the residues a log witness or a non-torsion witness (`autoCoord`). When a
polynomial's roots are missing (`probeMissing`), a root is adjoined (`NFC.extStep`) and `r` is
carried into the larger field (`carry`). Roots come from `rfF` (`Puis.rootsF`: checked p-adic
guesses, then RTB's complete norm method for the rest).

Nothing here is proved: every candidate goes through the proved checker `CertK.runW`, and the
first that passes is returned. That the builder always succeeds is milestone 2's work; until then
the curve procedures fall back to the exhaustive search when it returns `none`.
-/

namespace CurveNF

open CPoly Sup NFC Curves EllQuad.QCoords

/-- All roots in `ℚ[γ]/(M)` when the polynomial splits there (`Puis.rmNF`, with the fast root
finder `Puis.rootsF`), else `none`. -/
def rfF (M : CPoly ℚ) [Fact (Irreducible (toPoly M))] : RootFinder (NF M) := fun P ↦
  (Puis.rmNF M P).map (·.map Prod.fst)

/-- `a ∈ ℚ[γ]/(M)` at `γ ↦ γ'`. -/
def embAt {M M' : CPoly ℚ} [Fact (Irreducible (toPoly M))] [Fact (Irreducible (toPoly M'))]
    (γ' : NF M') (a : NF M) : NF M' :=
  Kron.evalC (a.1.map fun q ↦ (q : NF M')) γ'

/-- The weight above infinity for the integral basis: the least `k > 0` with `InvOK`. -/
def kIOf {F : Type*} (Fc : BPoly F) : ℕ :=
  ((List.range 256).find? fun k ↦ 0 < k && invOKb k (k * (Fc.length - 1)) Fc).getD 1

/-- **Carry `r` into a larger field**: `ℚ[γ']/(M')` from adjoining a root of `g` over
`ℚ[γ]/(M)`; find an image `γ''` of `γ` under which `g` has a root, and return the image of `r`. -/
def carry (M M' : CPoly ℚ) [Fact (Irreducible (toPoly M))] [Fact (Irreducible (toPoly M'))]
    (g : CPoly (NF M)) (r : NF M) : Option (NF M') :=
  let gs := ((Puis.rootsF M' (M.map fun q ↦ (q : NF M'))).getD []).dedup
  (gs.find? fun γ'' ↦ !((Puis.rootsF M' (g.map (embAt γ''))).getD []).isEmpty).map
    fun γ'' ↦ embAt γ'' r

/-- `g` without the roots it already has in `ℚ[γ]/(M)`: the squarefree part divided by `X − ρ` for
each root `ρ` found (`Puis.rootsF`). Adjoining a root of the result enlarges the
field. -/
def dropKnownRoots (M : CPoly ℚ) [Fact (Irreducible (toPoly M))] (g : CPoly (NF M)) :
    CPoly (NF M) :=
  let h := sqfreePart g
  ((Puis.rootsF M h).getD []).dedup.foldl (fun h ρ ↦ (divMod h [-ρ, 1]).1) h

variable (f : CPoly ℚ) [Fact (Irreducible (toPoly f))]

/-- The certificate data from the pipeline's outputs: all log witnesses (the trivial one where a
coordinate has none) with all non-torsion witnesses, after each non-torsion witness alone. -/
def dataOf (Mi : IrrQ) [Fact (Irreducible (toPoly Mi.1))] (P : CurveProb (NF Mi.1))
    (cs : List (Option (Option (LogWit (NF Mi.1)) × List (TorsWitP (NF Mi.1))))) :
    List (CertData Mi) :=
  let ws := cs.map fun c ↦ (c.bind (·.1)).getD ⟨1, [[1]], [1]⟩
  let tws := cs.flatMap fun c ↦ (c.map (·.2)).getD []
  tws.map (fun tw ↦ (P.pts, P.inf, [], [tw], none)) ++ [(P.pts, P.inf, ws, tws, none)]

/-- The base change of `P0` along `θ ↦ r`, with no branch data, if `r` is a root of `f`. -/
def baseAt (P0 : CurveProb (NF f)) (Mi : IrrQ) [Fact (Irreducible (toPoly Mi.1))] (r : NF Mi.1) :
    Option (CurveProb (NF Mi.1)) :=
  if h : EllQuad.evalQK f r = 0 then
    some (P0.baseChange (embC f Mi.1 (r := r) (by rwa [EllQuad.evalQK_eq] at h)) P0.k []
      ⟨1, [], 0⟩)
  else none

/-- Certificates from the pipeline over `ℚ[γ]/(M)` (with `r`), the first that passes the check. -/
def certTry (P0 : CurveProb (NF f)) (exs : List ℕ) (ex fuel L tp B : ℕ) (Mi : IrrQ)
    [Fact (Irreducible (toPoly Mi.1))] (r : NF Mi.1) (Pm : CurveProb (NF Mi.1)) : Option CertK :=
  let rf := rfF Mi.1
  (autoGlobal rf Pm.Fc Pm.n (kIOf Pm.Fc) ex fuel).bind fun T ↦
    exs.findSome? fun e ↦ (autoCurveProb rf Pm.Fc Pm.n Pm.k Pm.A Pm.D e).bind fun P ↦
      (autoPairs Mi.1 3).findSome? fun pq ↦
        let Pc := { Pm with pts := P.pts, inf := P.inf }
        let cs := (List.finRange (dim (NF Mi.1))).map
          (autoCoord rf (redAtM Mi.1) Pc T L tp B pq.1 pq.2)
        (dataOf Mi P cs).findSome? fun d ↦
          let c : CertK := ⟨Mi, r, d⟩
          if (c.runW f P0).isSome then some c else none

/-- Branch data from the pipeline over `ℚ[γ]/(M)` (with `r`), the first that passes the check. -/
def brTry (P0 : CurveProb (NF f)) (exs : List ℕ) (Mi : IrrQ) [Fact (Irreducible (toPoly Mi.1))]
    (r : NF Mi.1) (Pm : CurveProb (NF Mi.1)) : Option BrK :=
  exs.findSome? fun e ↦
    (autoCurveProb (rfF Mi.1) Pm.Fc Pm.n Pm.k Pm.A Pm.D e).bind fun P ↦
      let c : BrK := ⟨Mi, r, P.pts, P.inf⟩
      if (c.run f P0).isSome then some c else none

variable {α : Type} (P0 : CurveProb (NF f)) (L fuel : ℕ)
  (tryAt : (Mi : IrrQ) → [Fact (Irreducible (toPoly Mi.1))] → NF Mi.1 →
    CurveProb (NF Mi.1) → Option α)

/-- **The loop over number fields** (at most `m` extensions): over `ℚ[γ]/(M)` with the root `r`,
adjoin missing roots (`probeMissing`, `NFC.extStep`, `carry`) until none are missing, then
`tryAt`. -/
def autoLoop : ℕ → (Mi : IrrQ) → NF Mi.1 → Option α
  | 0, _, _ => none
  | m + 1, Mi, r =>
    haveI : Fact (Irreducible (toPoly Mi.1)) := ⟨Kron.irredQ_sound _ Mi.2⟩
    (baseAt f P0 Mi r).bind fun Pm ↦
    match probeMissing (rfF Mi.1) Pm.Fc Pm.n Pm.k (kIOf Pm.Fc) Pm.D L fuel with
    | none => tryAt Mi r Pm
    | some g =>
      let g' := dropKnownRoots Mi.1 g
      match NFC.extStep Mi.1 g' with
      | some ⟨M', hM'⟩ =>
        haveI : Fact (Irreducible (toPoly M')) := ⟨Kron.irredQ_sound _ hM'⟩
        (carry Mi.1 M' g' r).bind fun r' ↦ autoLoop m ⟨M', hM'⟩ r'
      | none => none

/-- Start the loop at `K` itself, with `r = θ`. -/
def autoStart : Option α :=
  if h : Kron.irredQ f = true then autoLoop f P0 16 10 tryAt 4 ⟨f, h⟩ (gen f) else none

/-- **A certificate for `P0`, built directly.** -/
def autoCertK : Option CertK :=
  autoStart f P0 fun Mi _ r Pm ↦ certTry f P0 [0, 8, 16] 2 10 16 10 12 Mi r Pm

/-- **Branch data for `P0`, built directly.** -/
def autoBrK : Option BrK :=
  autoStart f P0 fun Mi _ r Pm ↦ brTry f P0 [0, 8, 16] Mi r Pm

end CurveNF
