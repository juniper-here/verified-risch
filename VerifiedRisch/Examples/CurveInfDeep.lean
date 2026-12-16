import VerifiedRisch.R2InfRam
import VerifiedRisch.XField
import VerifiedRisch.TheoremA
import VerifiedRisch.Base

/-!
# The Risch equation on a curve, two levels deep

On `θ² = t₁ t₂² + 1` over `K(t₂)`, `K = ℚ(x)(t₁)`, `t₁ = eˣ`, `t₂ = log x`, the residue algebra
at `t₂ = ∞` is `K(√t₁)`. `xOracle` solves the residue equations there on the inner curve
`Z² = t₁` over `ℚ(x)(t₁)`, whose own oracle at `t₁ = ∞` is again `xOracle`, one level down: that
curve is ramified at `t₁ = ∞`, so it passes to `s = √t₁` and solves over `ℚ(x)` there.

* `Z′ = c θ′`: `Z = θ` with `c = 1`, and a constant with `c = 0`;
* `Z′ = c (θ/t₂)′`: `Z = θ/t₂` with `c = 1`, and a constant with `c = 0`.

Each example records the bounds, the number of parameters and, for a basis of the constant
solutions, `c` and `Z`. These are computations checked with `native_decide`.
-/

namespace VerifiedRisch.Examples.CurveInfDeep

open VerifiedRisch VerifiedRisch.R2 VerifiedRisch.Ech

local notation "F" => GFrac (GFrac ℚ)

private def X0 : RischOps (GFrac ℚ) := xOps ratOps

private def xc (p : List ℚ) : GFrac ℚ := (p, [1])

/-- `K = ℚ(x)(t₁)`, `t₁ = eˣ`. -/
private def K1 : RischOps F := ktOps X0 true (xc [0, 1])

private def kc (a : GFrac ℚ) : F := ([a], [xc [1]])

private def t1 : F := ([xc [], xc [1]], [xc [1]])

/-- `θ² = t₁ t₂² + 1`. -/
private def fs : Row F := [[kc (xc [-1]), kc (xc []), K1.O.neg t1], []]

/-- `(log x)′ = 1/x`. -/
private def ηl : F := kc ([1], [0, 1])

private def mkR0 (n : ℕ) (fs : Row ℚ) (o : R2.Ord ℚ) (e : List ℤ) :
    ℚ → List (List ℚ) → List (List ℚ) × List (List ℚ) := constR ratOps.O n false 1 fs o e

/-- The oracle at `t₁ = ∞`, for curves over `ℚ(x)(t₁)`. -/
private def mkR1 (n : ℕ) (fs : Row (GFrac ℚ)) (o : R2.Ord (GFrac ℚ)) (e : List ℤ) :
    GFrac ℚ → List (List (GFrac ℚ)) → List (List (GFrac ℚ)) × List (List (GFrac ℚ)) :=
  xOracle n ratOps X0.O true (xc [1]) false 1 mkR0 fs o e

private def evF (f : List F) (v : List ℚ) : F :=
  (List.range f.length).foldl (fun a p ↦
    K1.O.add a (K1.O.mul (f.getD p (kc (xc []))) (kc (xc [v.getD p 0])))) (kc (xc []))

set_option synthInstance.maxSize 1000 in
private structure Sols where
  B : ℤ × ℕ × ℕ
  np : ℕ
  sols : List (List ℚ × El F)
deriving DecidableEq

private def rde (g : El F) : Option Sols :=
  (normBasis K1.O 2 fs).map fun (o, e) ↦
    let fr : GPoly F × GPoly F := ([kc (xc [])], [kc (xc [1])])
    let r := rdeAuto 2 fs K1 (xOracle 2 X0 K1.O false ηl true (xc [1]) mkR1 fs o e) false ηl o e
      fr [g]
    ⟨rdeBounds 2 K1 false ηl o e fr [g], r.2.np,
      (K1.ratNull r.2.np r.2.rows).map fun (v : List ℚ) ↦ (v.take 1, elNorm K1.O (ofW K1.O o
        (r.1, r.2.ys.map fun (y : List (List F)) ↦ y.map (evF · v))))⟩

/-- `(θ/d)′`. -/
private def gOf (d : GPoly F) : El F :=
  let w := ktW K1.O false ηl
  elDeriv K1.O 2 fs w (thetaD K1.O 2 fs w) (d, [[], [kc (xc [1])]])

/-- `0 ∈ K`. -/
private def k0 : F := ([], [xc [1]])

theorem deep_theta : rde (gOf [kc (xc [1])]) = some ⟨(2, 0, 0), 2,
    [([1], ([kc (xc [1])], [[], [kc (xc [1])]])),
      ([0], ([kc (xc [1])], [[kc (xc [1 / 9])], []]))]⟩ := by
  native_decide

theorem deep_theta_t : rde (gOf [k0, kc (xc [1])]) = some ⟨(1, 0, 0), 3,
    [([1], ([k0, kc (xc [1])], [[], [kc (xc [1])]])),
      ([0], ([kc (xc [1])], [[kc (xc [-1 / 10])], []]))]⟩ := by
  native_decide

end VerifiedRisch.Examples.CurveInfDeep
