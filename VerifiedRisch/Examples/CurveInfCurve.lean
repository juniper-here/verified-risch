import VerifiedRisch.R2InfCurve
import VerifiedRisch.XField
import VerifiedRisch.Base

/-!
# The Risch equation on a curve whose residue algebra at infinity does not split

Over the constants (`k = ℚ`, `x′ = 1`), `rdeAuto` with the linear-algebra oracle `constR` and
`f ∈ ℚ(x)` with poles. Each example records the bounds (weighted degree at infinity, order at
`t`, bound at the poles of `f`), the denominator `Q`, the number of parameters and, for a basis
of the constant solutions, `c` and the coordinates of `Y` (`Z = Σ yᵢ wᵢ / Q`):

* `Z′ + Z/x = 3x c`: `Z = x²` with `c = 1`, and `Z = 1/x` with `c = 0` (a pole of `f` at `0`,
  indicial root `1`);
* `Z′ + Z/(2x) = 0` over `ℚ(x)`: only `Z = 0` (`x^(−1/2)` is not rational);
* the same on `y² = x`: `Z = y/x = 1/y`;
* `Z′ + x Z = c (1/(2x) + x) y` on `y² = x`: `Z = y` with `c = 1`.

On `θ² = x t² + 1` over `ℚ(x)`, `t = eˣ`, the residue algebra at infinity is `ℚ(x)[α]/(α² − x)`
(`α` the residue of `θ/t`), a field. `curvePrde` solves its equations on the curve
`Z² = x` over `ℚ(x)` (`inner`), one level down. Each example records the bounds, `Q`, the number
of parameters and, for a basis of the constant solutions, `c` and `Z`:

* `Z′ = c θ′`: `Z = θ` with `c = 1`, and `Z = 1` with `c = 0`;
* `Z′ + Z = c ((θ/x)′ + θ/x)`: `Z = θ/x` with `c = 1`, and `Z = 1/(2t) = e⁻ˣ/2` with `c = 0`;
* `Z′ + Z = c ((θ/t)′ + θ/t)`: `Z = θ/t` with `c = 1`, and `Z = 1/t` with `c = 0`;
* `Z′ + x Z = c ((θ/t)′ + x θ/t)`: `Z = θ/t` with `c = 1` only (`e^(−x²/2)` is not in `L`).

These are computations checked with `native_decide`.
-/

namespace VerifiedRisch.Examples.CurveInfCurve

open VerifiedRisch VerifiedRisch.R2 VerifiedRisch.Ech

/-! ## Over the constants -/

private def evQ (f v : List ℚ) : ℚ :=
  (List.range f.length).foldl (fun a p ↦ a + f.getD p 0 * v.getD p 0) 0

private structure QSol where
  c : List ℚ
  ys : List (List ℚ)
deriving DecidableEq

private structure QSols where
  B : ℤ × ℕ × ℕ
  Q : GPoly ℚ
  np : ℕ
  sols : List QSol
deriving DecidableEq

private def runQ (n : ℕ) (fs : Row ℚ) (fr : GPoly ℚ × GPoly ℚ) (g : El ℚ) : Option QSols :=
  (normBasis ratOps.O n fs).map fun (o, e) ↦
    let r := rdeAuto n fs ratOps (constR ratOps.O n false 1 fs o e) false 1 o e fr [g]
    ⟨rdeBounds n ratOps false 1 o e fr [g], r.1, r.2.np,
      (ratOps.ratNull r.2.np r.2.rows).map fun v ↦ ⟨v.take 1, r.2.ys.map (·.map (evQ · v))⟩⟩

theorem q_pole : runQ 1 [[]] ([1], [0, 1]) ([1], [[0, 3]]) =
    some ⟨(2, 0, 1), [0, 1], 2, [⟨[1], [[0, 0, 0, 1]]⟩, ⟨[0], [[1, 0, 0, 0]]⟩]⟩ := by
  native_decide

theorem q_half : runQ 1 [[]] ([1], [0, 2]) ([1], [[]]) =
    some ⟨(1, 0, 1), [0, 1], 2, [⟨[1], [[0, 0, 0]]⟩]⟩ := by
  native_decide

theorem q_sqrt : runQ 2 [[0, -1], []] ([1], [0, 2]) ([1], [[], []]) =
    some ⟨(1, 0, 1), [0, 1], 3, [⟨[1], [[0, 0, 0], [0, 0]]⟩, ⟨[0], [[0, 0, 0], [1, 0]]⟩]⟩ := by
  native_decide

theorem q_sqrt_x : runQ 2 [[0, -1], []] ([0, 1], [1]) ([0, 2], [[], [1, 0, 2]]) =
    some ⟨(3, 0, 0), [2], 1, [⟨[1], [[0, 0, 0, 0], [2, 0, 0]]⟩]⟩ := by
  native_decide

/-! ## Over `ℚ(x)`, `t = eˣ` -/

private def X0 : RischOps (GFrac ℚ) := xOps ratOps

private def xc (p : List ℚ) : GFrac ℚ := (p, [1])

private def fs : Row (GFrac ℚ) := [[xc [-1], xc [], xc [0, -1]], []]

private def wT : GPoly (GFrac ℚ) := ktW X0.O true (xc [1])

private def evF (f : List (GFrac ℚ)) (v : List ℚ) : GFrac ℚ :=
  (List.range f.length).foldl (fun a p ↦
    X0.O.add a (X0.O.mul (f.getD p (xc [])) (xc [v.getD p 0]))) (xc [])

private def dEl (z : El (GFrac ℚ)) : El (GFrac ℚ) := elDeriv X0.O 2 fs wT (thetaD X0.O 2 fs wT) z

private def mkR (n : ℕ) (fs : Row ℚ) (o : R2.Ord ℚ) (e : List ℤ) :
    ℚ → List (List ℚ) → List (List ℚ) × List (List ℚ) := constR ratOps.O n false 1 fs o e

private structure Sol where
  c : List ℚ
  z : El (GFrac ℚ)
deriving DecidableEq

private structure Sols where
  B : ℤ × ℕ × ℕ
  Q : GPoly (GFrac ℚ)
  np : ℕ
  sols : List Sol
deriving DecidableEq

private def rde (f : GFrac ℚ) (g : El (GFrac ℚ)) : Option Sols :=
  (normBasis X0.O 2 fs).map fun (o, e) ↦
    let c := resTable X0.O 2 fs o e
    let I := inner 2 ratOps X0.O c [resTheta 2 X0.O o e 1] 4
    let r := rdeAuto 2 fs X0 (curvePrde 2 ratOps X0.O false 1 mkR c (resOne X0.O 2 o e) I)
      true (xc [1]) o e ([f], [xc [1]]) [g]
    ⟨rdeBounds 2 X0 true (xc [1]) o e ([f], [xc [1]]) [g], r.1, r.2.np,
      (X0.ratNull r.2.np r.2.rows).map fun v ↦
        ⟨v.take 1, elNorm X0.O (ofW X0.O o (r.1, r.2.ys.map (·.map (evF · v))))⟩⟩

/-- `θ/d`. -/
private def thOver (d : GPoly (GFrac ℚ)) : El (GFrac ℚ) := (d, [[], [xc [1]]])

/-- `Z′ + f Z` for `Z = θ/d`. -/
private def gOf (f : GFrac ℚ) (d : GPoly (GFrac ℚ)) : El (GFrac ℚ) :=
  elAdd X0.O (dEl (thOver d)) (elMul X0.O 2 fs ([xc [1]], [[f]]) (thOver d))

theorem curve_theta : rde (xc []) (dEl (thOver [xc [1]])) =
    some ⟨(1, 0, 0), [xc [1]], 2,
      [⟨[1], ([xc [1]], [[], [xc [1]]])⟩, ⟨[0], ([xc [1]], [[xc [1]], []])⟩]⟩ := by
  native_decide

theorem curve_theta_x : rde (xc [1]) (gOf (xc [1]) [xc [0, 1]]) =
    some ⟨(1, 2, 0), [xc [], xc [], ([-1 / 2, 2], [1 / 2, 1])], 2,
      [⟨[1], ([xc [1]], [[], [([1], [0, 1])]])⟩,
        ⟨[0], ([xc [], xc [1]], [[xc [1 / 2]], []])⟩]⟩ := by
  native_decide

theorem curve_theta_t : rde (xc [1]) (gOf (xc [1]) [xc [], xc [1]]) =
    some ⟨(0, 2, 0), [xc [], xc [], xc [1]], 2,
      [⟨[1], ([xc [], xc [1]], [[], [xc [1]]])⟩, ⟨[0], ([xc [], xc [1]], [[xc [1]], []])⟩]⟩ := by
  native_decide

theorem curve_theta_t_x : rde (xc [0, 1]) (gOf (xc [0, 1]) [xc [], xc [1]]) =
    some ⟨(0, 1, 0), [xc [], ([1], [-1, 1])], 1,
      [⟨[1], ([xc [], xc [1]], [[], [xc [1]]])⟩]⟩ := by
  native_decide

end VerifiedRisch.Examples.CurveInfCurve
