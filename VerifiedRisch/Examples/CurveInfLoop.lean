import VerifiedRisch.R2InfRde
import VerifiedRisch.XField
import VerifiedRisch.Base

/-!
# The Risch equation at infinity on `θ² = t² + 1` over `ℚ(x)`, `t = eˣ`

`infPrde` finds every `Y = y₀ + y₁ θ` (`yᵢ ∈ ℚ(x)[t]`, weighted degree `≤ N`) and constant `c`
with `Y′ + b Y = c G`. The residue algebra at infinity is `ℚ(x)[Y]/(Y² − 1)`, split by the
constant idempotents `(1 ± Y)/2` (`splitPrde`, which calls the parametric Risch solver of
`ℚ(x)`). Each example records the number of parameters and, for a basis of the constant
solutions of the conditions, `c` and the coordinates of `Y` (coefficients in `t`):

* `Y′ = c · 3t²θ`: `c = 1`, `Y = (1 + t²)θ`, and `c = 0`, `Y = 1`;
* `Y′ = c θ`: only `c = 0`, `Y = 1` (`∫ θ` needs a logarithm);
* `Y′ + Y = c (1 + 4t²)θ`: `c = 1`, `Y = (1 + t²)θ`, and no constant (`e⁻ˣ ∉ L`).

`rdeAuto` adds the denominators and the bounds: for `Z′ + f Z = c g` it records the bounds
(weighted degree of `Z` at infinity, order at `t`, bound at the poles of `f`), the denominator
`Q` and the solutions `Z = (Σ yᵢ wᵢ)/Q`:

* `Z′ = c (θ/(t − 1))′`: bounds `(0, 0, 0)`, `Q = 196(1 − t)`, and `c = 1`, `Z = −1 + θ/(t − 1)`,
  and `c = 0`, `Z = −1/196`;
* `Z′ = c (θ/t)′`: bounds `(0, 1, 0)`, `Q = −t`, and `c = ∓1/2`, `Z = −1/2 ∓ θ/(2t)`;
* `Z′ + Z = c θ`: `ℚ(x)`'s log-derivative test finds `−1 = −t′/t`, so the order at `t` may be
  `2`: bounds `(1, 2, 0)`, `Q = t²`, and only `c = 0`, `Z = 1/t = e⁻ˣ`.

These are computations checked with `native_decide`.
-/

namespace VerifiedRisch.Examples.CurveInfLoop

open VerifiedRisch VerifiedRisch.R2 VerifiedRisch.Ech

private def X0 : RischOps (GFrac ℚ) := xOps ratOps

private def xc (p : List ℚ) : GFrac ℚ := (p, [1])

private def fs : Row (GFrac ℚ) := [[xc [-1], xc [], xc [-1]], []]

/-- `t′ = t`. -/
private def wT : GPoly (GFrac ℚ) := [xc [], xc [1]]

/-- The idempotents `(1 ± Y)/2` and the inverse matrix. -/
private def Pm : List (List (GFrac ℚ)) := [[xc [1 / 2], xc [1 / 2]], [xc [1 / 2], xc [-1 / 2]]]
private def Qm : List (List (GFrac ℚ)) := [[xc [1], xc [1]], [xc [1], xc [-1]]]

/-- The value of a form at rational parameters. -/
private def evF (f : List (GFrac ℚ)) (v : List ℚ) : GFrac ℚ :=
  (List.range f.length).foldl (fun a p ↦
    X0.O.add a (X0.O.mul (f.getD p (xc [])) (xc [v.getD p 0]))) (xc [])

/-- One constant solution: `c` and the coordinates of `Y`. -/
private structure Sol where
  c : List ℚ
  y : List (List (GFrac ℚ))
deriving DecidableEq

/-- The number of parameters and the solutions. -/
private structure Sols where
  np : ℕ
  sols : List Sol
deriving DecidableEq

private def solve (b : GPoly (GFrac ℚ)) (G : Row (GFrac ℚ)) (N : ℤ) : Option Sols :=
  (normBasis X0.O 2 fs).map fun (o, e) ↦
    let EM := derivMat X0.O 2 fs wT o
    let Gw := toW X0.O 2 o ([xc [1]], G)
    let st := infPrde X0.O 2 (splitPrde X0.O 2 X0.prde Pm Qm) (xc []) (xc [1]) EM e [xc [1]] b
      [Gw.2] N
    ⟨st.np, (X0.ratNull st.np st.rows).map fun v ↦
      ⟨v.take 1, st.ys.map fun y ↦ y.map fun f ↦ evF f v⟩⟩

theorem solve_3t2 :
    solve [] [[], [xc [], xc [], xc [3]]] 3 =
      some ⟨2, [⟨[1], [[xc [], xc [], xc [], xc []], [xc [1], xc [], xc [1]]]⟩,
        ⟨[0], [[xc [1], xc [], xc [], xc []], [xc [], xc [], xc []]]⟩]⟩ := by
  native_decide

theorem solve_theta :
    solve [] [[], [xc [1]]] 2 = some ⟨2, [⟨[0], [[xc [1], xc [], xc []], [xc [], xc []]]⟩]⟩ := by
  native_decide

theorem solve_exp :
    solve [xc [1]] [[], [xc [1], xc [], xc [4]]] 3 =
      some ⟨1, [⟨[1], [[xc [], xc [], xc [], xc []], [xc [1], xc [], xc [1]]]⟩]⟩ := by
  native_decide

/-- `Z ↦ Z′`. -/
private def dEl (z : El (GFrac ℚ)) : El (GFrac ℚ) :=
  elDeriv X0.O 2 fs wT (thetaD X0.O 2 fs wT) z

/-- The bounds, the denominator, the number of parameters and the solutions. -/
private structure RSols where
  B : ℤ × ℕ × ℕ
  Q : GPoly (GFrac ℚ)
  np : ℕ
  sols : List Sol
deriving DecidableEq

private def rde (f : GFrac ℚ) (g : El (GFrac ℚ)) : Option RSols :=
  (normBasis X0.O 2 fs).map fun (o, e) ↦
    let B := rdeBounds 2 X0 true (xc [1]) o e ([f], [xc [1]]) [g]
    let r := rdeAuto 2 fs X0 (splitPrde X0.O 2 X0.prde Pm Qm) true (xc [1]) o e
      ([f], [xc [1]]) [g]
    ⟨B, r.1, r.2.np, (X0.ratNull r.2.np r.2.rows).map fun v ↦
      ⟨v.take 1, r.2.ys.map fun y ↦ y.map fun f ↦ evF f v⟩⟩

theorem rde_pole :
    rde (xc []) (dEl ([xc [-1], xc [1]], [[], [xc [1]]])) =
      some ⟨(0, 0, 0), [xc [196], xc [-196]], 2,
        [⟨[1], [[xc [-196], xc [196]], [xc [-196]]]⟩, ⟨[0], [[xc [-1], xc [1]], [xc []]]⟩]⟩ := by
  native_decide

theorem rde_pole_t :
    rde (xc []) (dEl ([xc [], xc [1]], [[], [xc [1]]])) =
      some ⟨(0, 1, 0), [xc [], xc [-1]], 3,
        [⟨[-1 / 2], [[xc [], xc [1 / 2]], [xc [1 / 2]]]⟩,
          ⟨[1 / 2], [[xc [], xc [1 / 2]], [xc [-1 / 2]]]⟩]⟩ := by
  native_decide

theorem rde_exp :
    rde (xc [1]) ([xc [1]], [[], [xc [1]]]) =
      some ⟨(1, 2, 0), [xc [], xc [], xc [1]], 3,
        [⟨[0], [[xc [], xc [1], xc [], xc []], [xc [], xc [], xc []]]⟩]⟩ := by
  native_decide

end VerifiedRisch.Examples.CurveInfLoop
