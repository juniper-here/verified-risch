import VerifiedRisch.R2InfRam
import VerifiedRisch.XField
import VerifiedRisch.Base

/-!
# The Risch equation on a curve ramified at infinity

On `θ² = x t`, `θ² = t` and `θ³ = t` over `ℚ(x)`, the places over `t = ∞` are ramified
(`θ ~ √(xt)`), so the residue algebra at infinity has nilpotents. `xOracle` passes to
`s = t^(1/E)`: for `θ² = x t`, `E = 2` and the curve `θ² = x s²` is unramified over `s = ∞`, with
residue algebra `ℚ(x)(√x)` (for `θ² = t`, `ℚ(x) × ℚ(x)`), and `ramPrde` solves the levels in
turn. Each example records the bounds (weighted degree at infinity, order at `t`, bound at the
poles of `f`), the denominator `Q`, the number of parameters and, for a basis of the constant
solutions, `c` and `Z`.

`θ² = x t`, `t = eˣ`:
* `Z′ = c θ′`: `Z = θ` with `c = 1`, and `Z = 1` with `c = 0`;
* `Z′ + Z = c ((θ/t)′ + θ/t)`: `Z = θ/t` with `c = 1`, and `Z = 1/(2t)` with `c = 0`;
* `Z′ + x Z = c ((θ/t)′ + x θ/t)`: `Z = θ/t` with `c = 1` only.

`θ² = x t`, `t = log x`:
* `Z′ = c θ′`: `Z = θ` with `c = 1`, and a constant with `c = 0`;
* `Z′ = c (θ/t)′`: `Z = θ/t` with `c = 1`, and a constant with `c = 0`;
* `Z′ + Z = c (θ′ + θ)`: `Z = θ` with `c = 1` only (`e⁻ˣ ∉ L`).

`θ² = t`, `t = log x` (the `s`-curve `θ² = s²` is reducible; the oracle does not mind):
* `Z′ = c θ′` and `Z′ = c (θ/t)′`: `Z = θ`, `Z = θ/t` with `c = 1`, and constants with `c = 0`.

`θ³ = t`, `t = eˣ` (`E = 2` does not separate the places over infinity; `E = 3` does):
* `Z′ = c θ′`: `Z = θ` with `c = 1`, and `Z = 1` with `c = 0`.

`θ² = x t`, `t = log x`, `f = −1/(2x) − (5 + 2x)/(2x t)`: `Z′ + f Z = c (−(1 + x) θ)` has
`Z = (t² + x t) θ` with `c = 1`. The weighted degree of `Z` exceeds that of `Z′ + f Z` by two,
so the bound comes from the `1/t` coefficient `a = −(5 + 2x)/(2x)` of `f`: `a = −5/2 · (log x)′ −
x′`, so `κ(a) = −5/2` (Bronstein 1990, Prop. 3.5).

These are computations checked with `native_decide`.
-/

namespace VerifiedRisch.Examples.CurveInfRam

open VerifiedRisch VerifiedRisch.R2 VerifiedRisch.Ech

private def X0 : RischOps (GFrac ℚ) := xOps ratOps

private def xc (p : List ℚ) : GFrac ℚ := (p, [1])

/-- `θ² = x t`. -/
private def fsA : Row (GFrac ℚ) := [[xc [], xc [0, -1]], []]

/-- `θ² = t`. -/
private def fsB : Row (GFrac ℚ) := [[xc [], xc [-1]], []]

/-- `θ³ = t`. -/
private def fsC : Row (GFrac ℚ) := [[xc [], xc [-1]], [], []]

/-- `(log x)′ = 1/x`. -/
private def ηl : GFrac ℚ := ([1], [0, 1])

private def evF (f : List (GFrac ℚ)) (v : List ℚ) : GFrac ℚ :=
  (List.range f.length).foldl (fun a p ↦
    X0.O.add a (X0.O.mul (f.getD p (xc [])) (xc [v.getD p 0]))) (xc [])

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

private def rdeF (N : ℕ) (fs : Row (GFrac ℚ)) (exp : Bool) (η : GFrac ℚ)
    (fr : GPoly (GFrac ℚ) × GPoly (GFrac ℚ)) (g : El (GFrac ℚ)) : Option Sols :=
  (normBasis X0.O N fs).map fun (o, e) ↦
    let r := rdeAuto N fs X0 (xOracle N ratOps X0.O exp η false 1 mkR fs o e) exp η o e fr [g]
    ⟨rdeBounds N X0 exp η o e fr [g], r.1, r.2.np,
      (X0.ratNull r.2.np r.2.rows).map fun v ↦
        ⟨v.take 1, elNorm X0.O (ofW X0.O o (r.1, r.2.ys.map (·.map (evF · v))))⟩⟩

private def rde (N : ℕ) (fs : Row (GFrac ℚ)) (exp : Bool) (η f : GFrac ℚ) (g : El (GFrac ℚ)) :
    Option Sols :=
  rdeF N fs exp η ([f], [xc [1]]) g

/-- `θ/d` (on a curve of degree `N`). -/
private def th (N : ℕ) (d : GPoly (GFrac ℚ)) : El (GFrac ℚ) :=
  (d, [] :: [xc [1]] :: List.replicate (N - 2) [])

/-- `Z′ + f Z` for `Z = θ/d`. -/
private def gOf (N : ℕ) (fs : Row (GFrac ℚ)) (exp : Bool) (η f : GFrac ℚ) (d : GPoly (GFrac ℚ)) :
    El (GFrac ℚ) :=
  let w := ktW X0.O exp η
  elAdd X0.O (elDeriv X0.O N fs w (thetaD X0.O N fs w) (th N d))
    (elMul X0.O N fs ([xc [1]], [[f]]) (th N d))

theorem exp_theta : rde 2 fsA true (xc [1]) (xc []) (gOf 2 fsA true (xc [1]) (xc []) [xc [1]]) =
    some ⟨(1, 0, 0), [xc [1]], 2,
      [⟨[1], ([xc [1]], [[], [xc [1]]])⟩, ⟨[0], ([xc [1]], [[xc [1]], []])⟩]⟩ := by
  native_decide

theorem exp_theta_t :
    rde 2 fsA true (xc [1]) (xc [1]) (gOf 2 fsA true (xc [1]) (xc [1]) [xc [], xc [1]]) =
      some ⟨(0, 2, 0), [xc [], xc [], ([0, 2], [1, 1])], 2,
        [⟨[1], ([xc [], xc [1]], [[], [xc [1]]])⟩,
          ⟨[0], ([xc [], xc [1]], [[xc [1 / 2]], []])⟩]⟩ := by
  native_decide

theorem exp_theta_t_x :
    rde 2 fsA true (xc [1]) (xc [0, 1]) (gOf 2 fsA true (xc [1]) (xc [0, 1]) [xc [], xc [1]]) =
      some ⟨(0, 1, 0), [xc [], ([0, 1], [1 / 2, -1 / 2, 1])], 1,
        [⟨[1], ([xc [], xc [1]], [[], [xc [1]]])⟩]⟩ := by
  native_decide

theorem log_theta : rde 2 fsA false ηl (xc []) (gOf 2 fsA false ηl (xc []) [xc [1]]) =
    some ⟨(2, 0, 0), [xc [-1]], 2,
      [⟨[1], ([xc [1]], [[], [xc [1]]])⟩, ⟨[0], ([xc [1]], [[xc [-2]], []])⟩]⟩ := by
  native_decide

theorem log_theta_t : rde 2 fsA false ηl (xc []) (gOf 2 fsA false ηl (xc []) [xc [], xc [1]]) =
    some ⟨(1, 0, 0), [xc [], xc [2]], 3,
      [⟨[1], ([xc [], xc [1]], [[], [xc [1]]])⟩, ⟨[0], ([xc [1]], [[xc [-1 / 2]], []])⟩]⟩ := by
  native_decide

theorem log_theta_one : rde 2 fsA false ηl (xc [1]) (gOf 2 fsA false ηl (xc [1]) [xc [1]]) =
    some ⟨(2, 0, 0), [([-1, -2], [1])], 1, [⟨[1], ([xc [1]], [[], [xc [1]]])⟩]⟩ := by
  native_decide

theorem sqrt_log : rde 2 fsB false ηl (xc []) (gOf 2 fsB false ηl (xc []) [xc [1]]) =
    some ⟨(1, 0, 0), [xc [0, 2]], 2,
      [⟨[1], ([xc [1]], [[], [xc [1]]])⟩, ⟨[0], ([xc [1]], [[xc [1 / 2]], []])⟩]⟩ := by
  native_decide

theorem sqrt_log_t : rde 2 fsB false ηl (xc []) (gOf 2 fsB false ηl (xc []) [xc [], xc [1]]) =
    some ⟨(1, 0, 0), [xc [], xc [0, -4]], 3,
      [⟨[1], ([xc [], xc [1]], [[], [xc [1]]])⟩, ⟨[0], ([xc [1]], [[xc [-1 / 4]], []])⟩]⟩ := by
  native_decide

theorem cube_exp : rde 3 fsC true (xc [1]) (xc []) (gOf 3 fsC true (xc [1]) (xc []) [xc [1]]) =
    some ⟨(1, 0, 0), [xc [1]], 2, [⟨[1], ([xc [1]], [[], [xc [1]], []])⟩,
      ⟨[0], ([xc [1]], [[xc [1]], [], []])⟩]⟩ := by
  native_decide

/-- `f = −1/(2x) − (5 + 2x)/(2x t)` and `Z = (t² + x t) θ` on `θ² = x t`, `t = log x`:
`Z′ + f Z = −(1 + x) θ`. -/
theorem log_kappa : rdeF 2 fsA false ηl ([([-5, -2], [0, 2]), ([-1], [0, 2])], [xc [], xc [1]])
    ([xc [1]], [[], [xc [-1, -1]]]) =
      some ⟨(3, 0, 0), [xc [1]], 3, [⟨[1], ([xc [1]], [[], [xc [], xc [0, 1], xc [1]]])⟩]⟩ := by
  native_decide

end VerifiedRisch.Examples.CurveInfRam
