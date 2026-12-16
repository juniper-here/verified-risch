import VerifiedRisch.R2InfPrim
import RischTragerBronstein.Computable.CurveModel

/-!
# The residue algebra at infinity

`normBasis` gives an integral basis normal at infinity with exponents `e`; `resTable` and
`resDeriv` give the multiplication table and the derivation of the residue algebra
`R̄ = O_∞ / z O_∞` (`z = 1/t`) in the basis `w̄ᵢ` of the reductions of `t^(eᵢ) wᵢ`. `infOk`
checks that none of the entries has a pole at infinity. Each example records
`(e, infOk, table, derivation)`.

* `y² = x³ + 1` over `ℚ`, `t = x`: `w̃ = 1, y/x²`, and `R̄ = ℚ[ε]/(ε²)` (one ramified place);
* `θ² = t² + 1` over `ℚ`, `t′ = t`: `w̃ = 1, θ/t`, and `R̄ = ℚ[Y]/(Y² − 1)` (two places);
* `θ² = x t² + 1` over `ℚ(x)`, `t′ = t` (`t = eˣ`): `w̃ = 1, θ/t`, `R̄ = ℚ(x)[Y]/(Y² − x)`, a
  quadratic extension of `ℚ(x)`, with `δ(Y) = Y/(2x)`.

`primElt` presents a reduced `R̄` as `K[Z]/(m)`: on `y² = x³ + 1` it finds nothing (`R̄` is not
reduced), on `θ² = t² + 1` it finds `v = 1 + Y` with `m = Z(Z − 2)` (two places), and on
`θ² = x t² + 1` it finds `v = 1 + Y` with `m = (Z − 1)² − x`.

These are computations checked with `native_decide`.
-/

namespace VerifiedRisch.Examples.CurveInfRes

open VerifiedRisch.R2 VerifiedRisch.Ech

private def Qc : COps ℚ := COps.ofDecidableField ℚ

private abbrev XO := Curves.xOpsR ℚ

/-- The exponents, the check, the table and the derivation. -/
private structure Res (α : Type) where
  e : List ℤ
  ok : Bool
  tab : List (List (List α))
  der : List (List α)
deriving DecidableEq

private def run {α : Type} (O : COps α) (n : ℕ) (fs : Row α) (w : GPoly α) : Option (Res α) :=
  (normBasis O n fs).map fun (o, e) ↦
    ⟨e, infOk O n fs w o e, resTable O n fs o e, resDeriv O n fs w o e⟩

theorem res_ell :
    run Qc 2 [[-1, 0, 0, -1], []] [1] =
      some ⟨[0, -2], true, [[[1, 0], [0, 1]], [[0, 1], [0, 0]]], [[0, 0], [0, 0]]⟩ := by
  native_decide

theorem res_split :
    run Qc 2 [[-1, 0, -1], []] [0, 1] =
      some ⟨[0, -1], true, [[[1, 0], [0, 1]], [[0, 1], [1, 0]]], [[0, 0], [0, 0]]⟩ := by
  native_decide

theorem res_sqrt_x :
    run XO 2 [[([-1], [1]), ([], [1]), ([0, -1], [1])], []] [([], [1]), ([1], [1])] =
      some ⟨[0, -1], true,
        [[[([1], [1]), ([], [1])], [([], [1]), ([1], [1])]],
          [[([], [1]), ([1], [1])], [([0, 1], [1]), ([], [1])]]],
        [[([], [1]), ([], [1])], [([], [1]), ([1 / 2], [0, 1])]]⟩ := by
  native_decide

/-- The unit of `R̄` and the primitive element with its polynomial. -/
private structure Prim (α : Type) where
  one : List α
  pe : Option (List α × GPoly α)
deriving DecidableEq

private def prim {α : Type} (O : COps α) (n : ℕ) (fs : Row α) : Option (Prim α) :=
  (normBasis O n fs).map fun (o, e) ↦
    ⟨resOne O n o e, primElt O n (resTable O n fs o e) (n * n)⟩

theorem prim_ell : prim Qc 2 [[-1, 0, 0, -1], []] = some ⟨[1, 0], none⟩ := by
  native_decide

theorem prim_split : prim Qc 2 [[-1, 0, -1], []] = some ⟨[1, 0], some ([1, 1], [0, -2, 1])⟩ :=
    by
  native_decide

theorem prim_sqrt_x :
    prim XO 2 [[([-1], [1]), ([], [1]), ([0, -1], [1])], []] =
      some ⟨[([1], [1]), ([], [1])],
        some ([([1], [1]), ([1], [1])], [([1, -1], [1]), ([-2], [1]), ([1], [1])])⟩ := by
  native_decide

end VerifiedRisch.Examples.CurveInfRes
