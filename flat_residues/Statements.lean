import VerifiedRisch.FlatResidue
open VerifiedRisch.FlatResidue
namespace Pieces
variable {C K L : Type*} [Field C] [Field K] [Field L] [Algebra C K] [Algebra K L] [Algebra C L]
  [IsScalarTower C K L]

/-- Piece 2: derivatives of regular functions with respect to a uniformizer are regular.
`L` is a function field of one variable over `K`: algebraic over `K(X)` with `X` transcendental, and `dX X = 1`. -/
theorem div_dX_mem [CharZero K] (dX : Derivation K L L) (hfg : (⊤ : IntermediateField K L).FG)
    (X : L) (hXt : Transcendental K X) (hXalg : Algebra.IsAlgebraic (IntermediateField.adjoin K {X}) L)
    (hdX : dX X = 1)
    (v : ValuationSubring L) (hv : IsPlace (K := K) v) {π : L} (hπ : IsUnif v π) {x : L}
    (hx : x ∈ v) : dX x / dX π ∈ v := by
  sorry

/-- Piece 3: a logarithmic derivative has the order as its residue. Same setting as piece 2. -/
theorem hasResidue_logDeriv [CharZero K] [CharZero C] (dX : Derivation K L L)
    (hfg : (⊤ : IntermediateField K L).FG)
    (X : L) (hXt : Transcendental K X) (hXalg : Algebra.IsAlgebraic (IntermediateField.adjoin K {X}) L)
    (hdX : dX X = 1)
    (v : ValuationSubring L) (hv : IsPlace (K := K) v)
    {u : L} {n : ℤ} (hu : OrdEq v u n) :
    HasResidue C dX v (dX u / u) (n : C) := by
  sorry
end Pieces
