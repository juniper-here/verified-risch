import VerifiedRisch.FlatResidue
open VerifiedRisch.FlatResidue
namespace Pieces
variable {C K L : Type*} [Field C] [Field K] [Field L] [Algebra C K] [Algebra K L] [Algebra C L]
  [IsScalarTower C K L]

/-- Piece FR-2. -/
theorem comm_of_separable (X : L) (dX : Derivation K L L) (d : Derivation C L L)
    [Algebra.IsSeparable (IntermediateField.adjoin K {X}) L]
    (hK : ∀ k : K, d (dX (algebraMap K L k)) = dX (d (algebraMap K L k)))
    (hX : d (dX X) = dX (d X)) :
    ∀ x : L, d (dX x) = dX (d x) := by
  sorry

/-- Piece FR-4: derivatives of regular functions with respect to a uniformizer are regular. -/
theorem div_dX_mem [CharZero K] (dX : Derivation K L L) (hfg : (⊤ : IntermediateField K L).FG)
    (v : ValuationSubring L) (hv : IsPlace (K := K) v) {π : L} (hπ : IsUnif v π) {x : L}
    (hx : x ∈ v) : dX x / dX π ∈ v := by
  sorry

/-- Piece FR-5: a logarithmic derivative has the order as its residue. -/
theorem hasResidue_logDeriv [CharZero K] [CharZero C] (dX : Derivation K L L)
    (hfg : (⊤ : IntermediateField K L).FG) (v : ValuationSubring L) (hv : IsPlace (K := K) v)
    {u : L} {n : ℤ} (hu : OrdEq v u n) :
    HasResidue C dX v (dX u / u) (n : C) := by
  sorry
end Pieces
