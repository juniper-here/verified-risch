import VerifiedRisch.T3LiftFam
import VerifiedRisch.T3PlCert

/-!
# Lifting a problem's special points once, above the margin

`liftMargin P` lifts every special certificate of `P` by `marginT P`, the largest
`2 dmax + 3 + mufFin` over its points. The order bound `dmax` does not change under lifting
(`dmax_lift`), so the lifted problem has the precision margin `PlCert.MarginOK` at every point
(`liftMargin_margin`), for any valid `P`.
-/

namespace Curves

open CPoly Sup EllQuad.QCoords

variable {F : Type*} [Field F] [DecidableEq F] [CharZero F] [EllQuad.QCoords F]

/-- The margin a special point needs: `2 dmax + 3 + mufFin`. -/
def marginAt (P : CurveProb F) (ac : F × BranchCert F) : ℕ :=
  2 * PlComp.dmax P.Fc P.n ac.1 ac.2 + 3 + P.mufFin ac.1 ac.2.N

/-- The largest margin of the special points. -/
def marginT (P : CurveProb F) : ℕ := (P.pts.map (marginAt P)).foldr max 0

/-- **The problem with its special certificates lifted above the margin.** -/
def liftMargin (P : CurveProb F) : CurveProb F := liftP P (marginT P)

lemma liftMargin_Fc (P : CurveProb F) : (liftMargin P).Fc = P.Fc := rfl

lemma fE_liftMargin {C E : Type*} [Field C] [Field E] [Algebra C E] (S : CurveData C E)
    (P : CurveProb F) (ψ : F →+* C) : S.fE (liftMargin P) ψ = S.fE P ψ := rfl

lemma le_foldr_max_nat {l : List ℕ} {a : ℕ} (h : a ∈ l) : a ≤ l.foldr max 0 := by
  induction l with
  | nil => simp at h
  | cons b l ih =>
    rcases List.mem_cons.mp h with rfl | h
    · exact le_max_left _ _
    · exact (ih h).trans (le_max_right _ _)

/-- **The lifted problem has the precision margin at every special point.** -/
theorem liftMargin_margin {P : CurveProb F} (hV : P.ValidFacts) :
    ∀ ac ∈ (liftMargin P).pts, PlCert.MarginOK (liftMargin P) ac := by
  intro ac' hac'
  obtain ⟨ac, hac, rfl⟩ := List.mem_map.mp hac'
  change ac.2.N * (2 * PlComp.dmax P.Fc P.n ac.1 (liftAC P.Fc P.n (marginT P) ac).2 + 3 +
    P.mufFin ac.1 ac.2.N) ≤ ac.2.prec + ac.2.N * marginT P
  rw [PlCert.dmax_lift (marginT P) hV hac]
  have h1 : marginAt P ac ≤ marginT P := le_foldr_max_nat (List.mem_map.mpr ⟨ac, hac, rfl⟩)
  have h2 : ac.2.N * marginAt P ac ≤ ac.2.N * marginT P := Nat.mul_le_mul_left _ h1
  exact h2.trans (Nat.le_add_left _ _)

end Curves
