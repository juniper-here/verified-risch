import VerifiedRisch.CurveProbOf
import VerifiedRisch.DiffMaps
import VerifiedRisch.CurveShape
import VerifiedRisch.CurveIrr

/-!
# The curve over the algebraic closure of `ℚ(θ)`

For a curve `C0` over `ℚ(θ) = NFK.NF f` that stays irreducible over the algebraic closure `K̄` of
`ℚ(θ)` (`AbsIrr C0`), `Ebar = K̄(x)[y]/(F)` with `x′ = 1` is a realization of the curve with
algebraically closed constants, as RTB's decision on curves needs (`curveBar`):

* `Kbar f`, with the zero derivation; `ιb : NFC.NF f → K̄`;
* `Fbar C0`, the curve over `K̄`, `FbarX C0` over `K̄(x)`, `Ebar = AdjoinRoot (FbarX C0)`;
* `curveBar`: the `CurveData` (`x`, `y`, `F`), with `x′ = 1`, constants `K̄` and `Ebar = K̄(x, y)`.
-/

open Polynomial CPoly Differential IntermediateField

namespace VerifiedRisch

namespace CurveBar

open Nf

variable (f : CPoly ℚ) [Fact (Irreducible (toPoly f))]

/-- The algebraic closure of `ℚ(θ)`. -/
abbrev Kbar : Type := AlgebraicClosure (NFK.NF f)

/-- The zero derivation on `K̄`. -/
noncomputable scoped instance : Differential (Kbar f) := ⟨0⟩

lemma kbar_deriv (c : Kbar f) : c′ = 0 := rfl

/-- `NFC.NF f → K̄`. -/
noncomputable def ιb : NFC.NF f →+* Kbar f :=
  (algebraMap (NFK.NF f) (Kbar f)).comp (nfConv f).symm.toRingHom

/-- The curve over `K̄`. -/
noncomputable def Fbar (C0 : Curves.CurveProb (NFC.NF f)) : (Kbar f)[X][X] :=
  (Sup.toB C0.Fc).map (mapRingHom (ιb f))

/-- **The curve stays irreducible over `K̄`.** -/
def AbsIrr (C0 : Curves.CurveProb (NFC.NF f)) : Prop := Irreducible (Fbar f C0)

/-- The curve over `K̄(x)`. -/
noncomputable def FbarX (C0 : Curves.CurveProb (NFC.NF f)) : (RatFunc (Kbar f))[X] :=
  (Fbar f C0).map (algebraMap (Kbar f)[X] (RatFunc (Kbar f)))

variable {f} in
lemma fbar_monic {C0 : Curves.CurveProb (NFC.NF f)} (hS : C0.shapeOK = true) :
    (Fbar f C0).Monic :=
  (CurveNF.shapeFacts C0 hS).2.1.1.map _

variable {f} in
lemma fbarX_monic {C0 : Curves.CurveProb (NFC.NF f)} (hS : C0.shapeOK = true) :
    (FbarX f C0).Monic :=
  (fbar_monic hS).map _

variable {f} in
lemma fbarX_irreducible {C0 : Curves.CurveProb (NFC.NF f)} (hS : C0.shapeOK = true)
    (habs : AbsIrr f C0) : Irreducible (FbarX f C0) :=
  ((fbar_monic hS).irreducible_iff_irreducible_map_fraction_map).1 habs

/-- `x′ = 1` on `K̄(x)`, written as the image of the base level's `x′`. -/
noncomputable def vb : (Kbar f)[X] :=
  (GPoly.toPoly (nfRischField f).M (xW (nfOps f).O)).map (algebraMap (NFK.NF f) (Kbar f))

lemma vb_eq : vb f = 1 := by
  simp [vb, xW, GPoly.toPoly, (nfRischField f).M.sem_one]

noncomputable scoped instance : Differential (RatFunc (Kbar f)) := ratFuncOfDeriv (vb f)

section Ebar

variable (C0 : Curves.CurveProb (NFC.NF f)) [Fact (Irreducible (FbarX f C0))]
  [Fact (FbarX f C0).Monic]

/-- `K̄(x)[y]/(F)`. -/
abbrev Ebar : Type := AdjoinRoot (FbarX f C0)

instance : CharZero (Ebar f C0) :=
  charZero_of_injective_algebraMap (algebraMap (RatFunc (Kbar f)) (Ebar f C0)).injective

omit [Fact (Irreducible (FbarX f C0))] [Fact (FbarX f C0).Monic] in
lemma ebar_algebraMap (c : Kbar f) : algebraMap (Kbar f) (Ebar f C0) c =
    algebraMap (RatFunc (Kbar f)) (Ebar f C0) (algebraMap (Kbar f) (RatFunc (Kbar f)) c) :=
  IsScalarTower.algebraMap_apply _ _ _ c

lemma ebar_C_deriv (c : Kbar f) : (algebraMap (Kbar f) (Ebar f C0) c)′ = 0 := by
  have := differentialAlgebra_ratFuncOfDeriv (vb f)
  rw [ebar_algebraMap, deriv_algebraMap, deriv_algebraMap, kbar_deriv, map_zero, map_zero]

noncomputable instance : DifferentialAlgebra (Kbar f) (Ebar f C0) :=
  ⟨fun c ↦ by rw [ebar_C_deriv, kbar_deriv, map_zero]⟩

/-- `x` in `Ebar`. -/
noncomputable def xb : Ebar f C0 := algebraMap (RatFunc (Kbar f)) (Ebar f C0) RatFunc.X

lemma xb_deriv : (xb f C0)′ = 1 := by
  rw [xb, deriv_algebraMap, ratFuncOfDeriv_X, vb_eq, map_one, map_one]

omit [Fact (FbarX f C0).Monic] in
lemma aeval_xb (q : (Kbar f)[X]) : aeval (xb f C0) q =
    algebraMap (RatFunc (Kbar f)) (Ebar f C0) (algebraMap (Kbar f)[X] (RatFunc (Kbar f)) q) := by
  rw [xb, ← RatFunc.algebraMap_X, Polynomial.aeval_algebraMap_apply,
    Polynomial.aeval_algebraMap_apply, aeval_X_left_apply]

omit [Fact (FbarX f C0).Monic] in
lemma root_fbar : ((Fbar f C0).map (aeval (xb f C0)).toRingHom).eval (AdjoinRoot.root _) = 0 := by
  have hh : (aeval (xb f C0)).toRingHom = (algebraMap (RatFunc (Kbar f)) (Ebar f C0)).comp
      (algebraMap (Kbar f)[X] (RatFunc (Kbar f))) := by
    exact RingHom.ext fun q ↦ aeval_xb f C0 q
  rw [hh, ← Polynomial.map_map, ← FbarX, eval_map, ← aeval_def, AdjoinRoot.aeval_eq,
    AdjoinRoot.mk_self]

variable {f C0}

/-- **The curve over `K̄`, realized in `Ebar`.** -/
noncomputable def curveBar (hS : C0.shapeOK = true) (habs : AbsIrr f C0) :
    Curves.CurveData (Kbar f) (Ebar f C0) where
  x := xb f C0
  y := AdjoinRoot.root _
  F := Fbar f C0
  htr := Differential.transcendental_of_deriv_ne_zero (kbar_deriv f)
    (by rw [xb_deriv]; exact one_ne_zero)
  monic := fbar_monic hS
  irr := curve_irr' _ _ (Differential.transcendental_of_deriv_ne_zero (kbar_deriv f)
    (by rw [xb_deriv]; exact one_ne_zero)) _ (fbar_monic hS) habs (root_fbar f C0)
  root := root_fbar f C0

omit [Fact (FbarX f C0).Monic] in
/-- **`Ebar` is generated by `x` and `y`** over `K̄`. -/
lemma ebar_gen (z : Ebar f C0) :
    z ∈ (Kbar f)⟮xb f C0⟯⟮AdjoinRoot.root (FbarX f C0)⟯ := by
  set T := (Kbar f)⟮xb f C0⟯⟮AdjoinRoot.root (FbarX f C0)⟯
  have hK : ∀ w ∈ (Kbar f)⟮xb f C0⟯, w ∈ T := fun w hw ↦ T.algebraMap_mem ⟨w, hw⟩
  have hp : ∀ p : (Kbar f)[X], aeval (xb f C0) p ∈ T := fun p ↦ by
    induction p using Polynomial.induction_on with
    | C c => rw [aeval_C]; exact hK _ (IntermediateField.algebraMap_mem _ c)
    | add p q hp hq => rw [map_add]; exact add_mem hp hq
    | monomial n c ih =>
      rw [pow_succ, ← mul_assoc, map_mul, aeval_X]
      exact mul_mem ih (hK _ (IntermediateField.mem_adjoin_simple_self _ _))
  have hr : ∀ r : RatFunc (Kbar f), algebraMap (RatFunc (Kbar f)) (Ebar f C0) r ∈ T := fun r ↦ by
    rw [← RatFunc.num_div_denom r, map_div₀, ← aeval_xb, ← aeval_xb]
    exact div_mem (hp _) (hp _)
  obtain ⟨g, rfl⟩ := AdjoinRoot.mk_surjective z
  rw [← AdjoinRoot.aeval_eq]
  induction g using Polynomial.induction_on with
  | C r => rw [aeval_C]; exact hr r
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | monomial n r ih =>
    rw [pow_succ, ← mul_assoc, map_mul, aeval_X]
    exact mul_mem ih (IntermediateField.mem_adjoin_simple_self _ _)

end Ebar

end CurveBar

end VerifiedRisch
