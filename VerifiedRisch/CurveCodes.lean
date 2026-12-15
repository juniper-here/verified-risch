import VerifiedRisch.CurveLRValid
import VerifiedRisch.AdjoinModel
import VerifiedRisch.CodeEval
import VerifiedRisch.LdrRows
import VerifiedRisch.NfConv

/-!
# Codes for the curve field `L` and for `LR = L[z]/(R)`

* `MX f`: the base model of `ℚ(θ)(x)` (codes `GFrac (NF f)`);
* `fxCode C0`: codes of the curve's equation over `ℚ(θ)(x)`, with `toPoly = FX f C0`;
* `ML f C0`: the model of `L = ℚ(θ)(x)[y]/(F)` (codes `GPoly (GFrac (NF f))`), the curve
  level's own model;
* `rCode`: codes of `R` over `L`; `MR`: the model of `LR`;
* `κR c`: the code in `LR` of a constant `c ∈ ℚ(γ)`, a polynomial in `z` with rational
  coefficients.
-/

open Polynomial CPoly Differential

set_option linter.unusedSectionVars false

namespace VerifiedRisch

namespace CurveBar

open Nf

variable (f : CPoly ℚ) [Fact (Irreducible (toPoly f))] (C0 : Curves.CurveProb (NFC.NF f))

/-- The base model of `ℚ(θ)(x)`. -/
noncomputable abbrev MX : CField (GFrac (NFK.NF f)) (RatFunc (NFK.NF f)) (xOps (nfOps f)).O :=
  (Level.baseNf f).R.M

/-- The base operations. -/
abbrev OX : COps (GFrac (NFK.NF f)) := (xOps (nfOps f)).O

/-- A polynomial in `x` over `ℚ(θ)`, as a code of `ℚ(θ)(x)`. -/
def polyCode (q : CPoly (NFC.NF f)) : GFrac (NFK.NF f) := (q.map (nfcToNfk f), [(nfOps f).O.one])

lemma nfcToNfk_eq (c : NFC.NF f) : nfcToNfk f c = (nfConv f).symm c := rfl

lemma toPoly_map_nfc (q : CPoly (NFC.NF f)) :
    CPoly.toPoly (q.map (nfcToNfk f)) = (CPoly.toPoly q).map (nfConv f).symm.toRingHom := by
  induction q with
  | nil => simp
  | cons a q ih => simp [ih, nfcToNfk_eq]

lemma sem_polyCode (q : CPoly (NFC.NF f)) :
    (MX f).sem (polyCode f q) = algebraMap (NFK.NF f)[X] (RatFunc (NFK.NF f))
      ((CPoly.toPoly q).map (nfConv f).symm.toRingHom) := by
  change GFrac.sem (nfRischField f).M _ = _
  rw [GFrac.sem, polyCode, toPoly_nfM, toPoly_nfM, toPoly_map_nfc]
  simp only [CPoly.toPoly_cons, CPoly.toPoly_nil, mul_zero, add_zero, RatFunc.algebraMap_C]
  rw [show (nfOps f).O.one = (1 : NFK.NF f) from rfl, map_one, div_one]

/-- **Codes of the curve's equation.** -/
def fxCode : GPoly (GFrac (NFK.NF f)) := C0.Fc.map (polyCode f)

lemma toPoly_fxCode : GPoly.toPoly (MX f) (fxCode f C0) = FX f C0 := by
  rw [FX, fxCode]
  induction C0.Fc with
  | nil => simp
  | cons a W ih => simp [ih, sem_polyCode]

variable [Fact (Irreducible (FX f C0))] [Fact (FX f C0).Monic]

/-- **The model of the curve field `L`**: polynomials in `y` over `ℚ(θ)(x)`, modulo `F`. -/
noncomputable def ML : CField (GPoly (GFrac (NFK.NF f))) (LC f C0) ((OX f).algExt (fxCode f C0)) :=
  adjoinVia (MX f) (fxCode f C0) (FX f C0) (toPoly_fxCode f C0)

/-- The curve level's operations. -/
abbrev OL : COps (GPoly (GFrac (NFK.NF f))) := (OX f).algExt (fxCode f C0)

lemma ML_sem (a : GPoly (GFrac (NFK.NF f))) :
    (ML f C0).sem a = AdjoinRoot.mk (FX f C0) (GPoly.toPoly (MX f) a) := rfl

/-- The code in `L` of a constant `c ∈ ℚ(θ)`. -/
def constL (c : NFK.NF f) : GPoly (GFrac (NFK.NF f)) := [([c], [(nfOps f).O.one])]

lemma sem_constL (c : NFK.NF f) :
    (ML f C0).sem (constL f c) = algebraMap (NFK.NF f) (LC f C0) c := by
  rw [ML_sem, constL, GPoly.toPoly_cons, GPoly.toPoly_nil, mul_zero, add_zero]
  change AdjoinRoot.mk _ (C (GFrac.sem (nfRischField f).M _)) = _
  rw [GFrac.sem, toPoly_nfM, toPoly_nfM]
  simp only [CPoly.toPoly_cons, CPoly.toPoly_nil, mul_zero, add_zero, RatFunc.algebraMap_C]
  rw [show (nfOps f).O.one = (1 : NFK.NF f) from rfl, map_one, div_one, AdjoinRoot.mk_C,
    IsScalarTower.algebraMap_apply (NFK.NF f) (RatFunc (NFK.NF f)) (LC f C0),
    RatFunc.algebraMap_eq_C, AdjoinRoot.algebraMap_eq]

variable {M : CPoly ℚ} [Fact (Irreducible (toPoly M))] (r : NFC.NF M)

/-- **Codes of `R` over `L`.** -/
def rCode : GPoly (GPoly (GFrac (NFK.NF f))) := (CurveR.RK f M r).map (constL f)

lemma toPoly_rCode : GPoly.toPoly (ML f C0) (rCode f r) = RL f C0 r := by
  rw [RL, rCode]
  induction CurveR.RK f M r with
  | nil => simp
  | cons a W ih => simp [ih, sem_constL]

variable [Fact (Irreducible (RL f C0 r))] [Fact (RL f C0 r).Monic]

/-- **The model of `LR = L[z]/(R)`.** -/
noncomputable def MR : CField (GPoly (GPoly (GFrac (NFK.NF f)))) (LR f C0 r)
    ((OL f C0).algExt (rCode f r)) :=
  adjoinVia (ML f C0) (rCode f r) (RL f C0 r) (toPoly_rCode f C0 r)

/-- The operations of `LR`. -/
abbrev OR : COps (GPoly (GPoly (GFrac (NFK.NF f)))) := (OL f C0).algExt (rCode f r)

lemma MR_sem (a : GPoly (GPoly (GFrac (NFK.NF f)))) :
    (MR f C0 r).sem a = AdjoinRoot.mk (RL f C0 r) (GPoly.toPoly (ML f C0) a) := rfl

/-- The code in `LR` of a constant `c ∈ ℚ(γ)`: its polynomial in `z`. -/
def κR (c : NFC.NF M) : GPoly (GPoly (GFrac (NFK.NF f))) := c.1.map (ratCode (OL f C0))

lemma toPoly_κR (c : NFC.NF M) :
    GPoly.toPoly (ML f C0) (κR f C0 c) = (CPoly.toPoly c.1).map (algebraMap ℚ (LC f C0)) := by
  rw [κR]
  induction c.1 with
  | nil => simp
  | cons a W ih => simp [ih, sem_ratCode]

lemma sem_κR (c : NFC.NF M) : (MR f C0 r).sem (κR f C0 c) = γR f C0 r c := by
  rw [MR_sem, toPoly_κR, γR_apply, ← AdjoinRoot.aeval_eq, aeval_map_algebraMap]

end CurveBar

end VerifiedRisch
