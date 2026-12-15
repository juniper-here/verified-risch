import VerifiedRisch.CurveCodes

/-!
# RTB's witness elements as codes of `LR`

For any curve `S` over `ℚ(γ)` in `LR` whose `x, y` have codes `xc, yc` (the curve itself, or its
Möbius transform), the elements of RTB's witness have codes, evaluated by Horner's rule with the
constants `ℚ(γ)` coded by `κR`:

* `wCode W`: `W(x, y)` (`S.wE`); `qCode Q`: `Q(x)` (`S.qE`); `uCode w`: `W/Q` (`S.uE`);
* `vCode P cs`: `Σ_b c_b · x^e y^i / R0(x)` (`S.vvE`).
-/

open Polynomial CPoly Differential Curves

set_option linter.unusedSectionVars false

namespace VerifiedRisch

namespace CurveBar

open Nf

variable (f : CPoly ℚ) [Fact (Irreducible (toPoly f))] (C0 : Curves.CurveProb (NFC.NF f))
variable [Fact (Irreducible (FX f C0))] [Fact (FX f C0).Monic]
variable {M : CPoly ℚ} [Fact (Irreducible (toPoly M))] (r : NFC.NF M)
variable [Fact (Irreducible (RL f C0 r))] [Fact (RL f C0 r).Monic]

/-- Codes of `LR`. -/
abbrev αR := GPoly (GPoly (GFrac (NFK.NF f)))

/-- `W(x, y)`. -/
def wCode (xc yc : αR f) (W : Sup.BPoly (NFC.NF M)) : αR f :=
  CodeEval.evB (OR f C0 r) (κR f C0) xc yc W

/-- `Q(x)`. -/
def qCode (xc : αR f) (Q : CPoly (NFC.NF M)) : αR f :=
  CodeEval.evC (OR f C0 r) (κR f C0) xc Q

/-- `W(x, y)/Q(x)`. -/
def uCode (xc yc : αR f) (w : Curves.LogWit (NFC.NF M)) : αR f :=
  CodeEval.divC (OR f C0 r) (wCode f C0 r xc yc w.W) (qCode f C0 r xc w.Q)

/-- `Σ_b c_b · xᵉ yⁱ / R0(x)`. -/
def vCode (xc yc : αR f) (P : CurveProb (NFC.NF M)) (cs : List (NFC.NF M)) : αR f :=
  CodeEval.sumC (OR f C0 r) ((List.range P.basisIdx.length).map fun b ↦
    (OR f C0 r).mul (κR f C0 (cs.getD b 0))
      (CodeEval.divC (OR f C0 r)
        (wCode f C0 r xc yc (Curves.basisB (P.basisIdx.getD b (0, 0)).1
          (P.basisIdx.getD b (0, 0)).2))
        (qCode f C0 r xc P.R0)))

attribute [local instance] γAlg nfMDiff

variable (S : CurveData (NFC.NF M) (LR f C0 r)) (xc yc : αR f)
  (hx : (MR f C0 r).sem xc = S.x) (hy : (MR f C0 r).sem yc = S.y)

include hx in
lemma sem_qCode (Q : CPoly (NFC.NF M)) :
    (MR f C0 r).sem (qCode f C0 r xc Q) = (S.qE (RingHom.id _) Q : LR f C0 r) := by
  rw [qCode, CodeEval.sem_evC _ _ _ (γR f C0 r) (sem_κR f C0 r), hx]
  change _ = aeval S.x ((CPoly.toPoly Q).map (RingHom.id _))
  rw [Polynomial.map_id, aeval_def]
  rfl

include hx hy in
lemma sem_wCode (W : Sup.BPoly (NFC.NF M)) :
    (MR f C0 r).sem (wCode f C0 r xc yc W) = (S.wE (RingHom.id _) W : LR f C0 r) := by
  rw [wCode, CodeEval.sem_evB _ _ _ (γR f C0 r) (sem_κR f C0 r), hx, hy]
  change _ = ((((Sup.toB W).map (mapRingHom (RingHom.id _))).map (aeval S.x).toRingHom).eval S.y)
  rw [Polynomial.map_map]
  congr 2
  refine Polynomial.ringHom_ext (fun c ↦ ?_) ?_
  · simp only [coe_eval₂RingHom, eval₂_C, RingHom.comp_apply, coe_mapRingHom, Polynomial.map_C,
      RingHom.id_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_C]
    rfl
  · simp

include hx hy in
lemma sem_uCode (w : Curves.LogWit (NFC.NF M)) :
    (MR f C0 r).sem (uCode f C0 r xc yc w) = (S.uE (RingHom.id _) w : LR f C0 r) := by
  rw [uCode, CodeEval.sem_divC, sem_wCode f C0 r S xc yc hx hy, sem_qCode f C0 r S xc hx]
  rfl

include hx hy in
lemma sem_vCode (P : CurveProb (NFC.NF M)) (cs : List (NFC.NF M)) :
    (MR f C0 r).sem (vCode f C0 r xc yc P cs) = (S.vvE P (RingHom.id _) cs : LR f C0 r) := by
  rw [vCode, CodeEval.sem_sumC_range, CurveData.vvE]
  push_cast
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [(MR f C0 r).sem_mul, sem_κR, CodeEval.sem_divC, sem_wCode f C0 r S xc yc hx hy,
    sem_qCode f C0 r S xc hx]
  rfl

end CurveBar

end VerifiedRisch
