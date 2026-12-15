import VerifiedRisch.CurveWitCode

/-!
# The witness identity in codes

`xcR, ycR` code `x, y` in `LR`; for a Möbius witness, `mobX, mobY` code `x' = 1/(x − e)` and
`y' = y·x'^k₀`. With `xyCodes V` the right pair, RTB's witness becomes an identity between values
of codes (`witness_codes`):

`f = (vCode)′ + Σⱼ κR(cⱼ) · (uCodeⱼ)′/uCodeⱼ` in `LR`,

ready to be summed over the conjugates of `γ`.
-/

open Polynomial CPoly Differential Curves EllQuad.QCoords

set_option linter.unusedSectionVars false

namespace VerifiedRisch

namespace CurveBar

open Nf

variable (f : CPoly ℚ) [Fact (Irreducible (toPoly f))] (C0 : Curves.CurveProb (NFC.NF f))

/-- `x` in `ℚ(θ)(x)`. -/
def xK : GFrac (NFK.NF f) := ([(nfOps f).O.zero, (nfOps f).O.one], [(nfOps f).O.one])

/-- `x` in `LR`. -/
def xcR : αR f := [[xK f]]

/-- `y` in `LR`. -/
def ycR : αR f := [[(OX f).zero, (OX f).one]]

variable {M : CPoly ℚ} (r : NFC.NF M)

/-- `1/(x − e)`. -/
def mobX (xc : αR f) (e : NFC.NF M) : αR f :=
  CodeEval.divC (OR f C0 r) (OR f C0 r).one ((OR f C0 r).add xc ((OR f C0 r).neg (κR f C0 e)))

/-- `y · x'^k₀`. -/
def mobY (yc x' : αR f) (k₀ : ℕ) : αR f :=
  (OR f C0 r).mul yc (CodeEval.powC (OR f C0 r) x' k₀)

/-- The codes of the curve's `x, y` the witness is read on. -/
def xyCodes (mob : Option (NFC.NF M × ℕ × ℕ × ℕ)) : αR f × αR f :=
  match mob with
  | none => (xcR f, ycR f)
  | some (e, k₀, _, _) =>
    let x' := mobX f C0 r (xcR f) e
    (x', mobY f C0 r (ycR f) x' k₀)

variable [Fact (Irreducible (FX f C0))] [Fact (FX f C0).Monic]
variable [Fact (Irreducible (toPoly M))] [Fact (Irreducible (RL f C0 r))] [Fact (RL f C0 r).Monic]

lemma sem_xK : (MX f).sem (xK f) = RatFunc.X := by
  change GFrac.sem (nfRischField f).M _ = _
  rw [GFrac.sem, xK, toPoly_nfM, toPoly_nfM]
  simp only [CPoly.toPoly_cons, CPoly.toPoly_nil, mul_zero, add_zero]
  rw [show (nfOps f).O.one = (1 : NFK.NF f) from rfl, show (nfOps f).O.zero = (0 : NFK.NF f) from
    rfl, map_one, map_zero, zero_add, mul_one, map_one, div_one, RatFunc.algebraMap_X]

lemma sem_xcR : (MR f C0 r).sem (xcR f) = xR f C0 r := by
  rw [MR_sem, xcR, GPoly.toPoly_cons, GPoly.toPoly_nil, mul_zero, add_zero, AdjoinRoot.mk_C,
    ML_sem, GPoly.toPoly_cons, GPoly.toPoly_nil, mul_zero, add_zero, AdjoinRoot.mk_C, sem_xK]
  rfl

lemma sem_ycR : (MR f C0 r).sem (ycR f) = yR f C0 r := by
  rw [MR_sem, ycR, GPoly.toPoly_cons, GPoly.toPoly_nil, mul_zero, add_zero, AdjoinRoot.mk_C,
    ML_sem]
  simp only [GPoly.toPoly_cons, GPoly.toPoly_nil, mul_zero, add_zero, (MX f).sem_zero,
    (MX f).sem_one, map_zero, zero_add, map_one, mul_one, AdjoinRoot.mk_X]
  rfl

attribute [local instance] γAlg nfMDiff

lemma sem_mobX (S : CurveData (NFC.NF M) (LR f C0 r)) (xc : αR f) (hx : (MR f C0 r).sem xc = S.x)
    (e : NFC.NF M) :
    (MR f C0 r).sem (mobX f C0 r xc e) = 1 / (S.x - algebraMap (NFC.NF M) (LR f C0 r) e) := by
  rw [mobX, CodeEval.sem_divC, (MR f C0 r).sem_one, (MR f C0 r).sem_add, (MR f C0 r).sem_neg,
    sem_κR, hx, ← sub_eq_add_neg]
  rfl

lemma sem_mobY (yc x' : αR f) (k₀ : ℕ) :
    (MR f C0 r).sem (mobY f C0 r yc x' k₀) = (MR f C0 r).sem yc * (MR f C0 r).sem x' ^ k₀ := by
  rw [mobY, (MR f C0 r).sem_mul, CodeEval.sem_powC]

end CurveBar

namespace CurveBar

open Nf

variable (f : CPoly ℚ) [Fact (Irreducible (toPoly f))] (C0 : Curves.CurveProb (NFC.NF f))
variable [Fact (Irreducible (FX f C0))] [Fact (FX f C0).Monic]

attribute [local instance] γAlg nfMDiff

/-- **RTB's witness, as an identity between values of codes in `LR`.** -/
theorem witness_codes (hS : C0.shapeOK = true) (habs : AbsIrr f C0) (a : GPoly (GFrac (NFK.NF f)))
    (V : CurveNF.CurveWK) [Fact (Irreducible (toPoly V.W.M.1))]
    [Fact (Irreducible (RL f C0 V.r))] [Fact (RL f C0 V.r).Monic]
    (hr : aeval V.r (toPoly f) = 0) (hsrc : V.Src f (probOf f C0 a)) :
    let xy := xyCodes f C0 V.r V.W.mob
    let sem := (MR f C0 V.r).sem
    let u := fun j ↦ uCode f C0 V.r xy.1 xy.2 (CurveProb.witAt V.W.w.ws j)
    algebraMap (LC f C0) (LR f C0 V.r)
        (AdjoinRoot.mk _ (CPoly.toPoly (a.map (GFrac.sem (nfRischField f).M)))) =
      (sem (vCode f C0 V.r xy.1 xy.2 V.W.P V.W.w.cs))′ +
        (if V.W.w.logs then ∑ j : Fin (dim (NFC.NF V.W.M.1)),
          sem (κR f C0 (CurveData.cj (RingHom.id _) V.W.w.ws j)) * ((sem (u j))′ / sem (u j))
          else 0) ∧
      (V.W.w.logs = true → ∀ j, sem (u j) ≠ 0) := by
  dsimp only
  set xy := xyCodes f C0 V.r V.W.mob with hxyd
  set sem := (MR f C0 V.r).sem with hsem
  have hW := witness_LR f C0 hS habs a V hr hsrc
  set S := curveLR f C0 hr hS habs
  -- the identity on a curve `S''` whose `x, y` are the values of `xy`
  suffices hex : ∃ S'' : CurveData (NFC.NF V.W.M.1) (LR f C0 V.r), sem xy.1 = S''.x ∧
      sem xy.2 = S''.y ∧
      algebraMap (LC f C0) (LR f C0 V.r)
          (AdjoinRoot.mk _ (CPoly.toPoly (a.map (GFrac.sem (nfRischField f).M)))) =
        (S''.vvE V.W.P (RingHom.id _) V.W.w.cs : LR f C0 V.r)′ +
          (if V.W.w.logs then ∑ j : Fin (dim (NFC.NF V.W.M.1)),
            algebraMap _ (LR f C0 V.r) (CurveData.cj (RingHom.id _) V.W.w.ws j) *
              ((S''.uE (RingHom.id _) (CurveProb.witAt V.W.w.ws j) : LR f C0 V.r)′ /
                (S''.uE (RingHom.id _) (CurveProb.witAt V.W.w.ws j) : LR f C0 V.r))
            else 0) ∧
        (V.W.w.logs = true →
          ∀ j, (S''.uE (RingHom.id _) (CurveProb.witAt V.W.w.ws j) : LR f C0 V.r) ≠ 0) by
    obtain ⟨S'', hx, hy, h1, h2⟩ := hex
    have hu : ∀ j, sem (uCode f C0 V.r xy.1 xy.2 (CurveProb.witAt V.W.w.ws j)) =
        (S''.uE (RingHom.id _) (CurveProb.witAt V.W.w.ws j) : _) :=
      fun j ↦ sem_uCode f C0 V.r S'' xy.1 xy.2 hx hy _
    refine ⟨?_, fun hl j ↦ by rw [hu]; exact h2 hl j⟩
    rw [h1, hsem, sem_vCode f C0 V.r S'' xy.1 xy.2 hx hy]
    congr 2
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← hsem, hu, hsem, sem_κR]
    rfl
  cases hmob : V.W.mob with
  | none =>
    obtain ⟨hF, hv⟩ := hW.1 hmob
    have hxy : xy = (xcR f, ycR f) := by simp only [xy, xyCodes, hmob]
    refine ⟨S, by rw [hxy]; exact sem_xcR f C0 V.r, by rw [hxy]; exact sem_ycR f C0 V.r, ?_, hv.2⟩
    rw [hF]
    exact hv.1
  | some m =>
    obtain ⟨e, k₀, DA, k'⟩ := m
    obtain ⟨S', hx', hy', h1, h2⟩ := hW.2 e k₀ DA k' hmob
    have hxy : xy = (mobX f C0 V.r (xcR f) e,
        mobY f C0 V.r (ycR f) (mobX f C0 V.r (xcR f) e) k₀) := by simp only [xy, xyCodes, hmob]
    have hX0 : sem (mobX f C0 V.r (xcR f) e) = S'.x := by
      rw [hx']
      exact sem_mobX f C0 V.r S (xcR f) (sem_xcR f C0 V.r) e
    have hY0 : sem (mobY f C0 V.r (ycR f) (mobX f C0 V.r (xcR f) e) k₀) = S'.y := by
      rw [hy', hsem, sem_mobY, ← hsem, hX0, hsem, sem_ycR]
      rfl
    exact ⟨S', by rw [hxy]; exact hX0, by rw [hxy]; exact hY0, h1, h2⟩

end CurveBar

end VerifiedRisch
