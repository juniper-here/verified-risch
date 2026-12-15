import VerifiedRisch.NfConv
import VerifiedRisch.NfField
import VerifiedRisch.CurveWitK

/-!
# The integrand on a curve as a problem for the curve search

On the curve level over `ℚ(θ)(x)`, an integrand is a code `a = ∑ aᵢ yⁱ`, every `aᵢ` a fraction
of polynomials in `x` over `ℚ(θ) = NFK.NF f`. `probOf C0 a` writes it as `A(x, y)/D(x)` with one
common denominator, over RTB's number field type `NFC.NF f` (`nfConv`), on the curve of `C0`:

* `shapeOK_probOf`: the problem keeps the shape of `C0` (numerators trimmed, `D ≠ 0`);
* `psi_sem_probOf`: under any ring map `ψ` of `K(x)[y]/(p)` that sends the constants, `x` and `y`
  to those of a curve `S` (through `ιc`), the integrand goes to RTB's `S.fE (probOf C0 a) ιc`.
-/

open Polynomial CPoly Differential

namespace VerifiedRisch

section Shape

variable {F : Type*} [Field F] [DecidableEq F]

/-- The problem on the curve of `P` with numerator `W` (coefficients trimmed) and denominator
`Q`. -/
def _root_.Curves.CurveProb.withAD (P : Curves.CurveProb F) (W : Sup.BPoly F) (Q : CPoly F) :
    Curves.CurveProb F :=
  { P with A := W.map trim, D := Q }

/-- **The shape is kept** when the integrand changes, if the new denominator is not zero. -/
lemma shapeOK_withAD (P : Curves.CurveProb F) (hS : P.shapeOK = true) (W : Sup.BPoly F)
    (Q : CPoly F) (hQ : toPoly Q ≠ 0) : (P.withAD W Q).shapeOK = true := by
  have hS' := hS
  simp only [Curves.CurveProb.shapeOK, Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true, List.mem_range, Bool.not_eq_true'] at hS'
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, -⟩, h9⟩, -⟩, -⟩ := hS'
  have hdisc : toPoly (Curves.discRC P.Fc P.n P.k) ≠ 0 := by
    intro h0
    have : toPoly P.R0 = 0 := by
      simp only [Curves.CurveProb.R0, toPoly_trim, CPoly.toPoly_mul, h0, zero_mul]
    rw [← trim_eq_nil_iff] at this
    rw [this] at h9; simp at h9
  simp only [Curves.CurveProb.shapeOK, Bool.and_eq_true, List.all_eq_true, List.mem_range,
    Bool.not_eq_true']
  refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨decide_eq_true h1, decide_eq_true h2⟩, decide_eq_true h3⟩, decide_eq_true h4⟩,
    decide_eq_true h5⟩, fun j hj ↦ decide_eq_true (h6 j hj)⟩, fun j hj ↦ decide_eq_true (h7 j hj)⟩,
    ?_⟩, decide_eq_true ?_⟩, decide_eq_true ?_⟩, fun j hj ↦ decide_eq_true ?_⟩
  · rw [Bool.eq_false_iff, Ne, isZero_iff]; exact hQ
  · change 0 < (trim (trim (mul (Curves.discRC P.Fc P.n P.k) Q))).length
    rw [List.length_pos_iff, Ne, trim_eq_nil_iff, toPoly_trim, CPoly.toPoly_mul]
    exact mul_ne_zero hdisc hQ
  · rw [List.length_pos_iff, Ne, trim_eq_nil_iff]; exact hQ
  · refine Curves.A_shape_of_trim (P.withAD W Q) (fun i hi ↦ ?_) j hj
    replace hi : i < (W.map trim).length := hi
    refine ⟨W.getD i [], ?_⟩
    change (W.map trim).getD i [] = _
    rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map,
      List.getD_eq_getElem _ _ (by simpa using hi)]

end Shape

section Sem

open Nf

variable (f : CPoly ℚ) [Fact (Irreducible (toPoly f))]

/-- **The integrand as a curve problem**: one common denominator `D(x)`, numerators `Aᵢ(x)`,
over `NFC.NF f`, on the curve of `C0`. -/
def probOf (C0 : Curves.CurveProb (NFC.NF f)) (a : GPoly (GFrac (NFK.NF f))) :
    Curves.CurveProb (NFC.NF f) :=
  let cd := comDen (nfOps f).O (a.map (normFrac (nfOps f).O))
  C0.withAD (cd.2.map (·.map (nfkToNfc f))) (cd.1.map (nfkToNfc f))

lemma toPoly_nfM (l : GPoly (NFK.NF f)) : GPoly.toPoly (nfRischField f).M l = CPoly.toPoly l := by
  induction l with
  | nil => rfl
  | cons c l ih => rw [GPoly.toPoly_cons, CPoly.toPoly_cons, ih]; rfl

lemma comDen_probOf_ne (a : GPoly (GFrac (NFK.NF f))) :
    CPoly.toPoly (comDen (nfOps f).O (a.map (normFrac (nfOps f).O))).1 ≠ 0 ∧
      (a.map (GFrac.sem (nfRischField f).M)) = (comDen (nfOps f).O (a.map (normFrac (nfOps f).O))).2.map fun G ↦
        algebraMap (NFK.NF f)[X] (RatFunc (NFK.NF f)) (CPoly.toPoly G) /
          algebraMap (NFK.NF f)[X] (RatFunc (NFK.NF f)) (CPoly.toPoly (comDen (nfOps f).O (a.map (normFrac (nfOps f).O))).1) := by
  have hd : ∀ b ∈ a.map (normFrac (nfOps f).O), GPoly.toPoly (nfRischField f).M b.2 ≠ 0 := by
    intro b hb
    obtain ⟨q, -, rfl⟩ := List.mem_map.mp hb
    exact (normFrac_spec (nfRischField f).M q).2.1.ne_zero
  obtain ⟨h0, -, hm⟩ := comDen_spec (nfRischField f).M _ hd
  refine ⟨by rwa [← toPoly_nfM], ?_⟩
  have : a.map (GFrac.sem (nfRischField f).M) = (a.map (normFrac (nfOps f).O)).map (GFrac.sem (nfRischField f).M) := by
    rw [List.map_map]
    refine List.map_congr_left fun q _ ↦ ?_
    exact ((normFrac_spec (nfRischField f).M q).1).symm
  rw [this, hm]
  simp only [toPoly_nfM]

/-- **The problem keeps the shape of the curve.** -/
lemma shapeOK_probOf (C0 : Curves.CurveProb (NFC.NF f)) (hS : C0.shapeOK = true)
    (a : GPoly (GFrac (NFK.NF f))) : (probOf f C0 a).shapeOK = true := by
  refine shapeOK_withAD C0 hS _ _ ?_
  change CPoly.toPoly (List.map (nfConv f).toRingHom _) ≠ 0
  rw [CPoly.DegCert.toPoly_mapL, Ne, Polynomial.map_eq_zero_iff (nfConv f).injective]
  exact (comDen_probOf_ne f a).1

section Psi

lemma eval_toPoly_map_div {E : Type*} [Field E] (l : List E) (d t : E) :
    (CPoly.toPoly (l.map (· / d))).eval t = (CPoly.toPoly l).eval t / d := by
  induction l with
  | nil => simp
  | cons c l ih =>
    simp only [List.map_cons, CPoly.toPoly_cons, eval_add, eval_C, eval_mul, eval_X, ih]
    ring

lemma eval₂_toPoly {R E : Type*} [CommRing R] [CommRing E] (h : R →+* E) (l : List R) (t : E) :
    (CPoly.toPoly l).eval₂ h t = (CPoly.toPoly (l.map h)).eval t := by
  rw [CPoly.DegCert.toPoly_mapL, eval_map]

lemma eval_toB_map {R E : Type*} [CommRing R] [CommRing E] (g : R[X] →+* E) (W : Sup.BPoly R)
    (t : E) : ((Sup.toB W).map g).eval t = (CPoly.toPoly (W.map fun c ↦ g (CPoly.toPoly c))).eval t := by
  induction W with
  | nil => simp
  | cons c W ih =>
    simp only [Sup.toB_cons, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C,
      Polynomial.map_X, eval_add, eval_C, eval_mul, eval_X, ih, List.map_cons, CPoly.toPoly_cons]

variable {C E : Type*} [Field C] [Field E] [Algebra C E]
  (S : Curves.CurveData C E) (ιc : NFC.NF f →+* C) (C0 : Curves.CurveProb (NFC.NF f))

/-- **The integrand on a realization of the curve**: a ring map `ψ` of `K(x)[y]/(p)` that sends the
constants, `x` and `y` to those of `S` (through `ιc`) sends the integrand `a` to RTB's
`A(x, y)/D(x)` of `probOf C0 a`. -/
theorem psi_sem_probOf (p : (RatFunc (NFK.NF f))[X]) (ψ : AdjoinRoot p →+* E)
    (hc : ∀ c : NFK.NF f, ψ (AdjoinRoot.of p (algebraMap (NFK.NF f) (RatFunc (NFK.NF f)) c)) =
      algebraMap C E (ιc (nfConv f c)))
    (hx : ψ (AdjoinRoot.of p RatFunc.X) = S.x) (hy : ψ (AdjoinRoot.root p) = S.y)
    (a : GPoly (GFrac (NFK.NF f))) :
    ψ (AdjoinRoot.mk p (CPoly.toPoly (a.map (GFrac.sem (nfRischField f).M)))) =
      (S.fE (probOf f C0 a) ιc : E) := by
  set cd := comDen (nfOps f).O (a.map (normFrac (nfOps f).O)) with hcd
  set g : NFK.NF f →+* E := (algebraMap C E).comp (ιc.comp (nfConv f).toRingHom) with hg
  set χ : (NFK.NF f)[X] →+* E :=
    ψ.comp ((AdjoinRoot.of p).comp (algebraMap (NFK.NF f)[X] (RatFunc (NFK.NF f)))) with hχd
  have hχ : ∀ q, χ q = q.eval₂ g S.x := fun q ↦ by
    show χ q = eval₂RingHom g S.x q
    refine RingHom.congr_fun (Polynomial.ringHom_ext (f := χ) (g := eval₂RingHom g S.x)
      (fun c ↦ ?_) ?_) q
    · simp only [hχd, RingHom.coe_comp, Function.comp_apply, RatFunc.algebraMap_C,
        coe_eval₂RingHom, eval₂_C]
      rw [← RatFunc.algebraMap_eq_C, hc]; rfl
    · simp only [hχd, RingHom.coe_comp, Function.comp_apply, RatFunc.algebraMap_X,
        coe_eval₂RingHom, eval₂_X, hx]
  have hx' : ∀ q : (NFK.NF f)[X], aeval S.x ((q.map (nfConv f).toRingHom).map ιc) = χ q := by
    intro q
    rw [hχ, aeval_def, eval₂_map, eval₂_map]; rfl
  obtain ⟨-, hm⟩ := comDen_probOf_ne f a
  -- the left side
  rw [← AdjoinRoot.aeval_eq, aeval_def, Polynomial.hom_eval₂, hy, hm, eval₂_toPoly, List.map_map]
  have hl : ((ψ.comp (algebraMap (RatFunc (NFK.NF f)) (AdjoinRoot p))) ∘ fun G ↦
      algebraMap (NFK.NF f)[X] (RatFunc (NFK.NF f)) (CPoly.toPoly G) /
        algebraMap (NFK.NF f)[X] (RatFunc (NFK.NF f)) (CPoly.toPoly cd.1)) =
      (· / χ (CPoly.toPoly cd.1)) ∘ fun G ↦ χ (CPoly.toPoly G) := by
    funext G
    simp only [Function.comp_apply, map_div₀]; rfl
  rw [hl, ← List.map_map, eval_toPoly_map_div]
  -- the right side
  show _ = S.evXY ((Sup.toB (probOf f C0 a).A).map (mapRingHom ιc)) /
    aeval S.x ((CPoly.toPoly (probOf f C0 a).D).map ιc)
  have hA : (probOf f C0 a).A = (cd.2.map (·.map (nfConv f).toRingHom)).map trim := rfl
  have hD : (probOf f C0 a).D = cd.1.map (nfConv f).toRingHom := rfl
  rw [hA, hD, Curves.toB_map_trim, Curves.toB_mapL, CPoly.DegCert.toPoly_mapL, hx',
    Curves.CurveData.evXY, Polynomial.map_map, Polynomial.map_map, eval_toB_map]
  congr 3
  refine List.map_congr_left fun G _ ↦ ?_
  simp only [RingHom.coe_comp, Function.comp_apply, coe_mapRingHom]
  rw [← hx']; rfl

end Psi

end Sem

end VerifiedRisch
