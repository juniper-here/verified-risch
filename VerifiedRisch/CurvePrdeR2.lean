import VerifiedRisch.CurveR2Setup

/-!
# The Risch equation on milestone 1's curve by milestone 2's ansatz

`decL` and `encL` convert between milestone 1's codes for the curve field and milestone 2's
elements `Σ pⱼ θʲ / d` (`sem_decL`, `esem_encL`). `prdeCurveR2` solves the Risch equation with
the proved constants-level ansatz `prdeNB` when the coefficient `a` lies in `ℚ(θ)(x)`, and falls
back to milestone 1's `prdeCurve` otherwise; `prdeCurveR2_spec` proves it correct either way.
-/

open Polynomial CPoly Differential

set_option linter.unusedSectionVars false

namespace VerifiedRisch
namespace CurveBar
open Nf R2 Ech

variable {f : CPoly ℚ} [Fact (Irreducible (toPoly f))] {C0 : Curves.CurveProb (NFC.NF f)}
variable [Fact (Irreducible (FX f C0))] [Fact (FX f C0).Monic]

/-- An element `Σ pⱼ θʲ / d` of milestone 2's representation, as a code of milestone 1's
(the coefficients `pⱼ / d`, `j < n`). -/
def decL (n : ℕ) (h : El (NFK.NF f)) : GPoly (GFrac (NFK.NF f)) :=
  (h.2.take n).map fun p ↦ (p, h.1)

lemma algL_div (p d : (NFK.NF f)[X]) :
    algebraMap (RatFunc (NFK.NF f)) (LC f C0)
        (algebraMap _ (RatFunc (NFK.NF f)) p / algebraMap _ (RatFunc (NFK.NF f)) d) =
      algebraMap (NFK.NF f)[X] (LC f C0) p / algebraMap (NFK.NF f)[X] (LC f C0) d := by
  rw [map_div₀, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]

lemma sem_decL (hS : C0.shapeOK = true) (h : El (NFK.NF f)) :
    (ML f C0).sem (decL C0.n h) = esem (nfRischField f).M (θL (C0 := C0)) (C0.n - 1) h := by
  have hn := (CurveNF.shapeFacts C0 hS).1
  rw [ML_sem, GPoly.toPoly_eq_sum_range _ _ ([], h.1), map_sum, esem_eq_div,
    ev_eq_evF, Finset.sum_div]
  have hlen : (decL C0.n h).length ≤ C0.n - 1 + 1 := by simp [decL]; omega
  have hterm : ∀ j < C0.n - 1 + 1, AdjoinRoot.mk (FX f C0)
      (C ((MX f).sem ((decL C0.n h).getD j ([], h.1))) * X ^ j) =
      algebraMap (NFK.NF f)[X] (LC f C0) (rsem (nfRischField f).M h.2 j) * θL ^ j /
        algebraMap (NFK.NF f)[X] (LC f C0) (GPoly.toPoly (nfRischField f).M h.1) := by
    intro j hj
    have e : (decL C0.n h).getD j ([], h.1) = (h.2.getD j [], h.1) := by
      rw [decL, show (([] : GPoly (NFK.NF f)), h.1) = (fun p ↦ (p, h.1)) [] from rfl, List.getD_map,
        List.getD_eq_getElem?_getD, List.getElem?_take, ite_eq_left (by omega),
        ← List.getD_eq_getElem?_getD]
    rw [e, map_mul, map_pow, AdjoinRoot.mk_C, AdjoinRoot.mk_X, ← AdjoinRoot.algebraMap_eq]
    change algebraMap _ _ (GFrac.sem (nfRischField f).M _) * _ = _
    rw [GFrac.sem, algL_div, div_mul_eq_mul_div]
    rfl
  rw [← Finset.sum_subset (Finset.range_mono hlen) ?_]
  · exact Finset.sum_congr rfl fun j hj ↦ hterm j (by have := Finset.mem_range.1 hj; omega)
  · intro j hj hj'
    rw [← hterm j (Finset.mem_range.1 hj), List.getD_eq_default _ _ (by simpa using hj')]
    change AdjoinRoot.mk _ (C (GFrac.sem (nfRischField f).M _) * _) = _
    simp [GFrac.sem]

variable (C0) in
/-- A code of milestone 1's `L`, in milestone 2's representation: reduced modulo `F`, then
over a common denominator `(d, [p₀, …, p_{n−1}])`. -/
def encL (a : GPoly (GFrac (NFK.NF f))) : El (NFK.NF f) :=
  comDen (nfOps f).O ((GPoly.algRed (OX f) (fxCode f C0) a).map (normFrac (nfOps f).O))

/-- The coefficients of `algRed a` are those of `encL a` over its denominator. -/
lemma coeff_encL (a : GPoly (GFrac (NFK.NF f))) (j : ℕ) :
    (GPoly.toPoly (MX f) (GPoly.algRed (OX f) (fxCode f C0) a)).coeff j =
      algebraMap _ (RatFunc (NFK.NF f)) (rsem (nfRischField f).M (encL C0 a).2 j) /
        algebraMap _ (RatFunc (NFK.NF f)) (GPoly.toPoly (nfRischField f).M (encL C0 a).1) := by
  set r := GPoly.algRed (OX f) (fxCode f C0) a
  obtain ⟨h0, hl, hm⟩ := comDen_normFrac_spec (nfRischField f) r
  have hl' : (encL C0 a).2.length = r.length := hl
  rw [coeff_toPoly_sem]
  rcases lt_or_ge j r.length with hj | hj
  · have := congrArg (fun l ↦ l.getD j 0) hm
    rw [List.getD_eq_getElem _ _ (by simpa using hj), List.getElem_map,
      List.getD_eq_getElem _ _ (by simpa [hl] using hj), List.getElem_map] at this
    rw [List.getD_eq_getElem _ _ hj]
    refine this.trans ?_
    simp only [rsem, ent]
    rw [List.getD_eq_getElem _ _ (by omega)]; rfl
  · rw [List.getD_eq_default _ _ hj]
    simp only [rsem, ent]
    rw [List.getD_eq_default _ _ (by omega)]
    change GFrac.sem (nfRischField f).M _ = _
    simp only [GFrac.sem, GPoly.toPoly_nil, map_zero, zero_div]
    exact div_eq_zero_iff.2 (Or.inl (by rw [map_eq_zero_iff _ (IsFractionRing.injective _ _)]; rfl))

lemma degree_algRed (hS : C0.shapeOK = true) (a : GPoly (GFrac (NFK.NF f))) :
    (GPoly.toPoly (MX f) (GPoly.algRed (OX f) (fxCode f C0) a)).degree < (C0.n : WithBot ℕ) := by
  have hF : GPoly.toPoly (MX f) (fxCode f C0) ≠ 0 := by
    rw [toPoly_fxCode]; exact (Fact.out : (FX f C0).Monic).ne_zero
  have := GPoly.divMod_degree_lt (MX f) a (fxCode f C0) hF
  rwa [toPoly_fxCode, degree_eq_natDegree (Fact.out : (FX f C0).Monic).ne_zero,
    fx_natDegree hS] at this

lemma encL_ok (hS : C0.shapeOK = true) (a : GPoly (GFrac (NFK.NF f))) :
    ElOk (nfRischField f).M (C0.n - 1) (encL C0 a) := by
  have hn := (CurveNF.shapeFacts C0 hS).1
  obtain ⟨h0, -, -⟩ := comDen_normFrac_spec (nfRischField f)
    (GPoly.algRed (OX f) (fxCode f C0) a)
  refine ⟨h0, fun j hj ↦ ?_⟩
  have hc := coeff_encL (C0 := C0) a j
  rw [coeff_eq_zero_of_degree_lt ((degree_algRed hS a).trans_le (by exact_mod_cast (by omega :
    C0.n ≤ j))), eq_comm, div_eq_zero_iff, map_eq_zero_iff _ (IsFractionRing.injective _ _),
    map_eq_zero_iff _ (IsFractionRing.injective _ _)] at hc
  exact hc.resolve_right h0

lemma esem_encL (hS : C0.shapeOK = true) (a : GPoly (GFrac (NFK.NF f))) :
    esem (nfRischField f).M (θL (C0 := C0)) (C0.n - 1) (encL C0 a) = (ML f C0).sem a := by
  have hn := (CurveNF.shapeFacts C0 hS).1
  set r := GPoly.algRed (OX f) (fxCode f C0) a
  have hr : (ML f C0).sem a = (ML f C0).sem r := by
    rw [ML_sem, ML_sem]
    exact (CField.phi_algRed (MX f) (fxCode f C0) (AdjoinRoot.mk (FX f C0))
      (by rw [toPoly_fxCode, AdjoinRoot.mk_self]) a).symm
  have hdeg : (GPoly.toPoly (MX f) r).natDegree < C0.n - 1 + 1 := by
    have := degree_algRed hS a
    by_cases h0 : GPoly.toPoly (MX f) r = 0
    · rw [h0, natDegree_zero]; omega
    rw [degree_eq_natDegree h0] at this
    have h2 : (GPoly.toPoly (MX f) r).natDegree < C0.n := by exact_mod_cast this
    omega
  rw [hr, ML_sem, as_sum_range' (GPoly.toPoly (MX f) r) _ hdeg, map_sum, esem_eq_div, ev_eq_evF,
    Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, AdjoinRoot.mk_C, AdjoinRoot.mk_X,
    ← AdjoinRoot.algebraMap_eq, coeff_encL, algL_div, div_mul_eq_mul_div]

variable (f C0) in
/-- **The Risch equation on the curve, by milestone 2's ansatz when it applies.** When `a`
reduces to an element of `ℚ(θ)(x)` and the inverse check passes, the ansatz on the basis normal
at infinity (`prdeNB`); otherwise milestone 1's `prdeCurve`. -/
def prdeCurveR2 (hS : C0.shapeOK = true) (a : GPoly (GFrac (NFK.NF f)))
    (bs : List (GPoly (GFrac (NFK.NF f)))) :
    List (GPoly (GFrac (NFK.NF f))) × List (List (GPoly (GFrac (NFK.NF f)))) :=
  let ar := GPoly.algRed (OX f) (fxCode f C0) a
  let n := C0.n - 1 + 1
  if ar.length ≤ 1 ∧ invOk (nfOps f).O n (fsRow C0)
      ([(nfOps f).O.one], fYRow (nfOps f).O n (fsRow C0)) = true then
    let r := prdeNB n (fsRow C0) (nfOps f) (normFrac (nfOps f).O (ar.getD 0 (OX f).zero))
      (bs.map (encL C0))
    (r.1.map (decL C0.n), r.2.map (·.map (constL f)))
  else prdeCurve f C0 hS a bs

/-- An element `a` whose reduction has length `≤ 1` lies in `ℚ(θ)(x)`. -/
lemma sem_of_short (a : GPoly (GFrac (NFK.NF f)))
    (h : (GPoly.algRed (OX f) (fxCode f C0) a).length ≤ 1) :
    (ML f C0).sem a = algebraMap (RatFunc (NFK.NF f)) (LC f C0)
      ((MX f).sem ((GPoly.algRed (OX f) (fxCode f C0) a).getD 0 (OX f).zero)) := by
  set ar := GPoly.algRed (OX f) (fxCode f C0) a
  have hr : (ML f C0).sem a = (ML f C0).sem ar := by
    rw [ML_sem, ML_sem]
    exact (CField.phi_algRed (MX f) (fxCode f C0) (AdjoinRoot.mk (FX f C0))
      (by rw [toPoly_fxCode, AdjoinRoot.mk_self]) a).symm
  rw [hr, ML_sem]
  rcases ar with _ | ⟨c, _ | ⟨d, l⟩⟩
  · simp [(MX f).sem_zero]
  · simp [AdjoinRoot.mk_C, AdjoinRoot.algebraMap_eq]
  · simp at h

/-- **`prdeCurveR2` meets the specification of the Risch equation on the curve.** -/
theorem prdeCurveR2_spec [Fact (Irreducible (FbarX f C0))] [Fact (FbarX f C0).Monic]
    (hS : C0.shapeOK = true) (habs : AbsIrr f C0) (a : GPoly (GFrac (NFK.NF f)))
    (bs : List (GPoly (GFrac (NFK.NF f)))) :
    PRDESpec ((ML f C0).sem a) (bs.map (ML f C0).sem)
      ((prdeCurveR2 f C0 hS a bs).1.map (ML f C0).sem)
      ((prdeCurveR2 f C0 hS a bs).2.map fun ρ ↦ ρ.map (ML f C0).sem) := by
  simp only [prdeCurveR2]
  split_ifs with h
  · obtain ⟨hl, hinv⟩ := h
    set fr := normFrac (nfOps f).O
      ((GPoly.algRed (OX f) (fxCode f C0) a).getD 0 (OX f).zero)
    obtain ⟨hfr, hmon, -⟩ := normFrac_spec (nfRischField f).M
      ((GPoly.algRed (OX f) (fxCode f C0) a).getD 0 (OX f).zero)
    have H := prdeNB_spec (RatFunc (NFK.NF f)) (nfRischField f) (lc_setup hS) (nf_deriv f) lc_hD
      const_LC (lc_powers hS).2 hinv fr hmon.ne_zero ((bs.map (encL C0))) fun g hg ↦ by
        obtain ⟨b, -, rfl⟩ := List.mem_map.1 hg
        exact encL_ok hS b
    have ha : (ML f C0).sem a = algebraMap (NFK.NF f)[X] (LC f C0)
        (GPoly.toPoly (nfRischField f).M fr.1) /
          algebraMap (NFK.NF f)[X] (LC f C0) (GPoly.toPoly (nfRischField f).M fr.2) := by
      rw [sem_of_short a hl, ← algL_div, hfr]; rfl
    have hb : bs.map (ML f C0).sem =
        (bs.map (encL C0)).map (esem (nfRischField f).M θL (C0.n - 1)) := by
      rw [List.map_map]; exact List.map_congr_left fun b _ ↦ (esem_encL hS b).symm
    set rr := prdeNB (C0.n - 1 + 1) (fsRow C0) (nfOps f) fr (bs.map (encL C0))
    have hh : (rr.1.map (decL C0.n)).map (ML f C0).sem =
        rr.1.map (esem (nfRischField f).M θL (C0.n - 1)) := by
      rw [List.map_map]; exact List.map_congr_left fun h _ ↦ sem_decL hS h
    have hρ : (rr.2.map (·.map (constL f))).map (fun ρ ↦ ρ.map (ML f C0).sem) =
        rr.2.map fun ρ ↦ ρ.map fun c ↦ algebraMap (NFK.NF f) (LC f C0)
          ((nfRischField f).M.sem c) := by
      rw [List.map_map]
      refine List.map_congr_left fun ρ _ ↦ ?_
      simp only [Function.comp_apply, List.map_map]
      exact List.map_congr_left fun c _ ↦ sem_constL f C0 c
    rw [ha, hb, hh, hρ]
    exact H
  · exact prdeCurve_spec hS habs a bs

end CurveBar
end VerifiedRisch
