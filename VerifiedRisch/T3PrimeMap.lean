import VerifiedRisch.T3GlobalMap

/-!
# T3c (9): the check at a prime pulled back along a field embedding

`primeCheck_mapR`: a reduction `R'` of the larger field `F'` pulls back along `ι : F →+* F'` to a
reduction of `F` (`RedFns.comapR`), and the check of `T.mapR ι` at `R'` is the check of `T` at the
pulled-back reduction. The only entries that are not literally mapped are those of the
recomputed cover polynomial `G`, which agree with the mapped ones coefficientwise
(`toPoly_G_mapR`); reductions send `0` to `0`.
-/

open Polynomial

namespace Curves

open CPoly Sup

section Map

variable {F F' : Type*} [Field F] [DecidableEq F] [Field F'] [DecidableEq F'] (ι : F →+* F')
variable {p : ℕ} [Fact p.Prime]

/-- A reduction of `F'` pulled back along `ι`. -/
def _root_.Sup.RedFns.comapR (R' : RedFns p F') : RedFns p F :=
  ⟨fun x ↦ R'.ok (ι x), fun x ↦ R'.red (ι x)⟩

omit [DecidableEq F] in
lemma getD_eq_of_toPoly_eq {L L' : CPoly F} (h : toPoly L = toPoly L') (i : ℕ) :
    L.getD i 0 = L'.getD i 0 := by
  rw [← coeff_toPoly, ← coeff_toPoly, h]

omit [DecidableEq F] [DecidableEq F'] in
lemma toPoly_map_eq_of_getD {L L' : CPoly F} (h : ∀ i, L.getD i 0 = L'.getD i 0)
    (f : F → F') (hf : f 0 = 0) : toPoly (L.map f) = toPoly (L'.map f) := by
  ext i
  rw [coeff_toPoly, coeff_toPoly]
  have e : ∀ M : CPoly F, (M.map f).getD i 0 = f (M.getD i 0) := fun M ↦ by
    simpa [hf] using getD_map_list f M 0 i
  rw [e, e, h]

omit [DecidableEq F] in
lemma all_of_getD {L L' : CPoly F} (h : ∀ i, L.getD i 0 = L'.getD i 0) (q : F → Bool)
    (hq : q 0 = true) (hL : L.all q = true) : L'.all q = true := by
  rw [List.all_eq_true] at hL ⊢
  intro x hx
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  rw [← List.getD_eq_getElem _ 0 hi, ← h i]
  by_cases hiL : i < L.length
  · rw [List.getD_eq_getElem _ _ hiL]; exact hL _ (List.getElem_mem hiL)
  · rw [List.getD_eq_default _ _ (by omega)]; exact hq

omit [DecidableEq F] [DecidableEq F'] in
lemma evalC_mapR (L : CPoly F) (a : F) : Kron.evalC (L.map ι) (ι a) = ι (Kron.evalC L a) := by
  rw [Kron.evalC_eq, Kron.evalC_eq, toPoly_mapHom, eval_map, eval₂_hom]

/-- Eisenstein's check along `ι`. -/
lemma eisCheck_mapR (T : GlobalCert F) : (T.mapR ι).eisCheck = T.eisCheck := by
  have hg : ∀ i, (T.Fc.map (·.map ι)).getD i [] = (T.Fc.getD i []).map ι := fun i ↦ by
    simpa using getD_map_list (·.map ι) T.Fc [] i
  have hd : ∀ L : CPoly F, Kron.evalC (CPoly.deriv (L.map ι)) (ι T.aE) =
      ι (Kron.evalC (CPoly.deriv L) T.aE) := fun L ↦ by
    rw [Kron.evalC_eq, Kron.evalC_eq, toPoly_deriv, toPoly_deriv, toPoly_mapHom,
      derivative_map, eval_map, eval₂_hom]
  simp only [GlobalCert.eisCheck, GlobalCert.mapR, hg, evalC_mapR, hd,
    map_eq_zero_iff ι ι.injective, ne_eq]

variable [CharZero F] [CharZero F']

/-- **The check at a prime, pulled back.** -/
theorem primeCheck_mapR (T : GlobalCert F) (hT : GlobalFacts T) (hαL : T.αL = [])
    (R' : RedFns p F')
    (h0 : R'.ok 0 = true) (hr0 : R'.red 0 = 0) (P : PrimeCert p)
    (h : primeCheck R' (T.mapR ι) P = true) : primeCheck (R'.comapR ι) T P = true := by
  have hG := getD_eq_of_toPoly_eq ((toPoly_G_mapR ι T hT).trans (toPoly_mapHom ι T.G).symm)
  have hall : (T.mapR ι).G.all R'.ok = T.G.all (fun x ↦ R'.ok (ι x)) := by
    rw [← Function.comp_def, ← List.all_map]
    exact Bool.eq_iff_iff.mpr ⟨all_of_getD hG R'.ok h0,
      all_of_getD (fun i ↦ (hG i).symm) R'.ok h0⟩
  have htp : toPoly ((T.mapR ι).G.map R'.red) = toPoly (T.G.map fun x ↦ R'.red (ι x)) := by
    rw [toPoly_map_eq_of_getD hG R'.red hr0, List.map_map]; rfl
  simp only [primeCheck, PrimeCert.Ip, okB, redBL] at h ⊢
  rw [ibCheck_congrG htp, hall] at h
  rw [eisCheck_mapR] at h
  have hr : redBL (R'.comapR ι) = fun W ↦ W.map (·.map fun x ↦ R'.red (ι x)) := rfl
  simp only [hr]
  simpa [hαL, Sup.RedFns.comapR, GlobalCert.mapR, IntBasisCert.mapP, List.map_map,
    List.all_map, Function.comp_def, okB, redBL] using h

end Map

section Congr

variable {F : Type*} [Field F] [DecidableEq F] {p : ℕ} [Fact p.Prime]

/-- The entries of a global certificate that the check at a prime reduces. -/
noncomputable def GlobalCert.ents (T : GlobalCert F) : List F :=
  T.Fc.flatten ++ T.I.Bc.flatten.flatten ++ T.I.Dc ++ T.G ++ [T.aE]

omit [DecidableEq F] in
lemma all_congr_mem {α : Type*} {L : List α} {f g : α → Bool} (h : ∀ a ∈ L, f a = g a) :
    L.all f = L.all g := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    simp only [List.all_cons, h a List.mem_cons_self, ih fun b hb ↦ h b (List.mem_cons_of_mem a hb)]

/-- **The check at a prime only sees the entries of the certificate.** -/
theorem primeCheck_congr (T : GlobalCert F) (hαL : T.αL = []) (hyL : T.yL = [])
    (R1 R2 : RedFns p F) (h : ∀ a ∈ T.ents, R1.ok a = R2.ok a ∧ R1.red a = R2.red a)
    (P : PrimeCert p) : primeCheck R1 T P = primeCheck R2 T P := by
  have hm : ∀ {a}, (a ∈ T.Fc.flatten ∨ a ∈ T.I.Bc.flatten.flatten ∨ a ∈ T.I.Dc ∨ a ∈ T.G ∨
      a = T.aE) → R1.ok a = R2.ok a ∧ R1.red a = R2.red a := fun {a} ha ↦ h a (by
    simp only [GlobalCert.ents, List.mem_append, List.mem_singleton]; tauto)
  have hF : ∀ W ∈ T.Fc, ∀ a ∈ W, R1.ok a = R2.ok a ∧ R1.red a = R2.red a := fun W hW a ha ↦
    hm (Or.inl (List.mem_flatten.mpr ⟨W, hW, ha⟩))
  have hB : ∀ B ∈ T.I.Bc, ∀ W ∈ B, ∀ a ∈ W, R1.ok a = R2.ok a ∧ R1.red a = R2.red a :=
    fun B hB W hW a ha ↦ hm (Or.inr (Or.inl (List.mem_flatten.mpr
      ⟨W, List.mem_flatten.mpr ⟨B, hB, hW⟩, ha⟩)))
  have hD : ∀ a ∈ T.I.Dc, R1.ok a = R2.ok a ∧ R1.red a = R2.red a := fun a ha ↦
    hm (Or.inr (Or.inr (Or.inl ha)))
  have hG : ∀ a ∈ T.G, R1.ok a = R2.ok a ∧ R1.red a = R2.red a := fun a ha ↦
    hm (Or.inr (Or.inr (Or.inr (Or.inl ha))))
  have hE := hm (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
  have eFr : ∀ W ∈ T.Fc, W.map R1.red = W.map R2.red := fun W hW ↦
    List.map_congr_left fun a ha ↦ (hF W hW a ha).2
  have e1 : redBL R1 T.Fc = redBL R2 T.Fc := List.map_congr_left eFr
  have e2 : T.I.Bc.map (redBL R1) = T.I.Bc.map (redBL R2) := List.map_congr_left fun B hB' ↦
    List.map_congr_left fun W hW ↦ List.map_congr_left fun a ha ↦ (hB B hB' W hW a ha).2
  have e3 : T.I.Dc.map R1.red = T.I.Dc.map R2.red := List.map_congr_left fun a ha ↦ (hD a ha).2
  have e4 : T.G.map R1.red = T.G.map R2.red := List.map_congr_left fun a ha ↦ (hG a ha).2
  have e5 : okB R1 T.Fc = okB R2 T.Fc := all_congr_mem fun W hW ↦
    all_congr_mem fun a ha ↦ (hF W hW a ha).1
  have e6 : T.I.Bc.all (okB R1) = T.I.Bc.all (okB R2) := all_congr_mem fun B hB' ↦
    all_congr_mem fun W hW ↦ all_congr_mem fun a ha ↦ (hB B hB' W hW a ha).1
  have e7 : T.I.Dc.all R1.ok = T.I.Dc.all R2.ok := all_congr_mem fun a ha ↦ (hD a ha).1
  have e8 : T.G.all R1.ok = T.G.all R2.ok := all_congr_mem fun a ha ↦ (hG a ha).1
  simp only [primeCheck, PrimeCert.Ip, e1, e2, e3, e4, e5, e6, e7, e8, hE.1, hE.2, hαL, hyL,
    List.all_nil, List.map_nil]

end Congr

end Curves
