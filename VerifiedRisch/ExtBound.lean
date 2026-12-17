import VerifiedRisch.PuiseuxBuild
import VerifiedRisch.PuiseuxErr
import RischTragerBronstein.Torsion.ValidExist

/-!
# Every missing root lies in one finite set

Over an algebraically closed `K`, the data of a curve problem read in `K` (its curve, the curve
at infinity, `D · disc`, `R0`, `D` and the precision constant at infinity) fix a finite set
`Ω ⊆ K`. Over any field `F ↪ K` carrying a problem with these data, every polynomial that
`certsOf` reports as not splitting is nonzero and has all its roots (in `K`) in `Ω`.

* `pAt_congr`, `stopAt_congr`: the search only reads the precision bound at `N ≥ 1`;
* `pminFin_eq`: the precision bound at a finite point, read in `K`;
* **`err_bound`**.
-/

open Polynomial

namespace Puis

open CPoly Sup NFC Curves

set_option linter.unusedSectionVars false

variable {F : Type*} [Field F] [DecidableEq F]

lemma pAt_congr (n : ℕ) {p p' : ℕ → ℕ} (h : ∀ N, 0 < N → p N = p' N) (k : ℕ) :
    pAt n p k = pAt n p' k := by
  have hp := h _ (pAt_pos n p k)
  simp only [pAt] at hp ⊢
  rw [hp]

lemma stopAt_congr {rm : RootsM F} {Fc : BPoly F} {n : ℕ} {a : F} {p p' : ℕ → ℕ}
    (h : ∀ N, 0 < N → p N = p' N) (k : ℕ) : stopAt rm Fc n a p k = stopAt rm Fc n a p' k := by
  simp only [stopAt, pAt_congr n h k]

lemma ptsOf_err {E B : Type*} (f : F → Except E B) : ∀ (as : List F) (e : E),
    ptsOf f as = .error e → ∃ a ∈ as, f a = .error e
  | [], e, h => by cases h
  | a :: as, e, h => by
    simp only [ptsOf] at h
    rcases ha : f a with e1 | b <;> rcases hs : ptsOf f as with e2 | bs <;>
      simp only [ha, hs, reduceCtorEq, Except.error.injEq] at h
    · exact ⟨a, List.mem_cons_self .., by rw [ha, h]⟩
    · exact ⟨a, List.mem_cons_self .., by rw [ha, h]⟩
    · obtain ⟨a', ha', h'⟩ := ptsOf_err f as e (by rw [hs, h])
      exact ⟨a', List.mem_cons_of_mem _ ha', h'⟩

/-- The precision bound at a finite point, read in `K`. -/
noncomputable def pminK {K : Type*} [Field K] (R0K DK : K[X]) (z : K) (N : ℕ) : ℕ :=
  (R0K.comp (Polynomial.C z + X ^ N)).natTrailingDegree +
    (DK.comp (Polynomial.C z + X ^ N)).natTrailingDegree

lemma pminFin_eq [CharZero F] {K : Type*} [Field K] (ψ : F →+* K) (P : CurveProb F)
    (hS : P.shapeOK = true) (a : F) {N : ℕ} (hN : 0 < N) :
    pminFin P a N = pminK ((toPoly P.R0).map ψ) ((toPoly P.D).map ψ) (ψ a) N := by
  obtain ⟨-, -, -, hR0, hDd⟩ := CurveNF.shapeFacts P hS
  have hD : toPoly P.D ≠ 0 := fun h0 ↦ hDd (by rw [CPoly.toPoly_mul, h0, zero_mul])
  have e1 := (ordC_compC_map (RingHom.id F) ψ P.R0 hR0 P.R0 (by simp) a hN).1
  have e2 := (ordC_compC_map (RingHom.id F) ψ P.D hD P.D (by simp) a hN).1
  simp only [RingHom.comp_id] at e1 e2
  exact congrArg₂ (· + ·) e1 e2

/-- A root of a split polynomial is listed with positive multiplicity, so it is a root. -/
lemma eval_of_mem {rm : RootsM F} (hrm : RMSpec rm) (hg : RMGood rm) {Q : CPoly F}
    {L : List (F × ℕ)} (hL : rm Q = some L) {a : F} (ha : a ∈ L.map Prod.fst) :
    (toPoly Q).eval a = 0 := by
  obtain ⟨-, lc, hlc⟩ := hrm _ _ hL
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ha
  rw [hlc, eval_mul, eval_list_prod]
  refine mul_eq_zero_of_right _ (List.prod_eq_zero (List.mem_map.mpr ⟨_, List.mem_map.mpr
    ⟨p, hp, rfl⟩, ?_⟩))
  simp [((hg _ _ hL).2 p hp).ne']

/-- The roots of the nonzero polynomials of a set. -/
def rootsOf {K : Type*} [Field K] (S : Set K[X]) : Set K := ⋃ Q ∈ S, {z | Q ≠ 0 ∧ Q.IsRoot z}

lemma rootsOf_finite {K : Type*} [Field K] {S : Set K[X]} (hS : S.Finite) : (rootsOf S).Finite := by
  refine hS.biUnion fun Q _ ↦ ?_
  by_cases h0 : Q = 0
  · simp [h0]
  · exact (finite_setOfPred_isRoot h0).subset fun z hz ↦ hz.2

lemma mem_rootsOf {K : Type*} [Field K] {S : Set K[X]} {Q : K[X]} (hQ : Q ∈ S) (h0 : Q ≠ 0) {z : K}
    (hz : Q.IsRoot z) : z ∈ rootsOf S :=
  Set.mem_biUnion hQ ⟨h0, hz⟩

lemma map_cc_ne {K : Type*} [Field K] (G : K[X][X]) (hmon : G.Monic) (N : ℕ) (z : K) :
    (G.map (psSubR N z)).map PowerSeries.constantCoeff ≠ 0 :=
  ((hmon.map _).map _).ne_zero

/-- **Every missing root lies in one finite set.** -/
theorem err_bound {K : Type} [Field K] [IsAlgClosed K] [CharZero K] (n c : ℕ) (G Gi : K[X][X])
    (Δ R0K DK : K[X]) (hΔ : Δ ≠ 0)
    (hmon : G.Monic) (hdeg : G.natDegree = n) (R : K[X]) (hR : R ≠ 0) (A B : K[X][X])
    (hAB : Polynomial.C R = A * G + B * derivative G)
    (hmonI : Gi.Monic) (hdegI : Gi.natDegree = n) (RI : K[X]) (hRI : RI ≠ 0) (AI BI : K[X][X])
    (hABI : Polynomial.C RI = AI * Gi + BI * derivative Gi) :
    ∃ Ω : Set K, Ω.Finite ∧ ∀ {F : Type} [Field F] [DecidableEq F] [CharZero F] (ψ : F →+* K)
      (rm : RootsM F) (hrm : RMSpec rm), RMGood rm → ∀ (P : CurveProb F) (hS : P.shapeOK = true),
      P.n = n → (toB P.Fc).map (mapRingHom ψ) = G →
      (toB (invB P.Fc P.k (P.k * P.n))).map (mapRingHom ψ) = Gi →
      (toPoly (mul P.D (discRC P.Fc P.n P.k))).map ψ = Δ → (toPoly P.R0).map ψ = R0K →
      (toPoly P.D).map ψ = DK → P.DWb + P.DA + 1 = c →
      ∀ g, certsOf rm P hS hrm = .error g →
        toPoly g ≠ 0 ∧ ∀ z, ((toPoly g).map ψ).IsRoot z → z ∈ Ω := by
  classical
  choose kf hkf using fun z ↦ stopAt_unif G n hmon hdeg R hR A B hAB z (pminK R0K DK z)
  obtain ⟨ki, hki⟩ := stopAt_unif Gi n hmonI hdegI RI hRI AI BI hABI 0 (fun N ↦ N * c)
  let T : K → ℕ → Set K[X] := fun z k ↦
    errSet (pAt n (pminK R0K DK z) k).2.2 (G.map (psSubR (pAt n (pminK R0K DK z) k).1 z))
  let Ti : ℕ → Set K[X] := fun k ↦
    errSet (pAt n (fun N ↦ N * c) k).2.2 (Gi.map (psSubR (pAt n (fun N ↦ N * c) k).1 0))
  set Ω : Set K := {z | Δ.IsRoot z} ∪
    (⋃ z ∈ {z | Δ.IsRoot z}, ⋃ k ∈ Set.Iic (kf z), rootsOf (T z k)) ∪
    ⋃ k ∈ Set.Iic ki, rootsOf (Ti k) with hΩ
  refine ⟨Ω, ?_, ?_⟩
  · refine ((finite_setOfPred_isRoot hΔ).union ?_).union ?_
    · exact (finite_setOfPred_isRoot hΔ).biUnion fun z _ ↦ (Set.finite_Iic _).biUnion fun k _ ↦
        rootsOf_finite (errSet_finite _ _)
    · exact (Set.finite_Iic _).biUnion fun k _ ↦ rootsOf_finite (errSet_finite _ _)
  intro F _ _ _ ψ rm hrm hg P hS hn hG hGi hΔP hR0 hD hc g h
  subst hn
  obtain ⟨-, -, -, -, hDd⟩ := CurveNF.shapeFacts P hS
  unfold certsOf at h
  rcases hL : rm (mul P.D (discRC P.Fc P.n P.k)) with _ | L <;>
    simp only [hL, Except.error.injEq] at h
  · subst h
    refine ⟨hDd, fun z hz ↦ Or.inl (Or.inl ?_)⟩
    rwa [hΔP] at hz
  -- a finite point
  have hpt : ∀ a ∈ L.map Prod.fst, ∀ e,
      certAt rm P.Fc P.n a (pminFin P a) (hexFin P hS hrm a) = .error e →
        toPoly e ≠ 0 ∧ ∀ z, ((toPoly e).map ψ).IsRoot z → z ∈ Ω := by
    intro a ha e he
    have hz0 : Δ.IsRoot (ψ a) := by
      rw [← hΔP, IsRoot, eval_map, eval₂_at_apply, eval_of_mem hrm hg hL ha, map_zero]
    obtain ⟨k, hk, hmem⟩ := certAt_err ψ hrm hg he
    have hpm : ∀ N, 0 < N → pminFin P a N = pminK R0K DK (ψ a) N := fun N hN ↦ by
      rw [pminFin_eq ψ P hS a hN, hR0, hD]
    have hkk : k ≤ kf (ψ a) :=
      hk _ (by rw [stopAt_congr hpm]; exact hkf (ψ a) ψ rm hrm P.Fc a hG rfl)
    rw [pAt_congr _ hpm, repEq, hG] at hmem
    have hne := errSet_ne _ _ (map_cc_ne G hmon _ _) _ hmem
    refine ⟨fun h0 ↦ hne (by rw [h0, Polynomial.map_zero]), fun z hz ↦ Or.inl (Or.inr ?_)⟩
    exact Set.mem_biUnion (x := ψ a) hz0 (Set.mem_biUnion (x := k) hkk (mem_rootsOf hmem hne hz))
  -- infinity
  have hinf : ∀ e, certAt rm (invB P.Fc P.k (P.k * P.n)) P.n 0 (pminInf P) (hexInf P hS hrm) =
      .error e → toPoly e ≠ 0 ∧ ∀ z, ((toPoly e).map ψ).IsRoot z → z ∈ Ω := by
    intro e he
    obtain ⟨k, hk, hmem⟩ := certAt_err ψ hrm hg he
    have hpm : pminInf P = fun N ↦ N * c := by funext N; simp [pminInf, hc]
    have hkk : k ≤ ki := hk _ (by rw [hpm]; exact hki ψ rm hrm _ 0 hGi (map_zero ψ))
    rw [hpm, repEq, hGi, map_zero] at hmem
    have hne := errSet_ne _ _ (map_cc_ne Gi hmonI _ _) _ hmem
    refine ⟨fun h0 ↦ hne (by rw [h0, Polynomial.map_zero]), fun z hz ↦ Or.inr ?_⟩
    exact Set.mem_biUnion (x := k) hkk (mem_rootsOf hmem hne hz)
  rcases hp : ptsOf (fun a ↦ certAt rm P.Fc P.n a (pminFin P a) (hexFin P hS hrm a))
      (L.map Prod.fst) with e | pts <;>
    rcases hi : certAt rm (invB P.Fc P.k (P.k * P.n)) P.n 0 (pminInf P) (hexInf P hS hrm) with
      e' | inf <;> simp only [hp, hi, reduceCtorEq, Except.error.injEq] at h <;> subst h
  · obtain ⟨a, ha, he⟩ := ptsOf_err _ _ _ hp; exact hpt a ha _ he
  · obtain ⟨a, ha, he⟩ := ptsOf_err _ _ _ hp; exact hpt a ha _ he
  · exact hinf _ hi

end Puis
