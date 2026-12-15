import VerifiedRisch.NormMono
import VerifiedRisch.LdrKtComplete1
import VerifiedRisch.LdrKtSound
import VerifiedRisch.LdrKtPre

/-!
# The log-derivative test over `K(t)`: completeness (DESIGN D7)

`ldrKt_complete`: when a relation `n f = v′ / v + Σ cᵢ wᵢ` exists, the test answers. The
relation's coefficients give a solution `y*` of the conditions with rational residues, so the
pre-step's vectors span it and one has a nonzero first entry; the residue step answers on every
combination of them; and the residue parts give a relation over `K`, which `K`'s own test then
finds.
`ldrKt_spec`: the test meets the interface's `LogDerivRelSpec`.
-/

open Polynomial Differential

namespace VerifiedRisch

variable {α : Type*} {K : Type*} [Field K] [Differential K] [CharZero K]

local notation "φ" => algebraMap K[X] (RatFunc K)
local notation "ι" => algebraMap K (RatFunc K)

variable {P : RischOps α}

/-- **The log-derivative test over `K(t)` never fails when a relation exists.** -/
theorem ldrKt_complete (RF : RischField K P) (exp : Bool) (η : α) (f : GFrac α)
    (ws : List (GFrac α))
    (hconst : letI := ratFuncOfDeriv (GPoly.toPoly RF.M (ktW P.O exp η))
      ∀ a : RatFunc K, a′ = 0 → a ∈ Set.range (algebraMap K (RatFunc K)))
    (hη : RF.ldrOk (RF.M.sem η))
    (hws : letI := ratFuncOfDeriv (GPoly.toPoly RF.M (ktW P.O exp η))
      ∀ x ∈ ws, IsEC (RatFunc K) (GFrac.sem RF.M x))
    (hrel : letI := ratFuncOfDeriv (GPoly.toPoly RF.M (ktW P.O exp η))
      ∃ n cs v, IsLogDerivRel (GFrac.sem RF.M f) (ws.map (GFrac.sem RF.M)) n cs v) :
    ∃ r, ldrKt P exp η f ws = some r := by
  let _ := ratFuncOfDeriv (GPoly.toPoly RF.M (ktW P.O exp η))
  have _ := differentialAlgebra_ratFuncOfDeriv (GPoly.toPoly RF.M (ktW P.O exp η))
  obtain ⟨n, cs, v, hn, -, hv, heq⟩ := hrel
  unfold ldrKt
  dsimp only
  set xs := f :: ws with hxs
  set N := xs.length with hN
  set nws := ws.length with hnws
  have hNn : N = nws + 1 := rfl
  set d := ldrDecomp P.O exp xs with hd
  set Q := ldrQ P.O d.1 with hQ
  set R := ldrR P.O d.1 with hR
  set rows := ldrRows P.O N Q d.2.1 d.2.2.1 d.2.2.2 with hrows
  set xx : ℕ → RatFunc K := fun j ↦ (xs.map (GFrac.sem RF.M)).getD j 0 with hxx
  -- every input is of the form `G′ + q v′ / v`
  have hwsE : ∀ i < nws, IsEC (RatFunc K) ((ws.map (GFrac.sem RF.M)).getD i 0) := fun i hi ↦ by
    rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map]
    exact hws _ (List.getElem_mem _)
  have hcombo : combo (cs.map fun q : ℚ ↦ (q : RatFunc K)) (ws.map (GFrac.sem RF.M)) =
      ∑ i ∈ Finset.range nws, (cs.getD i 0 : RatFunc K) * (ws.map (GFrac.sem RF.M)).getD i 0 := by
    rw [combo_eq_sum, List.length_map]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [getD_map_ratCast (K := RatFunc K)]
  rw [hcombo] at heq
  have hn' : (n : RatFunc K) ≠ 0 := Int.cast_ne_zero.mpr hn
  have hfE : IsEC (RatFunc K) (GFrac.sem RF.M f) := by
    have h1 : IsEC (RatFunc K) ((n : RatFunc K) * GFrac.sem RF.M f) := by
      rw [heq]
      exact isEC_add (isEC_logDeriv _) (isEC_sum _ _ fun i hi ↦
        isEC_qsmul _ (hwsE i (Finset.mem_range.mp hi)))
    have h2 := isEC_qsmul (1 / n : ℚ) h1
    rwa [← mul_assoc, show ((1 / n : ℚ) : RatFunc K) * (n : RatFunc K) = 1 by
      push_cast; field_simp, one_mul] at h2
  have hxxE : ∀ j < N, IsEC (RatFunc K) (xx j) := by
    intro j hj
    cases j with
    | zero => simpa [hxx, hxs] using hfE
    | succ i => simpa [hxx, hxs] using hwsE i (by omega)
  have hSE : ∀ y : ℕ → ℚ, IsEC (RatFunc K) (∑ j ∈ Finset.range N, (y j : RatFunc K) * xx j) :=
    fun y ↦ isEC_sum _ _ fun j hj ↦ isEC_qsmul _ (hxxE j (Finset.mem_range.mp hj))
  -- the relation's coefficients solve the conditions
  set ystar : ℕ → ℚ := fun j ↦ if j = 0 then 1 else -(cs.getD (j - 1) 0) / n with hystar
  have hSstar : ∑ j ∈ Finset.range N, (ystar j : RatFunc K) * xx j =
      φ (C ((1 / n : ℚ) : K)) * logDeriv v := by
    rw [hNn, Finset.sum_range_succ', phi_C, map_ratCast]
    have e1 : ∑ i ∈ Finset.range nws, (ystar (i + 1) : RatFunc K) * xx (i + 1) =
        -(n : RatFunc K)⁻¹ * ∑ i ∈ Finset.range nws,
          (cs.getD i 0 : RatFunc K) * (ws.map (GFrac.sem RF.M)).getD i 0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [hystar, hxx, hxs, List.map_cons, List.getD_cons_succ, Nat.add_sub_cancel,
        Nat.succ_ne_zero, ite_false]
      push_cast; ring
    have e0 : (ystar 0 : RatFunc K) * xx 0 = GFrac.sem RF.M f := by
      simp [hystar, hxx, hxs]
    have hinv : (n : RatFunc K)⁻¹ * n = 1 := inv_mul_cancel₀ hn'
    rw [e1, e0]
    push_cast
    linear_combination (n : RatFunc K)⁻¹ * heq - GFrac.sem RF.M f * hinv
  have hrowsStar := rows_of_star RF exp η xs ystar ((1 / n : ℚ) : K) v hv hSstar
  -- the pre-step: its vectors span the solutions with rational residues, `ystar` among them
  obtain ⟨vs, hpre, hrowsV', hratV, hspan⟩ := ldrKt_pre RF exp η hconst xs hSE
  have hresStar : RatRes (GPoly.toPoly RF.M (ktW P.O exp η)) (GPoly.toPoly RF.M R)
      (∑ j ∈ Finset.range N, (ystar j : RatFunc K) * xx j) := by
    rw [hSstar, phi_C, map_ratCast]
    exact ratRes_qsmul _ (ratRes_logDeriv hv)
  obtain ⟨z, hz⟩ := hspan ystar hrowsStar hresStar
  have hrowsV : ∀ u ∈ vs, ∀ ρ ∈ rows.map (List.map RF.M.sem),
      ratApp N ρ (fun j ↦ u.getD j 0) = 0 := fun u hu ↦ (hrowsV' u hu).2
  rw [show ldrPre P P.cRoots (ktW P.O exp η) N d.2.1 Q R (P.ratNull N rows) = some vs from hpre]
  dsimp only
  have hz0 : (1 : ℚ) = ∑ l ∈ Finset.range vs.length, z l * (vs.getD l []).getD 0 0 := by
    simpa [hystar] using hz 0 (by omega)
  -- so `ratNull` has a vector with a nonzero first entry
  obtain ⟨vstar, hfind⟩ : ∃ vstar, vs.find? (fun v ↦ decide (v.getD 0 0 ≠ 0)) = some vstar := by
    cases hf : vs.find? (fun v ↦ decide (v.getD 0 0 ≠ 0)) with
    | some vstar => exact ⟨vstar, rfl⟩
    | none =>
      exfalso
      have hall := List.find?_eq_none.mp hf
      have h0 : ∑ l ∈ Finset.range vs.length, z l * (vs.getD l []).getD 0 0 = 0 :=
        Finset.sum_eq_zero fun l hl ↦ by
          have hl' := Finset.mem_range.mp hl
          have := hall _ (List.getElem_mem hl')
          simp only [ne_eq, decide_not, Bool.not_eq_eq_eq_not, Bool.not_true,
            decide_eq_false_iff_not, not_not] at this
          rw [List.getD_eq_getElem _ _ hl', this, mul_zero]
      rw [h0] at hz0
      exact one_ne_zero hz0
  rw [hfind]
  dsimp only
  have hv0 : vstar.getD 0 0 ≠ 0 := by simpa using List.find?_some hfind
  have hmem := List.mem_of_find?_eq_some hfind
  set y0 := (List.range N).map fun j ↦ vstar.getD j 0 / vstar.getD 0 0 with hy0
  set bls := vs.map fun v ↦ (List.range N).map fun j ↦
    v.getD j 0 - v.getD 0 0 / vstar.getD 0 0 * vstar.getD j 0 with hbls
  -- the test's basis solves the conditions
  have hlin : ∀ (a b : ℚ) (u : List ℚ), u ∈ vs → ∀ (y : List ℚ),
      (∀ j < N, y.getD j 0 = a * u.getD j 0 + b * vstar.getD j 0) →
      ∀ ρ ∈ rows.map (List.map RF.M.sem), ratApp N ρ (fun j ↦ y.getD j 0) = 0 := by
    intro a b u hu y hy ρ hρ
    refine (ratApp_congr N ρ (x' := fun j ↦ a * u.getD j 0 + b * vstar.getD j 0) hy).trans
      ((ratApp_lin N ρ a b (fun j ↦ u.getD j 0) (fun j ↦ vstar.getD j 0)).trans ?_)
    rw [hrowsV _ hu ρ hρ, hrowsV _ hmem ρ hρ]
    ring
  have hy0len : y0.length = N := by simp [hy0]
  have hrows0 := hlin 0 (1 / vstar.getD 0 0) vstar hmem y0 fun j hj ↦ by
    rw [hy0, getD_range_map' N j _ 0 hj]; ring
  have hrowsB : ∀ b ∈ bls, b.length = N ∧
      ∀ ρ ∈ rows.map (List.map RF.M.sem), ratApp N ρ (fun j ↦ b.getD j 0) = 0 := by
    intro b hb
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hb
    exact ⟨by simp, hlin 1 (-(u.getD 0 0 / vstar.getD 0 0)) u hu _ fun j hj ↦ by
      rw [getD_range_map' N j _ 0 hj]; ring⟩
  -- the test's basis has rational residues
  have hlinR : ∀ (a b : ℚ) (u : List ℚ), u ∈ vs → ∀ (y : List ℚ),
      (∀ j < N, y.getD j 0 = a * u.getD j 0 + b * vstar.getD j 0) →
      RatRes (GPoly.toPoly RF.M (ktW P.O exp η)) (GPoly.toPoly RF.M R)
        (∑ j ∈ Finset.range N, (y.getD j 0 : RatFunc K) * xx j) := by
    intro a b u hu y hy
    have e : ∑ j ∈ Finset.range N, (y.getD j 0 : RatFunc K) * xx j =
        (a : RatFunc K) * ∑ j ∈ Finset.range N, (u.getD j 0 : RatFunc K) * xx j +
        (b : RatFunc K) * ∑ j ∈ Finset.range N, (vstar.getD j 0 : RatFunc K) * xx j := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j hj ↦ by
        rw [hy j (Finset.mem_range.mp hj)]; push_cast; ring
    rw [e]
    exact ratRes_add (ratRes_qsmul a (hratV u hu)) (ratRes_qsmul b (hratV vstar hmem))
  have hres0 := hlinR 0 (1 / vstar.getD 0 0) vstar hmem y0 fun j hj ↦ by
    rw [hy0, getD_range_map' N j _ 0 hj]; ring
  -- the residue step answers on the basis
  obtain ⟨r0, hstep0⟩ := ldrKt_step_complete RF exp η hconst xs y0 hy0len hrows0 hres0
  obtain ⟨rs, hseq⟩ := seqOpt_isSome (l := bls.map fun y ↦ ldrResStep P (ktW P.O exp η)
      (GPoly.divMod P.O (gcombo P.O y d.2.1) Q).1 R (fcombo (P.O.nmonomial (ktW P.O exp η)) y xs))
    fun x hx ↦ by
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hx
      obtain ⟨hbl, hrb⟩ := hrowsB b hb
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hb
      exact ldrKt_step_complete RF exp η hconst xs _ hbl hrb
        (hlinR 1 (-(u.getD 0 0 / vstar.getD 0 0)) u hu _ fun j hj ↦ by
          rw [getD_range_map' N j _ 0 hj]; ring)
  rw [hstep0, hseq]
  dsimp only
  -- what the residue steps say
  have h0 := step_sound' RF exp η xs y0 hy0len hstep0
  obtain ⟨hlenrs, hrs⟩ := map_eq_map_some (seqOpt_eq_some hseq)
  replace hlenrs : bls.length = rs.length := by simpa using hlenrs
  set k := vs.length with hk
  have hkrs : rs.length = k := by rw [← hlenrs, hbls, List.length_map]
  have hbmem : ∀ l < k, bls.getD l [] ∈ bls := fun l hl ↦ by
    rw [List.getD_eq_getElem _ _ (by rw [hbls, List.length_map]; exact hl)]
    exact List.getElem_mem _
  set dflt : α × ℕ × List (GPoly α × ℤ) := (P.O.zero, 1, []) with hdflt
  have hstepl : ∀ l < k, (rs.getD l dflt).2.1 ≠ 0 ∧
      (∀ x ∈ (rs.getD l dflt).2.2, GPoly.toPoly RF.M x.1 ≠ 0) ∧
      ι (RF.M.sem (rs.getD l dflt).1) = ((rs.getD l dflt).2.1 : RatFunc K) *
        ∑ j ∈ Finset.range N, ((bls.getD l []).getD j 0 : RatFunc K) * xx j -
        logDeriv (zprodPhi (tpl RF.M (rs.getD l dflt).2.2)) := fun l hl ↦
    step_sound' RF exp η xs _ (hrowsB _ (hbmem l hl)).1 (hrs l (by omega) [] dflt)
  -- every new `K` element is in `K`'s class
  have hok : ∀ x ∈ (rs.map (·.1) ++ if exp then [η] else []), RF.ldrOk (RF.M.sem x) := by
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hx
      obtain ⟨l, hl', rfl⟩ := List.mem_iff_getElem.mp hr
      apply ldrOk_of_isEC RF exp η hconst hη
      rw [show rs[l] = rs.getD l dflt from (List.getD_eq_getElem _ _ hl').symm,
        (hstepl l (by omega)).2.2, sub_eq_add_neg]
      refine isEC_add ?_ ?_
      · simpa using isEC_qsmul ((rs.getD l dflt).2.1 : ℚ) (hSE fun j ↦ (bls.getD l []).getD j 0)
      · simpa using isEC_qsmul (-1) (isEC_logDeriv (L := RatFunc K) _)
    · cases exp <;> simp at hx; rw [hx]; exact hη
  -- the relation over `K`
  set lam : ℕ → K := fun l ↦ RF.M.sem (rs.getD l dflt).1 with hlam
  set qs : ℕ → ℚ := fun l ↦ (r0.2.1 : ℚ) * z l / ((rs.getD l dflt).2.1 : ℚ) with hqs
  have hsplit := split_sum (L := RatFunc K) N (by omega) xx ystar z vstar vs
    (by simp [hystar]) hz
  rw [phi_C, map_ratCast] at hSstar
  push_cast at hSstar
  have hQL : IsQL (RatFunc K) (ι (RF.M.sem r0.1 + ∑ l ∈ Finset.range k, (qs l : K) * lam l)) := by
    have hterm : ∀ l ∈ Finset.range k, ι ((qs l : K) * lam l) =
        (r0.2.1 : RatFunc K) * ((z l : RatFunc K) *
          ∑ j ∈ Finset.range N, ((bls.getD l []).getD j 0 : RatFunc K) * xx j) +
        ((-qs l : ℚ) : RatFunc K) * logDeriv (zprodPhi (tpl RF.M (rs.getD l dflt).2.2)) := by
      intro l hl
      obtain ⟨hm, -, hX⟩ := hstepl l (Finset.mem_range.mp hl)
      have hm' : (((rs.getD l dflt).2.1 : ℕ) : RatFunc K) ≠ 0 := Nat.cast_ne_zero.mpr hm
      rw [map_mul, map_ratCast, hlam]
      dsimp only
      rw [hX, hqs]
      push_cast
      field_simp
      ring
    have e : ι (RF.M.sem r0.1 + ∑ l ∈ Finset.range k, (qs l : K) * lam l) =
        (((r0.2.1 : ℚ) * (1 / n) : ℚ) : RatFunc K) * logDeriv v +
        ((-1 : ℚ) : RatFunc K) * logDeriv (zprodPhi (tpl RF.M r0.2.2)) +
        ∑ l ∈ Finset.range k,
          ((-qs l : ℚ) : RatFunc K) * logDeriv (zprodPhi (tpl RF.M (rs.getD l dflt).2.2)) := by
      rw [map_add, map_sum, h0.2.2, Finset.sum_congr rfl hterm, Finset.sum_add_distrib,
        ← Finset.mul_sum]
      push_cast
      linear_combination (r0.2.1 : RatFunc K) * (hsplit.symm.trans hSstar)
    rw [e]
    refine isQL_add (isQL_add (isQL_qsmul _ (isQL_logDeriv hv)) (isQL_qsmul _ (isQL_logDeriv
      (zprodPhi_ne_zero _ (tpl_ne_zero RF.M _ h0.2.1))))) (isQL_sum _ _ fun l hl ↦
        isQL_qsmul _ (isQL_logDeriv (zprodPhi_ne_zero _
          (tpl_ne_zero RF.M _ (hstepl l (Finset.mem_range.mp hl)).2.1))))
  have hwv : ∀ e : Bool, GPoly.toPoly RF.M (ktW P.O e η) =
      if e then C (RF.M.sem η) * X else C (RF.M.sem η) := by
    intro e; cases e
    · exact toPoly_ktW_prim RF.M η
    · exact toPoly_ktW_exp RF.M η
  obtain ⟨nn, cs2, e2, hK⟩ := kRel_exists exp (RF.M.sem η) _ (hwv exp) k (RF.M.sem r0.1) lam qs hQL
  have hlist : (rs.map (·.1) ++ (if exp then [η] else [])).map RF.M.sem =
      (List.range k).map lam ++ (if exp then [RF.M.sem η] else []) := by
    rw [List.map_append]
    refine congrArg₂ (· ++ ·) ?_ ?_
    · refine List.ext_getElem (by simp [hkrs]) fun i h1 h2 ↦ ?_
      simp only [List.getElem_map, List.getElem_range, hlam]
      rw [List.getD_eq_getElem _ _ (by simpa using h1)]
    · cases exp <;> rfl
  have hs := RF.logDerivRel_spec r0.1 _ hok
  cases hKt : P.logDerivRel r0.1 (rs.map (·.1) ++ if exp then [η] else []) with
  | none =>
    rw [hKt] at hs
    exact absurd (hlist ▸ hK) (hs nn cs2 e2)
  | some t =>
    obtain ⟨a, b, c⟩ := t
    exact ⟨_, rfl⟩

/-- **The log-derivative test over `K(t)` meets its specification**: under DESIGN D7's
hypotheses, an answer is a relation, and `none` means no relation exists. -/
theorem ldrKt_spec (RF : RischField K P) (exp : Bool) (η : α) (f : GFrac α)
    (ws : List (GFrac α))
    (hconst : letI := ratFuncOfDeriv (GPoly.toPoly RF.M (ktW P.O exp η))
      ∀ a : RatFunc K, a′ = 0 → a ∈ Set.range (algebraMap K (RatFunc K)))
    (hη : RF.ldrOk (RF.M.sem η))
    (hws : letI := ratFuncOfDeriv (GPoly.toPoly RF.M (ktW P.O exp η))
      ∀ x ∈ ws, IsEC (RatFunc K) (GFrac.sem RF.M x)) :
    letI := ratFuncOfDeriv (GPoly.toPoly RF.M (ktW P.O exp η))
    LogDerivRelSpec (GFrac.sem RF.M f) (ws.map (GFrac.sem RF.M))
      ((ldrKt P exp η f ws).map fun r ↦ (r.1, r.2.1, GFrac.sem RF.M r.2.2)) := by
  let _ := ratFuncOfDeriv (GPoly.toPoly RF.M (ktW P.O exp η))
  cases h : ldrKt P exp η f ws with
  | none =>
    intro n cs v hr
    obtain ⟨r, hr'⟩ := ldrKt_complete RF exp η f ws hconst hη hws ⟨n, cs, v, hr⟩
    rw [h] at hr'
    exact absurd hr' (by simp)
  | some r =>
    obtain ⟨n, cs, U⟩ := r
    exact ldrKt_sound RF exp η f ws hconst hη hws h

end VerifiedRisch
