import VerifiedRisch.LdrKtAssemble
import VerifiedRisch.PolyPrdeSpec

/-!
# The log-derivative test over `K(t)`: soundness (DESIGN D7)

`ldrKt_sound`: every answer of `ldrKt` is a relation `n f = v′ / v + Σ cᵢ wᵢ`, when the `wᵢ` are
of the form `G′ + q v′ / v`, `t`'s own `η` is in `K`'s class, `K(t)` has no new constants and the
constants of `K` are rational (at a primitive level).
-/

open Polynomial Differential

namespace VerifiedRisch

variable {α : Type*} {K : Type*} [Field K] [Differential K] [CharZero K]

local notation "φ" => algebraMap K[X] (RatFunc K)
local notation "ι" => algebraMap K (RatFunc K)

omit [Differential K] [CharZero K] in
lemma getD_map_ratCast (l : List ℚ) (i : ℕ) :
    (l.map fun q : ℚ ↦ (q : K)).getD i 0 = (l.getD i 0 : K) := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getD_eq_getElem?_getD]
  cases l[i]? <;> simp

lemma map_eq_map_some {β γ : Type*} {as : List γ} {bs : List β} {g : γ → Option β}
    (h : as.map g = bs.map some) :
    as.length = bs.length ∧ ∀ l < bs.length, ∀ da db, g (as.getD l da) = some (bs.getD l db) := by
  have hlen : as.length = bs.length := by simpa using congrArg List.length h
  refine ⟨hlen, fun l hl da db ↦ ?_⟩
  have := congrArg (·[l]?) h
  simp only [List.getElem?_map, List.getElem?_eq_getElem hl,
    List.getElem?_eq_getElem (hlen ▸ hl : l < as.length), Option.map_some] at this
  rw [List.getD_eq_getElem _ _ (hlen ▸ hl), List.getD_eq_getElem _ _ hl]
  exact Option.some_injective _ this

/-- **The log-derivative test over `K(t)` is sound.** -/
theorem ldrKt_sound {P : RischOps α} (RF : RischField K P) (exp : Bool) (η : α) (f : GFrac α)
    (ws : List (GFrac α))
    (hconst : letI := ratFuncOfDeriv (GPoly.toPoly RF.M (ktW P.O exp η))
      ∀ a : RatFunc K, a′ = 0 → a ∈ Set.range (algebraMap K (RatFunc K)))
    (hratc : exp = false → ∀ c : K, c′ = 0 → ∃ q : ℚ, c = q)
    (hη : RF.ldrOk (RF.M.sem η))
    (hws : letI := ratFuncOfDeriv (GPoly.toPoly RF.M (ktW P.O exp η))
      ∀ x ∈ ws, IsE (RatFunc K) (GFrac.sem RF.M x))
    {n : ℤ} {cs : List ℚ} {U : GFrac α} (h : ldrKt P exp η f ws = some (n, cs, U)) :
    letI := ratFuncOfDeriv (GPoly.toPoly RF.M (ktW P.O exp η))
    IsLogDerivRel (GFrac.sem RF.M f) (ws.map (GFrac.sem RF.M)) n cs (GFrac.sem RF.M U) := by
  let _ := ratFuncOfDeriv (GPoly.toPoly RF.M (ktW P.O exp η))
  have _ := differentialAlgebra_ratFuncOfDeriv (GPoly.toPoly RF.M (ktW P.O exp η))
  unfold ldrKt at h
  dsimp only at h
  split at h
  · exact absurd h (by simp)
  rename_i vstar hfind
  split at h
  rotate_left
  · exact absurd h (by simp)
  rename_i r0 rs hstep0 hseq
  split at h
  · exact absurd h (by simp)
  rename_i n' cs' v' hK
  have h' := Option.some_injective _ h
  clear h
  set xs := f :: ws with hxs
  set N := xs.length with hN
  set nws := ws.length with hnws
  have hNn : N = nws + 1 := rfl
  set d := ldrDecomp P.O exp xs with hd
  set Q := ldrQ P.O d.1 with hQ
  set R := ldrR P.O d.1 with hR
  set vs := P.ratNull N (ldrRows P.O N Q d.2.1 d.2.2.1 d.2.2.2) with hvs
  set y0 := (List.range N).map fun j ↦ vstar.getD j 0 / vstar.getD 0 0 with hy0
  set bls := vs.map fun v ↦ (List.range N).map fun j ↦
    v.getD j 0 - v.getD 0 0 / vstar.getD 0 0 * vstar.getD j 0 with hbls
  have hv0 : vstar.getD 0 0 ≠ 0 := by simpa using List.find?_some hfind
  set w' : ℕ → RatFunc K := fun i ↦ (ws.map (GFrac.sem RF.M)).getD i 0 with hw'
  have hD0 := (ldrDecomp_spec RF.M exp xs).1
  have hR0 := (ldrQR_spec RF.M d.1 hD0).2.1
  -- the residue step on one combination
  have hstep : ∀ y : List ℚ, y.length = N → ∀ r, ldrResStep P (ktW P.O exp η)
      (GPoly.divMod P.O (gcombo P.O y d.2.1) Q).1 R (fcombo (P.O.monomial (ktW P.O exp η)) y xs) = some r →
      r.2.1 ≠ 0 ∧ (∀ x ∈ r.2.2, GPoly.toPoly RF.M x.1 ≠ 0) ∧ ι (RF.M.sem r.1) = r.2.1 * ((y.getD 0 0 : RatFunc K) *
        GFrac.sem RF.M f + ∑ i ∈ Finset.range nws, (y.getD (i + 1) 0 : RatFunc K) * w' i) -
        logDeriv (zprodPhi (tpl RF.M r.2.2)) := by
    intro y hy r hr
    obtain ⟨hm, hge, hX⟩ := ldrResStep_sound RF.M (ktW P.O exp η) _ R _ hr
    refine ⟨hm, hge hR0, ?_⟩
    have hfy : GFrac.sem RF.M (fcombo (P.O.monomial (ktW P.O exp η)) y xs) =
        (y.getD 0 0 : RatFunc K) * GFrac.sem RF.M f +
          ∑ i ∈ Finset.range nws, (y.getD (i + 1) 0 : RatFunc K) * w' i := by
      have e := sem_fcombo (CField.monomial RF.M (ktW P.O exp η)) y xs hy.ge
      refine e.trans ?_
      rw [show xs.length = nws + 1 from rfl, Finset.sum_range_succ', add_comm]
      have h1 : ∀ i, (CField.monomial RF.M (ktW P.O exp η)).sem
          (xs.getD (i + 1) (P.O.monomial (ktW P.O exp η)).zero) = w' i := fun i ↦ by
        simp only [hxs, List.getD_cons_succ, hw']
        rw [← getD_map_sem (CField.monomial RF.M (ktW P.O exp η))]
        rfl
      simp only [h1]
      rfl
    rw [hX, hfy]
    simp only [tpl]
  have hy0len : y0.length = N := by simp [hy0]
  have hy00 : y0.getD 0 0 = 1 := by
    rw [hy0, getD_range_map' N 0 _ 0 (by omega)]; exact div_self hv0
  have hbl : ∀ l < bls.length, (bls.getD l []).length = N ∧ (bls.getD l []).getD 0 0 = 0 := by
    intro l hl
    rw [List.getD_eq_getElem _ _ hl]
    simp only [hbls, List.getElem_map]
    refine ⟨by simp, ?_⟩
    rw [getD_range_map' N 0 _ 0 (by omega)]
    field_simp; ring
  obtain ⟨hm0, hge0, h0⟩ := hstep y0 hy0len r0 hstep0
  obtain ⟨hlenrs, hrs⟩ := map_eq_map_some (seqOpt_eq_some hseq)
  replace hlenrs : bls.length = rs.length := by simpa using hlenrs
  have hstepl : ∀ l < rs.length, (rs.getD l (P.O.zero, 1, [])).2.1 ≠ 0 ∧
      (∀ x ∈ (rs.getD l (P.O.zero, 1, [])).2.2, GPoly.toPoly RF.M x.1 ≠ 0) ∧
      ι (RF.M.sem (rs.getD l (P.O.zero, 1, [])).1) = (rs.getD l (P.O.zero, 1, [])).2.1 *
        ∑ i ∈ Finset.range nws, ((bls.getD l []).getD (i + 1) 0 : RatFunc K) * w' i -
        logDeriv (zprodPhi (tpl RF.M (rs.getD l (P.O.zero, 1, [])).2.2)) := fun l hl ↦ by
    obtain ⟨hlen, hz⟩ := hbl l (by omega)
    obtain ⟨hm, hge, he⟩ := hstep _ hlen _ (hrs l hl [] (P.O.zero, 1, []))
    refine ⟨hm, hge, ?_⟩
    rw [he, hz]; simp
  have hX : exp = true → logDeriv (φ X) = ι (RF.M.sem η) := by
    intro he
    have hwp : GPoly.toPoly RF.M (ktW P.O exp η) = C (RF.M.sem η) * X := by
      rw [he]; exact toPoly_ktW_exp RF.M η
    rw [logDeriv, RatFunc.algebraMap_X, ratFuncOfDeriv_X, hwp, map_mul, phi_C,
      RatFunc.algebraMap_X, mul_div_assoc, div_self RatFunc.X_ne_zero, mul_one]
  have hws' : ∀ i < nws, IsE (RatFunc K) (w' i) := fun i hi ↦ by
    simp only [hw']
    rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map]
    exact hws _ (List.getElem_mem _)
  have hok : ∀ x ∈ (rs.map (·.1) ++ if exp then [η] else []), RF.ldrOk (RF.M.sem x) := by
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hx
      obtain ⟨l, hl', rfl⟩ := List.mem_iff_getElem.mp hr
      apply ldrOk_of_isE RF exp η hconst hratc hη
      rw [show rs[l] = rs.getD l (P.O.zero, 1, []) from (List.getD_eq_getElem _ _ hl').symm,
        (hstepl l hl').2.2, sub_eq_add_neg]
      refine isE_add ?_ ?_
      · have := isE_qsmul ((rs.getD l (P.O.zero, 1, [])).2.1 : ℚ) (isE_sum _ _ fun i hi ↦
          isE_qsmul ((bls.getD l []).getD (i + 1) 0) (hws' i (Finset.mem_range.mp hi)))
        simpa using this
      · simpa using isE_qsmul (-1) (isE_logDeriv (L := RatFunc K) _)
    · cases exp <;> simp at hx; rw [hx]; exact hη
  have hs := RF.logDerivRel_spec r0.1 _ hok
  rw [hK] at hs
  obtain ⟨hn', hlen', hv', heq⟩ := hs
  have hrel : (n' : K) * RF.M.sem r0.1 = logDeriv (RF.M.sem v') + ∑ l ∈ Finset.range rs.length,
      (cs'.getD l 0 : K) * RF.M.sem (rs.getD l (P.O.zero, 1, [])).1 +
      (if exp then (cs'.getD rs.length 0 : K) * RF.M.sem η else 0) := by
    have hl2 : ((rs.map (·.1) ++ (if exp then [η] else [])).map RF.M.sem).length =
        rs.length + if exp then 1 else 0 := by cases exp <;> simp
    have hsum1 : ∑ l ∈ Finset.range rs.length, (cs'.map fun q : ℚ ↦ (q : K)).getD l 0 *
        ((rs.map (·.1) ++ (if exp then [η] else [])).map RF.M.sem).getD l 0 =
        ∑ l ∈ Finset.range rs.length, (cs'.getD l 0 : K) * RF.M.sem (rs.getD l (P.O.zero, 1, [])).1 :=
      Finset.sum_congr rfl fun l hl ↦ by
        have hl3 := Finset.mem_range.mp hl
        rw [getD_map_ratCast, List.map_append, List.getD_append _ _ _ _ (by simpa using hl3),
          getD_map_sem RF.M, List.getD_eq_getElem (rs.map (·.1)) P.O.zero (by simpa using hl3),
          List.getD_eq_getElem _ _ hl3, List.getElem_map]
    have hsum2 : ∑ x ∈ Finset.range (if exp then 1 else 0),
        (cs'.map fun q : ℚ ↦ (q : K)).getD (rs.length + x) 0 *
        ((rs.map (·.1) ++ (if exp then [η] else [])).map RF.M.sem).getD (rs.length + x) 0 =
        if exp then (cs'.getD rs.length 0 : K) * RF.M.sem η else 0 := by
      cases exp
      · simp
      · have he : ((rs.map (·.1) ++ [η]).map RF.M.sem).getD rs.length 0 = RF.M.sem η := by
          simp [List.getD_eq_getElem?_getD]
        simp only [ite_true, Finset.range_one, Finset.sum_singleton, add_zero, getD_map_ratCast, he]
    rw [heq, combo_eq_sum, hl2, Finset.sum_range_add, hsum1, hsum2, add_assoc]
  have hA := ldrAssemble_sem RF.M exp η nws y0 bls r0 rs n' cs' v' (GFrac.sem RF.M f) w' hX hm0
    hge0 (fun l hl ↦ (hstepl l hl).2.1) hv' hn'
    (by cases exp <;> simp at hlen' ⊢ <;> omega) (by simpa only [hy00, Rat.cast_one, one_mul] using h0)
    (fun l hl ↦ (hstepl l hl).2.2) hrel
  rw [h'] at hA
  dsimp only at hA
  obtain ⟨hn, hcs, hU, hE⟩ := hA
  refine ⟨hn, by simpa using hcs, hU, ?_⟩
  rw [hE, combo_eq_sum, List.length_map, ← hnws]
  exact congrArg _ (Finset.sum_congr rfl fun i _ ↦ by rw [getD_map_ratCast])

end VerifiedRisch
