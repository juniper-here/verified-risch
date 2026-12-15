import VerifiedRisch.KtDen
import VerifiedRisch.KtRows
import VerifiedRisch.KtEq
import VerifiedRisch.PolyPrdeComplete

/-!
# The parametric Risch equation over `K(t)`: correctness

`prdeKt_spec`: over `K(t)`, `t′ = η t` or `t′ = η`, with no new constants, `prdeKt` meets
`PRDESpec`: the solutions `y` of `y′ + a y = Σ cᵢ bᵢ` with constant `cᵢ` are exactly
`y = Σ dₚ hₚ` with constant `dₚ` meeting the reported linear conditions on `(c, d)`.

The proof follows the code: a solution is `W / E` (`kt_den`), `W` solves the polynomial
equation (`kt_eq_iff`) and has degree at most `ktDeg` (`ktDeg_spec`), so `polyPrde` finds it
(`polyPrde_complete`); and conversely (`polyPrde_sound`, `kt_eq_iff`).
-/

universe u

open Polynomial Differential

namespace VerifiedRisch

variable {α : Type*} {P : RischOps α} {K : Type u} [Field K] [Differential K] [CharZero K]
  (R : RischField K P)

local notation "tp" => GPoly.toPoly R.M
local notation "φ" => algebraMap K[X] (RatFunc K)
local notation "ι" => algebraMap K (RatFunc K)

lemma getD_map_toPoly (Gs : List (GPoly α)) (i : ℕ) :
    (Gs.map tp).getD i 0 = tp (Gs.getD i []) := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getD_eq_getElem?_getD]
  cases Gs[i]? <;> simp

lemma gSum_map_mul (F : GPoly α) (Gs : List (GPoly α)) (c : ℕ → K) :
    gSum R (Gs.map (GPoly.mul P.O F)) c = tp F * gSum R Gs c := by
  rw [gSum, gSum, List.length_map, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Finset.mem_range] at hi
  rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map, GPoly.toPoly_mul,
    List.getD_eq_getElem _ _ hi]
  ring

lemma gSum_coeff_eq_zero (Gs : List (GPoly α)) (c : ℕ → K) (d : ℕ)
    (hd : (Gs.map List.length).foldr max 0 ≤ d) : (gSum R Gs c).coeff d = 0 := by
  rw [gSum, finsetSum_coeff]
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  rw [Finset.mem_range] at hi
  rw [coeff_C_mul, coeff_toPoly_of_le R _ _ ?_, mul_zero]
  rw [List.getD_eq_getElem _ _ hi]
  exact (le_foldr_max _ _ (List.mem_map_of_mem (List.getElem_mem hi))).trans hd

/-- **The parametric Risch equation over `K(t)` is solved by `prdeKt`.** -/
theorem prdeKt_spec (exp : Bool) (η : α)
    (hconst : letI := ratFuncOfDeriv (tp (ktW P.O exp η))
      ∀ a : RatFunc K, a′ = 0 → a ∈ Set.range (algebraMap K (RatFunc K)))
    (hη : R.ldrOk (R.M.sem η))
    (a : GFrac α) (bs : List (GFrac α)) :
    letI := ratFuncOfDeriv (tp (ktW P.O exp η))
    PRDESpec (GFrac.sem R.M a) (bs.map (GFrac.sem R.M))
      ((prdeKt P exp η a bs).1.map (GFrac.sem R.M))
      ((prdeKt P exp η a bs).2.map (·.map (GFrac.sem R.M))) := by
  let _ := ratFuncOfDeriv (tp (ktW P.O exp η))
  have _ := differentialAlgebra_ratFuncOfDeriv (tp (ktW P.O exp η))
  obtain ⟨hsa, hmon, hcop⟩ := normFrac_spec R.M a
  obtain ⟨hH, hGl, hbs⟩ := comDen_normFrac_spec R bs
  have hEdef := toPoly_ktE R exp η a bs
  have hW := toPoly_ktW R.M exp η
  set w := ktW P.O exp η
  set A0 := (normFrac P.O a).1
  set Q := (normFrac P.O a).2
  set H := (comDen P.O (bs.map (normFrac P.O))).1
  set Gs := (comDen P.O (bs.map (normFrac P.O))).2
  set E := (ktData P exp η a bs).2.2.2.2
  have hQ := hmon.ne_zero
  have hE : tp E ≠ 0 := by
    rw [hEdef]
    refine mul_ne_zero (mul_ne_zero hH (pow_ne_zero _ hQ)) ?_
    split_ifs <;> first | exact pow_ne_zero _ X_ne_zero | exact one_ne_zero
  set pk := ktPoly P.O w A0 Q H E Gs
  have htpA : tp pk.1 = tp Q * tp H * tp E := by simp [pk, ktPoly]
  have htpB : tp pk.2.1 = tp A0 * tp H * tp E - tp Q * tp H * implicitDeriv (tp w) (tp E) := by
    simp [pk, ktPoly, GPoly.toPoly_derivT]
  have hA : GPoly.trim P.O pk.1 = pk.1 := GPoly.trim_trim (O := P.O) _
  have hB : GPoly.trim P.O pk.2.1 = pk.2.1 := GPoly.trim_trim (O := P.O) _
  have hA0 : tp pk.1 ≠ 0 := by rw [htpA]; exact mul_ne_zero (mul_ne_zero hQ hH) hE
  have hGhat : ∀ c, gSum R pk.2.2 c = tp Q * tp E ^ 2 * gSum R Gs c := fun c ↦ by
    simp only [pk, ktPoly]
    rw [gSum_map_mul, GPoly.toPoly_mul, toPoly_gpow]
  have hGlen : pk.2.2.length = bs.length := by simp [pk, ktPoly, hGl]
  set n := ktDeg P exp η pk.1 pk.2.1 pk.2.2
  set st := polyPrde P (ktW0 P.O exp η) (ktW1 P.O exp η) pk.1 pk.2.1 pk.2.2 n
  set L := ktLen bs.length st
  have hpr : prdeKt P exp η a bs = ((List.range L).map fun q ↦
      (st.qs.map fun ρ ↦ ρ.getD q P.O.zero, E), ktRows P.O bs.length st.rows) := rfl
  have hqsL : ∀ ρ ∈ st.qs, ρ.length ≤ L := fun ρ hρ ↦
    le_foldr_max' _ _ _ (List.mem_map_of_mem (List.mem_append_left _ hρ))
  have hrowsL : ∀ ρ ∈ st.rows, ρ.length ≤ L := fun ρ hρ ↦
    le_foldr_max' _ _ _ (List.mem_map_of_mem (List.mem_append_right _ hρ))
  have hkL : bs.length ≤ L := le_foldr_max_init _ _
  have hsem_hs : ((List.range L).map fun q ↦ (st.qs.map fun ρ ↦ ρ.getD q P.O.zero, E)).map
      (GFrac.sem R.M) = ((List.range L).map fun q ↦ tp (st.qs.map fun ρ ↦ ρ.getD q P.O.zero)).map
      fun V ↦ φ V / φ (tp E) := by
    rw [List.map_map, List.map_map]
    exact List.map_congr_left fun q _ ↦ rfl
  have hy : ∀ (ds : List (RatFunc K)) (δ : ℕ → K), (∀ q < L, ds.getD q 0 = ι (δ q)) →
      combo ds (((List.range L).map fun q ↦ tp (st.qs.map fun ρ ↦ ρ.getD q P.O.zero)).map
        fun V ↦ φ V / φ (tp E)) = φ (polyOf R.M st.qs δ) / φ (tp E) := by
    intro ds δ hδ
    rw [combo_frac _ _ _ δ (by simpa using hδ), polyOf_eq_sum R.M st.qs δ L hqsL, List.length_map,
      List.length_range]
    refine congrArg (fun V ↦ φ V / φ (tp E)) (Finset.sum_congr rfl fun q hq ↦ ?_)
    rw [List.getD_eq_getElem _ _ (by simpa using hq), List.getElem_map, List.getElem_range]
  have hkt : ∀ (V : K[X]) (c : ℕ → K),
      (φ V / φ (tp E))′ + φ (tp A0) / φ (tp Q) * (φ V / φ (tp E)) = φ (gSum R Gs c) / φ (tp H) ↔
        tp pk.1 * implicitDeriv (tp w) V + tp pk.2.1 * V = gSum R pk.2.2 c := by
    intro V c
    rw [kt_eq_iff (tp w) _ _ _ _ _ _ hQ hH hE, htpA, htpB, hGhat]
  intro y cs hlen hcs
  have hk : cs.length = bs.length := by rw [hlen, List.length_map]
  obtain ⟨κ, hκd, hκ⟩ := const_preimage_list (tp w) hconst cs hcs
  have hcomb : combo cs (bs.map (GFrac.sem R.M)) = φ (gSum R Gs κ) / φ (tp H) := by
    rw [hbs, show (Gs.map fun G ↦ φ (tp G) / φ (tp H)) = (Gs.map tp).map fun V ↦ φ V / φ (tp H)
      by rw [List.map_map]; rfl, combo_frac _ _ _ κ (fun i _ ↦ hκ i), List.length_map]
    exact congrArg (fun V ↦ φ V / φ (tp H)) (Finset.sum_congr rfl fun i _ ↦ by rw [getD_map_toPoly])
  have hsa' : GFrac.sem R.M a = φ (tp A0) / φ (tp Q) := hsa.symm
  rw [hpr]
  dsimp only
  rw [hsem_hs, hsa', hcomb]
  constructor
  · intro h
    obtain ⟨V, rfl⟩ := kt_den R exp η hconst hη a bs (gSum R Gs κ) y h
    have hpoly := (hkt V κ).mp h
    have hdeg : V.natDegree ≤ n := ktDeg_spec R exp η hconst hη pk.1 pk.2.1 pk.2.2 hA hB hA0 V _
      (gSum_coeff_eq_zero R pk.2.2 κ) hpoly
    set cl := (List.range bs.length).map κ
    have hcl : ∀ c ∈ cl, c′ = 0 := fun c hc ↦ by
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hc; exact hκd i
    have hcli : ∀ i < bs.length, cl.getD i 0 = κ i := fun i hi ↦ by
      rw [List.getD_eq_getElem _ _ (by simpa [cl] using hi)]; simp [cl]
    have heq : tp pk.1 * implicitDeriv (C (R.M.sem (ktW0 P.O exp η)) +
        C (R.M.sem (ktW1 P.O exp η)) * X) V + tp pk.2.1 * V =
        gSum R pk.2.2 fun i ↦ cl.getD i 0 := by
      rw [← hW, gSum_congr (R := R) (Gs := pk.2.2) _ κ (fun i hi ↦ hcli i (hGlen ▸ hi))]; exact hpoly
    obtain ⟨π, hπc, hπi, hπW, hπrows⟩ := polyPrde_complete (w0 := ktW0 P.O exp η)
      (w1 := ktW1 P.O exp η) (n := n) hA hB hA0 V hdeg cl hcl heq
    set δ : ℕ → K := fun q ↦ if q < L then π q else 0
    set ds := (List.range L).map fun q ↦ ι (π q)
    have hδ : ∀ q, ds.getD q 0 = ι (δ q) := fun q ↦ by
      by_cases hq : q < L
      · rw [List.getD_eq_getElem _ _ (by simpa [ds] using hq)]; simp [ds, δ, hq]
      · rw [List.getD_eq_default _ _ (by simpa [ds] using hq)]; simp [δ, hq]
    refine ⟨ds, by simp [ds], fun d hd ↦ ?_, ?_, ?_⟩
    · obtain ⟨q, _, rfl⟩ := List.mem_map.mp hd
      rw [DifferentialAlgebra.deriv_algebraMap, hπc, map_zero]
    · rw [hy ds π fun q hq ↦ by rw [hδ]; simp [δ, hq], hπW]
    · refine (kt_rows_iff R.M bs.length st.rows cs ds hk κ δ hκ hδ).mpr
        ⟨fun i hi ↦ ?_, fun ρ hρ ↦ ?_⟩
      · simp only [δ, show i < L by omega, ite_true]
        rw [hπi i (by rw [hGlen]; exact hi), hcli i hi]
      · rw [← hπrows ρ hρ, ev, ev]
        refine Finset.sum_congr rfl fun p hp ↦ ?_
        have : p < L := (Finset.mem_range.mp hp).trans_le (hrowsL ρ hρ)
        simp [δ, this]
  · rintro ⟨ds, hdl, hdc, rfl, hrows⟩
    obtain ⟨δ, hδd, hδ⟩ := const_preimage_list (tp w) hconst ds hdc
    obtain ⟨h1, h2⟩ := (kt_rows_iff R.M bs.length st.rows cs ds hk κ δ hκ hδ).mp hrows
    rw [hy ds δ fun q _ ↦ hδ q]
    refine (hkt _ κ).mpr ?_
    have hs := polyPrde_sound (R := R) (w0 := ktW0 P.O exp η) (w1 := ktW1 P.O exp η)
      (A := pk.1) (B := pk.2.1) (Gs := pk.2.2) (n := n) δ hδd h2
    rw [hW, hs]
    exact gSum_congr (R := R) (Gs := pk.2.2) _ _ fun i hi ↦ (h1 i (hGlen ▸ hi)).symm

end VerifiedRisch
