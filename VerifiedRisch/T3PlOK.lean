import VerifiedRisch.T3PlLoc

/-!
# T3b (5): the computed local place data passes

**`Fits.locOf_OK`**: if `Φ` fits the certificate `c`, `ζ` is a primitive `N`-th root of unity and
the precision has the margin `N (2 D + 3 + tx) ≤ prec` (`D = dmax`, the largest order of `∂_Y G`
along the roots), the computed `locOf tx Γf` (test precision `D + 1 + tx`) satisfies RTB's local
conditions `LocPlaces.OK`, for any multiplicities `Γf`.
-/

open Polynomial HahnSeries

namespace Curves

open CPoly Sup LaurentSeries Differential

namespace SplitFibre

variable {F : Type*} [Field F] [DecidableEq F] {Fc : BPoly F} {n : ℕ}
variable {Φ : SplitFibre (C := F) (K := F) (Gid Fc) n} {c : BranchCert F} (hF : Φ.Fits c)
  {ζ : F} (hζ : IsPrimitiveRoot ζ Φ.N) (tx : ℕ) (Γf : ℕ → ℕ)
include hF hζ

local notation "L" => PlComp.locOf Fc n Φ.a c ζ tx Γf
local notation "R" => Φ.repL hζ
local notation "D" => PlComp.dmax Fc n Φ.a c

/-- The margin: at least `2 D + 3 + tx` place-series coefficients are known. -/
lemma Fits.mOf_ge (hM : c.N * (2 * D + 3 + tx) ≤ c.prec) (π : Fin n) :
    2 * D + 3 + tx ≤ PlComp.mOf Fc n Φ.a c ζ π := by
  have hs := Φ.sIdx_pos hζ π
  have hsN : Φ.sIdx hζ π ≤ c.N := by rw [← hF.N]; exact Nat.div_le_self _ _
  have hN : 0 < c.N := hF.N ▸ Φ.hN
  rw [PlComp.mOf, hF.sOf_eq hζ]
  calc 2 * D + 3 + tx ≤ c.prec / c.N := (Nat.le_div_iff_mul_le hN).mpr (by linarith)
    _ ≤ c.prec / Φ.sIdx hζ π := Nat.div_le_div_left hsN hs

/-- The truncated place series has the coefficients of the place series. -/
lemma Fits.yF_getD (π : Fin n) {i : ℕ} (hi : i < PlComp.mOf Fc n Φ.a c ζ π) :
    (PlComp.yF Fc n Φ.a c ζ π).getD i 0 = PowerSeries.coeff i (Φ.placeSer hζ π) := by
  have hs := Φ.sIdx_pos hζ π
  have hlt : Φ.sIdx hζ π * i < c.prec := by
    rw [PlComp.mOf, hF.sOf_eq hζ] at hi
    have h1 : (i + 1) * Φ.sIdx hζ π ≤ c.prec :=
      (Nat.mul_le_mul_right _ hi).trans (Nat.div_mul_le_self _ _)
    rw [Nat.succ_mul, mul_comm] at h1; omega
  rw [PlComp.yF, List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map,
    List.getElem_range, hF.sOf_eq hζ, ← hF.coeff π hlt, placeSer, PowerSeries.coeff_mk]

lemma Fits.placeSer_dvd (π : Fin n) :
    (PowerSeries.X : PowerSeries F) ^ PlComp.mOf Fc n Φ.a c ζ π ∣
      Φ.placeSer hζ π - thetaT (RingHom.id F) (toPoly (PlComp.yF Fc n Φ.a c ζ π)) := by
  refine PowerSeries.X_pow_dvd_iff.mpr fun i hi ↦ ?_
  rw [map_sub, coeff_thetaT, hF.yF_getD hζ π hi, RingHom.id_apply, sub_self]

omit [DecidableEq F] hF in
/-- A root is a conjugate of the place series of its representative. -/
lemma y_eq_conjPS_of_iter {i : ℕ} {k : Fin n} (h : (Φ.conjPerm hζ)^[i] (Φ.rep hζ k) = k) :
    Φ.y k = conjPS (ζ ^ i) (Φ.sIdx hζ (Φ.rep hζ k)) (Φ.placeSer hζ (Φ.rep hζ k)) := by
  apply HahnSeries.ofPowerSeries_injective (Γ := ℤ)
  have e := Φ.conjPerm_iterate hζ i (Φ.rep hζ k)
  rw [h] at e
  rw [e, Φ.ofPS_y_eq_lsub hζ, ofPS_conjPS _ (pow_ne_zero _ (Φ.ζ_ne_zero hζ)) _ (Φ.sIdx_pos hζ _)]

/-- The approximations of the roots reproduce the roots up to `D`. -/
lemma Fits.approx_getD (hM : c.N * (2 * D + 3 + tx) ≤ c.prec) (k : ℕ) (hk : k < n) {i : ℕ}
    (hi : i ≤ D + tx) :
    (conjC ((L).ζ k) ((L).s k) ((L).y ((L).idx k))).getD i 0 =
      PowerSeries.coeff i (Φ.y ⟨k, hk⟩) := by
  set kk : Fin n := ⟨k, hk⟩
  have hs := Φ.sIdx_pos hζ (Φ.rep hζ kk)
  have hlt := Φ.idxOf_lt hζ kk
  rw [loc_ζ hF hζ tx Γf k hk, loc_s hF hζ tx Γf k hk, loc_idx hF hζ tx Γf k hk,
    loc_y hF hζ tx Γf _ hlt,
    Φ.getElem_idxOf hζ, getD_conjC _ hs, y_eq_conjPS_of_iter hζ (hF.cexp_spec hζ kk).2,
    coeff_conjPS]
  split_ifs with hd
  · rw [hF.yF_getD hζ _ (by
      have := hF.mOf_ge hζ tx hM (Φ.rep hζ kk)
      have := Nat.div_le_self i (Φ.sIdx hζ (Φ.rep hζ kk)); omega)]
  · rfl

/-- **The computed local place data passes the local conditions.** -/
theorem Fits.locOf_OK (hM : c.N * (2 * D + 3 + tx) ≤ c.prec) : (L).OK Fc n := by
  classical
  have hNc : Φ.N = c.N := hF.N
  have hrepR : ∀ t (ht : t < (R).length), Φ.rep hζ (R)[t] = (R)[t] := fun t ht ↦
    (Φ.mem_repL hζ _).mp (List.getElem_mem ht)
  have hΓsum : (L).Γ.sum = ∑ π ∈ Finset.univ.filter (fun π ↦ Φ.rep hζ π = π), Γf π := by
    simp only [PlComp.locOf, hF.reps_eq hζ, List.map_map]
    exact sum_sort_map _ _
  constructor
  · -- the root checks of the places
    intro t ht
    rw [loc_pls_length hF hζ] at ht
    rw [loc_e hF hζ tx Γf t ht, loc_pp hF hζ tx Γf t ht, loc_y hF hζ tx Γf t ht]
    refine ⟨Φ.period_pos hζ _, ?_⟩
    have hm := hF.mOf_ge hζ tx hM (R)[t]
    obtain ⟨h0, h1⟩ := dser_coeff (hF.dvd (R)[t]) (hF.rc (R)[t])
    exact rootCheck_place h0 h1 (hF.dAt_le (R)[t]) (by omega) (by omega)
      (hF.placeSer_dvd hζ (R)[t])
  · simp [PlComp.locOf]
  · simp [PlComp.locOf]
  · -- the roots
    intro k hk
    set kk : Fin n := ⟨k, hk⟩
    have hlt := Φ.idxOf_lt hζ kk
    have hm := hF.mOf_ge hζ tx hM (Φ.rep hζ kk)
    have hs := Φ.sIdx_pos hζ (Φ.rep hζ kk)
    rw [loc_idx hF hζ tx Γf k hk, loc_s hF hζ tx Γf k hk, loc_ζ hF hζ tx Γf k hk,
      loc_e hF hζ tx Γf _ hlt, loc_pp hF hζ tx Γf _ hlt, loc_pls_length hF hζ, Φ.getElem_idxOf hζ]
    refine ⟨hlt, hs, ?_, ?_, ?_⟩
    · show c.N = _
      rw [Φ.sIdx_mul hζ, hNc]
    · show (ζ ^ _) ^ c.N = 1
      rw [← pow_mul, mul_comm, pow_mul, ← hNc, hζ.pow_eq_one, one_pow]
    · show D + 1 + tx ≤ _
      calc D + 1 + tx ≤ PlComp.mOf Fc n Φ.a c ζ (Φ.rep hζ kk) - D := by omega
        _ ≤ _ := Nat.le_mul_of_pos_left _ hs
  · -- separation below `D + 1`
    intro k hk l hl hkl
    obtain ⟨j, hj, hne⟩ := hF.sep ⟨k, hk⟩ ⟨l, hl⟩ (fun h ↦ hkl (congrArg Fin.val h))
    refine ⟨j, show j < D + 1 + tx by omega, ?_⟩
    rw [hF.approx_getD hζ tx Γf hM k hk (Nat.le_add_right_of_le hj),
      hF.approx_getD hζ tx Γf hM l hl (Nat.le_add_right_of_le hj)]
    exact hne
  · -- the bounds
    intro t ht
    rw [loc_pls_length hF hζ] at ht
    rw [loc_Γ hF hζ tx Γf t ht, loc_e hF hζ tx Γf t ht]
    have h1 : Γf (R)[t] ≤ (L).Γ.sum := by
      simp only [PlComp.locOf, hF.reps_eq hζ, List.map_map]
      exact List.le_sum_of_mem (List.mem_map.mpr ⟨_, List.getElem_mem ht, rfl⟩)
    exact h1.trans (Nat.le_mul_of_pos_right _ (Φ.period_pos hζ _))
  · -- the degree on the fibre
    show _ = c.N * (L).Γ.sum
    rw [hΓsum, Finset.mul_sum, Finset.sum_range]
    have e1 : ∀ k : Fin n, (L).s k * (L).Γ.getD ((L).idx k) 0 =
        Φ.sIdx hζ (Φ.rep hζ k) * Γf (Φ.rep hζ k) := fun k ↦ by
      rw [loc_s hF hζ tx Γf k k.2, loc_idx hF hζ tx Γf k k.2,
        loc_Γ hF hζ tx Γf _ (Φ.idxOf_lt hζ _), Φ.getElem_idxOf hζ]
    rw [Finset.sum_congr rfl fun k _ ↦ e1 k]
    rw [← Finset.sum_fiberwise_of_maps_to (g := Φ.rep hζ)
      (t := Finset.univ.filter fun π ↦ Φ.rep hζ π = π)
      (fun k _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, Φ.rep_rep hζ k⟩)]
    refine Finset.sum_congr rfl fun π hπ ↦ ?_
    rw [Finset.sum_congr rfl fun k hk ↦ by rw [(Finset.mem_filter.mp hk).2], Finset.sum_const,
      smul_eq_mul, Φ.card_orbit hζ π (Finset.mem_filter.mp hπ).2, ← mul_assoc,
      mul_comm (Φ.period hζ π), Φ.sIdx_mul hζ, hNc]
  · -- `∑ Γ ≤ n cf`
    show (L).Γ.sum ≤ n * (L).Γ.sum
    rcases Nat.eq_zero_or_pos n with hn | hn
    · subst hn; simp [PlComp.locOf, PlComp.reps]
    · exact Nat.le_mul_of_pos_left _ hn
  · -- the ramification indices add up to `n`
    rw [loc_pls_length hF hζ]
    have e1 : ∀ t ∈ Finset.range (R).length,
        (L).e t = ((R).map (Φ.period hζ)).getD t 0 := fun t ht ↦ by
      have ht' := Finset.mem_range.mp ht
      rw [loc_e hF hζ tx Γf t ht', List.getD_eq_getElem _ _ (by simpa using ht'), List.getElem_map]
    rw [Finset.sum_congr rfl e1, ← sum_range_list, ← List.length_map (f := Φ.period hζ),
      map_getD_range, repL, sum_sort_map]
    exact Φ.sum_period_reps hζ
  · -- every place carries a root
    intro t ht
    rw [loc_pls_length hF hζ] at ht
    refine ⟨(R)[t], ((R)[t]).2, ?_⟩
    rw [loc_idx hF hζ tx Γf _ ((R)[t]).2]
    simp only [Fin.eta, hrepR t ht]
    exact (Φ.repL_nodup hζ).idxOf_getElem t ht

end SplitFibre

end Curves
