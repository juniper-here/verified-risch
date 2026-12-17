import RischTragerBronstein.Torsion.CertExistPt
import VerifiedRisch.R2AbhOrbit

/-!
# Branches at a point become power series after `x ↦ a + T^lcm(1..n)`

`exists_roots_lcm`: for a monic `G` of degree `n` over `K[x][Y]` (`K` algebraically closed of
characteristic `0`), `G(a + T^E, Y)`, `E = lcm(1, …, n)`, splits into linear factors over `K⟦T⟧`.
RTB's `exists_roots` gives some `N` doing this; the orbit lemma (`root_support_dvd`) shows that
the roots at `T^{N E}` are series in `T^N`, i.e. that `E` already works.
-/

open Polynomial HahnSeries

namespace Puis

open Curves VerifiedRisch.R2

section Aux

variable {K : Type*} [Field K]

lemma ex_injective {m : ℕ} (hm : m ≠ 0) : Function.Injective (Puiseux.ex (K := K) m) := by
  intro f g h
  ext j
  have := congrArg (fun x : PowerSeries K ↦ PowerSeries.coeff (m * j) x) h
  simpa only [Puiseux.ex_apply hm, PowerSeries.coeff_expand_mul] using this

lemma ex_psSubR {E m : ℕ} (hE : E ≠ 0) (hm : m ≠ 0) (a : K) (q : K[X]) :
    Puiseux.ex E (psSubR m a q) = psSubR (m * E) a q := by
  have h1 := ex_comp_psSubR m hm a
  have h2 := ex_comp_psSubR (m * E) (mul_ne_zero hm hE) a
  rw [← h2, ← h1, RingHom.comp_apply, RingHom.comp_apply, Puiseux.ex_ex hE hm,
    mul_comm E m]

lemma coeff_psSubR_of_not_dvd {e : ℕ} (he : e ≠ 0) (a : K) (q : K[X]) {j : ℕ} (hj : ¬ e ∣ j) :
    PowerSeries.coeff j (psSubR e a q) = 0 := by
  rw [← ex_comp_psSubR e he a, RingHom.comp_apply, Puiseux.ex_apply he]
  exact PowerSeries.coeff_expand_of_not_dvd _ _ _ hj

lemma ofPS_coeff_neg (x : PowerSeries K) {k : ℤ} (hk : k < 0) :
    (ofPowerSeries ℤ K x).coeff k = 0 := by
  rw [ofPowerSeries_apply]
  refine embDomain_of_notMem_range ?_
  rintro ⟨j, rfl⟩
  exact absurd hk (by simp)

lemma ofPS_support_dvd {e : ℕ} (x : PowerSeries K) (h : ∀ j : ℕ, ¬ e ∣ j → x.coeff j = 0) :
    ∀ k ∈ (ofPowerSeries ℤ K x).support, (e : ℤ) ∣ k := by
  intro k hk
  have hk0 : (ofPowerSeries ℤ K x).coeff k ≠ 0 := (HahnSeries.mem_support _ _).1 hk
  by_cases hneg : k < 0
  · exact absurd (ofPS_coeff_neg x hneg) hk0
  · obtain ⟨j, rfl⟩ := Int.eq_ofNat_of_zero_le (not_lt.1 hneg)
    rw [ofPowerSeries_apply_coeff] at hk0
    by_contra hd
    exact hk0 (h j fun hj ↦ hd (Int.natCast_dvd_natCast.2 hj))

end Aux

variable {K : Type*} [Field K] [IsAlgClosed K] [CharZero K]

/-- **At a point the branches are power series in `T` for `x ↦ a + T^lcm(1..n)`.** -/
theorem exists_roots_lcm (G : K[X][X]) (hmon : G.Monic) (n : ℕ) (hdeg : G.natDegree = n)
    (a : K) : ∃ l : List (PowerSeries K), l.length = n ∧
      G.map (psSubR (lcmUpTo n) a) = (l.map fun r ↦ X - Polynomial.C r).prod := by
  classical
  obtain ⟨m, hm, l, hl, h⟩ := exists_roots G hmon n hdeg a
  set E := lcmUpTo n with hE
  have hE0 : E ≠ 0 := (lcmUpTo_pos n).ne'
  have hmE : m * E ≠ 0 := mul_ne_zero hm hE0
  -- the roots at `T^(m E)`
  have hbig : G.map (psSubR (m * E) a) =
      ((l.map (Puiseux.ex E)).map fun r ↦ X - Polynomial.C r).prod := by
    have := congrArg (Polynomial.map (Puiseux.ex (K := K) E)) h
    rw [Polynomial.map_map] at this
    have e1 : (Puiseux.ex (K := K) E).comp (psSubR m a) = psSubR (m * E) a :=
      RingHom.ext fun q ↦ ex_psSubR hE0 hm a q
    rw [e1] at this
    rw [this, ← Polynomial.coe_mapRingHom, map_list_prod, List.map_map, List.map_map]
    congr 1
    refine List.map_congr_left fun r _ ↦ ?_
    simp
  -- in Laurent series
  set P : (LaurentSeries K)[X] := (G.map (psSubR (m * E) a)).map (ofPowerSeries ℤ K) with hP
  have hPm : P.Monic := (hmon.map _).map _
  have hPd : P.natDegree = n := by
    rw [hP, (hmon.map _).natDegree_map, hmon.natDegree_map, hdeg]
  have hc : ∀ i, ∀ k ∈ (P.coeff i).support, ((m * lcmUpTo P.natDegree : ℕ) : ℤ) ∣ k := by
    intro i
    rw [hPd, ← hE, hP, Polynomial.coeff_map, Polynomial.coeff_map]
    exact ofPS_support_dvd _ fun j hj ↦ coeff_psSubR_of_not_dvd hmE a _ hj
  have hsupp : ∀ r ∈ l, ∀ j : ℕ, ¬ m ∣ j → (Puiseux.ex E r).coeff j = 0 := by
    intro r hr j hj
    have hroot : P.eval (ofPowerSeries ℤ K (Puiseux.ex E r)) = 0 := by
      rw [hP, Polynomial.eval_map_apply, hbig,
        eval_prod_of_mem (l.map (Puiseux.ex E)) _ (List.mem_map_of_mem hr), map_zero]
    have := root_support_dvd P hPm m (Nat.pos_of_ne_zero hm) hc _ hroot
    by_contra hne
    refine hj (Int.natCast_dvd_natCast.1 (this j ?_))
    rw [HahnSeries.mem_support, ofPowerSeries_apply_coeff]
    exact hne
  set ρ : PowerSeries K → PowerSeries K :=
    fun r ↦ PowerSeries.mk fun j ↦ (Puiseux.ex E r).coeff (m * j) with hρdef
  have hρ : ∀ r ∈ l, Puiseux.ex m (ρ r) = Puiseux.ex E r := by
    intro r hr
    ext j
    rw [Puiseux.ex_apply hm, PowerSeries.coeff_expand]
    split_ifs with hd
    · obtain ⟨q, rfl⟩ := hd
      rw [Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hm)]
      simp [hρdef]
    · exact (hsupp r hr j hd).symm
  refine ⟨l.map ρ, by rw [List.length_map, hl], ?_⟩
  refine Polynomial.map_injective (Puiseux.ex m) (ex_injective hm) ?_
  have e2 : (Puiseux.ex (K := K) m).comp (psSubR E a) = psSubR (m * E) a :=
    RingHom.ext fun q ↦ by rw [RingHom.comp_apply, ex_psSubR hm hE0, mul_comm E m]
  rw [Polynomial.map_map, e2, hbig, ← Polynomial.coe_mapRingHom, map_list_prod, List.map_map,
    List.map_map, List.map_map]
  congr 1
  refine List.map_congr_left fun r hr ↦ ?_
  simp [hρ r hr]

end Puis
