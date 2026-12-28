import VerifiedRisch.EllGoodRedC

/-!
# The exact canonical height on `K(X)`, computed

For `y² = x³ + A x + B` over `K(X)`, minimal at every finite place and non-constant at infinity
(`1 ≤ nInf A B`):

* **`not_mem_E0g_of_y_zero`**: no point of order `2` has non-singular reduction at every place. With
  `ExH.dbl_E0g`, a non-zero point of `ExH.E0g` is never `2`-power torsion (`iter_ne_zero_of_E0g`).
  In fact `E0g` is torsion-free, but only this case is needed.
* `sPC`: RTB's weighted height `ExH.sP` on executable points, read off the reduced fraction
  (`sPC_spec`).
* **`canonHC`** finds the least `m ≥ 1` with `m • P ∈ E0g` (by `goodC`, searching at most `M!` steps, with
  `M` the bound of `ExH.exists_exponent`) and returns the rational number `sP(m • P) / m²`.
  **`canonH_eq_canonHC`**: this is exactly the canonical height. Torsion gives `0`.
* `pairC`: the exact Néron–Tate pairing, `(ĥ(P + Q) − ĥ(P) − ĥ(Q)) / 2` (`ntPairing_eq_pairC`).
-/

open Polynomial WeierstrassCurve WeierstrassCurve.Affine

namespace VerifiedRisch.EllHeightC

set_option linter.unusedSectionVars false

open FFHeight ExH EllGoodRed

open scoped Classical

variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

local notation "ι" => algebraMap K[X] (RatFunc K)

section TwoTorsion

variable (A B : K[X])

lemma natDegree_A_le : A.natDegree ≤ 4 * nInf A B := by
  have : (A.natDegree + 3) / 4 ≤ nInf A B := le_max_left _ _
  omega

/-- **No point of order `2` has non-singular reduction everywhere** on a non-constant model. -/
theorem not_mem_E0g_of_y_zero (hn : 1 ≤ nInf A B) {u w : K[X]} (hw : w ≠ 0)
    (hcop : IsCoprime u w) (h : (shortF (ι A) (ι B)).toAffine.Nonsingular (ι u / ι w) 0) :
    (.some (ι u / ι w) 0 h : (shortF (ι A) (ι B)).toAffine.Point) ∉ E0g A B := by
  intro hmem
  rw [mem_E0g_iff] at hmem
  obtain ⟨hfin, hinf⟩ := hmem
  have hc := (finite_good_iff A B hw hcop 0 h).mp hfin
  -- `F = 0`, since `y = 0`.
  have hF : numF A B u w = 0 := by
    have h' := h
    rw [ns_short] at h'
    have e := f_eq A B u w hw
    rw [← h'.1] at e
    have hw3 : (ι w) ^ 3 ≠ 0 := pow_ne_zero _ (ι_ne' hw)
    have : ι (numF A B u w) = 0 := by
      rw [eq_div_iff hw3] at e
      rw [← e]; ring
    exact (map_eq_zero_iff _ hinj).mp this
  rw [hF] at hc
  have hF' : IsUnit (numF' A u w) := isCoprime_zero_left.mp hc
  have hdF' : (numF' A u w).natDegree = 0 := natDegree_eq_zero_of_isUnit hF'
  -- `w` is a unit: `w ∣ u³` and `u, w` coprime.
  have hwu : IsUnit w := by
    have e : u ^ 3 = - (w * (A * u * w + B * w ^ 2)) := by
      have := hF; simp only [numF] at this; linear_combination this
    have hd : w ∣ u ^ 3 := by rw [e]; exact (dvd_neg).mpr (dvd_mul_right _ _)
    exact (hcop.pow_left (m := 3)).symm.isUnit_of_dvd' (dvd_refl _) hd
  have hdw : w.natDegree = 0 := natDegree_eq_zero_of_isUnit hwu
  -- `deg u ≤ 2 n`, since `3u² + A w²` is constant.
  have hdA := natDegree_A_le A B
  have hdu : u.natDegree ≤ 2 * nInf A B := by
    by_contra hlt
    push Not at hlt
    have h3 : (3 * u ^ 2 : K[X]).natDegree = 2 * u.natDegree := by
      rw [show (3 : K[X]) = C 3 from (map_ofNat C 3).symm, natDegree_C_mul (by norm_num),
        natDegree_pow]
    have hlo : (A * w ^ 2).natDegree < (3 * u ^ 2 : K[X]).natDegree := by
      rw [h3]
      calc (A * w ^ 2).natDegree ≤ A.natDegree + (w ^ 2).natDegree := natDegree_mul_le
        _ ≤ A.natDegree + 2 * w.natDegree := by gcongr; exact natDegree_pow_le
        _ < 2 * u.natDegree := by omega
    have : (numF' A u w).natDegree = 2 * u.natDegree := by
      simp only [numF']; rw [natDegree_add_eq_left_of_natDegree_lt hlo, h3]
    omega
  -- Then the point is singular at infinity.
  apply hinf
  have hs := sing_inf_iff A B (nInf A B) hw (uInf (nInf A B) ^ 3 * 0)
    (ns_scale (ι A) (ι B) (uInf (nInf A B)) _ 0 (uInf_ne _) h)
  refine (hs.mpr ⟨Or.inr (by omega), Or.inl hF, Or.inr (by rw [hdF', hdw]; omega)⟩)

/-- On a non-constant model, doubling a non-zero point of `E0g` never gives `0`. -/
theorem dbl_ne_zero_of_E0g (hn : 1 ≤ nInf A B) {Q : (shortF (ι A) (ι B)).toAffine.Point}
    (hQ : Q ∈ E0g A B) (hQ0 : Q ≠ 0) : MWPair.dbl Q ≠ 0 := by
  rcases Q with _ | ⟨x, y, h⟩
  · exact absurd rfl hQ0
  by_cases hy : y = 0
  · exfalso
    subst hy
    obtain ⟨u, w, hw, hcop, rfl⟩ : ∃ u w : K[X], w ≠ 0 ∧ IsCoprime u w ∧ x = ι u / ι w :=
      ⟨x.num, x.denom, x.denom_ne_zero, x.isCoprime_num_denom, (RatFunc.num_div_denom x).symm⟩
    exact not_mem_E0g_of_y_zero A B hn hw hcop h hQ
  · obtain ⟨hfin, hinf⟩ := (mem_E0g_iff A B _).mp hQ
    obtain ⟨x2, y2, h2, hadd, -⟩ := sH_double A B h hy hfin hinf
    unfold MWPair.dbl
    rw [hadd]
    exact Point.some_ne_zero h2

/-- **A non-zero point of `E0g` is not `2`-power torsion** (non-constant model). -/
theorem iter_ne_zero_of_E0g (hn : 1 ≤ nInf A B) {Q : (shortF (ι A) (ι B)).toAffine.Point}
    (hQ : Q ∈ E0g A B) (hQ0 : Q ≠ 0) (j : ℕ) : MWPair.dbl^[j] Q ≠ 0 := by
  induction j generalizing Q with
  | zero => exact hQ0
  | succ j ih =>
    rw [Function.iterate_succ_apply]
    exact ih (show Q + Q ∈ E0g A B from (E0g A B).add_mem hQ hQ)
      (dbl_ne_zero_of_E0g A B hn hQ hQ0)

end TwoTorsion

/-! ### The executable height -/

/-- RTB's weighted height `sP`, on executable points. -/
def sPC (n : ℕ) : PtC K → ℕ
  | none => 0
  | some (fx, _) => max (cdeg (reduce fx.1 fx.2).1) (cdeg (reduce fx.1 fx.2).2 + 2 * n)

lemma sPC_spec (A B : K[X]) (n : ℕ) (o : PtC K) (P : (shortW A B).toAffine.Point)
    (hR : FFHeight.Rel A B o P) :
    sPC n o = sP A B n (show (shortF (ι A) (ι B)).toAffine.Point from P) := by
  rcases o with _ | ⟨fx, fy⟩ <;> rcases P with _ | ⟨x, y, h⟩ <;> simp only [FFHeight.Rel] at hR
  · rfl
  obtain ⟨ox, -, vx, -⟩ := hR
  subst vx
  show _ = sH n (Fr.val fx)
  rw [Fr.val, ← reduce_div _ _ ox,
    sH_div_coprime _ _ _ (reduce_ne_zero _ _ ox) (reduce_coprime _ _ ox), sPC, cdeg_spec, cdeg_spec]

/-! ### The exponent, explicitly -/

/-- The bound `M` of `ExH.exists_exponent`: `M! • P` has non-singular reduction everywhere. -/
noncomputable def expM (A B : K[X]) : ℕ :=
  2 * ((4 * A ^ 3 + 27 * B ^ 2).natDegree + 12 * nInf A B) + 14

/-- **`ExH.exists_exponent` with its exponent named**: `M! • P ∈ E0g` (same proof). -/
theorem fact_nsmul_mem_E0g {A B : K[X]} (hΔ : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0)
    (hmin : ∀ p : K[X], Irreducible p → ¬(p ^ 4 ∣ A ∧ p ^ 6 ∣ B))
    (P : (shortF (ι A) (ι B)).toAffine.Point) : (expM A B).factorial • P ∈ E0g A B := by
  obtain ⟨M, hM⟩ : ∃ M, M = expM A B := ⟨_, rfl⟩
  rw [← hM]
  have step : ∀ (G : Type _) [AddCommGroup G] (H : AddSubgroup G) (Q : G),
      (∃ m : ℕ, 0 < m ∧ m ≤ M ∧ m • Q ∈ H) → M.factorial • Q ∈ H := by
    rintro G _ H Q ⟨m, h1, h2, h3⟩
    obtain ⟨c, hc⟩ := Nat.dvd_factorial h1 h2
    rw [hc, mul_nsmul]
    exact H.nsmul_mem h3 c
  have hΔ' : 4 * (ι A) ^ 3 + 27 * (ι B) ^ 2 ≠ 0 := by rw [ιΔ]; exact Fr.ι_ne hΔ
  refine AddSubgroup.mem_inf.mpr ⟨?_, ?_⟩
  · rw [AddSubgroup.mem_iInf]
    rintro ⟨p, hp⟩
    apply step
    obtain ⟨m, h1, h2, h3⟩ := local_index (V := Vp p hp) (dv_vp_int hp A) (dv_vp_int hp B) hΔ'
      (fun h ↦ hmin p hp ⟨(dv_vp_poly hp A 4).mp (by simpa using h.1),
        (dv_vp_poly hp B 6).mp (by simpa using h.2)⟩) P
    refine ⟨m, h1, ?_, h3⟩
    have hv : (Vp p hp).v (4 * (ι A) ^ 3 + 27 * (ι B) ^ 2) ≤
        (4 * A ^ 3 + 27 * B ^ 2).natDegree := by
      rw [ιΔ]; exact vp_le_natDegree hp hΔ
    rw [hM, expM]
    omega
  · rw [E0inf, AddSubgroup.mem_comap, map_nsmul]
    apply step
    have e12 : 4 * (uInf (nInf A B) ^ 4 * ι A) ^ 3 + 27 * (uInf (nInf A B) ^ 6 * ι B) ^ 2 =
        uInf (nInf A B) ^ 12 * ι (4 * A ^ 3 + 27 * B ^ 2) := by
      rw [← ιΔ]; ring
    have hEx := ex_inf (K := K) (n := nInf A B) (k := 12) hΔ
    obtain ⟨m, h1, h2, h3⟩ := local_index (V := Vinf) (haInf A B) (hbInf A B)
      (by rw [e12]; exact hEx.ne) (min_inf hΔ)
      (scaleHom (ι A) (ι B) (uInf (nInf A B)) (uInf_ne _) P)
    refine ⟨m, h1, ?_, h3⟩
    rw [e12, hEx.2] at h2
    push_cast at h2
    rw [hM, expM]
    omega

/-- The discriminant `4A³ + 27B²`, executable. -/
def discC (Ac Bc : CPoly K) : CPoly K :=
  CPoly.add (CPoly.smul 4 (CPoly.mul Ac (CPoly.mul Ac Ac))) (CPoly.smul 27 (CPoly.mul Bc Bc))

/-- `nInf`, executable. -/
def nInfC (Ac Bc : CPoly K) : ℕ := max ((cdeg Ac + 3) / 4) ((cdeg Bc + 5) / 6)

/-- `expM`, executable. -/
def expMC (Ac Bc : CPoly K) : ℕ := 2 * (cdeg (discC Ac Bc) + 12 * nInfC Ac Bc) + 14

lemma nInfC_spec {Ac Bc : CPoly K} {A B : K[X]} (hA : CPoly.toPoly Ac = A)
    (hB : CPoly.toPoly Bc = B) : nInfC Ac Bc = nInf A B := by
  rw [nInfC, nInf, cdeg_spec, cdeg_spec, hA, hB]

lemma expMC_spec {Ac Bc : CPoly K} {A B : K[X]} (hA : CPoly.toPoly Ac = A)
    (hB : CPoly.toPoly Bc = B) : expMC Ac Bc = expM A B := by
  have hd : CPoly.toPoly (discC Ac Bc) = 4 * A ^ 3 + 27 * B ^ 2 := by
    simp only [discC, CPoly.toPoly_add, CPoly.toPoly_smul, CPoly.toPoly_mul, hA, hB]
    rw [show (C (4 : K)) = 4 from map_ofNat C 4, show (C (27 : K)) = 27 from map_ofNat C 27]
    ring
  rw [expMC, expM, cdeg_spec, hd, nInfC_spec hA hB]

/-! ### The search for a good multiple -/

/-- Reduce both coordinates of an executable point to lowest terms. -/
def normPtC : PtC K → PtC K
  | none => none
  | some (fx, fy) => some (Fr.norm fx, Fr.norm fy)

lemma rel_normPtC {A B : K[X]} {o : PtC K} {P : (shortW A B).toAffine.Point}
    (h : FFHeight.Rel A B o P) : FFHeight.Rel A B (normPtC o) P := by
  rcases o with _ | ⟨fx, fy⟩ <;> rcases P with _ | ⟨x, y, hP⟩ <;> simp only [FFHeight.Rel] at h
  · exact trivial
  obtain ⟨ox, oy, vx, vy⟩ := h
  exact ⟨Fr.ok_norm ox, Fr.ok_norm oy, by rw [Fr.val_norm ox, vx], by rw [Fr.val_norm oy, vy]⟩

/-- From `q = m • P`, step through `m, m + 1, …` until the multiple is good (at most `F` steps). -/
def searchM (Ac Bc : CPoly K) (n : ℕ) (o : PtC K) : ℕ → ℕ → PtC K → ℕ × PtC K
  | 0, m, q => (m, q)
  | F + 1, m, q => if goodC Ac Bc n q then (m, q) else searchM Ac Bc n o F (m + 1) (normPtC (addC Ac o q))

theorem searchM_spec (A B : K[X]) (Ac Bc : CPoly K) (hA : CPoly.toPoly Ac = A)
    (hB : CPoly.toPoly Bc = B) (o : PtC K) (P : (shortW A B).toAffine.Point)
    (hR : FFHeight.Rel A B o P) :
    ∀ (F m : ℕ) (q : PtC K), 0 < m → FFHeight.Rel A B q (m • P) →
      0 < (searchM Ac Bc (nInf A B) o F m q).1 ∧
      FFHeight.Rel A B (searchM Ac Bc (nInf A B) o F m q).2
        ((searchM Ac Bc (nInf A B) o F m q).1 • P) ∧
      ((∃ j ≤ F, (show (shortF (ι A) (ι B)).toAffine.Point from (m + j) • P) ∈ E0g A B) →
        goodC Ac Bc (nInf A B) (searchM Ac Bc (nInf A B) o F m q).2 = true)
  | 0, m, q, hm, hq => by
    refine ⟨hm, hq, fun ⟨j, hj, hE⟩ ↦ ?_⟩
    obtain rfl : j = 0 := by omega
    exact (goodC_spec Ac Bc A B hA hB q _ hq).mpr hE
  | F + 1, m, q, hm, hq => by
    unfold searchM
    split_ifs with hg
    · exact ⟨hm, hq, fun _ ↦ hg⟩
    · have hq' : FFHeight.Rel A B (normPtC (addC Ac o q)) ((m + 1) • P) := by
        rw [succ_nsmul']; exact rel_normPtC (addC_spec Ac A B hA _ _ _ _ hR hq)
      obtain ⟨h1, h2, h3⟩ :=
        searchM_spec A B Ac Bc hA hB o P hR F (m + 1) (normPtC (addC Ac o q)) (by omega) hq'
      refine ⟨h1, h2, fun ⟨j, hj, hE⟩ ↦ h3 ?_⟩
      rcases j with _ | j
      · exact absurd ((goodC_spec Ac Bc A B hA hB q _ hq).mpr hE) hg
      · exact ⟨j, by omega, by rw [show m + 1 + j = m + (j + 1) by omega]; exact hE⟩

/-! ### The executable height -/

/-- **The exact canonical height**, as a rational number: `sP(m • P) / m²` for the least good `m`. -/
def canonHC (Ac Bc : CPoly K) (o : PtC K) : ℚ :=
  let r := searchM Ac Bc (nInfC Ac Bc) o (expMC Ac Bc).factorial 1 o
  (sPC (nInfC Ac Bc) r.2 : ℚ) / (r.1 : ℚ) ^ 2

lemma canonH_zero (A B : K[X]) (hΔ : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0) : canonH A B 0 = 0 := by
  have e := canonH_zsmul A B hΔ 0 2
  rw [show ((2 : ℤ) • (0 : (shortW A B).toAffine.Point)) = 0 from zsmul_zero 2] at e
  push_cast at e
  linarith

set_option linter.constructorNameAsVariable false in
/-- **`canonHC` is the canonical height**, on a model minimal at every finite place and
non-constant at infinity. It is `0` exactly on torsion. -/
theorem canonH_eq_canonHC (A B : K[X]) (hΔ : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0)
    (hmin : ∀ p : K[X], Irreducible p → ¬(p ^ 4 ∣ A ∧ p ^ 6 ∣ B)) (hn : 1 ≤ nInf A B)
    (Ac Bc : CPoly K) (hA : CPoly.toPoly Ac = A) (hB : CPoly.toPoly Bc = B) (o : PtC K)
    (P : (shortW A B).toAffine.Point) (hR : FFHeight.Rel A B o P) :
    canonH A B P = (canonHC Ac Bc o : ℝ) := by
  unfold canonHC
  rw [nInfC_spec hA hB, expMC_spec hA hB]
  obtain ⟨hm0, hRm, hgood⟩ := searchM_spec A B Ac Bc hA hB o P hR (expM A B).factorial 1 o
    one_pos (by rw [one_nsmul]; exact hR)
  generalize searchM Ac Bc (nInf A B) o (expM A B).factorial 1 o = r at hm0 hRm hgood ⊢
  have hg := hgood ⟨(expM A B).factorial - 1, le_refl _ |>.trans' (Nat.sub_le _ _), by
    rw [Nat.add_sub_cancel' (Nat.factorial_pos _)]
    exact fact_nsmul_mem_E0g hΔ hmin _⟩
  have hE := (goodC_spec Ac Bc A B hA hB _ _ hRm).mp hg
  have hs := sPC_spec A B (nInf A B) _ _ hRm
  dsimp only
  push_cast
  rw [hs]
  by_cases h0 : r.1 • P = 0
  · have e := canonH_zsmul A B hΔ P (r.1 : ℤ)
    rw [natCast_zsmul, h0, canonH_zero A B hΔ] at e
    have hm2 : ((r.1 : ℤ) : ℝ) ^ 2 ≠ 0 := by positivity
    have hP : canonH A B P = 0 := by
      rcases mul_eq_zero.mp e.symm with h | h
      · exact absurd h hm2
      · exact h
    rw [hP]
    simp only [h0]
    show (0 : ℝ) = ((sP A B (nInf A B) 0 : ℕ) : ℝ) / _
    simp [sP]
  · exact EllRelKernel.canonH_eq_sP_div A B hΔ P _ hm0 hE (iter_ne_zero_of_E0g A B hn hE h0)

/-! ### The exact pairing -/

/-- **The exact Néron–Tate pairing**, as a rational number. -/
def pairC (Ac Bc : CPoly K) (o1 o2 : PtC K) : ℚ :=
  (canonHC Ac Bc (addC Ac o1 o2) - canonHC Ac Bc o1 - canonHC Ac Bc o2) / 2

theorem ntPairing_eq_pairC (A B : K[X]) (hΔ : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0)
    (hmin : ∀ p : K[X], Irreducible p → ¬(p ^ 4 ∣ A ∧ p ^ 6 ∣ B)) (hn : 1 ≤ nInf A B)
    (Ac Bc : CPoly K) (hA : CPoly.toPoly Ac = A) (hB : CPoly.toPoly Bc = B) (o1 o2 : PtC K)
    (P Q : (shortW A B).toAffine.Point) (hP : FFHeight.Rel A B o1 P)
    (hQ : FFHeight.Rel A B o2 Q) :
    ntPairing A B hΔ P Q = (pairC Ac Bc o1 o2 : ℝ) := by
  have hPQ := addC_spec Ac A B hA _ _ _ _ hP hQ
  have e : ntPairing A B hΔ P Q = (canonH A B (P + Q) - canonH A B P - canonH A B Q) / 2 := rfl
  rw [e, canonH_eq_canonHC A B hΔ hmin hn Ac Bc hA hB _ _ hPQ,
    canonH_eq_canonHC A B hΔ hmin hn Ac Bc hA hB _ _ hP,
    canonH_eq_canonHC A B hΔ hmin hn Ac Bc hA hB _ _ hQ, pairC]
  push_cast; ring

/-! ### Relations among points: the exact rational Gram matrix -/

/-- A model that is not constant up to scaling is non-constant at infinity. -/
lemma one_le_nInf (A B : K[X]) (hcs : ¬ConstScale A B) : 1 ≤ nInf A B := by
  by_contra h
  have h0 : nInf A B = 0 := by omega
  have hA : A.natDegree = 0 := by
    have : (A.natDegree + 3) / 4 ≤ 0 := h0 ▸ le_max_left _ _
    omega
  have hB : B.natDegree = 0 := by
    have : (B.natDegree + 5) / 6 ≤ 0 := h0 ▸ le_max_right _ _
    omega
  apply hcs
  refine ⟨1, A.coeff 0, B.coeff 0, one_ne_zero, ?_, ?_⟩
  · rw [one_pow, one_mul, IsScalarTower.algebraMap_apply K K[X] (RatFunc K), Polynomial.algebraMap_eq,
      ← eq_C_of_natDegree_eq_zero hA]
  · rw [one_pow, one_mul, IsScalarTower.algebraMap_apply K K[X] (RatFunc K), Polynomial.algebraMap_eq,
      ← eq_C_of_natDegree_eq_zero hB]

/-- The exact Gram matrix of executable points. -/
def gramC (Ac Bc : CPoly K) {r : ℕ} (o : Fin r → PtC K) : Matrix (Fin r) (Fin r) ℚ :=
  fun i j ↦ pairC Ac Bc (o i) (o j)

/-- **Relations among points, decided by exact rational linear algebra.** On a model minimal at
every finite place and not constant up to scaling, an integer combination `∑ mᵢ Pᵢ` is torsion iff
`m` is in the kernel of the exact rational Gram matrix. -/
theorem torsion_comb_iff_gramC (A B : K[X]) (hΔ : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0)
    (hmin : ∀ p : K[X], Irreducible p → ¬(p ^ 4 ∣ A ∧ p ^ 6 ∣ B))
    (hcs : ¬ConstScale A B) (Ac Bc : CPoly K) (hA : CPoly.toPoly Ac = A)
    (hB : CPoly.toPoly Bc = B) {r : ℕ} (o : Fin r → PtC K) (P : Fin r → (shortW A B).toAffine.Point)
    (hR : ∀ i, FFHeight.Rel A B (o i) (P i)) (m : Fin r → ℤ) :
    (∃ k : ℕ, 0 < k ∧ k • GramKernel.comb P m = 0) ↔
      (gramC Ac Bc o).mulVec (fun j ↦ (m j : ℚ)) = 0 := by
  rw [EllRelKernel.torsion_comb_iff_gram A B hΔ hcs P m]
  have hn := one_le_nInf A B hcs
  have hg : GramKernel.gram (ntPairing A B hΔ) P =
      (gramC Ac Bc o).map (fun q : ℚ ↦ (q : ℝ)) := by
    ext i j
    simp only [GramKernel.gram, Matrix.map_apply, gramC]
    exact ntPairing_eq_pairC A B hΔ hmin hn Ac Bc hA hB _ _ _ _ (hR i) (hR j)
  rw [hg]
  have key : ∀ i, ((gramC Ac Bc o).map (fun q : ℚ ↦ (q : ℝ))).mulVec
      (fun j ↦ ((m j : ℤ) : ℝ)) i =
      (((gramC Ac Bc o).mulVec (fun j ↦ (m j : ℚ)) i : ℚ) : ℝ) := by
    intro i
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply]
    push_cast; rfl
  simp only [funext_iff, Pi.zero_apply, key, Rat.cast_eq_zero]

end VerifiedRisch.EllHeightC
