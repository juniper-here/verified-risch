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
* **`canonHC`** finds the least `m ≥ 1` with `m • P ∈ E0g` (by `goodC`; it exists by
  `ExH.exists_exponent`) and returns the rational number `sP(m • P) / m²`.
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

/-- The least `m ≥ 1` with `m • P` of non-singular reduction everywhere. -/
def mE (Ac Bc : CPoly K) (n : ℕ) (o : PtC K)
    (hex : ∃ m, goodC Ac Bc n (nsmulC Ac (m + 1) o) = true) : ℕ :=
  Nat.find hex + 1

/-- **The exact canonical height**, as a rational number. -/
def canonHC (Ac Bc : CPoly K) (n : ℕ) (o : PtC K)
    (hex : ∃ m, goodC Ac Bc n (nsmulC Ac (m + 1) o) = true) : ℚ :=
  (sPC n (nsmulC Ac (mE Ac Bc n o hex) o) : ℚ) / (mE Ac Bc n o hex : ℚ) ^ 2

/-- The search in `canonHC` ends, on a model minimal at every finite place. -/
theorem exists_good (A B : K[X]) (hΔ : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0)
    (hmin : ∀ p : K[X], Irreducible p → ¬(p ^ 4 ∣ A ∧ p ^ 6 ∣ B)) (Ac Bc : CPoly K)
    (hA : CPoly.toPoly Ac = A) (hB : CPoly.toPoly Bc = B) (o : PtC K)
    (P : (shortW A B).toAffine.Point) (hR : FFHeight.Rel A B o P) :
    ∃ m, goodC Ac Bc (nInf A B) (nsmulC Ac (m + 1) o) = true := by
  obtain ⟨N, hN, hmem⟩ := exists_exponent hΔ hmin
  refine ⟨N - 1, ?_⟩
  rw [Nat.sub_add_cancel hN, goodC_spec Ac Bc A B hA hB _ (N • P) (nsmulC_spec Ac A B hA o P hR N)]
  exact hmem _

lemma canonH_zero (A B : K[X]) (hΔ : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0) : canonH A B 0 = 0 := by
  have e := canonH_zsmul A B hΔ 0 2
  rw [show ((2 : ℤ) • (0 : (shortW A B).toAffine.Point)) = 0 from zsmul_zero 2] at e
  push_cast at e
  linarith

/-- **`canonHC` is the canonical height** (non-constant model; `0` exactly on torsion). -/
theorem canonH_eq_canonHC (A B : K[X]) (hΔ : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0) (hn : 1 ≤ nInf A B)
    (Ac Bc : CPoly K) (hA : CPoly.toPoly Ac = A) (hB : CPoly.toPoly Bc = B) (o : PtC K)
    (P : (shortW A B).toAffine.Point) (hR : FFHeight.Rel A B o P)
    (hex : ∃ m, goodC Ac Bc (nInf A B) (nsmulC Ac (m + 1) o) = true) :
    canonH A B P = (canonHC Ac Bc (nInf A B) o hex : ℝ) := by
  have hm0 : 0 < mE Ac Bc (nInf A B) o hex := Nat.succ_pos _
  have hg : goodC Ac Bc (nInf A B) (nsmulC Ac (mE Ac Bc (nInf A B) o hex) o) = true :=
    Nat.find_spec hex
  have hRm := nsmulC_spec Ac A B hA o P hR (mE Ac Bc (nInf A B) o hex)
  have hE := (goodC_spec Ac Bc A B hA hB _ _ hRm).mp hg
  have hs := sPC_spec A B (nInf A B) _ _ hRm
  unfold canonHC
  push_cast
  rw [hs]
  by_cases h0 : mE Ac Bc (nInf A B) o hex • P = 0
  · have e := canonH_zsmul A B hΔ P (mE Ac Bc (nInf A B) o hex : ℤ)
    rw [natCast_zsmul, h0, canonH_zero A B hΔ] at e
    have hm2 : ((mE Ac Bc (nInf A B) o hex : ℤ) : ℝ) ^ 2 ≠ 0 := by positivity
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
def pairC (Ac Bc : CPoly K) (n : ℕ) (o1 o2 : PtC K)
    (h1 : ∃ m, goodC Ac Bc n (nsmulC Ac (m + 1) o1) = true)
    (h2 : ∃ m, goodC Ac Bc n (nsmulC Ac (m + 1) o2) = true)
    (h12 : ∃ m, goodC Ac Bc n (nsmulC Ac (m + 1) (addC Ac o1 o2)) = true) : ℚ :=
  (canonHC Ac Bc n (addC Ac o1 o2) h12 - canonHC Ac Bc n o1 h1 - canonHC Ac Bc n o2 h2) / 2

theorem ntPairing_eq_pairC (A B : K[X]) (hΔ : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0) (hn : 1 ≤ nInf A B)
    (Ac Bc : CPoly K) (hA : CPoly.toPoly Ac = A) (hB : CPoly.toPoly Bc = B) (o1 o2 : PtC K)
    (P Q : (shortW A B).toAffine.Point) (hP : FFHeight.Rel A B o1 P) (hQ : FFHeight.Rel A B o2 Q)
    (h1 : ∃ m, goodC Ac Bc (nInf A B) (nsmulC Ac (m + 1) o1) = true)
    (h2 : ∃ m, goodC Ac Bc (nInf A B) (nsmulC Ac (m + 1) o2) = true)
    (h12 : ∃ m, goodC Ac Bc (nInf A B) (nsmulC Ac (m + 1) (addC Ac o1 o2)) = true) :
    ntPairing A B hΔ P Q = (pairC Ac Bc (nInf A B) o1 o2 h1 h2 h12 : ℝ) := by
  have hPQ := addC_spec Ac A B hA _ _ _ _ hP hQ
  have e : ntPairing A B hΔ P Q = (canonH A B (P + Q) - canonH A B P - canonH A B Q) / 2 := rfl
  rw [e, canonH_eq_canonHC A B hΔ hn Ac Bc hA hB _ _ hPQ h12,
    canonH_eq_canonHC A B hΔ hn Ac Bc hA hB _ _ hP h1,
    canonH_eq_canonHC A B hΔ hn Ac Bc hA hB _ _ hQ h2, pairC]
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
def gramC (Ac Bc : CPoly K) (n : ℕ) {r : ℕ} (o : Fin r → PtC K)
    (h1 : ∀ i, ∃ m, goodC Ac Bc n (nsmulC Ac (m + 1) (o i)) = true)
    (h2 : ∀ i j, ∃ m, goodC Ac Bc n (nsmulC Ac (m + 1) (addC Ac (o i) (o j))) = true) :
    Matrix (Fin r) (Fin r) ℚ :=
  fun i j ↦ pairC Ac Bc n (o i) (o j) (h1 i) (h1 j) (h2 i j)

/-- **Relations among points, decided by exact rational linear algebra.** On a model minimal at
every finite place and not constant up to scaling, an integer combination `∑ mᵢ Pᵢ` is torsion iff
`m` is in the kernel of the exact rational Gram matrix. -/
theorem torsion_comb_iff_gramC (A B : K[X]) (hΔ : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0)
    (hcs : ¬ConstScale A B) (Ac Bc : CPoly K) (hA : CPoly.toPoly Ac = A)
    (hB : CPoly.toPoly Bc = B) {r : ℕ} (o : Fin r → PtC K) (P : Fin r → (shortW A B).toAffine.Point)
    (hR : ∀ i, FFHeight.Rel A B (o i) (P i))
    (h1 : ∀ i, ∃ m, goodC Ac Bc (nInf A B) (nsmulC Ac (m + 1) (o i)) = true)
    (h2 : ∀ i j, ∃ m, goodC Ac Bc (nInf A B) (nsmulC Ac (m + 1) (addC Ac (o i) (o j))) = true)
    (m : Fin r → ℤ) :
    (∃ k : ℕ, 0 < k ∧ k • GramKernel.comb P m = 0) ↔
      (gramC Ac Bc (nInf A B) o h1 h2).mulVec (fun j ↦ (m j : ℚ)) = 0 := by
  rw [EllRelKernel.torsion_comb_iff_gram A B hΔ hcs P m]
  have hn := one_le_nInf A B hcs
  have hg : GramKernel.gram (ntPairing A B hΔ) P =
      (gramC Ac Bc (nInf A B) o h1 h2).map (fun q : ℚ ↦ (q : ℝ)) := by
    ext i j
    simp only [GramKernel.gram, Matrix.map_apply, gramC]
    exact ntPairing_eq_pairC A B hΔ hn Ac Bc hA hB _ _ _ _ (hR i) (hR j) _ _ _
  rw [hg]
  have key : ∀ i, ((gramC Ac Bc (nInf A B) o h1 h2).map (fun q : ℚ ↦ (q : ℝ))).mulVec
      (fun j ↦ ((m j : ℤ) : ℝ)) i =
      (((gramC Ac Bc (nInf A B) o h1 h2).mulVec (fun j ↦ (m j : ℚ)) i : ℚ) : ℝ) := by
    intro i
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply]
    push_cast; rfl
  simp only [funext_iff, Pi.zero_apply, key, Rat.cast_eq_zero]

/-- The searches in `gramC` end, on a model minimal at every finite place. -/
theorem gramC_hyps (A B : K[X]) (hΔ : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0)
    (hmin : ∀ p : K[X], Irreducible p → ¬(p ^ 4 ∣ A ∧ p ^ 6 ∣ B)) (Ac Bc : CPoly K)
    (hA : CPoly.toPoly Ac = A) (hB : CPoly.toPoly Bc = B) {r : ℕ} (o : Fin r → PtC K)
    (P : Fin r → (shortW A B).toAffine.Point) (hR : ∀ i, FFHeight.Rel A B (o i) (P i)) :
    (∀ i, ∃ m, goodC Ac Bc (nInf A B) (nsmulC Ac (m + 1) (o i)) = true) ∧
      (∀ i j, ∃ m, goodC Ac Bc (nInf A B) (nsmulC Ac (m + 1) (addC Ac (o i) (o j))) = true) :=
  ⟨fun i ↦ exists_good A B hΔ hmin Ac Bc hA hB _ _ (hR i),
    fun i j ↦ exists_good A B hΔ hmin Ac Bc hA hB _ _ (addC_spec Ac A B hA _ _ _ _ (hR i) (hR j))⟩

end VerifiedRisch.EllHeightC
