import VerifiedRisch.R2ResRootDet

/-!
# The residue polynomial is nonzero (milestone 2, step 6e, bridge T2d, part 1)

The leading coefficient of `resPoly = det(Z Δ + Γ)` is `det Δ`, where `Δ` is multiplication by
`D′` on `Ō / D Ō` in the basis `xʲ wᵢ`. When `D` and `D′` are coprime (`D` squarefree), `Δ` is
invertible: a vector `v` with `Δ v = 0` gives, block by block, a linear form `ψ` on `K[x]/(D)`
(`psi`) that vanishes on `xʲ D′`, hence on `D′ K[x]`, hence (Bézout) everywhere, so `v = 0`.
So `resPoly ≠ 0` (`resPoly_ne_zero`), and the branch values above the roots of `D`, all roots of
`resPoly` (`resPoly_root`), are finitely many.
-/

open Polynomial

namespace VerifiedRisch.R2

set_option linter.unusedSectionVars false

open GPoly Ech Round2

section Psi

variable {K : Type*} [Field K] (P : K[X])

lemma smul_modP (c : K) (p : K[X]) (hP : P ≠ 0) : (c • p) % P = c • (p % P) := by
  rw [← (mod_eq_self_iff hP).2 ((degree_smul_le c _).trans_lt (degree_mod_lt p hP))]
  refine mod_eq_of_dvd_sub ?_
  rw [← smul_sub, show p - p % P = P * (p / P) by
    linear_combination -(EuclideanDomain.div_add_mod p P)]
  exact ⟨c • (p / P), (mul_smul_comm c P (p / P)).symm⟩

/-- A linear form on `K[x]/(P)`: `p ↦ Σ_{j<d} (p mod P)ⱼ wⱼ`. -/
noncomputable def psi (hP : P ≠ 0) (d : ℕ) (w : ℕ → K) : K[X] →ₗ[K] K where
  toFun p := ∑ j ∈ Finset.range d, (p % P).coeff j * w j
  map_add' p q := by simp [add_mod, add_mul, Finset.sum_add_distrib]
  map_smul' c p := by simp [smul_modP P c p hP, Finset.mul_sum, mul_assoc]

variable {P}

lemma psi_apply (hP : P ≠ 0) (d : ℕ) (w : ℕ → K) (p : K[X]) :
    psi P hP d w p = ∑ j ∈ Finset.range d, (p % P).coeff j * w j := rfl

lemma psi_dvd (hP : P ≠ 0) (d : ℕ) (w : ℕ → K) {p : K[X]} (h : P ∣ p) : psi P hP d w p = 0 := by
  rw [psi_apply, EuclideanDomain.mod_eq_zero.2 h]; simp

lemma psi_X_pow {d : ℕ} (hP : P ≠ 0) (hd : P.natDegree = d) (w : ℕ → K) {j : ℕ} (hj : j < d) :
    psi P hP d w (X ^ j) = w j := by
  rw [psi_apply, (mod_eq_self_iff hP).2 (by
    rw [degree_X_pow, degree_eq_natDegree hP, hd]; exact_mod_cast hj)]
  simp [coeff_X_pow, Finset.sum_ite_eq', hj]

/-- **`ψ` vanishes everywhere** if it vanishes on `xʲ D′` (`j < d`) and `D′` is a unit mod `D`. -/
lemma psi_eq_zero_of {d : ℕ} (hP : P ≠ 0) (hd : P.natDegree = d) (w : ℕ → K)
    (hc : IsCoprime P (derivative P)) (h : ∀ j < d, psi P hP d w (X ^ j * derivative P) = 0)
    {j : ℕ} (hj : j < d) : w j = 0 := by
  have hm : ∀ p, psi P hP d w (p * derivative P) = 0 := fun p ↦ by
    have h1 : psi P hP d w (p * derivative P) = psi P hP d w ((p % P) * derivative P) := by
      rw [← sub_eq_zero, ← map_sub]
      refine psi_dvd hP d w ?_
      rw [← sub_mul, show p - p % P = P * (p / P) by
        linear_combination -(EuclideanDomain.div_add_mod p P)]
      exact (dvd_mul_right _ _).mul_right _
    have hlt : (p % P).natDegree < d := by
      rcases eq_or_ne (p % P) 0 with h0 | h0
      · rw [h0, natDegree_zero]; exact lt_of_le_of_lt (Nat.zero_le j) hj
      · rw [← hd]; exact natDegree_lt_natDegree h0 (degree_mod_lt p hP)
    rw [h1, as_sum_range_C_mul_X_pow' (p % P) hlt, Finset.sum_mul, map_sum]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    rw [mul_assoc, ← smul_eq_C_mul, map_smul, h i (Finset.mem_range.1 hi), smul_zero]
  obtain ⟨u, v, huv⟩ := hc
  rw [← psi_X_pow hP hd w hj, show (X : K[X]) ^ j = (X ^ j * v) * derivative P + P * (X ^ j * u)
    by linear_combination (-(X : K[X]) ^ j) * huv, map_add, hm, psi_dvd hP d w (dvd_mul_right _ _),
    add_zero]

end Psi

variable {α K : Type*} [Field K] [CharZero K] [Differential K] {O : COps α} (M : CField α K O)

/-- The remainder of `divMod` is `mod`. -/
lemma toPoly_divMod_rem (p D : GPoly α) (hD : toPoly M D ≠ 0) :
    toPoly M (GPoly.divMod O p D).2 = toPoly M p % toPoly M D := by
  rw [← (mod_eq_self_iff hD).2 (GPoly.divMod_degree_lt M p D hD)]
  refine (mod_eq_of_dvd_sub ?_).symm
  rw [GPoly.divMod_spec M p D, add_sub_cancel_right]
  exact dvd_mul_left _ _

/-- A vector `v` paired with the flat coordinates of `c`: block `i` is `ψᵢ(cᵢ)`. -/
lemma flat_pair (D : GPoly α) (hD : toPoly M D ≠ 0) (k : ℕ) (c : Row α) (v : ℕ → K) :
    ∑ m ∈ Finset.range ((k + 1) * (D.length - 1)),
      M.sem ((flatMod O (k + 1) D (D.length - 1) c).getD m O.zero) * v m =
      ∑ i ∈ Finset.range (k + 1), psi (toPoly M D) hD (D.length - 1)
        (fun j ↦ v ((D.length - 1) * i + j)) (toPoly M (ent i c)) := by
  rw [sum_range_mul_blocks]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [psi_apply]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [getD_flatMod D _ c (Finset.mem_range.1 hi) (Finset.mem_range.1 hj), ← coeff_toPoly_sem,
    toPoly_divMod_rem M _ D hD]

/-- **`Δ` is invertible** when `D` is squarefree. -/
theorem det_resMat_one_ne (k : ℕ) (T : List (List (Row α))) (D : GPoly α) (G : Row α)
    (hD : toPoly M D ≠ 0) (hdeg : (toPoly M D).natDegree = D.length - 1)
    (hc : IsCoprime (toPoly M D) (derivative (toPoly M D))) :
    (resMat M (k + 1) T D G 1).det ≠ 0 := by
  set d := D.length - 1
  intro h0
  obtain ⟨v, hv0, hv⟩ := (Matrix.exists_mulVec_eq_zero_iff).2 h0
  apply hv0
  set w : ℕ → K := fun m ↦ if h : m < (k + 1) * d then v ⟨m, h⟩ else 0
  have hrow : ∀ i < k + 1, ∀ j < d,
      psi (toPoly M D) hD d (fun j ↦ w (d * i + j)) (X ^ j * derivative (toPoly M D)) = 0 := by
    intro i hi j hj
    have hr : d * i + j < (k + 1) * d := by nlinarith
    have := congrFun hv ⟨d * i + j, hr⟩
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, resMat, Matrix.of_apply] at this
    have hvw : ∀ x : Fin ((k + 1) * d), v x = w x := fun x ↦ by simp [w, x.2]
    simp only [hvw] at this
    rw [Fin.sum_univ_eq_sum_range (fun m ↦ M.sem
      ((((resRows O (k + 1) T D G).getD (d * i + j) []).getD m []).getD 1 O.zero) * w m)] at this
    · rw [Finset.sum_congr rfl fun m hm ↦ by
        rw [getD_resRows O (k + 1) T D G hi hj (Finset.mem_range.1 hm)]] at this
      simp only [List.getD_cons_succ, List.getD_cons_zero] at this
      rw [flat_pair M D hD k, Finset.sum_eq_single i] at this
      · rw [← this, ← rsem, rsem_mkRow]
        simp [hi, toPoly_xPow]
        rfl
      · intro l hl hli
        rw [← rsem, rsem_mkRow]
        simp [hli]
      · intro h; exact absurd (Finset.mem_range.2 hi) h
  funext ⟨m, hm⟩
  have hm' : m < (k + 1) * d := hm
  have hd : 0 < d := Nat.pos_of_ne_zero fun h ↦ by rw [h, mul_zero] at hm'; omega
  have hi : m / d < k + 1 := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
  have := psi_eq_zero_of hD hdeg _ hc (hrow _ hi) (Nat.mod_lt m hd)
  rw [Nat.div_add_mod] at this
  exact (by simpa [w] using this : ∀ h, v ⟨m, h⟩ = 0) hm'

/-- **The residue polynomial is nonzero** when `D` is squarefree. -/
theorem resPoly_ne_zero (k : ℕ) (T : List (List (Row α))) (D : GPoly α) (G : Row α)
    (hD : toPoly M D ≠ 0) (hdeg : (toPoly M D).natDegree = D.length - 1)
    (hc : IsCoprime (toPoly M D) (derivative (toPoly M D))) :
    toPoly M (resPoly O (k + 1) T D G) ≠ 0 := by
  intro h
  have := Polynomial.coeff_det_X_add_C_card (resMat M (k + 1) T D G 1) (resMat M (k + 1) T D G 0)
  rw [← toPoly_resPoly, h, coeff_zero] at this
  exact det_resMat_one_ne M k T D G hD hdeg hc this.symm

end VerifiedRisch.R2
