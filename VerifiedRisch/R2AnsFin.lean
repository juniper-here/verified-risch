import VerifiedRisch.R2Bridge
import VerifiedRisch.RdeLocalGen

/-!
# Step 7 proofs: the ansatz bound at a finite branch

`ans_fin`: along a branch above a finite point `x = a`, a solution `Z` of
`Z′ + (fa/fq) Z = G` with `H G` integral there becomes integral after multiplying by
`gcd(H, H′) · fq^Bi`. The proof is `rde_branch_gen` with the right-hand side bound
`N − 1 − N μ_H` and the residue bound `N·Bi` (residue `N fa(a)/fq′(a)` at a root of `fq`,
`0` elsewhere), then `μ_H ≤ μ_gcd + 1` from Bezout.
-/

open Polynomial HahnSeries Curves Differential

namespace VerifiedRisch.R2

section Poly

variable {C K : Type*} [Field C] [Field K] [Algebra C K]

lemma lowerBd_branchSub_mult (N : ℕ) (hN : 0 < N) (a : K) (p : C[X]) :
    LowerBd (branchSub N a p) (N * (p.map (algebraMap C K)).rootMultiplicity a : ℕ) := by
  rcases eq_or_ne p 0 with rfl | hp
  · intro j _; simp
  · intro j hj
    exact HahnSeries.coeff_eq_zero_of_lt_order (by rw [order_branchSub N hN a p hp]; exact hj)

lemma comp_branch (N : ℕ) (a : K) (q : K[X]) :
    q.comp (Polynomial.C a + X ^ N) = expand K N (taylor a q) := by
  rw [taylor_apply, expand_eq_comp_X_pow, comp_assoc, add_comp, X_comp, C_comp, add_comm]

lemma branchSub_coeff_zero (N : ℕ) (hN : 0 < N) (a : K) (p : C[X]) :
    (branchSub N a p).coeff 0 = (p.map (algebraMap C K)).eval a := by
  rw [branchSub_apply, LaurentSeries.coeff_ofPS]
  simp only [le_refl, ↓reduceIte]
  rw [Polynomial.coeff_coe, comp_branch]
  simpa using coeff_expand_mul (p := N) (f := taylor a (p.map (algebraMap C K))) hN 0

lemma branchSub_coeff_N (N : ℕ) (hN : 0 < N) (a : K) (p : C[X]) :
    (branchSub N a p).coeff N = (p.map (algebraMap C K)).derivative.eval a := by
  rw [branchSub_apply, LaurentSeries.coeff_ofPS]
  simp only [Nat.cast_nonneg, ↓reduceIte]
  rw [Polynomial.coeff_coe, comp_branch]
  simpa using coeff_expand_mul (p := N) (f := taylor a (p.map (algebraMap C K))) hN 1

lemma rootMult_pow {K' : Type*} [Field K'] {p : K'[X]} (hp : p ≠ 0) (a : K') (n : ℕ) :
    (p ^ n).rootMultiplicity a = n * p.rootMultiplicity a := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ hp) hp), ih, Nat.succ_mul]

/-- **`gcd(H, H′)` keeps all but one of each root**: from `g = s H + t H′`. -/
lemma rootMult_le_of_bezout {K' : Type*} [Field K'] [CharZero K'] [Algebra C K'] (H g s t : C[X])
    (hg0 : g ≠ 0) (hg : g = s * H + t * derivative H) (a : K') :
    (H.map (algebraMap C K')).rootMultiplicity a ≤
      (g.map (algebraMap C K')).rootMultiplicity a + 1 := by
  set μ := (H.map (algebraMap C K')).rootMultiplicity a
  have hd : (X - Polynomial.C a) ^ (μ - 1) ∣ g.map (algebraMap C K') := by
    have h1 := pow_rootMultiplicity_dvd (H.map (algebraMap C K')) a
    have h2 := pow_sub_one_dvd_derivative_of_pow_dvd h1
    rw [derivative_map] at h2
    rw [hg, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul]
    exact dvd_add (dvd_mul_of_dvd_right ((pow_dvd_pow _ (Nat.sub_le _ _)).trans h1) _)
      (dvd_mul_of_dvd_right h2 _)
  have := (le_rootMultiplicity_iff
    ((Polynomial.map_ne_zero_iff (algebraMap C K').injective).2 hg0)).2 hd
  omega

end Poly

section Gcd

open GPoly

variable {α K : Type*} [Field K] [Differential K] {O : COps α} (M : CField α K O)

/-- The gcd of the code is a combination: `gcd = s p + t q`. -/
lemma gcd_bezout (p q : GPoly α) : ∃ s t : K[X],
    toPoly M (GPoly.gcd O p q) = s * toPoly M p + t * toPoly M q :=
  ⟨_, _, by rw [GPoly.toPoly_gcd]; exact (GPoly.egcd_spec M p q).symm⟩

end Gcd

end VerifiedRisch.R2

namespace VerifiedRisch.R2

open IntermediateField

set_option linter.unusedSectionVars false

variable {K' : Type*} [Field K'] {C L : Type*} [Field C] [Field L] [Algebra C L] [Algebra C K']

/-- A polynomial in `x` as an element of the function field. -/
noncomputable abbrev pE (S : CurveData C L) (p : C[X]) : C⟮S.x⟯⟮S.y⟯ := ⟨aeval S.x p, S.aeval_mem p⟩

lemma emb_pE (S : CurveData C L) (β : Br S K') (p : C[X]) :
    β.emb (pE S p) = branchSub β.N β.a p := by
  rw [Br.emb, S.embG_polyX]

lemma pE_ne_zero (S : CurveData C L) {p : C[X]} (hp : p ≠ 0) : pE S p ≠ 0 := fun h ↦ hp <| by
  have h1 := congrArg Subtype.val h
  exact (transcendental_iff_injective.1 S.htr) (by simpa using h1)

variable [CharZero K'] [CharZero C] [CharZero L]
variable [Differential C] [Differential L] [DifferentialAlgebra C L]

/-- **The ansatz bound at a finite branch.** If `Z′ + (fa/fq) Z = G` with `H G` integral there,
then `Z g fq^Bi` has no pole along the branch, for `g = s H + t H′` and `Bi` bounding the
rational residues `fa(a)/fq′(a)` at the roots of `fq`. -/
theorem ans_fin (S : CurveData C L) (hC : ∀ c : C, c′ = 0) (hx : S.x′ = 1) (β : Br S K')
    (Z G : C⟮S.x⟯⟮S.y⟯) (fa fq : C[X]) (hfq : fq ≠ 0)
    (hE : (Z : L)′ + ((pE S fa / pE S fq : C⟮S.x⟯⟮S.y⟯) : L) * Z = G)
    (H : C[X]) (hH : H ≠ 0) (hGH : LowerBd (β.emb (G * pE S H)) 0)
    (g s t : C[X]) (hg0 : g ≠ 0) (hg : g = s * H + t * derivative H) (Bi : ℕ)
    (hBi : ∀ q : ℚ, 0 < q → (fq.map (algebraMap C K')).eval β.a = 0 →
      (fa.map (algebraMap C K')).eval β.a =
        q * (fq.map (algebraMap C K')).derivative.eval β.a → q ≤ Bi) :
    LowerBd (β.emb (Z * pE S (g * fq ^ Bi))) 0 := by
  classical
  have hN : 0 < β.N := Nat.pos_of_ne_zero β.hN
  -- the right side
  have hGb : LowerBd (β.emb G)
      (-(β.N * (H.map (algebraMap C K')).rootMultiplicity β.a : ℕ)) := by
    rcases eq_or_ne G 0 with rfl | hG0
    · intro j _; simp
    have hHE : pE S H ≠ 0 := pE_ne_zero S hH
    have h1 := nonneg_of_lowerBd hGH
    rw [map_mul, order_mul (β.emb_ne_zero hG0) (β.emb_ne_zero hHE), emb_pE,
      order_branchSub β.N hN β.a H hH] at h1
    intro j hj
    exact HahnSeries.coeff_eq_zero_of_lt_order (by omega)
  have hw : LowerBd (β.emb G *
      LaurentSeries.derivation (HahnSeries.C β.a + single (β.N : ℤ) (1 : K')))
      ((β.N : ℤ) - 1 - (β.N * (H.map (algebraMap C K')).rootMultiplicity β.a : ℕ)) := by
    rw [SuperData.derivation_branchX β.N hN β.a]
    have := hGb.mul (lowerBd_single ((β.N : ℤ) - 1) (β.N : K'))
    convert this using 2; ring
  -- the residue
  set fE : C⟮S.x⟯⟮S.y⟯ := pE S fa / pE S fq
  have hfE : β.emb fE * branchSub β.N β.a fq = branchSub β.N β.a fa := by
    rw [← emb_pE, ← emb_pE, ← map_mul, div_mul_cancel₀ _ (pE_ne_zero S hfq)]
  set m : ℕ := if (fq.map (algebraMap C K')).eval β.a = 0 then β.N * Bi else 0
  have hres : LowerBd (β.emb fE *
      LaurentSeries.derivation (HahnSeries.C β.a + single (β.N : ℤ) (1 : K'))) (-1) →
      ∀ k : ℕ, (β.emb fE *
        LaurentSeries.derivation (HahnSeries.C β.a + single (β.N : ℤ) (1 : K'))).coeff (-1) =
          (k : K') → k ≤ m := by
    rw [SuperData.derivation_branchX β.N hN β.a]
    intro hA k hk
    by_cases hroot : (fq.map (algebraMap C K')).eval β.a = 0
    · have hsN : LowerBd (branchSub β.N β.a fq) β.N := by
        have hm1 : 1 ≤ (fq.map (algebraMap C K')).rootMultiplicity β.a :=
          (rootMultiplicity_pos ((Polynomial.map_ne_zero_iff
            (algebraMap C K').injective).2 hfq)).2 hroot
        refine (lowerBd_branchSub_mult β.N hN β.a fq).mono ?_
        exact_mod_cast Nat.le_mul_of_pos_right _ hm1
      have h1 := coeff_mul_lowerBd hA hsN
      rw [mul_right_comm, hfE, show (-1 : ℤ) + β.N = 0 + ((β.N : ℤ) - 1) by ring,
        coeff_mul_single_add, branchSub_coeff_zero β.N hN, hk, branchSub_coeff_N β.N hN] at h1
      simp only [m, hroot, ↓reduceIte]
      rcases Nat.eq_zero_or_pos k with rfl | hk0
      · exact Nat.zero_le _
      have hq := hBi ((k : ℚ) / β.N) (by positivity) hroot (by
        have hN0 : (β.N : K') ≠ 0 := by exact_mod_cast hN.ne'
        push_cast
        field_simp
        exact h1)
      rw [div_le_iff₀ (by exact_mod_cast hN)] at hq
      exact_mod_cast (by linarith : (k : ℚ) ≤ β.N * Bi)
    · simp only [m, hroot, ↓reduceIte]
      have hE0 : LowerBd (β.emb fE) 0 := by
        rcases eq_or_ne (β.emb fE) 0 with h0 | h0
        · rw [h0]; exact lowerBd_zero 0
        have hb0 : branchSub β.N β.a fq ≠ 0 := fun h ↦ hroot (by
          rw [← branchSub_coeff_zero β.N hN, h, HahnSeries.coeff_zero])
        have ho := congrArg HahnSeries.order hfE
        rw [order_mul h0 hb0, order_branchSub β.N hN β.a fq hfq,
          rootMultiplicity_eq_zero hroot] at ho
        have h2 := nonneg_of_lowerBd
          ((lowerBd_branchSub_mult β.N hN β.a fa).mono (by positivity))
        intro j hj
        exact HahnSeries.coeff_eq_zero_of_lt_order (by push_cast at ho; omega)
      have h3 := hE0.mul (lowerBd_single ((β.N : ℤ) - 1) (β.N : K'))
      have : (k : K') = 0 := by rw [← hk]; exact h3 _ (by omega)
      exact (Nat.cast_eq_zero.1 this).le
  have hz := rde_branch_gen S hC hx _ (CurveData.hX_fin β.N hN β.a) (branchSub β.N β.a)
    (branchSub_injective β.N hN β.a) (fun P ↦ by rw [SuperData.branchSub_eq_subst]) β.r β.hr
    Z fE G hE _ hw m hres
  -- the multiplier's order
  have hfq' : fq.map (algebraMap C K') ≠ 0 :=
    (Polynomial.map_ne_zero_iff (algebraMap C K').injective).2 hfq
  have hg' : g.map (algebraMap C K') ≠ 0 :=
    (Polynomial.map_ne_zero_iff (algebraMap C K').injective).2 hg0
  have hmul : ((g * fq ^ Bi).map (algebraMap C K')).rootMultiplicity β.a =
      (g.map (algebraMap C K')).rootMultiplicity β.a +
        Bi * (fq.map (algebraMap C K')).rootMultiplicity β.a := by
    rw [Polynomial.map_mul, Polynomial.map_pow,
      rootMultiplicity_mul (mul_ne_zero hg' (pow_ne_zero _ hfq')), rootMult_pow hfq']
  have hP := lowerBd_branchSub_mult β.N hN β.a (g * fq ^ Bi)
  rw [hmul] at hP
  rw [map_mul, emb_pE]
  refine (hz.mul hP).mono ?_
  have hb := rootMult_le_of_bezout H g s t hg0 hg β.a
  have hm : m ≤ β.N * (Bi * (fq.map (algebraMap C K')).rootMultiplicity β.a) := by
    simp only [m]
    split_ifs with hroot
    · have hm1 : 1 ≤ (fq.map (algebraMap C K')).rootMultiplicity β.a :=
        (rootMultiplicity_pos hfq').2 hroot
      exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ hm1)
    · exact Nat.zero_le _
  have hb' : β.N * (H.map (algebraMap C K')).rootMultiplicity β.a ≤
      β.N * (g.map (algebraMap C K')).rootMultiplicity β.a + β.N := by
    rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hb
  rw [Nat.mul_add] at hP ⊢
  generalize β.N * (H.map (algebraMap C K')).rootMultiplicity β.a = A at *
  generalize β.N * (g.map (algebraMap C K')).rootMultiplicity β.a = B at *
  generalize β.N * (Bi * (fq.map (algebraMap C K')).rootMultiplicity β.a) = D at *
  omega

end VerifiedRisch.R2
