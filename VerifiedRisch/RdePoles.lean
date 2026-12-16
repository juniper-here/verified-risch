import VerifiedRisch.RdeLocalGen
import VerifiedRisch.RdeRes

/-!
# Pole bounds for `z′ + a z = w` on a curve, any `a`

Let `P` be a valid curve problem whose integrand is `a = A/D`, and `Mr` a bound on the positive
rationals among the computed residues `allRes`. Along a branch with ramification `N`, the residue
of `a dx` is `0` or `N/N₀` times a computed one (`res_branch_fin`, `res_branch_inf`), so a natural
residue is at most `N · Mr`, and it is `0` above points that are not roots of `D · disc`. With
`rde_branch_gen`, every solution `z` of `z′ + a z = w`, `w = W(x, y)/Q(x)`, has:

* **`rde_poleFin_gen`**: pole order at most `N · mult_c(Q · (D·disc)^Mr)` above every finite `c`;
* **`rde_poleInf_gen`**: pole order at most `N · (D_W + 1 − deg Q + Mr)` above infinity.
-/

open Polynomial HahnSeries IntermediateField Curves CPoly Sup LaurentSeries Differential

namespace VerifiedRisch

/-- A residue that is `N/N₀` times a constant whose positive rational values are at most `Mr` is,
when natural, at most `N · Mr`. -/
lemma nat_le_of_scaled {C K : Type*} [Field C] [CharZero C] [Field K] [CharZero K] [Algebra C K]
    (ρ : K) (c : C) (N N₀ Mr : ℕ) (hN₀ : 0 < N₀) (hN : 0 < N)
    (h : (N₀ : K) * ρ = N * algebraMap C K c) (hc : ∀ q : ℚ, 0 < q → c = q → q ≤ Mr) :
    ∀ k : ℕ, ρ = k → k ≤ N * Mr := by
  intro k hk
  subst hk
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · exact Nat.zero_le _
  have hq : c = ((N₀ * k / N : ℚ) : C) := by
    apply (algebraMap C K).injective
    rw [map_ratCast]
    have hNK : (N : K) ≠ 0 := by exact_mod_cast hN.ne'
    push_cast
    field_simp
    rw [mul_comm]; exact h.symm
  have h1 := hc _ (by positivity) hq
  rw [div_le_iff₀ (by exact_mod_cast hN)] at h1
  have h2 : N₀ * k ≤ Mr * N := by exact_mod_cast h1
  have h3 : k ≤ N₀ * k := Nat.le_mul_of_pos_left k hN₀
  rw [mul_comm Mr] at h2
  omega

variable {F : Type*} [Field F] [DecidableEq F] [CharZero F]
variable {C L K : Type*} [Field C] [CharZero C] [Field L] [CharZero L] [Algebra C L] [Field K]
  [CharZero K] [Algebra C K]
variable [Differential C] [Differential L] [DifferentialAlgebra C L]

/-- `D · disc` of the problem, over `C`. -/
noncomputable abbrev ddC (P : CurveProb F) (ψ₀ : F →+* C) : C[X] :=
  (toPoly (mul P.D (discRC P.Fc P.n P.k))).map ψ₀

variable (S : CurveData C L) (P : CurveProb F) (ψ₀ : F →+* C)
  (hSF : S.F = (toB P.Fc).map (mapRingHom ψ₀)) (hV : P.ValidFacts) (a : C⟮S.x⟯⟮S.y⟯)
  (ha : (a : L) * aeval S.x ((toPoly P.D).map ψ₀) = S.evXY ((toB P.A).map (mapRingHom ψ₀)))
  (Mr : ℕ) (hMr : ∀ r ∈ P.allRes, ∀ q : ℚ, 0 < q → ψ₀ r = q → q ≤ Mr)

include hSF hV ha hMr

/-- **Finite pole bounds of solutions of `z′ + a z = w`.** -/
theorem rde_poleFin_gen (hC : ∀ c : C, c′ = 0) (hx : S.x′ = 1) (z w : C⟮S.x⟯⟮S.y⟯)
    (hE : (z : L)′ + (a : L) * z = w) (W : C[X][X]) (Q : C[X]) (hQ : Q ≠ 0)
    (hQD : Q * ddC P ψ₀ ^ Mr ≠ 0) (hw : (w : L) * aeval S.x Q = S.evXY W) :
    S.PoleBoundFin K z (Q * ddC P ψ₀ ^ Mr) := by
  intro c N hN r hsplit k
  have hN' := Nat.pos_of_ne_zero hN
  have hl : S.F.map (branchSub N c) = ((List.ofFn r).map fun t ↦ X - Polynomial.C t).prod := by
    rw [hsplit, List.map_ofFn, List.prod_ofFn]; rfl
  have hx' : r k ∈ List.ofFn r := List.mem_ofFn.mpr ⟨k, rfl⟩
  have hwb := S.lowerBd_fin N hN' c (r k) (S.root_of_split _ r hsplit k) w W Q hQ hw
  have hD := lowerBd_single ((N : ℤ) - 1) (N : K)
  rw [← SuperData.derivation_branchX N hN' c] at hD
  have hne : (Q * ddC P ψ₀ ^ Mr).map (algebraMap C K) ≠ 0 :=
    (Polynomial.map_ne_zero_iff (algebraMap C K).injective).mpr hQD
  set mQ := (Q.map (algebraMap C K)).rootMultiplicity c
  set M := ((Q * ddC P ψ₀ ^ Mr).map (algebraMap C K)).rootMultiplicity c
  have hres := res_branch_fin S P ψ₀ hSF hV a ha c N hN (List.ofFn r) hl (r k) hx'
  by_cases hroot : ((toPoly (mul P.D (discRC P.Fc P.n P.k))).map
      ((algebraMap C K).comp ψ₀)).eval c = 0
  · have hM : mQ + Mr ≤ M := by
      rw [le_rootMultiplicity_iff hne, pow_add, Polynomial.map_mul, Polynomial.map_pow]
      refine mul_dvd_mul (pow_rootMultiplicity_dvd _ _) (pow_dvd_pow_of_dvd ?_ _)
      rw [dvd_iff_isRoot, IsRoot, Polynomial.map_map]; exact hroot
    have hb := rde_branch_gen S hC hx _ (CurveData.hX_fin N hN' c) (branchSub N c)
      (branchSub_injective N hN' c) (fun P ↦ by rw [SuperData.branchSub_eq_subst]) (r k)
      (S.root_of_split _ r hsplit k) z a w hE _ (hwb.mul hD) (N * Mr) (fun _ k' hk' ↦ by
        rcases hres with h0 | ⟨-, r', hr', N₀, hN₀, heq⟩
        · rw [LaurentSeries.res] at h0
          have : (k' : K) = 0 := by rw [← hk']; exact h0
          rw [Nat.cast_eq_zero.mp this]; exact Nat.zero_le _
        · exact nat_le_of_scaled _ _ N N₀ Mr hN₀ hN' heq (hMr r' hr') k' hk')
    refine hb.mono ?_
    have h1 : N * mQ + N * Mr ≤ N * M := by rw [← mul_add]; exact Nat.mul_le_mul_left _ hM
    have : (0 : ℤ) ≤ ((N * mQ : ℕ) : ℤ) := by positivity
    have : (0 : ℤ) ≤ ((N * M : ℕ) : ℤ) := by positivity
    have : (0 : ℤ) ≤ ((N * Mr : ℕ) : ℤ) := by positivity
    zify at h1
    push_cast at *; clear hb
    omega
  · have hM : mQ ≤ M := by
      rw [le_rootMultiplicity_iff hne, Polynomial.map_mul]
      exact (pow_rootMultiplicity_dvd _ _).trans (dvd_mul_right _ _)
    have hb := rde_branch_gen S hC hx _ (CurveData.hX_fin N hN' c) (branchSub N c)
      (branchSub_injective N hN' c) (fun P ↦ by rw [SuperData.branchSub_eq_subst]) (r k)
      (S.root_of_split _ r hsplit k) z a w hE _ (hwb.mul hD) 0 (fun _ k' hk' ↦ by
        rcases hres with h0 | ⟨h1, -⟩
        · rw [LaurentSeries.res] at h0
          have : (k' : K) = 0 := by rw [← hk']; exact h0
          rw [Nat.cast_eq_zero.mp this]
        · exact absurd h1 hroot)
    refine hb.mono ?_
    have h1 : N * mQ ≤ N * M := Nat.mul_le_mul_left _ hM
    have : (0 : ℤ) ≤ ((N * mQ : ℕ) : ℤ) := by positivity
    have : (0 : ℤ) ≤ ((N * M : ℕ) : ℤ) := by positivity
    have : (0 : ℤ) ≤ ((N * Mr : ℕ) : ℤ) := by positivity
    zify at h1
    push_cast at *; clear hb
    omega

/-- **Pole bounds of solutions of `z′ + a z = w` above infinity.** -/
theorem rde_poleInf_gen (hC : ∀ c : C, c′ = 0) (hx : S.x′ = 1) (z w : C⟮S.x⟯⟮S.y⟯)
    (hE : (z : L)′ + (a : L) * z = w) (kF : ℕ) (hk : ∀ i, (S.F.coeff i).natDegree ≤ kF)
    (W : C[X][X]) (Q : C[X]) (hQ : Q ≠ 0) (hw : (w : L) * aeval S.x Q = S.evXY W) (DW : ℕ)
    (hDW : ∀ i, W.coeff i ≠ 0 → (W.coeff i).natDegree + kF * i ≤ DW) :
    S.PoleBoundInf K z (DW + 1 - Q.natDegree + Mr) := by
  intro N hN r hsplit k
  have hN' := Nat.pos_of_ne_zero hN
  have hl : S.F.map (infSub N) = ((List.ofFn r).map fun t ↦ X - Polynomial.C t).prod := by
    rw [hsplit, List.map_ofFn, List.prod_ofFn]; rfl
  have hx' : r k ∈ List.ofFn r := List.mem_ofFn.mpr ⟨k, rfl⟩
  have hwb := S.lowerBd_inf N hN' kF hk (r k) (S.root_of_split _ r hsplit k) w W Q hQ hw DW hDW
  have hD := lowerBd_single (-(N : ℤ) - 1) (-(N : K))
  rw [← SuperData.derivation_infX N] at hD
  obtain ⟨r', hr', N₀, hN₀, heq⟩ := res_branch_inf S P ψ₀ hSF hV a ha N hN (List.ofFn r) hl (r k) hx'
  have hb := rde_branch_gen S hC hx _ (CurveData.hX_inf N hN') (infSub N) (infSub_injective N hN')
    (fun P ↦ by rw [SuperData.infSub_eq_subst]) (r k) (S.root_of_split _ r hsplit k) z a w hE _
    (hwb.mul hD) (N * Mr) (fun _ k' hk' ↦ nat_le_of_scaled _ _ N N₀ Mr hN₀ hN' heq (hMr r' hr') k' hk')
  refine hb.mono ?_
  have h0 : (0 : ℤ) ≤ (N : ℤ) := by positivity
  rcases le_total (DW + 1) Q.natDegree with hle | hle
  · rw [Nat.sub_eq_zero_of_le hle, zero_add]
    have : (0 : ℤ) ≤ ((N * Mr : ℕ) : ℤ) := by positivity
    have h2 : ((N * (DW + 1) : ℕ) : ℤ) ≤ ((N * Q.natDegree : ℕ) : ℤ) := by
      exact_mod_cast Nat.mul_le_mul_left _ hle
    push_cast at this h2 ⊢
    refine le_min (le_min (by omega) ?_) le_rfl
    nlinarith
  · have : (0 : ℤ) ≤ ((N * Mr : ℕ) : ℤ) := by positivity
    push_cast [Nat.cast_sub hle] at this ⊢
    refine le_min (le_min ?_ ?_) ?_ <;> nlinarith

omit [CharZero K] [Algebra C K] in
/-- **Every solution of `z′ + a z = w` lies in the ansatz space**
`z · discR · Q · (D·disc)^Mr = W_z(x, y)`, with the `x`-degrees of `W_z` bounded. -/
theorem rde_ansatz_gen (hC : ∀ c : C, c′ = 0) (hx : S.x′ = 1) (z w : C⟮S.x⟯⟮S.y⟯)
    (hE : (z : L)′ + (a : L) * z = w) (kF : ℕ) (hk : ∀ i, (S.F.coeff i).natDegree ≤ kF)
    (W : C[X][X]) (Q : C[X]) (hQ : Q ≠ 0) (hQD : Q * ddC P ψ₀ ^ Mr ≠ 0)
    (hw : (w : L) * aeval S.x Q = S.evXY W) (DW : ℕ)
    (hDW : ∀ i, W.coeff i ≠ 0 → (W.coeff i).natDegree + kF * i ≤ DW) :
    ∃ Wz : C[X][X], Wz.natDegree < S.F.natDegree ∧
      (∀ j, (Wz.coeff j).natDegree ≤ (Q * ddC P ψ₀ ^ Mr).natDegree + (DW + 1 - Q.natDegree + Mr) +
        ((S.F.natDegree - 1) * (S.F.natDegree - 1) + (S.F.natDegree - 1)) * S.degB) ∧
      (z : L) * aeval S.x (S.discR * (Q * ddC P ψ₀ ^ Mr)) = S.evXY Wz :=
  S.ansatz (K := AlgebraicClosure C) z _ hQD _
    (rde_poleFin_gen S P ψ₀ hSF hV a ha Mr hMr hC hx z w hE W Q hQ hQD hw)
    (rde_poleInf_gen S P ψ₀ hSF hV a ha Mr hMr hC hx z w hE kF hk W Q hQ hw DW hDW)

end VerifiedRisch
