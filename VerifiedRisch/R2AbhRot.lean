import VerifiedRisch.R2AnsInf

/-!
# Abhyankar, part A1a: rotating a Laurent series

`rot ζ`: `Σ cₖ Tᵏ ↦ Σ ζᵏ cₖ Tᵏ`, the substitution `T ↦ ζ T`, a ring endomorphism of `K'((T))`.
It fixes every series supported on multiples of `M` when `ζ ^ M = 1` (`rot_eq_of_dvd`), in
particular `infSub M p` (`rot_infSub`).
-/

open Polynomial HahnSeries Differential

namespace VerifiedRisch.R2

variable {K' : Type*} [Field K']

/-- The coefficientwise map `cₖ ↦ ζᵏ cₖ`. -/
noncomputable def rotFun (ζ : K') (hζ : ζ ≠ 0) (f : LaurentSeries K') : LaurentSeries K' :=
  ⟨fun k ↦ ζ ^ k * f.coeff k, by
    refine f.isPWO_support.mono ?_
    intro k hk
    simp only [Function.mem_support, ne_eq, mul_eq_zero, zpow_ne_zero _ hζ, false_or] at hk
    exact hk⟩

lemma rotFun_coeff (ζ : K') (hζ : ζ ≠ 0) (f : LaurentSeries K') (k : ℤ) :
    (rotFun ζ hζ f).coeff k = ζ ^ k * f.coeff k := rfl

/-- The substitution `T ↦ ζ T`. -/
noncomputable def rot (ζ : K') (hζ : ζ ≠ 0) : LaurentSeries K' →+* LaurentSeries K' where
  toFun := rotFun ζ hζ
  map_one' := by
    ext k
    rw [rotFun_coeff, HahnSeries.coeff_one]
    by_cases h : k = 0 <;> simp [h]
  map_mul' f g := by
    ext k
    rw [rotFun_coeff, HahnSeries.coeff_mul, HahnSeries.coeff_mul, Finset.mul_sum]
    have hs : ∀ h : LaurentSeries K', (rotFun ζ hζ h).support = h.support := by
      intro h; ext j
      simp only [HahnSeries.mem_support, rotFun_coeff, ne_eq, mul_eq_zero, zpow_ne_zero _ hζ,
        false_or]
    refine Finset.sum_bij (fun p _ ↦ p) (fun p hp ↦ ?_) (fun _ _ _ _ h ↦ h)
      (fun p hp ↦ ⟨p, ?_, rfl⟩) (fun p hp ↦ ?_)
    · rw [Finset.mem_antidiagonal] at hp ⊢
      rwa [hs, hs]
    · rw [Finset.mem_antidiagonal] at hp ⊢
      rwa [hs, hs] at hp
    · have hp' := (Finset.mem_antidiagonal.1 hp).2.2
      rw [rotFun_coeff, rotFun_coeff, ← hp', zpow_add₀ hζ]
      ring
  map_zero' := by ext k; simp [rotFun_coeff]
  map_add' f g := by ext k; simp [rotFun_coeff, mul_add]

variable {ζ : K'} {hζ : ζ ≠ 0}

lemma rot_coeff (ζ : K') (hζ : ζ ≠ 0) (f : LaurentSeries K') (k : ℤ) :
    (rot ζ hζ f).coeff k = ζ ^ k * f.coeff k := rfl

lemma rot_rot (ζ η : K') (hζ : ζ ≠ 0) (hη : η ≠ 0) (f : LaurentSeries K') :
    rot ζ hζ (rot η hη f) = rot (ζ * η) (mul_ne_zero hζ hη) f := by
  ext k
  simp only [rot_coeff, mul_zpow, mul_assoc]

lemma rot_congr {ζ η : K'} (h : ζ = η) (hζ : ζ ≠ 0) (hη : η ≠ 0) (f : LaurentSeries K') :
    rot ζ hζ f = rot η hη f := by
  subst h; rfl

lemma rot_one_apply (f : LaurentSeries K') : rot (1 : K') one_ne_zero f = f := by
  ext k; simp [rot_coeff]

/-- `rot ζ` fixes the series supported on multiples of `M` when `ζ ^ M = 1`. -/
lemma rot_eq_of_dvd (M : ℕ) (hM : ζ ^ M = 1) (f : LaurentSeries K')
    (h : ∀ k ∈ f.support, (M : ℤ) ∣ k) : rot ζ hζ f = f := by
  ext k
  rw [rot_coeff]
  by_cases hk : f.coeff k = 0
  · simp [hk]
  · obtain ⟨c, hc⟩ := h k (HahnSeries.mem_support _ _ |>.2 hk)
    rw [hc, zpow_mul, zpow_natCast, hM, one_zpow, one_mul]

section InfSub

variable {C : Type*} [Field C] [Algebra C K']

lemma rot_infSub (M : ℕ) (hM : ζ ^ M = 1) (p : C[X]) :
    rot ζ hζ (infSub (C := C) (K := K') M p) = infSub (C := C) (K := K') M p := by
  have key : (rot ζ hζ).comp (infSub (C := C) (K := K') M) = infSub (C := C) (K := K') M := by
    refine Polynomial.ringHom_ext (fun a ↦ ?_) ?_
    · ext k
      simp only [RingHom.comp_apply, infSub, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C,
        RingHom.comp_apply, rot_coeff, HahnSeries.C_apply, HahnSeries.coeff_single]
      by_cases hk : k = 0 <;> simp [hk]
    · ext k
      simp only [RingHom.comp_apply, infSub, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X,
        rot_coeff, HahnSeries.coeff_single]
      by_cases hk : k = -(M : ℤ)
      · subst hk
        rw [zpow_neg, zpow_natCast, hM, inv_one, one_mul]
      · simp [hk]
  exact congrArg (fun φ ↦ φ p) key

end InfSub

end VerifiedRisch.R2
