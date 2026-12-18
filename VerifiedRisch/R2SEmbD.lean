import VerifiedRisch.R2SEmb
import VerifiedRisch.R2SD0

/-!
# `ι` is differential (milestone S5)

`emb_deriv`: for `t ↦ sᴱ`, `θ ↦ Y`, the embedding `ι : L → SB` intertwines the derivation of `L`
(`t′ = W(t)`) with `D₀` of `SB` (`s′ = g₀` with `E sᴱ⁻¹ g₀ = W(sᴱ)`).
-/

open Polynomial Differential

set_option linter.unusedSectionVars false

namespace VerifiedRisch.R2

section Generic

variable {R : Type*} [CommRing R] [Differential R]

/-- Differentiating `θᵏ⁺¹ = −Σ aⱼ θʲ`. -/
lemma deriv_root_eq (a : ℕ → R) (k : ℕ) (θ : R)
    (h : θ ^ (k + 1) = -∑ j ∈ Finset.range (k + 1), a j * θ ^ j) :
    θ′ * (((k + 1 : ℕ) : R) * θ ^ k + ∑ j ∈ Finset.range (k + 1), a j * (j : R) * θ ^ (j - 1)) =
      -∑ j ∈ Finset.range (k + 1), (a j)′ * θ ^ j := by
  have h1 := congrArg (fun x : R ↦ x′) h
  simp only [Derivation.leibniz_pow, map_neg, map_sum, Derivation.leibniz, smul_eq_mul,
    nsmul_eq_mul, Nat.add_sub_cancel] at h1
  simp only [Finset.mul_sum, mul_add] at *
  rw [Finset.sum_add_distrib, neg_add] at h1
  have e1 : ∑ i ∈ Finset.range (k + 1), θ′ * (a i * (i : R) * θ ^ (i - 1)) =
      ∑ x ∈ Finset.range (k + 1), a x * ((x : R) * (θ ^ (x - 1) * θ′)) :=
    Finset.sum_congr rfl fun i _ ↦ by ring
  have e2 : ∑ j ∈ Finset.range (k + 1), (a j)′ * θ ^ j =
      ∑ x ∈ Finset.range (k + 1), θ ^ x * (a x)′ :=
    Finset.sum_congr rfl fun i _ ↦ by ring
  rw [e1, e2]
  linear_combination h1

end Generic

section Poly

variable {K : Type*} [Field K] [Differential K] {k E : ℕ} {P : ℕ → K[X]}

lemma mapCoeffs_comp (hE : 0 < E) (q : K[X]) :
    mapCoeffs (q.comp (X ^ E)) = (mapCoeffs q).comp (X ^ E) := by
  rw [← expand_eq_comp_X_pow, ← expand_eq_comp_X_pow]
  ext n
  rw [coeff_mapCoeffs, coeff_expand hE, coeff_expand hE]
  split_ifs
  · rw [coeff_mapCoeffs]
  · exact Derivation.map_zero _

lemma diff_poly (g : RatFunc K) (hsep : (sPoly K k E P).Separable) (r : K[X]) :
    (SB.diff g hsep).deriv (algebraMap K[X] (SB K k E P) r) =
      algebraMap K[X] (SB K k E P) (mapCoeffs r) +
        algebraMap (RatFunc K) (SB K k E P) g * algebraMap K[X] (SB K k E P) (derivative r) := by
  rw [IsScalarTower.algebraMap_apply K[X] (RatFunc K) (SB K k E P), SB.diff_algebraMap]
  let _ := ratDiff g
  rw [ratDiff_algebraMap, map_add, map_mul,
    ← IsScalarTower.algebraMap_apply K[X] (RatFunc K) (SB K k E P),
    ← IsScalarTower.algebraMap_apply K[X] (RatFunc K) (SB K k E P)]

/-- **`D₀` on polynomials in `s`**: `D₀ q(sᴱ) = (implicitDeriv W q)(sᴱ)` if `E sᴱ⁻¹ g₀ = W(sᴱ)`. -/
lemma diff_comp (hE : 0 < E) (g : RatFunc K) (hsep : (sPoly K k E P).Separable) (W : K[X])
    (hg : algebraMap K[X] (RatFunc K) (C (E : K) * X ^ (E - 1)) * g =
      algebraMap K[X] (RatFunc K) (W.comp (X ^ E))) (q : K[X]) :
    (SB.diff g hsep).deriv (algebraMap K[X] (SB K k E P) (q.comp (X ^ E))) =
      algebraMap K[X] (SB K k E P) ((implicitDeriv W q).comp (X ^ E)) := by
  have hg' := congrArg (algebraMap (RatFunc K) (SB K k E P)) hg
  rw [map_mul, ← IsScalarTower.algebraMap_apply K[X] (RatFunc K) (SB K k E P),
    ← IsScalarTower.algebraMap_apply K[X] (RatFunc K) (SB K k E P)] at hg'
  rw [diff_poly, mapCoeffs_comp hE, derivative_comp, derivative_X_pow]
  simp only [implicitDeriv, Derivation.add_apply, Derivation.smul_apply,
    Derivation.restrictScalars_apply, derivative'_apply, smul_eq_mul,
    add_comp, mul_comp, map_add, map_mul]
  simp only [map_mul] at hg' ⊢
  linear_combination (algebraMap K[X] (SB K k E P) ((derivative q).comp (X ^ E))) * hg'

end Poly

section Emb

variable {K : Type*} [Field K] [Differential K] {F : Type*} [Field F] [Algebra K[X] F]
  [IsFractionRing K[X] F] {L : Type*} [CommRing L] [Algebra K[X] L] [Algebra F L]
  [IsScalarTower K[X] F L] [Differential L] {k E : ℕ} {p : ℕ → K[X]}

/-- The value at `Y` of the derivative of the equation, in the form of `deriv_root_eq`. -/
lemma sPoly_deriv_eq :
    aeval (AdjoinRoot.root (sPoly K k E p)) (derivative (sPoly K k E p)) =
      ((k + 1 : ℕ) : SB K k E p) * SB.Y ^ k + ∑ j ∈ Finset.range (k + 1),
        algebraMap K[X] (SB K k E p) (expand K E (p j)) * (j : SB K k E p) * SB.Y ^ (j - 1) := by
  unfold sPoly
  simp only [derivative_X_pow, derivative_mul, derivative_C,
    zero_mul, zero_add, map_add, map_sum, map_mul, map_natCast, map_pow, aeval_X, aeval_C]
  rw [Nat.add_sub_cancel]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have h := (IsScalarTower.algebraMap_apply K[X] (RatFunc K) (SB K k E p)
    (expand K E (p j))).symm
  rw [← mul_assoc]
  erw [h]; rfl

/-- **`ι` is differential**: `D₀ (ι x) = ι x′`. -/
theorem emb_deriv (hE : 0 < E) (g : RatFunc K) (hsep : (sPoly K k E p).Separable) (W : K[X])
    (hg : algebraMap K[X] (RatFunc K) (C (E : K) * X ^ (E - 1)) * g =
      algebraMap K[X] (RatFunc K) (W.comp (X ^ E)))
    (hDL : ∀ q : K[X], (algebraMap K[X] L q)′ = algebraMap K[X] L (implicitDeriv W q))
    {θ : L}
    (hθ : θ ^ (k + 1) = -∑ j ∈ Finset.range (k + 1), algebraMap K[X] L (p j) * θ ^ j)
    (hspan : ⊤ ≤ Submodule.span F (Set.range fun i : Fin (k + 1) ↦ θ ^ (i : ℕ)))
    (ι : L →+* SB K k E p)
    (hι : ∀ q : K[X], ι (algebraMap K[X] L q) = algebraMap K[X] (SB K k E p) (q.comp (X ^ E)))
    (hιθ : ι θ = SB.Y) (x : L) :
    (SB.diff g hsep).deriv (ι x) = ι x′ := by
  let D := (SB.diff g hsep).deriv
  set Φ : L → SB K k E p := fun x ↦ D (ι x) - ι x′ with hΦ
  have hmul : ∀ x y, Φ (x * y) = ι x * Φ y + ι y * Φ x := fun x y ↦ by
    simp only [hΦ, map_mul, Derivation.leibniz, smul_eq_mul, map_add]; ring
  have hadd : ∀ x y, Φ (x + y) = Φ x + Φ y := fun x y ↦ by
    simp only [hΦ, map_add]; ring
  have hpoly : ∀ q : K[X], Φ (algebraMap K[X] L q) = 0 := fun q ↦ by
    simp only [hΦ, hDL, hι, sub_eq_zero]
    exact diff_comp hE g hsep W hg q
  have hF : ∀ b : F, Φ (algebraMap F L b) = 0 := fun b ↦ by
    obtain ⟨q, r, hr, hb⟩ := IsFractionRing.div_surjective (A := K[X]) b
    have hr0 : r ≠ 0 := nonZeroDivisors.ne_zero hr
    have hr' : algebraMap K[X] F r ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective K[X] F)).2 hr0
    have hbr : algebraMap F L b * algebraMap K[X] L r = algebraMap K[X] L q := by
      have : b * algebraMap K[X] F r = algebraMap K[X] F q := by
        rw [← hb]; exact div_mul_cancel₀ _ hr'
      have := congrArg (algebraMap F L) this
      simpa only [map_mul, ← IsScalarTower.algebraMap_apply] using this
    have h1 := hmul (algebraMap F L b) (algebraMap K[X] L r)
    rw [hbr, hpoly, hpoly, mul_zero, zero_add] at h1
    have hu : IsUnit (ι (algebraMap K[X] L r)) := by
      rw [hι]
      refine NzUnit.isUnit_algebraMap (K := K) ?_
      rw [← expand_eq_comp_X_pow]
      exact fun h ↦ hr0 ((expand_eq_zero hE).1 h)
    exact (hu.mul_right_eq_zero).1 h1.symm
  have hQ : IsUnit (aeval (AdjoinRoot.root (sPoly K k E p)) (derivative (sPoly K k E p))) :=
    IsUnit.of_mul_eq_one (derivInv (sPoly K k E p) hsep) (by
      rw [mul_comm]; exact derivInv_mul _ hsep)
  have hΦθ : Φ θ = 0 := by
    let _ := SB.diff g hsep
    have hL := deriv_root_eq (fun j ↦ algebraMap K[X] L (p j)) k θ hθ
    have hB := deriv_root_eq (fun j ↦ algebraMap K[X] (SB K k E p) (expand K E (p j))) k SB.Y
      (by rw [SB.Y_pow])
    have hQ' := sPoly_deriv_eq (K := K) (k := k) (E := E) (p := p)
    have hιQ : ι (((k + 1 : ℕ) : L) * θ ^ k + ∑ j ∈ Finset.range (k + 1),
        algebraMap K[X] L (p j) * (j : L) * θ ^ (j - 1)) =
        ((k + 1 : ℕ) : SB K k E p) * SB.Y ^ k + ∑ j ∈ Finset.range (k + 1),
          algebraMap K[X] (SB K k E p) (expand K E (p j)) * (j : SB K k E p) * SB.Y ^ (j - 1) := by
      simp only [map_add, map_mul, map_sum, map_natCast, map_pow, hιθ, hι, expand_eq_comp_X_pow]
    have hcoef : ∀ j, D (algebraMap K[X] (SB K k E p) (expand K E (p j))) =
        ι (algebraMap K[X] L (p j))′ := fun j ↦ by
      have := hpoly (p j)
      simp only [hΦ, hι, ← expand_eq_comp_X_pow, sub_eq_zero] at this
      exact this
    rw [hQ'] at hQ
    have e1 : ι θ′ * (((k + 1 : ℕ) : SB K k E p) * SB.Y ^ k + ∑ j ∈ Finset.range (k + 1),
        algebraMap K[X] (SB K k E p) (expand K E (p j)) * (j : SB K k E p) * SB.Y ^ (j - 1)) =
        -∑ j ∈ Finset.range (k + 1), ι (algebraMap K[X] L (p j))′ * SB.Y ^ j := by
      rw [← hιQ, ← map_mul, hL]
      simp only [map_neg, map_sum, map_mul, map_pow, hιθ]
    have e2 := hB
    have hc' : ∀ j, (algebraMap K[X] (SB K k E p) (expand K E (p j)))′ =
        ι (algebraMap K[X] L (p j))′ := hcoef
    simp only [hc'] at e2
    refine (hQ.mul_left_eq_zero).1 ?_
    show (D (ι θ) - ι θ′) * _ = 0
    rw [hιθ, sub_mul, e1]
    change SB.Y′ * _ - _ = 0
    rw [e2]
    ring
  have hpow : ∀ n : ℕ, Φ (θ ^ n) = 0 := fun n ↦ by
    induction n with
    | zero => simp [hΦ]
    | succ n ih => rw [pow_succ, hmul, ih, hΦθ]; ring
  have hx : x ∈ Submodule.span F (Set.range fun i : Fin (k + 1) ↦ θ ^ (i : ℕ)) := hspan trivial
  have : Φ x = 0 := by
    induction hx using Submodule.span_induction with
    | mem y hy => obtain ⟨i, rfl⟩ := hy; exact hpow i
    | zero => simp [hΦ]
    | add y z _ _ hy hz => rw [hadd, hy, hz, add_zero]
    | smul f y _ hy => rw [Algebra.smul_def, hmul, hF, hy]; ring
  exact sub_eq_zero.1 this
