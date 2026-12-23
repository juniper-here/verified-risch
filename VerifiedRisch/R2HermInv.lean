import VerifiedRisch.R2BoundFin
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.RingTheory.AdjoinRoot

/-!
# Bronstein's Proposition 2.2: the Hermite system is invertible modulo `V`

`L` is a differential field over `K[t]` (`t′ = w`), `b₀, …, b_{n−1}` a basis of the integral
closure `Ō` of `K[t]` in `L` (`hbI`, `hbC`, `hbL`), and `E bₖ′ = Σⱼ Mₖⱼ bⱼ`. For `V` squarefree
with normal irreducible factors (`p ∤ p′`), `U` coprime to `V`, `E Q = U V` and `m ≥ 1`, the
matrix of the Hermite step (`hermMat`)

  `Nⱼₖ = −m U V′ δⱼₖ + Q Mₖⱼ`

has a determinant coprime to `V` (`hermMat_det_coprime`): Hermite's linear system can be solved
modulo `V` by the adjugate, without factoring.

The proof (after Bronstein 1990, Prop. 2.2) goes through the places of `L`. If an irreducible
`p ∣ V` divided `det N`, a non-zero solution of `N B ≡ 0 (mod p)` gives `h = Σ Bₖ bₖ ∈ Ō` with
`h ∉ p Ō`, so some place `v` over `p` (ramification `r`) has `ord_v h = κ < r`. Then
`g = h / V^m` has order `κ − m r ≠ 0`, so by the order formula at a normal place
(`normal_logDeriv`) `ord_v(p g′) = ord_v g`, and `X = U V^(m+1) g′` has order `κ < r`. But
`X = Σⱼ (U V Bⱼ′ + (N B)ⱼ) bⱼ` (`hermX_eq`) has coefficients divisible by `p`, so `X ∈ p Ō` has
order at least `r`.
-/

open Polynomial Differential IsDedekindDomain WithZero Matrix

set_option linter.unusedSectionVars false

namespace VerifiedRisch.R2

variable {K : Type*} [Field K] [Differential K] [CharZero K] {L : Type*} [Field L]
  [Algebra K[X] L] [Differential L] [FaithfulSMul K[X] L]

attribute [local instance] algKL towerKL

local notation "BF" => integralClosure K[X] L
local notation "alg" => algebraMap K[X] L

/-- **The matrix of a Hermite step**: `Nⱼₖ = −m U V′ δⱼₖ + Q Mₖⱼ` (`V′` for `t′ = w`). -/
noncomputable def hermMat {n : ℕ} (w Q U V : K[X]) (Mx : Fin n → Fin n → K[X]) (m : ℕ) :
    Matrix (Fin n) (Fin n) K[X] :=
  fun j k ↦ (if j = k then -((m : K[X]) * U * implicitDeriv w V) else 0) + Q * Mx k j

variable (w : K[X])
  (hD : ∀ p : K[X], (algebraMap K[X] L p)′ = algebraMap K[X] L (implicitDeriv w p))
  {n : ℕ} (b : Fin n → L)
include hD

/-- **The Hermite identity**: for `h = Σ Bₖ bₖ` and `E Q = U V`,
`U V^(m+1) (h / V^m)′ = Σⱼ (U V Bⱼ′ + (N B)ⱼ) bⱼ`. -/
lemma hermX_eq (E Q U V : K[X]) (Mx : Fin n → Fin n → K[X])
    (hEM : ∀ k, alg E * (b k)′ = ∑ j, alg (Mx k j) * b j) (hQ : E * Q = U * V)
    (hV0 : V ≠ 0) {m : ℕ} (hm : 1 ≤ m) (B : Fin n → K[X]) :
    alg U * alg V ^ (m + 1) * ((∑ k, alg (B k) * b k) / alg V ^ m)′ =
      ∑ j, alg (U * V * implicitDeriv w (B j) + (hermMat w Q U V Mx m *ᵥ B) j) * b j := by
  set h := ∑ k, alg (B k) * b k with hh
  have hV : alg V ≠ 0 := (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective K[X] L)).2 hV0
  set g := h / alg V ^ m with hg
  have hgh : g * alg V ^ m = h := div_mul_cancel₀ _ (pow_ne_zero _ hV)
  have hd := congrArg (fun x ↦ x′) hgh
  simp only [Derivation.leibniz, Derivation.leibniz_pow, hD, smul_eq_mul, nsmul_eq_mul] at hd
  -- `U V^(m+1) g′ = U V h′ − m U V′ h`
  have hX : alg U * alg V ^ (m + 1) * g′ =
      alg U * alg V * h′ - (m : L) * alg U * alg (implicitDeriv w V) * h := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (by omega : m ≠ 0)
    rw [← hd, ← hgh]
    simp only [Nat.add_sub_cancel]
    push_cast
    ring
  -- `h′ = Σ Bₖ′ bₖ + Σ Bₖ bₖ′`
  have hh' : h′ = ∑ k, (alg (implicitDeriv w (B k)) * b k + alg (B k) * (b k)′) := by
    rw [hh, map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Derivation.leibniz, hD, smul_eq_mul, smul_eq_mul]; ring
  -- `U V bₖ′ = Q Σⱼ Mₖⱼ bⱼ`
  have hUV : ∀ k, alg U * alg V * (b k)′ = alg Q * ∑ j, alg (Mx k j) * b j := fun k ↦ by
    rw [← hEM k, ← map_mul, ← hQ, map_mul]; ring
  rw [hX, hh', Finset.mul_sum, Finset.mul_sum]
  simp only [mul_add, Finset.sum_add_distrib]
  have e1 : ∀ k, alg U * alg V * (alg (B k) * (b k)′) =
      alg (B k) * (alg Q * ∑ j, alg (Mx k j) * b j) := fun k ↦ by
    rw [← hUV k]; ring
  simp only [e1, Finset.mul_sum]
  rw [Finset.sum_comm (f := fun k j ↦ alg (B k) * (alg Q * (alg (Mx k j) * b j)))]
  simp only [Matrix.mulVec, dotProduct, hermMat, map_add, map_mul, add_mul, map_sum,
    Finset.sum_add_distrib, Finset.sum_mul, ite_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true, map_neg, neg_mul, map_natCast]
  rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [show ∑ x, alg (B x) * (alg Q * (alg (Mx x j) * b j)) =
    ∑ i, alg Q * alg (Mx i j) * alg (B i) * b j from Finset.sum_congr rfl fun _ _ ↦ by ring]
  ring

variable [IsDedekindDomain (integralClosure K[X] L)] [Module.Finite K[X] (integralClosure K[X] L)]
  [IsFractionRing (integralClosure K[X] L) L]

variable
  (hbI : ∀ y : Fin n → K[X], ∑ i, algebraMap K[X] L (y i) * b i ∈ integralClosure K[X] L)
  (hbC : ∀ x : L, IsIntegral K[X] x → ∃ y : Fin n → K[X], x = ∑ i, algebraMap K[X] L (y i) * b i)
  (hbL : ∀ y : Fin n → K[X], ∑ i, algebraMap K[X] L (y i) * b i = 0 → ∀ i, y i = 0)
include hbI hbC hbL

/-- **Bronstein's Proposition 2.2**: the determinant of the Hermite system is coprime to `V`. -/
theorem hermMat_det_coprime (E Q U V : K[X]) (Mx : Fin n → Fin n → K[X])
    (hEM : ∀ k, alg E * (b k)′ = ∑ j, alg (Mx k j) * b j) (hQ : E * Q = U * V)
    (hV : Squarefree V) (hVn : ∀ p : K[X], Irreducible p → p ∣ V → ¬ p ∣ implicitDeriv w p)
    (hUV : IsCoprime U V) {m : ℕ} (hm : 1 ≤ m) :
    IsCoprime (hermMat w Q U V Mx m).det V := by
  classical
  have hV0 : V ≠ 0 := hV.ne_zero
  refine isCoprime_of_irreducible_dvd (fun h ↦ hV0 h.2) fun p hp hpd hpV ↦ ?_
  have hp0 : p ≠ 0 := hp.ne_zero
  have : Fact (Irreducible p) := ⟨hp⟩
  -- a non-zero solution modulo `p`
  set N := hermMat w Q U V Mx m
  have hdet : (N.map (AdjoinRoot.mk p)).det = 0 := by
    rw [show N.map (AdjoinRoot.mk p) = (AdjoinRoot.mk p).mapMatrix N from rfl, ← RingHom.map_det,
      AdjoinRoot.mk_eq_zero]
    exact hpd
  obtain ⟨v0, hv0, hNv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet
  set B : Fin n → K[X] := fun k ↦ Function.surjInv (AdjoinRoot.mk_surjective (g := p)) (v0 k)
  have hB : ∀ k, AdjoinRoot.mk p (B k) = v0 k := fun k ↦
    Function.surjInv_eq (AdjoinRoot.mk_surjective (g := p)) _
  obtain ⟨k0, hk0⟩ : ∃ k0, ¬ p ∣ B k0 := by
    by_contra hall
    push Not at hall
    exact hv0 (funext fun k ↦ by rw [← hB, AdjoinRoot.mk_eq_zero.2 (hall k)]; rfl)
  have hNB : ∀ j, p ∣ (N *ᵥ B) j := fun j ↦ by
    rw [← AdjoinRoot.mk_eq_zero, RingHom.map_mulVec,
      show (AdjoinRoot.mk p ∘ B) = v0 from funext hB, hNv]; rfl
  -- `h = Σ Bₖ bₖ` is integral, not in `p Ō`
  set h := ∑ k, alg (B k) * b k with hh
  have hh0 : h ≠ 0 := fun h0 ↦ hk0 (by rw [hbL B h0 k0]; exact dvd_zero _)
  have hnot : ¬ IsIntegral K[X] (h / alg p) := by
    intro hint
    obtain ⟨y, hy⟩ := hbC _ hint
    have hpL : alg p ≠ 0 := (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective K[X] L)).2 hp0
    have h2 : ∑ i, alg (B i - p * y i) * b i = 0 := by
      have : h = alg p * ∑ i, alg (y i) * b i := by rw [← hy]; field_simp
      simp only [map_sub, map_mul, sub_mul, Finset.sum_sub_distrib]
      rw [← hh, this, Finset.mul_sum]
      simp only [mul_assoc, sub_self]
    have := hbL _ h2 k0
    exact hk0 ⟨y k0, by linear_combination this⟩
  -- a place `v` over `p` where `h / p` has a pole
  obtain ⟨v, hv⟩ : ∃ v : HeightOneSpectrum BF, ¬ v.valuation L (h / alg p) ≤ 1 := by
    by_contra hall
    push Not at hall
    obtain ⟨⟨y, hy⟩, hyx⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one L _ hall
    exact hnot (hyx ▸ hy)
  have hvh : v.valuation L h ≤ 1 := v.valuation_le_one (K := L) ⟨h, hbI B⟩
  have hpv : algebraMap K[X] BF p ∈ v.asIdeal := by
    by_contra hn
    have h1 : v.valuation L (alg p) = 1 := (v.valuation_eq_one_iff_notMem (K := L)).2 hn
    exact hv (by rw [map_div₀, h1, div_one]; exact hvh)
  -- the places below and the ramification index
  obtain ⟨p1, hp1, hcomap1⟩ := exists_prime_below v
  have hcomap : ∀ q : K[X], algebraMap K[X] BF q ∈ v.asIdeal ↔ p ∣ q := by
    have hass : Associated p1 p := hp1.associated_of_dvd hp ((hcomap1 p).1 hpv)
    intro q
    rw [hcomap1 q]
    exact hass.dvd_iff_dvd_left
  obtain ⟨r, hr0, hr⟩ := exists_ram v p hp0 hpv
  -- the order `κ` of `h`, with `κ < r`
  have hvh0 : v.valuation L h ≠ 0 := (Valuation.ne_zero_iff _).2 hh0
  set κ := -log (v.valuation L h) with hκ
  have hvhκ : v.valuation L h = exp (-κ) := by rw [hκ, neg_neg, exp_log hvh0]
  have hκr : κ < r := by
    by_contra hle
    push Not at hle
    refine hv ?_
    rw [map_div₀, hvhκ, hr, div_le_one₀ (by simp), exp_le_exp]
    omega
  -- the valuations of `V` and `U`
  obtain ⟨V1, hV1⟩ := hpV
  have hpV1 : ¬ p ∣ V1 := fun ⟨s, hs⟩ ↦ hp.not_isUnit (hV p ⟨s, by rw [hV1, hs]; ring⟩)
  have hvV : v.valuation L (alg V) = exp (-r) := by
    have := val_poly v p hpv r hr hcomap 1 hpV1
    rw [pow_one, ← hV1, Nat.cast_one, one_mul] at this
    exact this
  have hpU : ¬ p ∣ U := fun h ↦ hp.not_isUnit (hUV.isUnit_of_dvd' h ⟨V1, hV1⟩)
  have hvU : v.valuation L (alg U) = 1 := val_poly_unit v p hpv hcomap hpU
  have hnorm : v.valuation L (alg (implicitDeriv w p)) = 1 :=
    val_poly_unit v p hpv hcomap (hVn p hp ⟨V1, hV1⟩)
  -- `g = h / V^m` has order `κ − m r ≠ 0`
  have hVL : alg V ≠ 0 := (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective K[X] L)).2 hV0
  set g := h / alg V ^ m with hg
  have hg0 : g ≠ 0 := div_ne_zero hh0 (pow_ne_zero _ hVL)
  have hvg : v.valuation L g = exp (-(κ - m * r)) := by
    rw [hg, map_div₀, map_pow, hvhκ, hvV, ← exp_nsmul, ← exp_sub]
    congr 1; simp only [nsmul_eq_mul]; ring
  have hmm0 : κ - m * r ≠ 0 := by
    have : (1 : ℤ) ≤ m := by exact_mod_cast hm
    nlinarith
  have hL := normal_logDeriv v w hD p hp0 hpv r hr hg0 _ hvg hmm0 hr0.ne' hnorm
  -- so `p g′` has the order of `g`, and `p X` has order `r + κ`
  have hpg : v.valuation L (alg p * g′) = exp (-(κ - m * r)) := by
    have : alg p * g′ = (alg p * logDeriv g) * g := by rw [logDeriv]; field_simp
    rw [this, Valuation.map_mul, hL, one_mul, hvg]
  set X := alg U * alg V ^ (m + 1) * g′ with hX
  have hvX : v.valuation L (alg p * X) = exp (-(r + κ)) := by
    have : alg p * X = alg U * alg V ^ (m + 1) * (alg p * g′) := by rw [hX]; ring
    rw [this, Valuation.map_mul, Valuation.map_mul, map_pow, hvU, hvV, hpg, one_mul,
      ← exp_nsmul, ← exp_add]
    congr 1; simp only [nsmul_eq_mul]; push_cast; ring
  -- but `X ∈ p Ō`
  have hXe := hermX_eq w hD b E Q U V Mx hEM hQ hV0 hm B
  rw [← hh, ← hg, ← hX] at hXe
  have hcoef : ∀ j, p ∣ U * V * implicitDeriv w (B j) + (N *ᵥ B) j := fun j ↦
    dvd_add ⟨U * V1 * implicitDeriv w (B j), by rw [hV1]; ring⟩ (hNB j)
  choose c hc using hcoef
  have hXp : X = alg p * ∑ j, alg (c j) * b j := by
    rw [hXe, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hc j, map_mul]; ring
  have hle : v.valuation L (alg p * X) ≤ exp (-(r + r)) := by
    rw [hXp, ← mul_assoc, Valuation.map_mul, Valuation.map_mul, hr, ← exp_add]
    have h1 := v.valuation_le_one (K := L) ⟨_, hbI c⟩
    calc exp (-r + -r) * v.valuation L (∑ j, alg (c j) * b j) ≤ exp (-r + -r) * 1 :=
          mul_le_mul_right h1 _
      _ = exp (-(r + r)) := by rw [mul_one]; congr 1; ring
  rw [hvX, exp_le_exp] at hle
  omega

end VerifiedRisch.R2
