import VerifiedRisch.ParamForm
import VerifiedRisch.ParamPower
import RischTragerBronstein.Algebraic.LaurentDeriv
import RischTragerBronstein.Curves.Puiseux

/-!
# Elementary integrals of Laurent series in a parameter

`E` is a differential field whose constants are an algebraically closed field `k`. On `E⸨X⸩` the derivation acts on each coefficient, so the parameter `X`
is a constant.

**`liouvilleForm_coeff`**: if `F ∈ E⸨X⸩` has an elementary integral, over any extension of `E⸨X⸩` and with any constants there, then its coefficient of `X⁰`
has a Liouville form over `E`. So a function that has no elementary integral at one value of the parameters has none for symbolic parameters either.

The proof: the algebraic constants of an elementary integral are Puiseux series over `k`, so that `X ↦ Xᴺ` brings the Liouville form into `E⸨X⸩`
(`exists_ram_splits`); there each term `c u′/u` has the coefficient `c₀ u₀′/u₀ + w′` (`liouvilleForm_coeff_log`), as `u = Xᵐ u₀ Q` with `Q(0) = 1`, and `Q` has a
logarithm in `E⟦X⟧`.
-/

open HahnSeries PowerSeries LaurentSeries Differential Finset

noncomputable section
open Curves (LiouvilleFormE liouvilleFormE_deriv)

namespace VerifiedRisch.Ser

universe u

section Diff

variable {E : Type*} [Field E] [Differential E]

/-- The derivation on each coefficient, as an additive homomorphism. -/
def coefHom : E⸨X⸩ →+ E⸨X⸩ where
  toFun x := x.map (Differential.deriv (R := E))
  map_zero' := by ext n; exact map_zero _
  map_add' x y := by ext n; exact map_add _ _ _

@[simp] theorem coeff_coefHom (x : E⸨X⸩) (n : ℤ) : (coefHom x).coeff n = (x.coeff n)′ := rfl

theorem support_coefHom (x : E⸨X⸩) : (coefHom x).support ⊆ x.support := fun n hn h ↦ hn (by
  change (x.coeff n)′ = 0
  rw [show x.coeff n = 0 from h, map_zero])

theorem coefHom_mul (x y : E⸨X⸩) : coefHom (x * y) = x * coefHom y + y * coefHom x := by
  ext n
  rw [coeff_coefHom, coeff_add, mul_comm y, HahnSeries.coeff_mul, coeff_mul_right' y.isPWO_support (support_coefHom y),
    coeff_mul_left' x.isPWO_support (support_coefHom x), map_sum, ← sum_add_distrib]
  refine sum_congr rfl fun ij _ ↦ ?_
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, coeff_coefHom, coeff_coefHom]
  ring

attribute [-instance] HahnSeries.powerSeriesAlgebra in
/-- **The derivation on `E⸨X⸩` that acts on each coefficient.** -/
instance instDifferential : Differential E⸨X⸩ :=
  ⟨Derivation.mk' (AddMonoidHom.toIntLinearMap coefHom) coefHom_mul⟩

theorem coeff_deriv (x : E⸨X⸩) (n : ℤ) : (x′).coeff n = (x.coeff n)′ := rfl

theorem deriv_mul (x y : E⸨X⸩) : (x * y)′ = x * y′ + y * x′ := coefHom_mul x y

theorem deriv_ofPS (F : E⟦X⟧) : (ofPowerSeries ℤ E F)′ = ofPowerSeries ℤ E (D F) := by
  ext n
  rw [coeff_deriv, LaurentSeries.coeff_ofPS, LaurentSeries.coeff_ofPS]
  split_ifs
  · rw [coeff_D]
  · exact map_zero _

end Diff

/-! ### The substitution `X ↦ Xᴺ` -/

section Ram

variable {R S : Type*} [CommRing R] [CommRing S] {N : ℕ}

/-- The substitution `X ↦ Xᴺ`. -/
def ram (R : Type*) [CommRing R] (hN : N ≠ 0) : R⸨X⸩ →+* R⸨X⸩ :=
  embDomainRingHom (AddMonoidHom.mulLeft (N : ℤ)) (mul_right_injective₀ (by exact_mod_cast hN)) fun _ _ ↦
    mul_le_mul_iff_right₀ (by exact_mod_cast Nat.pos_of_ne_zero hN)

theorem coeff_ram (hN : N ≠ 0) (x : R⸨X⸩) (n : ℤ) : (ram R hN x).coeff (N * n) = x.coeff n :=
  embDomain_coeff (f := ⟨⟨AddMonoidHom.mulLeft (N : ℤ), _⟩, _⟩)

theorem coeff_ram_of_not_dvd (hN : N ≠ 0) (x : R⸨X⸩) {n : ℤ} (h : ¬ (N : ℤ) ∣ n) : (ram R hN x).coeff n = 0 :=
  embDomain_of_notMem_range fun ⟨m, hm⟩ ↦ h ⟨m, hm.symm⟩

theorem coeff_zero_ram (hN : N ≠ 0) (x : R⸨X⸩) : (ram R hN x).coeff 0 = x.coeff 0 := by
  simpa using coeff_ram hN x 0

theorem ram_deriv {E : Type*} [Field E] [Differential E] (hN : N ≠ 0) (x : E⸨X⸩) : (ram E hN x)′ = ram E hN x′ := by
  ext n
  rw [coeff_deriv]
  by_cases h : (N : ℤ) ∣ n
  · obtain ⟨m, rfl⟩ := h; rw [coeff_ram, coeff_ram, coeff_deriv]
  · rw [coeff_ram_of_not_dvd hN _ h, coeff_ram_of_not_dvd hN _ h, map_zero]

theorem ram_ofPS (hN : N ≠ 0) (F : R⟦X⟧) : ram R hN (ofPowerSeries ℤ R F) = ofPowerSeries ℤ R (PowerSeries.expand N hN F) := by
  ext n
  by_cases h : (N : ℤ) ∣ n
  · obtain ⟨m, rfl⟩ := h
    rw [coeff_ram]
    rcases lt_or_ge m 0 with hm | hm
    · rw [ofPowerSeries_apply, ofPowerSeries_apply, embDomain_of_notMem_range, embDomain_of_notMem_range] <;> rintro ⟨i, hi⟩
      · have hN' : (0 : ℤ) < N := by exact_mod_cast Nat.pos_of_ne_zero hN
        have := mul_neg_of_pos_of_neg hN' hm
        change (i : ℤ) = _ at hi; omega
      · change (i : ℤ) = _ at hi; omega
    · lift m to ℕ using hm
      rw [ofPowerSeries_apply_coeff, ← Nat.cast_mul, ofPowerSeries_apply_coeff, PowerSeries.coeff_expand_mul]
  · rw [coeff_ram_of_not_dvd hN _ h]
    rcases lt_or_ge n 0 with hm | hm
    · rw [ofPowerSeries_apply, embDomain_of_notMem_range]; rintro ⟨i, hi⟩; change (i : ℤ) = _ at hi; omega
    · lift n to ℕ using hm
      rw [ofPowerSeries_apply_coeff, PowerSeries.coeff_expand_of_not_dvd _ _ _ (by exact_mod_cast h)]

/-- A map on each coefficient. -/
def coefMap (f : R →+* S) : R⸨X⸩ →+* S⸨X⸩ where
  toFun x := x.map f
  map_one' := by ext n; change f ((1 : R⸨X⸩).coeff n) = _; rw [HahnSeries.coeff_one, HahnSeries.coeff_one]; split_ifs <;> simp
  map_mul' x y := HahnSeries.map_mul (f : R →ₙ+* S)
  map_zero' := by ext n; exact map_zero f
  map_add' x y := by ext n; exact map_add f _ _

theorem coeff_coefMap (f : R →+* S) (x : R⸨X⸩) (n : ℤ) : (coefMap f x).coeff n = f (x.coeff n) := rfl

theorem ram_coefMap (hN : N ≠ 0) (f : R →+* S) (x : R⸨X⸩) : ram S hN (coefMap f x) = coefMap f (ram R hN x) := by
  ext n
  by_cases h : (N : ℤ) ∣ n
  · obtain ⟨m, rfl⟩ := h; rw [coeff_ram, coeff_coefMap, coeff_coefMap, coeff_ram]
  · rw [coeff_ram_of_not_dvd hN _ h, coeff_coefMap, coeff_ram_of_not_dvd hN _ h, map_zero]

end Ram

/-! ### Splitting after a substitution -/

section Split

variable {k : Type*} [Field k] [CharZero k] [IsAlgClosed k]

/-- **A monic polynomial over `k⸨X⸩` splits after some substitution `X ↦ Xᴺ`.** -/
theorem exists_ram_splits {q : Polynomial k⸨X⸩} (hq : q.Monic) : ∃ (N : ℕ) (hN : N ≠ 0), (q.map (ram k hN)).Splits := by
  classical
  obtain ⟨⟨b, hb⟩, h⟩ := IsLocalization.exist_integer_multiples_of_finset (nonZeroDivisors k⟦X⟧) (q.support.image q.coeff)
  have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
  have hint (i : ℕ) : ∃ c, algebraMap k⟦X⟧ k⸨X⸩ c = algebraMap k⟦X⟧ k⸨X⸩ b * q.coeff i := by
    by_cases hi : q.coeff i = 0
    · exact ⟨0, by rw [hi, map_zero, mul_zero]⟩
    · obtain ⟨c, hc⟩ := h _ (mem_image_of_mem _ (Polynomial.mem_support_iff.2 hi))
      exact ⟨c, by rw [hc, Algebra.smul_def]⟩
  set β := algebraMap k⟦X⟧ k⸨X⸩ b
  have hβ : β ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective k⟦X⟧ k⸨X⸩)).2 hb0
  have hl : q.scaleRoots β ∈ Polynomial.lifts (algebraMap k⟦X⟧ k⸨X⸩) := (Polynomial.lifts_iff_coeff_lifts _).2 fun i ↦ by
    rw [Polynomial.coeff_scaleRoots]
    rcases lt_trichotomy i q.natDegree with hi | rfl | hi
    · obtain ⟨c, hc⟩ := hint i
      obtain ⟨m, hm⟩ : ∃ m, q.natDegree - i = m + 1 := ⟨q.natDegree - i - 1, by omega⟩
      exact ⟨c * b ^ m, by rw [hm, map_mul, map_pow, hc]; ring⟩
    · exact ⟨1, by rw [map_one, hq.coeff_natDegree, Nat.sub_self, pow_zero, one_mul]⟩
    · exact ⟨0, by rw [map_zero, Polynomial.coeff_eq_zero_of_natDegree_lt hi, zero_mul]⟩
  obtain ⟨H, hH, -, hHm⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hl ((Polynomial.monic_scaleRoots_iff β).2 hq)
  obtain ⟨N, hN, l, -, hl⟩ := Puiseux.puiseux_split _ H hHm rfl
  refine ⟨N, hN, ?_⟩
  have h1 : ((q.map (ram k hN)).scaleRoots (ram k hN β)).Splits := by
    rw [← Polynomial.map_scaleRoots _ _ _ (by rw [hq.leadingCoeff, map_one]; exact one_ne_zero), ← hH, Polynomial.map_map,
      show (ram k hN).comp (algebraMap k⟦X⟧ k⸨X⸩) = (algebraMap k⟦X⟧ k⸨X⸩).comp (Puiseux.ex N) from RingHom.ext fun F ↦ by
        rw [RingHom.comp_apply, RingHom.comp_apply, Puiseux.ex_apply hN]; exact ram_ofPS hN F,
      ← Polynomial.map_map, hl, Polynomial.map_list_prod]
    refine Polynomial.Splits.listProd fun p hp ↦ ?_
    simp only [List.mem_map] at hp
    obtain ⟨_, ⟨r, _, rfl⟩, rfl⟩ := hp
    rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
    exact Polynomial.Splits.X_sub_C _
  have h2 := h1.scaleRoots (ram k hN β)⁻¹
  rwa [← Polynomial.scaleRoots_mul, mul_inv_cancel₀ ((map_ne_zero _).2 hβ), Polynomial.scaleRoots_one] at h2

end Split

/-! ### The coefficient of `X⁰` -/

section Main

variable {E : Type*} [Field E] [Differential E] [CharZero E]

/-- **The coefficient of `X⁰` of `c u′/u`** has a Liouville form over `E`. -/
theorem liouvilleForm_coeff_log {c u : E⸨X⸩} (hc : c′ = 0) (hu : u ≠ 0) : LiouvilleFormE ((c * logDeriv u).coeff 0) := by
  have hc0 (n : ℤ) : (c.coeff n)′ = 0 := by rw [← coeff_deriv, hc, HahnSeries.coeff_zero]
  set P := u.powerSeriesPart with hP
  have hPu : single u.order (1 : E) * ofPowerSeries ℤ E P = u := single_order_mul_powerSeriesPart u
  have hs : (single u.order (1 : E) : E⸨X⸩)′ = 0 := by
    ext n
    rw [coeff_deriv, HahnSeries.coeff_single, HahnSeries.coeff_zero]
    split_ifs <;> simp
  have hP0 : PowerSeries.constantCoeff P ≠ 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, hP, powerSeriesPart_coeff, Nat.cast_zero, add_zero]
    exact fun h ↦ hu (HahnSeries.coeff_order_eq_zero.1 h)
  set g := PowerSeries.constantCoeff P
  have hg : (PowerSeries.C g : E⟦X⟧) * PowerSeries.C g⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ hP0, map_one]
  obtain ⟨L, -, hL, -⟩ := exists_log (U := PowerSeries.C g⁻¹ * P) (g := 0) (by simp [hP0, g]) (by simp [hP0, g, logDeriv])
  have hD (a : E) : D (PowerSeries.C a : E⟦X⟧) = PowerSeries.C a′ := by
    ext n; rw [coeff_D, PowerSeries.coeff_C, PowerSeries.coeff_C]; split_ifs <;> simp
  have key : P * (PowerSeries.C (logDeriv g) + D L) = D P := by
    have h1 : P = PowerSeries.C g * (PowerSeries.C g⁻¹ * P) := by rw [← mul_assoc, hg, one_mul]
    have h2 := congrArg D h1
    rw [D_mul, ← hL, hD] at h2
    rw [h2, mul_add, logDeriv, div_eq_mul_inv, map_mul]
    linear_combination (- P * D L) * hg
  have h0 : ofPowerSeries ℤ E P ≠ 0 := by rintro h; rw [h, mul_zero] at hPu; exact hu hPu.symm
  have h3 : logDeriv u = HahnSeries.C (logDeriv g) + (ofPowerSeries ℤ E L)′ := by
    rw [← hPu, logDeriv, deriv_mul, hs, mul_zero, add_zero,
      mul_div_mul_left _ _ (by rintro h; rw [h, zero_mul] at hPu; exact hu hPu.symm), div_eq_iff h0, deriv_ofPS, deriv_ofPS, ← ofPowerSeries_C, ← map_add,
      ← map_mul, ← key, mul_comm]
  rw [h3, mul_add, coeff_add, mul_comm c, HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, smul_eq_mul, mul_comm (logDeriv g)]
  refine (LiouvilleFormE.log (hc0 0) hP0).add ?_
  rw [show c * (ofPowerSeries ℤ E L)′ = (c * ofPowerSeries ℤ E L)′ by rw [deriv_mul, hc, mul_zero, add_zero], coeff_deriv]
  exact liouvilleFormE_deriv _

end Main

/-- **An elementary integral with a symbolic parameter gives one at the value `0` of the parameter**: if `F ∈ E⸨X⸩` has an elementary integral, then its
coefficient of `X⁰` has a Liouville form over `E`. The constants of `E` are an algebraically closed field `k`. -/
theorem liouvilleForm_coeff {k E : Type u} [Field k] [CharZero k] [IsAlgClosed k] [Field E] [Differential E] [CharZero E] (i : k →+* E)
    (hi : ∀ a : E, a′ = 0 ↔ a ∈ i.range) {F : E⸨X⸩} (h : HasElementaryIntegral F) : LiouvilleFormE (F.coeff 0) := by
  have : CharZero E⸨X⸩ := charZero_of_injective_algebraMap (algebraMap E E⸨X⸩).injective
  obtain ⟨σ, hσ, v, L, hL, e⟩ := exists_liouvilleForm_map h (K := E⸨X⸩) (fun σ ↦ ∀ x : E⸨X⸩, (σ x).coeff 0 = x.coeff 0) fun p hp h0 ↦ by
    have hr (n : ℕ) : p.coeff n ∈ (coefMap i).range := by
      have h1 (m : ℤ) : (p.coeff n).coeff m ∈ i.range := (hi _).1 (by
        rw [← coeff_deriv, ← coeff_mapCoeffs, h0, Polynomial.coeff_zero, HahnSeries.coeff_zero])
      choose c hc using h1
      refine ⟨⟨c, (p.coeff n).isPWO_support.mono fun m hm h ↦ hm ?_⟩, HahnSeries.ext (funext hc)⟩
      have := hc m
      rw [show (p.coeff n).coeff m = 0 from h] at this
      exact i.injective (this.trans (map_zero i).symm)
    obtain ⟨q, rfl, -, hq⟩ := Polynomial.lifts_and_natDegree_eq_and_monic ((Polynomial.lifts_iff_coeff_lifts p).2 hr) hp
    obtain ⟨N, hN, hs⟩ := exists_ram_splits hq
    refine ⟨ram E hN, coeff_zero_ram hN, ram_deriv hN, ?_⟩
    rw [Polynomial.map_map, show (ram E hN).comp (coefMap i) = (coefMap i).comp (ram k hN) from RingHom.ext (ram_coefMap hN i), ← Polynomial.map_map]
    exact hs.map _
  rw [← hσ, e, coeff_add, coeff_deriv]
  refine (liouvilleFormE_deriv _).add ?_
  clear e
  induction L with
  | nil => exact .zero
  | cons p L ih =>
    rw [List.map_cons, List.sum_cons, coeff_add]
    exact (liouvilleForm_coeff_log (hL p List.mem_cons_self).1 (hL p List.mem_cons_self).2).add (ih fun q hq ↦ hL q (List.mem_cons_of_mem _ hq))

end VerifiedRisch.Ser
