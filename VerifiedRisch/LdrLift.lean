import VerifiedRisch.LdrBasic
import VerifiedRisch.DenSpecial
import RischTragerBronstein.Liouville.PrimitiveCore
import RischTragerBronstein.Liouville.ExponentialCore

/-!
# From `K(t)` down to `K` in the log-derivative test (DESIGN D7)

With no new constants in `K(t)`:

* `ek_prim`, `ek_exp`: an element of `K` of the form `G′ + q v′ / v` (`G, v ∈ K(t)`) has the same
  form over `K`, up to `c₀ η` with `c₀` constant (`t′ = η`), or up to a rational multiple of `η`
  (`t′ = η t`). This is Liouville's theorem for one level, from RTB.
* `lk_prim`, `lk_exp`: a logarithmic derivative of `K(t)` that lies in `K` is `e′ / e` with
  `e ∈ K`, plus `n η` with `n ∈ ℤ` at an exponential level.
-/

open Polynomial Differential

namespace VerifiedRisch

variable {K : Type*} [Field K] [Differential K] [CharZero K]

local notation "φ" => algebraMap K[X] (RatFunc K)
local notation "ι" => algebraMap K (RatFunc K)

omit [Differential K] [CharZero K] in
lemma phi_C (a : K) : φ (C a) = ι a := by
  rw [RatFunc.algebraMap_C, RatFunc.algebraMap_eq_C]

/-- **Liouville at a primitive level**, for one logarithm. -/
theorem ek_prim (w0 : K) (v : K[X]) (hv : v = C w0)
    (hconst : letI := ratFuncOfDeriv v
      ∀ a : RatFunc K, a′ = 0 → a ∈ Set.range (algebraMap K (RatFunc K)))
    (α : K) (h : letI := ratFuncOfDeriv v; IsE (RatFunc K) (ι α)) :
    ∃ (e c₀ d : K) (q : ℚ), e ≠ 0 ∧ c₀′ = 0 ∧ α = (q : K) * logDeriv e + c₀ * w0 + d′ := by
  subst hv
  let _ := ratFuncOfDeriv (C w0)
  let _ : Differential K[X] := polynomialOfDeriv (C w0)
  have _ := differentialAlgebra_ratFuncOfDeriv (C w0)
  have _ : DifferentialAlgebra K[X] (RatFunc K) := differentialAlgebra_ofFractionRing _ _
  obtain ⟨G, u, q, hu, hG⟩ := h
  have hc := poly_const_of_hconst _ hconst
  have hD : ∀ P : K[X], P′ = implicitDeriv (C w0) P := fun _ ↦ rfl
  obtain ⟨e, c₀, d, he, hc₀, hα⟩ := liouville_primitive_core w0 hD hc {()} (fun _ ↦ (q : K))
    (fun _ ↦ u) (fun _ _ ↦ hu) G α (by
      rw [Finset.sum_singleton, phi_C, phi_C, hG, map_ratCast]; ring)
  refine ⟨e (), c₀, d, q, he () (Finset.mem_singleton_self _), hc₀, ?_⟩
  rw [hα, Finset.sum_singleton]

/-- **Liouville at an exponential level**, for one logarithm. -/
theorem ek_exp (b : K) (v : K[X]) (hv : v = C b * X)
    (hconst : letI := ratFuncOfDeriv v
      ∀ a : RatFunc K, a′ = 0 → a ∈ Set.range (algebraMap K (RatFunc K)))
    (α : K) (h : letI := ratFuncOfDeriv v; IsE (RatFunc K) (ι α)) :
    ∃ (e d : K) (q r : ℚ), e ≠ 0 ∧ α = (q : K) * logDeriv e + (r : K) * b + d′ := by
  subst hv
  let _ := ratFuncOfDeriv (C b * X)
  let _ : Differential K[X] := polynomialOfDeriv (C b * X)
  have _ := differentialAlgebra_ratFuncOfDeriv (C b * X)
  have _ : DifferentialAlgebra K[X] (RatFunc K) := differentialAlgebra_ofFractionRing _ _
  obtain ⟨G, u, q, hu, hG⟩ := h
  have hc := poly_constX_of_hconst _ hconst
  have hD : ∀ P : K[X], P′ = implicitDeriv (C b * X) P := fun _ ↦ rfl
  obtain ⟨e, m, d, he, hα⟩ := liouville_exponential_core b hD hc {()} (fun _ ↦ (q : K))
    (fun _ ↦ u) (fun _ _ ↦ hu) G α (by
      rw [Finset.sum_singleton, phi_C, phi_C, hG, map_ratCast]; ring)
  refine ⟨e (), d, q, q * m (), he () (Finset.mem_singleton_self _), ?_⟩
  rw [hα, Finset.sum_singleton, Finset.sum_singleton]
  push_cast; ring

omit [CharZero K] in
/-- The coefficients of an `IsEC` element of `K(t)`, as constants of `K`, when `K(t)` has no new
constants. -/
lemma isEC_coeffs (v : K[X])
    (hconst : letI := ratFuncOfDeriv v
      ∀ a : RatFunc K, a′ = 0 → a ∈ Set.range (algebraMap K (RatFunc K)))
    (h : RatFunc K) (hE : letI := ratFuncOfDeriv v; IsEC (RatFunc K) h) :
    letI := ratFuncOfDeriv v
    ∃ (G : RatFunc K) (n : ℕ) (κ : Fin n → K) (u : Fin n → RatFunc K), (∀ i, (κ i)′ = 0) ∧
      (∀ i, u i ≠ 0) ∧ h = ∑ i, φ (C (κ i)) * logDeriv (u i) + G′ := by
  let _ := ratFuncOfDeriv v
  have _ := differentialAlgebra_ratFuncOfDeriv v
  obtain ⟨G, l, hl, rfl⟩ := hE
  have hcoef : ∀ i : Fin l.length, ∃ κ : K, ι κ = l[i.1].1 := fun i ↦
    hconst _ (hl _ (List.getElem_mem _)).1
  choose κ hκ using hcoef
  refine ⟨G, l.length, κ, fun i ↦ l[i.1].2, fun i ↦ ?_, fun i ↦ (hl _ (List.getElem_mem _)).2, ?_⟩
  · apply (algebraMap K (RatFunc K)).injective
    rw [← deriv_algebraMap, hκ, (hl _ (List.getElem_mem _)).1, map_zero]
  · rw [← Fin.sum_univ_fun_getElem l fun x ↦ x.1 * logDeriv x.2, add_comm]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ ↦ ?_) rfl
    rw [phi_C, hκ]

/-- **Liouville at a primitive level**, constant coefficients. -/
theorem ekc_prim (w0 : K) (v : K[X]) (hv : v = C w0)
    (hconst : letI := ratFuncOfDeriv v
      ∀ a : RatFunc K, a′ = 0 → a ∈ Set.range (algebraMap K (RatFunc K)))
    (α : K) (h : letI := ratFuncOfDeriv v; IsEC (RatFunc K) (ι α)) :
    ∃ (n : ℕ) (κ e : Fin n → K) (c₀ d : K), (∀ i, (κ i)′ = 0) ∧ (∀ i, e i ≠ 0) ∧ c₀′ = 0 ∧
      α = ∑ i, κ i * logDeriv (e i) + c₀ * w0 + d′ := by
  obtain ⟨G, n, κ, u, hκ, hu, hG⟩ := isEC_coeffs v hconst _ h
  subst hv
  let _ := ratFuncOfDeriv (C w0)
  let _ : Differential K[X] := polynomialOfDeriv (C w0)
  have _ := differentialAlgebra_ratFuncOfDeriv (C w0)
  have _ : DifferentialAlgebra K[X] (RatFunc K) := differentialAlgebra_ofFractionRing _ _
  have hc := poly_const_of_hconst _ hconst
  have hD : ∀ P : K[X], P′ = implicitDeriv (C w0) P := fun _ ↦ rfl
  obtain ⟨e, c₀, d, he, hc₀, hα⟩ := liouville_primitive_core w0 hD hc Finset.univ κ u
    (fun i _ ↦ hu i) G α (by rw [phi_C, hG])
  exact ⟨n, κ, e, c₀, d, hκ, fun i ↦ he i (Finset.mem_univ _), hc₀, hα⟩

/-- **Liouville at an exponential level**, constant coefficients. -/
theorem ekc_exp (b : K) (v : K[X]) (hv : v = C b * X)
    (hconst : letI := ratFuncOfDeriv v
      ∀ a : RatFunc K, a′ = 0 → a ∈ Set.range (algebraMap K (RatFunc K)))
    (α : K) (h : letI := ratFuncOfDeriv v; IsEC (RatFunc K) (ι α)) :
    ∃ (n : ℕ) (κ e : Fin n → K) (c₀ d : K), (∀ i, (κ i)′ = 0) ∧ (∀ i, e i ≠ 0) ∧ c₀′ = 0 ∧
      α = ∑ i, κ i * logDeriv (e i) + c₀ * b + d′ := by
  obtain ⟨G, n, κ, u, hκ, hu, hG⟩ := isEC_coeffs v hconst _ h
  subst hv
  let _ := ratFuncOfDeriv (C b * X)
  let _ : Differential K[X] := polynomialOfDeriv (C b * X)
  have _ := differentialAlgebra_ratFuncOfDeriv (C b * X)
  have _ : DifferentialAlgebra K[X] (RatFunc K) := differentialAlgebra_ofFractionRing _ _
  have hc := poly_constX_of_hconst _ hconst
  have hD : ∀ P : K[X], P′ = implicitDeriv (C b * X) P := fun _ ↦ rfl
  obtain ⟨e, m, d, he, hα⟩ := liouville_exponential_core b hD hc Finset.univ κ u
    (fun i _ ↦ hu i) G α (by rw [phi_C, hG])
  refine ⟨n, κ, e, ∑ i, κ i * m i, d, hκ, fun i ↦ he i (Finset.mem_univ _), ?_, hα⟩
  rw [map_sum]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have hm : ((m i : ℤ) : K)′ = 0 := by
    have := deriv_ratCast (L := K) ((m i : ℤ) : ℚ); rwa [Rat.cast_intCast] at this
  exact deriv_mul_eq_zero (hκ i) hm

/-- **A logarithmic derivative in `K`, primitive level.** -/
theorem lk_prim (w0 : K) (v : K[X]) (hv : v = C w0) (u : RatFunc K) (hu : u ≠ 0) (κ : K)
    (h : letI := ratFuncOfDeriv v; logDeriv u = ι κ) : ∃ e : K, e ≠ 0 ∧ κ = logDeriv e := by
  subst hv
  let _ := ratFuncOfDeriv (C w0)
  let _ : Differential K[X] := polynomialOfDeriv (C w0)
  have _ := differentialAlgebra_ratFuncOfDeriv (C w0)
  have _ : DifferentialAlgebra K[X] (RatFunc K) := differentialAlgebra_ofFractionRing _ _
  have hD : ∀ P : K[X], P′ = implicitDeriv (C w0) P := fun _ ↦ rfl
  obtain ⟨e, he, hp⟩ := logDeriv_sub_isProperFrac hD u hu
  refine ⟨e, he, ?_⟩
  rw [h, phi_C, ← map_sub, ← phi_C] at hp
  have := eq_zero_of_isProperFrac_poly hp (IsFractionRing.injective K[X] (RatFunc K))
  exact sub_eq_zero.mp (C_eq_zero.mp this)

/-- **A logarithmic derivative in `K`, exponential level.** -/
theorem lk_exp (b : K) (v : K[X]) (hv : v = C b * X) (u : RatFunc K) (hu : u ≠ 0) (κ : K)
    (h : letI := ratFuncOfDeriv v; logDeriv u = ι κ) :
    ∃ (e : K) (n : ℤ), e ≠ 0 ∧ κ = logDeriv e + n * b := by
  subst hv
  let _ := ratFuncOfDeriv (C b * X)
  let _ : Differential K[X] := polynomialOfDeriv (C b * X)
  have _ := differentialAlgebra_ratFuncOfDeriv (C b * X)
  have _ : DifferentialAlgebra K[X] (RatFunc K) := differentialAlgebra_ofFractionRing _ _
  have hD : ∀ P : K[X], P′ = implicitDeriv (C b * X) P := fun _ ↦ rfl
  obtain ⟨e, n, he, hp⟩ := logDeriv_sub_isProperFrac_exp hD u hu
  refine ⟨e, n, he, ?_⟩
  rw [h, phi_C, ← map_sub, ← phi_C] at hp
  have := eq_zero_of_isProperFrac_poly hp (IsFractionRing.injective K[X] (RatFunc K))
  exact sub_eq_zero.mp (C_eq_zero.mp this)

end VerifiedRisch
