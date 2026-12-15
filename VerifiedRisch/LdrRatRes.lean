import VerifiedRisch.LdrStep

/-!
# Rational residues at every factor (DESIGN D7)

`RatRes w R h`: for the derivation of `K(t)` with `t′ = w`, `h` has a rational residue (and at most
a simple pole) at every irreducible factor of `R`. The residue step of the log-derivative test
succeeds exactly on such elements; once the constants need not be rational, the test first cuts
its search down to them.
-/

open Polynomial Differential

namespace VerifiedRisch

variable {K : Type*} [Field K] [Differential K]

local notation "φ" => algebraMap K[X] (RatFunc K)

/-- Rational residues of `h` at every irreducible factor of `R`, for `t′ = w`. -/
def RatRes (w R : K[X]) (h : RatFunc K) : Prop :=
  letI : Differential K[X] := polynomialOfDeriv w
  letI : Differential (RatFunc K) := ratFuncOfDeriv w
  haveI : DifferentialAlgebra K[X] (RatFunc K) := differentialAlgebra_ofFractionRing _ _
  ∀ p : K[X], (hp : Irreducible p) → p ∣ R → ∃ q : ℚ, Res p hp.prime h q

/-- A constant does not change the residues. -/
lemma ratRes_add_const (w R : K[X]) (h : RatFunc K) (c : K) :
    RatRes w R (h + φ (C c)) ↔ RatRes w R h := by
  let _ : Differential K[X] := polynomialOfDeriv w
  let _ : Differential (RatFunc K) := ratFuncOfDeriv w
  have _ : DifferentialAlgebra K[X] (RatFunc K) := differentialAlgebra_ofFractionRing _ _
  have hc : ∀ (p : K[X]) (hp : Prime p), Res p hp (φ (C c)) 0 := fun p hp ↦
    res_of_mem hp (algebraMap_mem_regularAt hp (C c))
  constructor
  · intro h' p hp hpR
    obtain ⟨q, e⟩ := h' p hp hpR
    exact ⟨q, by simpa using res_sub hp.prime e (hc p hp.prime)⟩
  · intro h' p hp hpR
    obtain ⟨q, e⟩ := h' p hp hpR
    exact ⟨q, by simpa using res_add hp.prime e (hc p hp.prime)⟩

/-- Rational residues are closed under rational combinations. -/
lemma ratRes_add [CharZero K] {w R : K[X]} {h₁ h₂ : RatFunc K} (e₁ : RatRes w R h₁)
    (e₂ : RatRes w R h₂) : RatRes w R (h₁ + h₂) := by
  let _ : Differential K[X] := polynomialOfDeriv w
  let _ : Differential (RatFunc K) := ratFuncOfDeriv w
  have _ : DifferentialAlgebra K[X] (RatFunc K) := differentialAlgebra_ofFractionRing _ _
  intro p hp hpR
  obtain ⟨q₁, f₁⟩ := e₁ p hp hpR
  obtain ⟨q₂, f₂⟩ := e₂ p hp hpR
  exact ⟨q₁ + q₂, by simpa using res_add hp.prime f₁ f₂⟩

lemma ratRes_qsmul [CharZero K] {w R : K[X]} (a : ℚ) {h : RatFunc K} (e : RatRes w R h) :
    RatRes w R ((a : RatFunc K) * h) := by
  let _ : Differential K[X] := polynomialOfDeriv w
  let _ : Differential (RatFunc K) := ratFuncOfDeriv w
  have _ : DifferentialAlgebra K[X] (RatFunc K) := differentialAlgebra_ofFractionRing _ _
  intro p hp hpR
  obtain ⟨q, f⟩ := e p hp hpR
  refine ⟨a * q, ?_⟩
  have := res_smul hp.prime (a : K) f
  rw [RatFunc.algebraMap_C, ← RatFunc.algebraMap_eq_C, map_ratCast] at this
  simpa using this

lemma ratRes_zero [CharZero K] {w R : K[X]} : RatRes w R 0 := by
  let _ : Differential K[X] := polynomialOfDeriv w
  let _ : Differential (RatFunc K) := ratFuncOfDeriv w
  have _ : DifferentialAlgebra K[X] (RatFunc K) := differentialAlgebra_ofFractionRing _ _
  intro p hp _
  exact ⟨0, by simpa using res_of_mem hp.prime (zero_mem _)⟩

lemma ratRes_sum [CharZero K] {w R : K[X]} {ι : Type*} (s : Finset ι) (f : ι → RatFunc K)
    (hf : ∀ i ∈ s, RatRes w R (f i)) : RatRes w R (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using ratRes_zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact ratRes_add (hf a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- A logarithmic derivative has integer residues. -/
lemma ratRes_logDeriv [CharZero K] {w R : K[X]} {u : RatFunc K} (hu : u ≠ 0) :
    letI : Differential (RatFunc K) := ratFuncOfDeriv w
    RatRes w R (logDeriv u) := by
  let _ : Differential K[X] := polynomialOfDeriv w
  let _ : Differential (RatFunc K) := ratFuncOfDeriv w
  have _ : DifferentialAlgebra K[X] (RatFunc K) := differentialAlgebra_ofFractionRing _ _
  intro p hp _
  obtain ⟨m, e⟩ := res_logDeriv hp.prime hu
  exact ⟨m, by simpa using e⟩

section Unique

variable [Differential K[X]] [Differential (RatFunc K)] [DifferentialAlgebra K[X] (RatFunc K)]

local notation "O" => regularAt (RatFunc K)

/-- **A root of the residue polynomial is a residue** (the converse of `res_dvd_sub`). -/
lemma res_of_dvd_sub {p : K[X]} (hp : Prime p) {R₁ B r : K[X]} (hR₁ : ¬p ∣ R₁)
    (hr : p * R₁ ∣ r * (p * R₁)′ - B) {c : K} (h : p ∣ r - C c) :
    Res p hp (φ B / φ (p * R₁)) c := by
  have hp0 : φ p ≠ 0 := phi_ne_zero hp.ne_zero
  have hR0 : φ R₁ ≠ 0 := phi_ne_zero fun h ↦ hR₁ (h ▸ dvd_zero p)
  have hform : φ B / φ (p * R₁) - φ (C c) * (φ p′ / φ p) =
      φ (B - C c * p′ * R₁) / φ (p * R₁) := by
    simp only [map_mul, map_sub]; field_simp
  obtain ⟨s, hs⟩ : p ∣ B - C c * p′ * R₁ := by
    have e : B - C c * p′ * R₁ = (r - C c) * p′ * R₁ + p * (r * R₁′) - (r * (p * R₁)′ - B) := by
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]; ring
    rw [e]
    exact dvd_sub (dvd_add (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h _) _)
      (dvd_mul_right _ _)) ((dvd_mul_right p R₁).trans hr)
  unfold Res
  rw [hform, hs, map_mul, map_mul, mul_div_mul_left _ _ hp0]
  exact phi_div_mem hp hR₁

/-- **Residues are unique** at a normal prime. -/
lemma res_unique {p : K[X]} (hp : Prime p) (hnorm : ¬p ∣ p′) {h : RatFunc K} {c d : K}
    (e₁ : Res p hp h c) (e₂ : Res p hp h d) : c = d := by
  by_contra hne
  have e := res_sub hp e₁ e₂
  rw [sub_self] at e
  unfold Res at e
  have hcd : c - d ≠ 0 := sub_ne_zero.mpr hne
  have hm := mul_mem (algebraMap_mem_regularAt hp (C (-(c - d)⁻¹))) e
  have hp0 : φ p ≠ 0 := phi_ne_zero hp.ne_zero
  have h1 : φ (C (-(c - d)⁻¹)) * (0 - φ (C (c - d)) * (φ p′ / φ p)) = φ p′ / φ (p * 1) := by
    rw [mul_one, zero_sub, mul_neg, ← mul_assoc, ← map_mul, ← C_mul, neg_mul,
      inv_mul_cancel₀ hcd, C_neg, C_1, map_neg, map_one]
    ring
  rw [h1] at hm
  exact hnorm (dvd_of_div_mem hp (fun h ↦ hp.not_isUnit (isUnit_of_dvd_one h)) hm)

end Unique

end VerifiedRisch
