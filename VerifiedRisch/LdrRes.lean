import VerifiedRisch.LdrBasic
import RischTragerBronstein.Liouville.PoleOrder
import RischTragerBronstein.Liouville.MonicPrimes
import RischTragerBronstein.Differential.Monomial

/-!
# Residues at a prime of `K[t]` (DESIGN D7)

`Res p h c`: `h - c p′ / p` is regular at the prime `p`, i.e. `h` has at most a simple pole at
`p`, with residue `c ∈ K`. RTB's local theory gives:

* `res_logDeriv`: a logarithmic derivative has an integer residue at every prime;
* `res_isE`: at a normal prime, an element `G′ + q v′ / v` with at most a simple pole there has a
  rational residue (its `G` has no pole at `p`);
* `res_dvd_sub`: if `R = p R₁` (`p ∤ R₁`) and `r R′ ≡ B (mod R)`, then the residue `c` of `B / R`
  at the normal prime `p` satisfies `p ∣ r - c`;
* `res_logDeriv_poly`: `a′ / a` has residue `1` at a simple factor `p` of `a`, `0` if `p ∤ a`.
-/

set_option linter.unusedSectionVars false

open Polynomial Differential

namespace VerifiedRisch

variable {K : Type*} [Field K] [Differential K] [Differential K[X]]
variable [Differential (RatFunc K)] [DifferentialAlgebra K[X] (RatFunc K)]

local notation "φ" => algebraMap K[X] (RatFunc K)
local notation "O" => regularAt (RatFunc K)

/-- `h` has at most a simple pole at `p`, with residue `c`. -/
def Res (p : K[X]) (hp : Prime p) (h : RatFunc K) (c : K) : Prop :=
  h - φ (C c) * (φ p′ / φ p) ∈ O p hp

section

variable {p : K[X]} (hp : Prime p)

lemma phi_ne_zero {a : K[X]} (ha : a ≠ 0) : φ a ≠ 0 :=
  (map_ne_zero_iff _ (IsFractionRing.injective K[X] (RatFunc K))).mpr ha

lemma res_add {h₁ h₂ : RatFunc K} {c₁ c₂ : K} (e₁ : Res p hp h₁ c₁) (e₂ : Res p hp h₂ c₂) :
    Res p hp (h₁ + h₂) (c₁ + c₂) := by
  have := add_mem e₁ e₂
  unfold Res; convert this using 1; rw [C_add, map_add]; ring

lemma res_sub {h₁ h₂ : RatFunc K} {c₁ c₂ : K} (e₁ : Res p hp h₁ c₁) (e₂ : Res p hp h₂ c₂) :
    Res p hp (h₁ - h₂) (c₁ - c₂) := by
  have := sub_mem e₁ e₂
  unfold Res; convert this using 1; rw [C_sub, map_sub]; ring

lemma res_smul (a : K) {h : RatFunc K} {c : K} (e : Res p hp h c) :
    Res p hp (φ (C a) * h) (a * c) := by
  have := mul_mem (algebraMap_mem_regularAt hp (C a)) e
  unfold Res; convert this using 1; rw [C_mul, map_mul]; ring

lemma res_of_mem {h : RatFunc K} (e : h ∈ O p hp) : Res p hp h 0 := by
  unfold Res; simpa using e

lemma res_congr {h : RatFunc K} {c d : K} (e : Res p hp h c) (hcd : c = d) : Res p hp h d :=
  hcd ▸ e

lemma res_sum {ι : Type*} (s : Finset ι) (h : ι → RatFunc K) (c : ι → K)
    (e : ∀ i ∈ s, Res p hp (h i) (c i)) : Res p hp (∑ i ∈ s, h i) (∑ i ∈ s, c i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using res_of_mem hp (zero_mem _)
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact res_add hp (e a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ e i (Finset.mem_insert_of_mem hi))

/-- Integer residues of a logarithmic derivative. -/
lemma res_logDeriv {u : RatFunc K} (hu : u ≠ 0) : ∃ n : ℤ, Res p hp (logDeriv u) n := by
  obtain ⟨n, hn⟩ := logDeriv_sub_mem_regularAt hp hu
  refine ⟨n, ?_⟩
  unfold Res
  convert hn using 3
  rw [map_intCast, map_intCast]

include hp in
/-- `p ∤ a`: no residue. -/
lemma isUnitAt_of_not_dvd {a : K[X]} (ha : ¬p ∣ a) : IsUnitAt (RatFunc K) p (φ a) :=
  ⟨a, 1, ha, hp.not_dvd_one, by simp⟩

lemma res_logDeriv_unit {a : K[X]} (ha : ¬p ∣ a) : Res p hp (logDeriv (φ a)) 0 :=
  res_of_mem hp ((isUnitAt_of_not_dvd hp ha).logDeriv_mem_regularAt hp)

/-- `a = p a₁`, `p ∤ a₁`: residue `1`. -/
lemma res_logDeriv_simple {a₁ : K[X]} (ha₁ : ¬p ∣ a₁) : Res p hp (logDeriv (φ (p * a₁))) 1 := by
  have hp0 : φ p ≠ 0 := phi_ne_zero hp.ne_zero
  have ha0 : φ a₁ ≠ 0 := phi_ne_zero fun h ↦ ha₁ (h ▸ dvd_zero p)
  rw [map_mul, Differential.logDeriv_mul _ _ hp0 ha0]
  have := res_logDeriv_unit hp ha₁
  unfold Res at this ⊢
  convert this using 1
  rw [Differential.logDeriv, deriv_algebraMap]
  simp

open Classical in
/-- `p ∤ a` or `p ∥ a`: the residue of `a′ / a` is the multiplicity of `p` in `a`. -/
lemma res_logDeriv_poly {a : K[X]} (ha : a ≠ 0) (hsq : ¬p * p ∣ a) :
    Res p hp (logDeriv (φ a)) (if p ∣ a then 1 else 0) := by
  split_ifs with hpa
  · obtain ⟨a₁, rfl⟩ := hpa
    refine res_logDeriv_simple hp fun h ↦ hsq ?_
    exact mul_dvd_mul_left p h
  · exact res_logDeriv_unit hp hpa

/-- At a normal prime, an element `G′ + q v′ / v` with at most a simple pole has a rational
residue. -/
lemma res_isE [CharZero K] (hnorm : ¬p ∣ p′) {h : RatFunc K} (eh : IsE (RatFunc K) h)
    (hs : φ p * h ∈ O p hp) : ∃ q : ℚ, Res p hp h q := by
  obtain ⟨G, u, q, hu, rfl⟩ := eh
  have hnat : ∀ k : ℕ, k ≠ 0 → ¬p ∣ (k : K[X]) := fun k hk hdvd ↦
    hp.not_isUnit (isUnit_of_dvd_unit hdvd (by
      rw [← C_eq_natCast, isUnit_C, isUnit_iff_ne_zero]; exact Nat.cast_ne_zero.mpr hk))
  have hq : (q : RatFunc K) = φ (C (q : K)) := by
    rw [RatFunc.algebraMap_C, ← RatFunc.algebraMap_eq_C, map_ratCast]
  have hG := mem_regularAt_of_liouville_eq' hp hnorm hnat {()} (fun _ ↦ (q : RatFunc K))
    (fun _ ↦ u) G _ (fun _ _ ↦ by rw [hq]; exact algebraMap_mem_regularAt hp _)
    (fun _ _ ↦ hu) hs (by rw [Finset.sum_singleton]; ring)
  obtain ⟨n, hn⟩ := res_logDeriv hp hu
  refine ⟨q * n, ?_⟩
  have e1 := res_of_mem hp (deriv_mem_regularAt hp hG)
  have e2 := res_smul hp (q : K) hn
  rw [← hq] at e2
  have := res_add hp e1 e2
  push_cast at this ⊢
  simpa using this

/-- `a / (p b)` regular at `p` with `p ∤ b` forces `p ∣ a`. -/
lemma dvd_of_div_mem {a b : K[X]} (hb : ¬p ∣ b) (h : φ a / φ (p * b) ∈ O p hp) : p ∣ a := by
  obtain ⟨c, d, hd, hcd⟩ := h
  have hpb : φ (p * b) ≠ 0 := phi_ne_zero (mul_ne_zero hp.ne_zero fun h ↦ hb (h ▸ dvd_zero p))
  have h2 : a * d = c * (p * b) := IsFractionRing.injective K[X] (RatFunc K) (by
    rw [map_mul, map_mul, ← hcd]; field_simp)
  have : p ∣ a * d := ⟨c * b, by rw [h2]; ring⟩
  exact (hp.dvd_or_dvd this).resolve_right hd

/-- **The residue polynomial at one prime.** -/
lemma res_dvd_sub (hnorm : ¬p ∣ p′) {R₁ B r : K[X]} (hR₁ : ¬p ∣ R₁)
    (hr : p * R₁ ∣ r * (p * R₁)′ - B) {c : K} (e : Res p hp (φ B / φ (p * R₁)) c) :
    p ∣ r - C c := by
  have hp0 : φ p ≠ 0 := phi_ne_zero hp.ne_zero
  have hR0 : φ R₁ ≠ 0 := phi_ne_zero fun h ↦ hR₁ (h ▸ dvd_zero p)
  have hform : φ B / φ (p * R₁) - φ (C c) * (φ p′ / φ p) =
      φ (B - C c * p′ * R₁) / φ (p * R₁) := by
    simp only [map_mul, map_sub]; field_simp
  unfold Res at e
  rw [hform] at e
  have h1 := dvd_of_div_mem hp hR₁ e
  have h2 : p ∣ r * (p * R₁)′ - B := (dvd_mul_right p R₁).trans hr
  have h3 : p ∣ (r - C c) * p′ * R₁ := by
    have : (r - C c) * p′ * R₁ = (r * (p * R₁)′ - B) + (B - C c * p′ * R₁) - p * (r * R₁′) := by
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]; ring
    rw [this]
    exact dvd_sub (dvd_add h2 h1) (dvd_mul_right _ _)
  rcases hp.dvd_or_dvd h3 with h4 | h4
  · exact (hp.dvd_or_dvd h4).resolve_right hnorm
  · exact absurd h4 hR₁

end

end VerifiedRisch
