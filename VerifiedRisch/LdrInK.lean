import VerifiedRisch.LdrRes
import RischTragerBronstein.Liouville.PrimitivePolyPart
import RischTragerBronstein.Liouville.ExponentialLaurentPart
import RischTragerBronstein.Rational.SquarefreePart

/-!
# The three global facts behind the log-derivative test over `K(t)` (DESIGN D7)

* `dvd_of_simple`: if `B / D` has at most simple poles and `D = Q R` with `Q ∣ D′`, then `Q ∣ B`
  (the linear condition "simple poles");
* `c2_prim`, `c2_exp`: a rational multiple of a logarithmic derivative has polynomial part in `K`
  (primitive level), Laurent part in `K` (exponential level) (the linear condition on the
  polynomial or Laurent part);
* `eq_const_of_regular`: `m B / R - V′ / V` with `deg B < deg R` and no pole at any prime lies
  in `K` (what is left after the residues are taken out).

And the product `V = Π aᵢ ^ eᵢ` with its logarithmic derivative and residues (`res_zprodPhi`).
-/

set_option linter.unusedSectionVars false

open Polynomial Differential

namespace VerifiedRisch

variable {K : Type*} [Field K] [Differential K] [Differential K[X]]
variable [Differential (RatFunc K)] [DifferentialAlgebra K[X] (RatFunc K)]

local notation "φ" => algebraMap K[X] (RatFunc K)
local notation "O" => regularAt (RatFunc K)

lemma phi_div_mem {a b p : K[X]} (hp : Prime p) (hb : ¬p ∣ b) : φ a / φ b ∈ O p hp :=
  ⟨a, b, hb, by
    rw [div_mul_cancel₀ _ (phi_ne_zero (a := b) fun h ↦ hb (by rw [h]; exact dvd_zero p))]⟩

/-- **Simple poles: the multiple part of the denominator divides the numerator.** -/
theorem dvd_of_simple [CharZero K] {D Q R B : K[X]} (hD : D ≠ 0) (hQR : D = Q * R) (hQ : Q ∣ derivative D)
    (h : ∀ p : K[X], p.Monic → ∀ hp : Irreducible p, p ∣ D →
      φ p * (φ B / φ D) ∈ O p hp.prime) : Q ∣ B := by
  have hQ0 : φ Q ≠ 0 := phi_ne_zero fun h0 ↦ hD (by rw [hQR, h0, zero_mul])
  obtain ⟨P, hP⟩ := exists_polynomial_of_regularAt (φ B / φ Q) fun p hm hp ↦ by
    by_cases hpQ : p ∣ Q
    · have hpD : p ∣ D := hQR ▸ hpQ.mul_right R
      obtain ⟨R₁, hR₁⟩ := irreducible_dvd_sqfreePart hD hQR hQ hp hpD
      have hp0 : φ p ≠ 0 := phi_ne_zero hp.ne_zero
      have hR10 : φ R₁ ≠ 0 := phi_ne_zero fun h0 ↦ hD (by rw [hQR, hR₁, h0]; ring)
      have heq : φ B / φ Q = φ R₁ * (φ p * (φ B / φ D)) := by
        rw [hQR, hR₁]; simp only [map_mul]; field_simp
      rw [heq]
      exact mul_mem (algebraMap_mem_regularAt _ _) (h p hm hp hpD)
    · exact phi_div_mem hp.prime hpQ
  refine ⟨P, IsFractionRing.injective K[X] (RatFunc K) ?_⟩
  rw [map_mul, ← hP]; field_simp

/-- **Polynomial part of a logarithmic derivative, primitive level.** -/
theorem c2_prim [CharZero K] {η : K} (hDp : ∀ P : K[X], P′ = implicitDeriv (C η) P) {B D L : K[X]}
    (hD0 : D ≠ 0) (hdeg : B.degree < D.degree) (q : K) (u : RatFunc K) (hu : u ≠ 0)
    (h : φ B / φ D + φ L = φ (C q) * logDeriv u) : ∃ c : K, L = C c := by
  obtain ⟨e, -, hp⟩ := logDeriv_sub_isProperFrac hDp u hu
  refine ⟨q * logDeriv e, ?_⟩
  have hB : IsProperFrac K (φ B / φ D) := ⟨B, D, hD0, hdeg, rfl⟩
  have h2 := isProperFrac_sub (isProperFrac_C_mul q hp) hB
  have h3 : φ (C q) * (logDeriv u - φ (C (logDeriv e))) - φ B / φ D =
      φ (L - C (q * logDeriv e)) := by
    rw [map_sub, C_mul, map_mul]; linear_combination -h
  rw [h3] at h2
  exact sub_eq_zero.mp (eq_zero_of_isProperFrac_poly h2 (IsFractionRing.injective _ _))

/-- **Laurent part of a logarithmic derivative, exponential level.** -/
theorem c2_exp [CharZero K] {b : K} (hDe : ∀ P : K[X], P′ = implicitDeriv (C b * X) P) {B D L : K[X]} (k : ℕ)
    (hD0 : D ≠ 0) (hDX : ¬X ∣ D) (hdeg : B.degree < D.degree) (q : K) (u : RatFunc K)
    (hu : u ≠ 0) (h : φ B / φ D + φ L / φ (X ^ k) = φ (C q) * logDeriv u) :
    ∃ c : K, L = C c * X ^ k := by
  obtain ⟨e, -, n, hp⟩ := logDeriv_sub_isNProperFrac hDe u hu
  set κ := logDeriv e + (n : K) * b
  refine ⟨q * κ, ?_⟩
  have hB : IsNProperFrac K (φ B / φ D) := ⟨B, D, hD0, hDX, hdeg, rfl⟩
  have h2 := isNProperFrac_sub (isNProperFrac_C_mul q hp) hB
  have hXk : φ (X ^ k) ≠ 0 := phi_ne_zero (pow_ne_zero _ X_ne_zero)
  have h3 : φ (C q) * (logDeriv u - φ (C κ)) - φ B / φ D =
      φ (L - C (q * κ) * X ^ k) / φ (X ^ k) := by
    rw [show φ (L - C (q * κ) * X ^ k) / φ (X ^ k) = φ L / φ (X ^ k) - φ (C q) * φ (C κ) by
      simp only [map_sub, map_mul]; field_simp]
    linear_combination -h
  rw [h3] at h2
  exact sub_eq_zero.mp (eq_zero_of_isNProperFrac_laurent h2)

/-- **No poles left: the element lies in `K`.** -/
theorem eq_const_of_regular
    (hP : ∀ u : RatFunc K, u ≠ 0 → ∃ κ : K, IsProperFrac K (logDeriv u - φ (C κ)))
    {B R : K[X]} (hR0 : R ≠ 0) (hdeg : B.degree < R.degree) (m : K) (V : RatFunc K) (hV : V ≠ 0)
    (hreg : ∀ p : K[X], p.Monic → ∀ hp : Irreducible p,
      φ (C m) * (φ B / φ R) - logDeriv V ∈ O p hp.prime) :
    ∃ κ : K, φ (C m) * (φ B / φ R) - logDeriv V = φ (C κ) := by
  obtain ⟨P, hPe⟩ := exists_polynomial_of_regularAt _ hreg
  obtain ⟨κ, hκ⟩ := hP V hV
  have hB : IsProperFrac K (φ B / φ R) := ⟨B, R, hR0, hdeg, rfl⟩
  have h2 := isProperFrac_sub (isProperFrac_C_mul m hB) hκ
  have h3 : φ (C m) * (φ B / φ R) - (logDeriv V - φ (C κ)) = φ (P + C κ) := by
    rw [map_add, ← hPe]; ring
  rw [h3] at h2
  have := eq_zero_of_isProperFrac_poly h2 (IsFractionRing.injective _ _)
  exact ⟨-κ, by rw [hPe, eq_neg_of_add_eq_zero_left this, C_neg]⟩

/-! ### Products of powers of polynomials -/

/-- `Π φ(aᵢ) ^ eᵢ`. -/
noncomputable def zprodPhi (l : List (K[X] × ℤ)) : RatFunc K :=
  (l.map fun x ↦ φ x.1 ^ x.2).prod

omit [Differential K[X]] [Differential (RatFunc K)]
  [DifferentialAlgebra K[X] (RatFunc K)] in
lemma zprodPhi_ne_zero (l : List (K[X] × ℤ)) (h : ∀ x ∈ l, x.1 ≠ 0) : zprodPhi l ≠ 0 := by
  induction l with
  | nil => simp [zprodPhi]
  | cons x l ih =>
    simp only [zprodPhi, List.map_cons, List.prod_cons] at ih ⊢
    exact mul_ne_zero (zpow_ne_zero _ ((map_ne_zero_iff _ (IsFractionRing.injective K[X] (RatFunc K))).mpr
      (h x List.mem_cons_self)))
      (ih fun y hy ↦ h y (List.mem_cons_of_mem _ hy))

omit [Differential K[X]] [DifferentialAlgebra K[X] (RatFunc K)] in
lemma logDeriv_zprodPhi (l : List (K[X] × ℤ)) (h : ∀ x ∈ l, x.1 ≠ 0) :
    logDeriv (zprodPhi l) = (l.map fun x ↦ (x.2 : RatFunc K) * logDeriv (φ x.1)).sum := by
  induction l with
  | nil => simp [zprodPhi]
  | cons x l ih =>
    have hl : ∀ y ∈ l, y.1 ≠ 0 := fun y hy ↦ h y (List.mem_cons_of_mem _ hy)
    have h1 := zprodPhi_ne_zero l hl
    have h0 : φ x.1 ^ x.2 ≠ 0 := zpow_ne_zero _ ((map_ne_zero_iff _ (IsFractionRing.injective K[X] (RatFunc K))).mpr
      (h x List.mem_cons_self))
    have : zprodPhi (x :: l) = φ x.1 ^ x.2 * zprodPhi l := by simp [zprodPhi]
    rw [this, Differential.logDeriv_mul _ _ h0 h1, logDeriv_zpowZ, ih hl, List.map_cons,
      List.sum_cons]

open Classical in
/-- Residue of `V′ / V` at a prime that divides no `aᵢ` twice. -/
lemma res_zprodPhi {p : K[X]} (hp : Prime p) (l : List (K[X] × ℤ)) (h : ∀ x ∈ l, x.1 ≠ 0)
    (hsq : ∀ x ∈ l, ¬p * p ∣ x.1) :
    Res p hp (logDeriv (zprodPhi l)) (l.map fun x ↦ (x.2 : K) * if p ∣ x.1 then 1 else 0).sum := by
  rw [logDeriv_zprodPhi l h]
  induction l with
  | nil => simpa using res_of_mem hp (zero_mem _)
  | cons x l ih =>
    rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons]
    refine res_add hp ?_ (ih (fun y hy ↦ h y (List.mem_cons_of_mem _ hy))
      (fun y hy ↦ hsq y (List.mem_cons_of_mem _ hy)))
    have e := res_smul hp (x.2 : K) (res_logDeriv_poly hp (h x List.mem_cons_self)
      (hsq x List.mem_cons_self))
    rwa [map_intCast, map_intCast] at e

end VerifiedRisch
