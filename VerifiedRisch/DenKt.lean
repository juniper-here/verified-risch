import VerifiedRisch.DenSpecial
import VerifiedRisch.ExpRegular

/-!
# The denominator of a solution over `K(t)`, both kinds of level

`y′ + (A₀ / Q) y = G₀ / H` in `K(t)` with no new constants, `B` a bound on the indicial roots
(`IndNorm`):

* `den_prim` (`t′ = w₀`): `y = W / (H Q^B)`;
* `den_exp` (`t′ = b t`, `H = tᵐ D₁` with `t ∤ D₁`, `N` as in `exp_regular`):
  `y = W / (H Q^B tᴺ)`.
-/

open Polynomial Differential

namespace VerifiedRisch

open Tower.Sys

variable {K : Type*} [Field K] [Differential K] [CharZero K]

local notation "φ" => algebraMap K[X] (RatFunc K)

/-- **The denominator at a primitive level.** -/
theorem den_prim (w0 : K)
    (hconst : letI := ratFuncOfDeriv (C w0 + C 0 * X)
      ∀ a : RatFunc K, a′ = 0 → a ∈ Set.range (algebraMap K (RatFunc K)))
    (A0 Q G0 H : K[X]) (hQ : Q ≠ 0) (hH : H ≠ 0) (B : ℕ)
    (hind : ∀ (p : K[X]) (e : ℕ), Irreducible p → p ∣ Q → p ∣ A0 - C (e : K) * DzL w0 0 Q →
      e ≤ B) (y : RatFunc K) :
    letI := ratFuncOfDeriv (C w0 + C 0 * X)
    y′ + φ A0 / φ Q * y = φ G0 / φ H → ∃ W : K[X], y = φ W / φ (H * Q ^ B) := by
  intro h
  obtain ⟨W, hW⟩ := den_bound w0 0 A0 Q G0 H hQ hH B hind 1 one_ne_zero y
    (fun p _ hp hsp _ ↦ absurd hsp (prim_not_special w0 hconst p hp)) h
  exact ⟨W, by rw [hW, mul_one]⟩

/-- **The denominator at an exponential level.** -/
theorem den_exp (b : K)
    (hconst : letI := ratFuncOfDeriv (C 0 + C b * X)
      ∀ a : RatFunc K, a′ = 0 → a ∈ Set.range (algebraMap K (RatFunc K)))
    (A0 Q G0 H : K[X]) (hQ : Q ≠ 0) (hH : H ≠ 0) (hcop : IsCoprime A0 Q) (B : ℕ)
    (hind : ∀ (p : K[X]) (e : ℕ), Irreducible p → p ∣ Q → p ∣ A0 - C (e : K) * DzL 0 b Q →
      e ≤ B)
    (m : ℕ) (D1 : K[X]) (hHm : H = X ^ m * D1) (hD1 : ¬X ∣ D1) (N : ℕ) (hmN : m ≤ N)
    (hN : ¬X ∣ Q → ∀ r : ℕ, N < r → ∀ e : K, e ≠ 0 →
      e′ + (A0.coeff 0 / Q.coeff 0 - r * b) * e ≠ 0) (y : RatFunc K) :
    letI := ratFuncOfDeriv (C 0 + C b * X)
    y′ + φ A0 / φ Q * y = φ G0 / φ H → ∃ W : K[X], y = φ W / φ (H * Q ^ B * X ^ N) := by
  intro h
  have hreg := exp_regular b A0 Q G0 H hQ hcop m D1 hHm hD1 N hmN hN y h
  exact den_bound 0 b A0 Q G0 H hQ hH B hind (X ^ N) (pow_ne_zero _ X_ne_zero) y
    (fun p e hp hsp he ↦ exp_special_dvd b hconst y N hreg p e hp hsp he) h

end VerifiedRisch
