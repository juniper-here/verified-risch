import VerifiedRisch.EllHeightC
import RischTragerBronstein.Computable.SquarefreePart
import RischTragerBronstein.Mixed.PolyRoot

/-!
# Computing a minimal model of `y² = x³ + A x + B` over `K(X)`, without factoring

The model is minimal at the finite places when no irreducible `p` has `p⁴ ∣ A` and `p⁶ ∣ B`.
In characteristic `0`, `p^k ∣ f` iff `p` divides `f, f′, …, f⁽ᵏ⁻¹⁾`, so the primes to remove are those
dividing `D = gcd(A, A′, A″, A‴, B, B′, …, B⁽⁵⁾)`. With `r` the squarefree part of `D`:

* **`pow_dvd_of_derivs`**: a separable `r` dividing `f, …, f⁽ᵏ⁻¹⁾` has `r^k ∣ f`;
* if `deg r = 0`, the model is minimal; otherwise replace `(A, B)` by `(A / r⁴, B / r⁶)` and repeat.

**`minC_spec`**: `minC` returns `(A′, B′, w)` with `A = w⁴ A′`, `B = w⁶ B′`, `w ≠ 0`, `Δ′ ≠ 0` and the new
model minimal. RTB's `ExH.canonH_scale` moves points and heights between the two models.
-/

open Polynomial

namespace VerifiedRisch.EllMinModel

set_option linter.unusedSectionVars false

variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

/-- **A separable `r` dividing `f, f′, …, f⁽ᵏ⁻¹⁾` has `r^k ∣ f`** (characteristic `0`). -/
theorem pow_dvd_of_derivs {r : K[X]} (hr : r.Separable) :
    ∀ (k : ℕ) (f : K[X]), (∀ i < k, r ∣ derivative^[i] f) → r ^ k ∣ f
  | 0, f, _ => by simp
  | k + 1, f, h => by
    have hr0 : r ≠ 0 := hr.ne_zero
    have hf : r ∣ f := by simpa using h 0 (Nat.succ_pos _)
    have h1 : r ^ k ∣ f := pow_dvd_of_derivs hr k f (fun i hi ↦ h i (by omega))
    have h2 : r ^ k ∣ derivative f := pow_dvd_of_derivs hr k (derivative f) (fun i hi ↦ by
      have := h (i + 1) (by omega)
      rwa [Function.iterate_succ_apply] at this)
    obtain ⟨g, rfl⟩ := h1
    rw [pow_succ]
    apply mul_dvd_mul_left
    rcases k with _ | k
    · simpa using hf
    · rw [derivative_mul, derivative_pow] at h2
      have h3 : r ^ (k + 1) ∣ C ((k + 1 : ℕ) : K) * r ^ k * derivative r * g := by
        have hd : r ^ (k + 1) ∣ r ^ (k + 1) * derivative g := dvd_mul_right _ _
        have := (dvd_add_left hd).mp h2
        simpa [Nat.add_sub_cancel] using this
      have e : C ((k + 1 : ℕ) : K) * r ^ k * derivative r * g =
          r ^ k * (g * (C ((k + 1 : ℕ) : K) * derivative r)) := by ring
      rw [e, pow_succ] at h3
      have h4 : r ∣ g * (C ((k + 1 : ℕ) : K) * derivative r) :=
        (mul_dvd_mul_iff_left (pow_ne_zero k hr0)).mp h3
      have hc : ((k + 1 : ℕ) : K) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
      have hcop : IsCoprime r (C ((k + 1 : ℕ) : K) * derivative r) :=
        (isCoprime_mul_unit_left_right (isUnit_C.mpr hc.isUnit) r (derivative r)).mpr
          hr
      exact hcop.dvd_of_dvd_mul_right h4

/-- The derivatives `f, f′, …, f⁽ᵏ⁻¹⁾` of an executable polynomial. -/
def derivs (p : CPoly K) (k : ℕ) : List (CPoly K) := (List.range k).map (fun i ↦ CPoly.deriv^[i] p)

lemma toPoly_deriv_iter (p : CPoly K) (i : ℕ) :
    CPoly.toPoly (CPoly.deriv^[i] p) = derivative^[i] (CPoly.toPoly p) := by
  induction i generalizing p with
  | zero => rfl
  | succ i ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih, CPoly.toPoly_deriv]

/-- The gcd of a list of executable polynomials. -/
def gcdL : List (CPoly K) → CPoly K
  | [] => []
  | p :: l => CPoly.gcd p (gcdL l)

lemma toPoly_gcd' (p q : CPoly K) : CPoly.toPoly (CPoly.gcd p q) = CPoly.toPoly (CPoly.egcd p q).1 :=
  CPoly.toPoly_gcd p q

lemma gcdL_dvd : ∀ (l : List (CPoly K)), ∀ p ∈ l, CPoly.toPoly (gcdL l) ∣ CPoly.toPoly p
  | [], _, h => absurd h List.not_mem_nil
  | q :: l, p, h => by
    rw [gcdL, toPoly_gcd']
    rcases List.mem_cons.mp h with rfl | h
    · exact (CPoly.egcd_dvd _ _).1
    · exact (CPoly.egcd_dvd _ _).2.trans (gcdL_dvd l p h)

lemma dvd_gcdL {h : K[X]} : ∀ (l : List (CPoly K)), (∀ p ∈ l, h ∣ CPoly.toPoly p) →
    h ∣ CPoly.toPoly (gcdL l)
  | [], _ => by simp [gcdL]
  | q :: l, H => by
    rw [gcdL, toPoly_gcd']
    exact CPoly.dvd_egcd _ _ (H q List.mem_cons_self)
      (dvd_gcdL l fun p hp ↦ H p (List.mem_cons_of_mem _ hp))

attribute [irreducible] gcdL

lemma mem_derivs {p q : CPoly K} {k : ℕ} : q ∈ derivs p k ↔ ∃ i < k, CPoly.deriv^[i] p = q := by
  simp [derivs, eq_comm]

/-- The gcd of `A, …, A‴, B, …, B⁽⁵⁾`. -/
def dC (Ac Bc : CPoly K) : CPoly K := gcdL (derivs Ac 4 ++ derivs Bc 6)

/-- **The primes to remove divide `dC`.** -/
lemma dvd_dC_of_pow {p : K[X]} (Ac Bc : CPoly K) (hA : p ^ 4 ∣ CPoly.toPoly Ac)
    (hB : p ^ 6 ∣ CPoly.toPoly Bc) : p ∣ CPoly.toPoly (dC Ac Bc) := by
  unfold dC
  refine dvd_gcdL _ fun q hq ↦ ?_
  rcases List.mem_append.mp hq with hq | hq <;> obtain ⟨i, hi, rfl⟩ := mem_derivs.mp hq <;>
    rw [toPoly_deriv_iter]
  · have := pow_sub_dvd_iterate_derivative_of_pow_dvd i hA
    exact (dvd_pow_self p (by omega)).trans this
  · have := pow_sub_dvd_iterate_derivative_of_pow_dvd i hB
    exact (dvd_pow_self p (by omega)).trans this

lemma dvd_of_mem_dC {r : K[X]} (Ac Bc : CPoly K) (hr : r ∣ CPoly.toPoly (dC Ac Bc)) (q : CPoly K)
    (hq : q ∈ derivs Ac 4 ++ derivs Bc 6) : r ∣ CPoly.toPoly q :=
  dvd_trans hr (gcdL_dvd _ q hq)

/-- **Divisors of `dC` divide the derivatives.** -/
lemma derivs_of_dvd_dC {r : K[X]} (Ac Bc : CPoly K) (hr : r ∣ CPoly.toPoly (dC Ac Bc)) :
    (∀ i < 4, r ∣ derivative^[i] (CPoly.toPoly Ac)) ∧
      (∀ i < 6, r ∣ derivative^[i] (CPoly.toPoly Bc)) := by
  constructor
  · intro i hi
    have h := dvd_of_mem_dC Ac Bc hr (CPoly.deriv^[i] Ac)
      (List.mem_append.mpr (Or.inl (mem_derivs.mpr ⟨i, hi, rfl⟩)))
    rwa [toPoly_deriv_iter] at h
  · intro i hi
    have h := dvd_of_mem_dC Ac Bc hr (CPoly.deriv^[i] Bc)
      (List.mem_append.mpr (Or.inr (mem_derivs.mpr ⟨i, hi, rfl⟩)))
    rwa [toPoly_deriv_iter] at h

lemma dC_ne_zero (Ac Bc : CPoly K) (h : CPoly.toPoly Ac ≠ 0 ∨ CPoly.toPoly Bc ≠ 0) :
    CPoly.toPoly (dC Ac Bc) ≠ 0 := by
  intro h0
  have h1 := derivs_of_dvd_dC Ac Bc (dvd_refl (CPoly.toPoly (dC Ac Bc)))
  rw [h0] at h1
  rcases h with h | h
  · exact h (zero_dvd_iff.mp (h1.1 0 (by norm_num)))
  · exact h (zero_dvd_iff.mp (h1.2 0 (by norm_num)))

/-- One step: the squarefree part of `dC`, if it is not constant. -/
def minStep (Ac Bc : CPoly K) : Option (CPoly K) :=
  let r := CPoly.sqfreePart (dC Ac Bc)
  if FFHeight.cdeg r = 0 then none else some r

/-- **The executable minimal model**: `(A′, B′, w)`. -/
def minC : ℕ → CPoly K → CPoly K → CPoly K × CPoly K × CPoly K
  | 0, Ac, Bc => (Ac, Bc, [1])
  | f + 1, Ac, Bc =>
    match minStep Ac Bc with
    | none => (Ac, Bc, [1])
    | some r =>
      let res := minC f (CPoly.div Ac (CPoly.powCR r 4)) (CPoly.div Bc (CPoly.powCR r 6))
      (res.1, res.2.1, CPoly.mul r res.2.2)

/-- Minimal at every finite place. -/
def IsMin (A B : K[X]) : Prop := ∀ p : K[X], Irreducible p → ¬(p ^ 4 ∣ A ∧ p ^ 6 ∣ B)

lemma toPoly_one : CPoly.toPoly ([1] : CPoly K) = 1 := by simp [CPoly.toPoly]

/-- **`minC` computes a minimal model.** -/
theorem minC_spec : ∀ (f : ℕ) (Ac Bc : CPoly K),
    (CPoly.toPoly Ac).natDegree + (CPoly.toPoly Bc).natDegree < f →
    (CPoly.toPoly Ac ≠ 0 ∨ CPoly.toPoly Bc ≠ 0) →
    CPoly.toPoly Ac = CPoly.toPoly (minC f Ac Bc).2.2 ^ 4 * CPoly.toPoly (minC f Ac Bc).1 ∧
      CPoly.toPoly Bc = CPoly.toPoly (minC f Ac Bc).2.2 ^ 6 * CPoly.toPoly (minC f Ac Bc).2.1 ∧
      CPoly.toPoly (minC f Ac Bc).2.2 ≠ 0 ∧
      IsMin (CPoly.toPoly (minC f Ac Bc).1) (CPoly.toPoly (minC f Ac Bc).2.1)
  | 0, _, _, hf, _ => absurd hf (Nat.not_lt_zero _)
  | f + 1, Ac, Bc, hf, hnz => by
    have hD := dC_ne_zero Ac Bc hnz
    unfold minC
    unfold minStep
    simp only
    split_ifs with hdeg
    · -- minimal already
      refine ⟨by rw [toPoly_one, one_pow, one_mul], by rw [toPoly_one, one_pow, one_mul],
        by rw [toPoly_one]; exact one_ne_zero, fun p hp ⟨hA, hB⟩ ↦ ?_⟩
      have hpD := dvd_dC_of_pow Ac Bc hA hB
      have hD0 : (CPoly.toPoly (dC Ac Bc)).natDegree = 0 := by
        by_contra hne
        have := CPoly.sqfreePart_natDegree_pos (dC Ac Bc) hD (Nat.pos_of_ne_zero hne)
        rw [← FFHeight.cdeg_spec] at this; omega
      rw [eq_C_of_natDegree_eq_zero hD0] at hpD hD
      have hc : (CPoly.toPoly (dC Ac Bc)).coeff 0 ≠ 0 := fun h ↦ hD (by rw [h, C_0])
      exact hp.not_isUnit (isUnit_of_dvd_unit hpD (isUnit_C.mpr hc.isUnit))
    · have hrsq := CPoly.squarefree_sqfreePart (dC Ac Bc) hD
      have hrD : CPoly.toPoly (CPoly.sqfreePart (dC Ac Bc)) ∣ CPoly.toPoly (dC Ac Bc) :=
        ⟨_, CPoly.sqfreePart_mul (dC Ac Bc) hD⟩
      generalize CPoly.sqfreePart (dC Ac Bc) = r at hrsq hrD hdeg ⊢
      dsimp only
      have hrsep : (CPoly.toPoly r).Separable := PerfectField.separable_iff_squarefree.mpr hrsq
      have hr0 : CPoly.toPoly r ≠ 0 := hrsep.ne_zero
      obtain ⟨dA, dB⟩ := derivs_of_dvd_dC Ac Bc hrD
      have hr4 := pow_dvd_of_derivs hrsep 4 _ dA
      have hr6 := pow_dvd_of_derivs hrsep 6 _ dB
      have hr4' : CPoly.toPoly (CPoly.powCR r 4) ∣ CPoly.toPoly Ac := by rwa [CPoly.toPoly_powCR]
      have hr6' : CPoly.toPoly (CPoly.powCR r 6) ∣ CPoly.toPoly Bc := by rwa [CPoly.toPoly_powCR]
      have hp4 : CPoly.toPoly (CPoly.powCR r 4) ≠ 0 := by rw [CPoly.toPoly_powCR]; exact pow_ne_zero _ hr0
      have hp6 : CPoly.toPoly (CPoly.powCR r 6) ≠ 0 := by rw [CPoly.toPoly_powCR]; exact pow_ne_zero _ hr0
      have eA := CPoly.div_mul_of_dvd Ac _ hp4 hr4'
      have eB := CPoly.div_mul_of_dvd Bc _ hp6 hr6'
      rw [CPoly.toPoly_powCR] at eA eB
      generalize CPoly.div Ac (CPoly.powCR r 4) = A' at eA ⊢
      generalize CPoly.div Bc (CPoly.powCR r 6) = B' at eB ⊢
      have hdr : 1 ≤ (CPoly.toPoly r).natDegree := by rw [← FFHeight.cdeg_spec]; omega
      -- the degree measure drops
      have hdeg' : (CPoly.toPoly A').natDegree + (CPoly.toPoly B').natDegree < f := by
        have dA' : (CPoly.toPoly A').natDegree + 4 * (CPoly.toPoly r).natDegree ≤
            (CPoly.toPoly Ac).natDegree ∨ CPoly.toPoly Ac = 0 := by
          by_cases hA0 : CPoly.toPoly Ac = 0
          · exact Or.inr hA0
          · left
            have hA'0 : CPoly.toPoly A' ≠ 0 := fun h ↦ hA0 (by rw [eA, h, zero_mul])
            rw [eA, natDegree_mul hA'0 (pow_ne_zero _ hr0), natDegree_pow]
        have dB' : (CPoly.toPoly B').natDegree + 6 * (CPoly.toPoly r).natDegree ≤
            (CPoly.toPoly Bc).natDegree ∨ CPoly.toPoly Bc = 0 := by
          by_cases hB0 : CPoly.toPoly Bc = 0
          · exact Or.inr hB0
          · left
            have hB'0 : CPoly.toPoly B' ≠ 0 := fun h ↦ hB0 (by rw [eB, h, zero_mul])
            rw [eB, natDegree_mul hB'0 (pow_ne_zero _ hr0), natDegree_pow]
        have zA : CPoly.toPoly Ac = 0 → CPoly.toPoly A' = 0 := fun h ↦ by
          rw [eA] at h; exact (mul_eq_zero.mp h).resolve_right (pow_ne_zero _ hr0)
        have zB : CPoly.toPoly Bc = 0 → CPoly.toPoly B' = 0 := fun h ↦ by
          rw [eB] at h; exact (mul_eq_zero.mp h).resolve_right (pow_ne_zero _ hr0)
        rcases dA' with dA' | dA' <;> rcases dB' with dB' | dB'
        · omega
        · rw [zB dB', natDegree_zero]; omega
        · rw [zA dA', natDegree_zero]; omega
        · rcases hnz with h | h <;> contradiction
      have hnz' : CPoly.toPoly A' ≠ 0 ∨ CPoly.toPoly B' ≠ 0 := by
        rcases hnz with h | h
        · exact Or.inl fun h0 ↦ h (by rw [eA, h0, zero_mul])
        · exact Or.inr fun h0 ↦ h (by rw [eB, h0, zero_mul])
      obtain ⟨e1, e2, e3, e4⟩ := minC_spec f A' B' hdeg' hnz'
      refine ⟨?_, ?_, ?_, e4⟩
      · rw [eA, e1, CPoly.toPoly_mul]; ring
      · rw [eB, e2, CPoly.toPoly_mul]; ring
      · rw [CPoly.toPoly_mul]; exact mul_ne_zero hr0 e3

/-- The discriminant scales by `w¹²`. -/
lemma disc_scale (A B A' B' w : K[X]) (hA : A = w ^ 4 * A') (hB : B = w ^ 6 * B') :
    4 * A ^ 3 + 27 * B ^ 2 = w ^ 12 * (4 * A' ^ 3 + 27 * B' ^ 2) := by
  rw [hA, hB]; ring

end VerifiedRisch.EllMinModel
