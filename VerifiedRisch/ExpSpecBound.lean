import VerifiedRisch.Spec
import VerifiedRisch.MonoFacts

/-!
# The special pole order at an exponential level, from the log-derivative test

At an exponential level (`t′ = b t`, no new constants), a pole of order `r` at `t` beyond the
right-hand side needs a nonzero `e ∈ K` with `e′ + (g₀ − r b) e = 0`, i.e.
`−g₀ = e′/e − r b`. Such an `r` is unique: from any relation `n (−g₀) = v′/v + c b` returned by
`logDerivRel (−g₀) [b]` it is `−c / n` (else `e^{nq} / v^q` with `q` the denominator of `c` would
give `z′ = j b z`, `j ≠ 0`). `expSpecBound` reads the bound off the result, and
`expSpecBound_spec` proves that no `r` above it works.
-/

open Polynomial Differential

namespace VerifiedRisch

/-- The bound on the special pole order read off `logDerivRel (−g₀) [b]`. -/
def expSpecBound {β : Type*} : Option (ℤ × List ℚ × β) → ℕ
  | none => 0
  | some (n, cs, _) => (⌈-(cs.headD 0) / (n : ℚ)⌉).toNat

lemma expSpecBound_map {β γ : Type*} (f : β → γ) (o : Option (ℤ × List ℚ × β)) :
    expSpecBound (o.map fun r ↦ (r.1, r.2.1, f r.2.2)) = expSpecBound o := by
  cases o <;> rfl

variable {K : Type*} [Field K] [Differential K]

lemma logDeriv_zpow' (a : K) (ha : a ≠ 0) (k : ℤ) :
    logDeriv (a ^ k) = (k : K) * logDeriv a := by
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg k
  · rw [zpow_natCast, logDeriv_pow]; simp
  · rw [zpow_neg, zpow_natCast, inv_eq_one_div, logDeriv_div _ _ one_ne_zero (pow_ne_zero _ ha),
      logDeriv_one, logDeriv_pow]
    push_cast; ring

variable [CharZero K]

/-- **No special order above `expSpecBound`**, given that `z′ + j b z = 0` has no nonzero solution
for an integer `j ≠ 0`. -/
theorem expSpecBound_spec_hom (b : K)
    (hom : ∀ z : K, z ≠ 0 → ∀ j : ℤ, j ≠ 0 → z′ + (j : K) * b * z ≠ 0)
    (g0 : K) (res : Option (ℤ × List ℚ × K)) (hres : LogDerivRelSpec (-g0) [b] res)
    (r : ℕ) (hr : expSpecBound res < r) (e : K) (he : e ≠ 0) :
    e′ + (g0 - r * b) * e ≠ 0 := by
  intro h
  have hle : logDeriv e = r * b - g0 := by
    unfold logDeriv; field_simp; linear_combination h
  cases res with
  | none =>
    refine hres 1 [-(r : ℚ)] e ⟨one_ne_zero, rfl, he, ?_⟩
    simp only [List.map_cons, List.map_nil, combo_cons, combo_nil_left, hle]
    push_cast; ring
  | some x =>
    obtain ⟨n, cs, v⟩ := x
    obtain ⟨hn, hlen, hv, hrel⟩ := hres
    obtain ⟨c, rfl⟩ : ∃ c, cs = [c] := by
      match cs, hlen with
      | [c], _ => exact ⟨c, rfl⟩
    simp only [List.map_cons, List.map_nil, combo_cons, combo_nil_left, add_zero] at hrel
    -- `z = e^{nq} / v^q` has `logDeriv z = (n q r + p) b`
    set q := c.den
    set p := c.num
    have hcq : (c : K) * (q : K) = (p : K) := by
      have := Rat.mul_den_eq_num c
      exact_mod_cast congrArg (fun x : ℚ ↦ (x : K)) this
    set z := e ^ (n * q) / v ^ q
    have hz : z ≠ 0 := div_ne_zero (zpow_ne_zero _ he) (pow_ne_zero _ hv)
    have hlz : logDeriv z = ((n * q * r + p : ℤ) : K) * b := by
      rw [logDeriv_div _ _ (zpow_ne_zero _ he) (pow_ne_zero _ hv), logDeriv_zpow' e he,
        logDeriv_pow, hle]
      have hv' : logDeriv v = (n : K) * -g0 - (c : K) * b := by rw [hrel]; ring
      rw [hv']
      push_cast
      linear_combination b * hcq
    have hj : n * q * r + p = 0 := by
      by_contra hj
      apply hom z hz (-(n * q * r + p)) (by omega)
      have : z′ = logDeriv z * z := by unfold logDeriv; field_simp
      rw [this, hlz]; push_cast; ring
    -- hence `r = −c / n`
    have hrq : (r : ℚ) = -c / n := by
      have hq0 : (q : ℚ) ≠ 0 := by exact_mod_cast c.den_nz
      have hn0 : (n : ℚ) ≠ 0 := by exact_mod_cast hn
      have hcq' : c * q = p := Rat.mul_den_eq_num c
      have hj' : (n : ℚ) * q * r + p = 0 := by exact_mod_cast hj
      field_simp
      rw [← hcq'] at hj'
      apply mul_left_cancel₀ hq0
      linear_combination hj'
    simp only [expSpecBound, List.headD_cons] at hr
    rw [← hrq, Int.ceil_natCast, Int.toNat_natCast] at hr
    exact lt_irrefl _ hr

/-- **No special pole order above `expSpecBound`**, at an exponential level. -/
theorem expSpecBound_spec (b : K)
    (hconst : letI := ratFuncOfDeriv (C 0 + C b * X)
      ∀ a : RatFunc K, a′ = 0 → a ∈ Set.range (algebraMap K (RatFunc K)))
    (g0 : K) (res : Option (ℤ × List ℚ × K)) (hres : LogDerivRelSpec (-g0) [b] res)
    (r : ℕ) (hr : expSpecBound res < r) (e : K) (he : e ≠ 0) :
    e′ + (g0 - r * b) * e ≠ 0 :=
  expSpecBound_spec_hom b (exp_hom_ne b hconst) g0 res hres r hr e he

/-- **No special degree above `expSpecBound`**: the same with `−b` in place of `b`, read off
`logDerivRel (−g₀) [−b]`. -/
theorem expSpecBound_spec_neg (b : K)
    (hconst : letI := ratFuncOfDeriv (C 0 + C b * X)
      ∀ a : RatFunc K, a′ = 0 → a ∈ Set.range (algebraMap K (RatFunc K)))
    (g0 : K) (res : Option (ℤ × List ℚ × K)) (hres : LogDerivRelSpec (-g0) [-b] res)
    (r : ℕ) (hr : expSpecBound res < r) (e : K) (he : e ≠ 0) :
    e′ + (g0 + r * b) * e ≠ 0 := by
  have hom : ∀ z : K, z ≠ 0 → ∀ j : ℤ, j ≠ 0 → z′ + (j : K) * -b * z ≠ 0 := fun z hz j hj ↦ by
    have := exp_hom_ne b hconst z hz (-j) (neg_ne_zero.mpr hj)
    push_cast at this; convert this using 2; ring
  have := expSpecBound_spec_hom (-b) hom g0 res hres r hr e he
  rwa [show g0 - r * -b = g0 + r * b by ring] at this

/-- **The pole order at `t` is read off `logDerivRel`.** If `n (−g₀) = u′/u + c η` with integers
`n ≠ 0`, `c`, and no `j η` (`j ≠ 0`) is a logarithmic derivative, then `logDerivRel (−g₀) [η]`
returns a relation `n' (−g₀) = u₁′/u₁ + c' η` with `c'/n' = c/n`. -/
theorem logDerivRel_ratio (η : K)
    (hη : ∀ (j : ℤ) (y : K), j ≠ 0 → y ≠ 0 → logDeriv y ≠ j * η) (g0 : K)
    (res : Option (ℤ × List ℚ × K)) (hres : LogDerivRelSpec (-g0) [η] res) (n c : ℤ) (hn : n ≠ 0)
    (u : K) (hu : u ≠ 0) (h : (n : K) * -g0 = logDeriv u + c * η) :
    ∃ x, res = some x ∧ x.2.1.headD 0 / (x.1 : ℚ) = c / n := by
  cases res with
  | none =>
    exact absurd ⟨hn, rfl, hu, by simpa [combo_cons, combo_nil_left] using h⟩
      (hres n [(c : ℚ)] u)
  | some x =>
    obtain ⟨n', cs, u'⟩ := x
    obtain ⟨hn', hlen, hu', hrel⟩ := hres
    obtain ⟨c', rfl⟩ : ∃ c', cs = [c'] := by
      match cs, hlen with
      | [c'], _ => exact ⟨c', rfl⟩
    simp only [List.map_cons, List.map_nil, combo_cons, combo_nil_left, add_zero] at hrel
    refine ⟨_, rfl, ?_⟩
    simp only [List.headD_cons]
    set q := c'.den
    set p := c'.num
    have hcq : (c' : K) * (q : K) = (p : K) := by
      have := Rat.mul_den_eq_num c'
      exact_mod_cast congrArg (fun x : ℚ ↦ (x : K)) this
    set z := u ^ (n' * q) / u' ^ (n * q)
    have hz : z ≠ 0 := div_ne_zero (zpow_ne_zero _ hu) (zpow_ne_zero _ hu')
    have hlz : logDeriv z = ((n * p - n' * q * c : ℤ) : K) * η := by
      rw [logDeriv_div _ _ (zpow_ne_zero _ hu) (zpow_ne_zero _ hu'), logDeriv_zpow' u hu,
        logDeriv_zpow' u' hu']
      have h1 : logDeriv u = n * -g0 - c * η := by rw [h]; ring
      have h2 : logDeriv u' = n' * -g0 - c' * η := by rw [hrel]; ring
      rw [h1, h2]
      push_cast
      linear_combination (n : K) * η * hcq
    have hj : n * p - n' * q * c = 0 := by
      by_contra hj
      exact hη _ z hj hz hlz
    have hq0 : (q : ℚ) ≠ 0 := by exact_mod_cast c'.den_nz
    have hn0 : (n : ℚ) ≠ 0 := by exact_mod_cast hn
    have hn0' : (n' : ℚ) ≠ 0 := by exact_mod_cast hn'
    have hcq' : c' * q = p := Rat.mul_den_eq_num c'
    have hj' : (n : ℚ) * p - n' * q * c = 0 := by exact_mod_cast hj
    rw [div_eq_div_iff hn0' hn0]
    rw [← hcq'] at hj'
    apply mul_left_cancel₀ hq0
    linear_combination hj'

end VerifiedRisch
