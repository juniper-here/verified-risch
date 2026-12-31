import VerifiedRisch.SolSpanBase
import AntiderivCheck.MultiQuad
import RischTragerBronstein.Computable.DegCert

/-!
# Factoring after a change of the variable

A norm over a field with roots has a small degree, but its coefficients can have hundreds of digits, most of them powers of one number that sits in every
root, or of a denominator. `facScaled` factors `p (c X + b)` instead of `p`, for numbers `c ≠ 0` and `b` that make the coefficients small, and goes back:
`p ↦ p (c X + b)` is an automorphism of `ℚ[X]`, so the factors correspond (`facScaled_spec`). The numbers come from `scaling`, which nothing rests on.
-/

open Polynomial

namespace VerifiedRisch

/-- `p (c X + b)`. -/
def affine (c b : ℚ) : GPoly ℚ → GPoly ℚ
  | [] => []
  | a :: p => CPoly.add [a] (CPoly.mul [b, c] (affine c b p))

/-- `p ↦ p (c X + b)`. -/
@[irreducible] noncomputable def affineE {c : ℚ} (hc : c ≠ 0) (b : ℚ) : ℚ[X] ≃ₐ[ℚ] ℚ[X] :=
  letI := invertibleOfNonzero hc
  algEquivCMulXAddC c b

lemma affineE_apply {c : ℚ} (hc : c ≠ 0) (b : ℚ) (p : ℚ[X]) : affineE hc b p = p.comp (C c * X + C b) := by
  let _ := invertibleOfNonzero hc
  unfold affineE
  simp [algEquivCMulXAddC_apply, aeval_eq_sum_range, comp, eval₂_eq_sum_range, Algebra.smul_def]

lemma toPoly_affine {c : ℚ} (hc : c ≠ 0) (b : ℚ) (p : GPoly ℚ) : CPoly.toPoly (affine c b p) = affineE hc b (CPoly.toPoly p) := by
  induction p with
  | nil => simp [affine]
  | cons a p ih =>
    rw [affine, CPoly.toPoly_add, CPoly.toPoly_mul, ih, CPoly.toPoly_cons a p, map_add, map_mul]
    simp only [affineE_apply, C_comp, X_comp, CPoly.toPoly_cons, CPoly.toPoly_nil]
    ring

lemma affineE_inv {c : ℚ} (hc : c ≠ 0) (b : ℚ) (p : ℚ[X]) : affineE (inv_ne_zero hc) (-c⁻¹ * b) (affineE hc b p) = p := by
  simp only [affineE_apply, comp_assoc]
  have : (C c * X + C b : ℚ[X]).comp (C c⁻¹ * X + C (-c⁻¹ * b)) = X := by
    simp only [add_comp, mul_comp, C_comp, X_comp, mul_add, ← mul_assoc, ← C_mul, mul_inv_cancel₀ hc, C_1, one_mul, add_assoc, ← C_add]
    rw [show c * -c⁻¹ * b + b = 0 by field_simp; ring, C_0, add_zero]
  rw [this, comp_X]

lemma affineE_irr {c : ℚ} (hc : c ≠ 0) (b : ℚ) {p : ℚ[X]} (h : Irreducible p) : Irreducible (affineE hc b p) :=
  (MulEquiv.irreducible_iff (affineE hc b)).2 h

lemma affineE_dvd {c : ℚ} (hc : c ≠ 0) (b : ℚ) {p q : ℚ[X]} (h : p ∣ q) : affineE hc b p ∣ affineE hc b q := by
  obtain ⟨r, rfl⟩ := h
  exact ⟨affineE hc b r, map_mul _ _ _⟩

lemma affineE_ne {c : ℚ} (hc : c ≠ 0) (b : ℚ) {p : ℚ[X]} (h : p ≠ 0) : affineE hc b p ≠ 0 :=
  (map_ne_zero_iff _ (affineE hc b).injective).2 h

/-- The factors of `p`, from those of `p (c X + b)` for the numbers `(c, b) = s p`. -/
def facScaled (s : GPoly ℚ → ℚ × ℚ) (fac : GPoly ℚ → List (GPoly ℚ)) (p : GPoly ℚ) : List (GPoly ℚ) :=
  if (s p).1 = 0 then fac p else (fac (affine (s p).1 (s p).2 p)).map fun g ↦ monQ (CPoly.trim (affine (s p).1⁻¹ (-(s p).1⁻¹ * (s p).2) g))

lemma exists_monic {r : ℚ[X]} (h : Irreducible r) : ∃ k : ℚ[X], k.Monic ∧ Irreducible k ∧ Associated k r := by
  have hu : IsUnit (C r.leadingCoeff⁻¹) := isUnit_C.2 (inv_ne_zero (leadingCoeff_ne_zero.2 h.ne_zero)).isUnit
  exact ⟨_, monic_C_mul_of_mul_leadingCoeff_eq_one (inv_mul_cancel₀ (leadingCoeff_ne_zero.2 h.ne_zero)), (irreducible_isUnit_mul hu).2 h,
    associated_unit_mul_left _ _ hu⟩

lemma toPoly_back {c : ℚ} (hc : c ≠ 0) (b : ℚ) {g : GPoly ℚ} (hg : CPoly.toPoly g ≠ 0) : ∃ u : ℚ[X], IsUnit u ∧
    CPoly.toPoly (monQ (CPoly.trim (affine c⁻¹ (-c⁻¹ * b) g))) = u * affineE (inv_ne_zero hc) (-c⁻¹ * b) (CPoly.toPoly g) ∧
    (CPoly.toPoly (monQ (CPoly.trim (affine c⁻¹ (-c⁻¹ * b) g)))).Monic := by
  have h0 : CPoly.toPoly (CPoly.trim (affine c⁻¹ (-c⁻¹ * b) g)) ≠ 0 := by
    rw [CPoly.toPoly_trim, toPoly_affine (inv_ne_zero hc)]; exact affineE_ne _ _ hg
  obtain ⟨h1, h2⟩ := toPoly_monQ h0
  exact ⟨_, isUnit_C.2 (inv_ne_zero (leadingCoeff_ne_zero.2 h0)).isUnit, by rw [h1, CPoly.toPoly_trim, toPoly_affine (inv_ne_zero hc)], h2⟩

lemma facScaled_complete (s : GPoly ℚ → ℚ × ℚ) {fac : GPoly ℚ → List (GPoly ℚ)} (h : FacCl ratRischField.M fac) (p : GPoly ℚ)
    (hp0 : GPoly.toPoly ratRischField.M p ≠ 0) (g : ℚ[X]) (hgm : g.Monic) (hgi : Irreducible g) (hgd : g ∣ GPoly.toPoly ratRischField.M p) :
    ∃ q ∈ facScaled s fac p, GPoly.toPoly ratRischField.M q = g := by
  by_cases hc : (s p).1 = 0
  · rw [show facScaled s fac p = fac p by rw [facScaled, ite_eq_left hc]]; exact h.complete p hp0 g hgm hgi hgd
  have e : facScaled s fac p = (fac (affine (s p).1 (s p).2 p)).map fun g ↦ monQ (CPoly.trim (affine (s p).1⁻¹ (-(s p).1⁻¹ * (s p).2) g)) := by
    rw [facScaled, ite_eq_right hc]
  obtain ⟨k, k1, k2, k3⟩ := exists_monic (affineE_irr hc (s p).2 hgi)
  have hgd' : g ∣ CPoly.toPoly p := by simpa only [toPoly_rat] using hgd
  rw [toPoly_rat] at hp0
  have hp1 : GPoly.toPoly ratRischField.M (affine (s p).1 (s p).2 p) = affineE hc (s p).2 (CPoly.toPoly p) := by rw [toPoly_rat, toPoly_affine hc]
  have k0 : GPoly.toPoly ratRischField.M (affine (s p).1 (s p).2 p) ≠ 0 := by rw [hp1]; exact affineE_ne _ _ hp0
  have k5 : affineE hc (s p).2 g ∣ affineE hc (s p).2 (CPoly.toPoly p) := affineE_dvd hc _ hgd'
  have k4 : k ∣ GPoly.toPoly ratRischField.M (affine (s p).1 (s p).2 p) := by rw [hp1]; exact k3.dvd.trans k5
  obtain ⟨q, hq, hqk⟩ := h.complete (affine (s p).1 (s p).2 p) k0 k k1 k2 k4
  rw [toPoly_rat] at hqk
  obtain ⟨u, hu, h1, h2⟩ := toPoly_back hc (s p).2 (g := q) (by rw [hqk]; exact k2.ne_zero)
  refine ⟨monQ (CPoly.trim (affine (s p).1⁻¹ (-(s p).1⁻¹ * (s p).2) q)), by rw [e]; exact List.mem_map.2 ⟨q, hq, rfl⟩, ?_⟩
  rw [toPoly_rat]
  refine eq_of_monic_of_associated h2 hgm ?_
  rw [h1, hqk]
  have h3 := k3.map (affineE (inv_ne_zero hc) (-(s p).1⁻¹ * (s p).2))
  rw [affineE_inv hc] at h3
  exact (associated_unit_mul_left _ _ hu).trans h3

/-- **Factoring after a change of the variable is right**, whatever the change. -/
theorem facScaled_spec (s : GPoly ℚ → ℚ × ℚ) {fac : GPoly ℚ → List (GPoly ℚ)} (h : FacCl ratRischField.M fac) : FacCl ratRischField.M (facScaled s fac) := by
  have hs : ∀ p, ∀ q ∈ facScaled s fac p, (CPoly.toPoly q).Monic ∧ Irreducible (CPoly.toPoly q) ∧ CPoly.toPoly q ∣ CPoly.toPoly p := by
    intro p q hq
    unfold facScaled at hq
    split_ifs at hq with hc
    · simp only [← toPoly_rat]; exact ⟨h.monic p q hq, h.irr p q hq, h.dvd p q hq⟩
    · obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hq
      have hi := h.irr _ g hg
      have hd := h.dvd _ g hg
      rw [toPoly_rat] at hi hd
      rw [toPoly_rat, toPoly_affine hc] at hd
      obtain ⟨u, hu, h1, h2⟩ := toPoly_back hc (s p).2 hi.ne_zero
      refine ⟨h2, ?_, ?_⟩ <;> rw [h1]
      · exact (irreducible_isUnit_mul hu).2 (affineE_irr _ _ hi)
      · have h3 := map_dvd (affineE (inv_ne_zero hc) (-(s p).1⁻¹ * (s p).2)) hd
        rw [affineE_inv hc] at h3
        exact hu.mul_left_dvd.2 h3
  refine ⟨fun p q hq ↦ ?_, fun p q hq ↦ ?_, fun p q hq ↦ ?_, facScaled_complete s h⟩
  · rw [toPoly_rat]; exact (hs p q hq).1
  · rw [toPoly_rat]; exact (hs p q hq).2.1
  · rw [toPoly_rat, toPoly_rat]; exact (hs p q hq).2.2

/-! ### The numbers (nothing is proved about them) -/

/-- The exponent of `q` in `n`. -/
def expo (q : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, n => if n % q = 0 then expo q k (n / q) + 1 else 0

/-- `n` without its small prime factors. -/
def rough (n : ℕ) : ℕ := (List.range 200).foldl (fun n i ↦ let q := i + 2; n / q ^ expo q n.log2 n) n

/-- The numbers `(c, b)` for which `p (c X + b)`, made monic, has small integral coefficients: `b` removes the second coefficient, and `c ^ i` is a common
factor of the `i`-th coefficients. The factor is found from the small primes, and for the rest as a root of a gcd or lcm of powers. -/
def scaling (p : GPoly ℚ) : ℚ × ℚ :=
  let p := CPoly.trim p
  let n := p.length - 1
  if n < 2 then (0, 0) else
    let l := p.getD n 1
    let b := -p.getD (n - 1) 0 / l / n
    let q := affine 1 b p
    let cs : List (ℕ × ℚ) := (List.range n).filterMap fun j ↦ let a := q.getD (n - 1 - j) 0; if a = 0 then none else some (j + 1, a / l)
    if cs.isEmpty then (0, 0) else
      -- small primes
      let c : ℚ := (List.range 200).foldl (fun c j ↦
        let r := j + 2
        if !r.Prime then c else
          let v (a : ℚ) : ℤ := (expo r a.num.natAbs.log2.succ a.num.natAbs : ℤ) - expo r a.den.log2.succ a.den
          let e := (cs.map fun t ↦ Int.fdiv (v t.2) t.1).foldl min ((cs.map fun t ↦ Int.fdiv (v t.2) t.1).headD 0)
          c * (r : ℚ) ^ e) 1
      let cs := cs.map fun t ↦ (t.1, t.2 / c ^ t.1)
      -- the rest
      let k := (cs.take 3).foldl (fun k t ↦ k.lcm t.1) 1
      let g := (cs.take 3).foldl (fun g t ↦ g.gcd (rough t.2.num.natAbs ^ (k / t.1))) 0
      let h := ((cs.take 6).filter fun t ↦ k % t.1 = 0).foldl (fun h t ↦ h.lcm (t.2.den ^ (k / t.1))) 1
      let root (m : ℕ) : ℕ := let r := AntiderivCheck.MQ.natRoot k m; if r ^ k = m then r else 1
      let g := root g
      let g := if cs.all fun t ↦ t.2.num.natAbs % g ^ t.1 = 0 then g else 1
      let c' : ℚ := (g : ℚ) / (root h : ℕ)
      -- what is left in the denominators
      let c' := cs.foldl (fun c' t ↦ c' / ((t.2 / c' ^ t.1).den : ℚ)) c'
      (c * c', b)

end VerifiedRisch
