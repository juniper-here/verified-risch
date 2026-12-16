import VerifiedRisch.PolyForm

/-!
# Top coefficients at a weighted degree

`DegLe p D`: every coefficient of `p` above `D : ℤ` vanishes; `cz p D` is the coefficient at `D`
(zero when `D < 0`). Products, sums and `t′ = w₀ + w₁ t` derivatives keep the bound, with the top
coefficient computed from the factors'.
-/

open Polynomial Differential

namespace VerifiedRisch

variable {K : Type*} [Field K]

/-- All coefficients of `p` above `D` vanish. -/
def DegLe (p : K[X]) (D : ℤ) : Prop := ∀ l : ℕ, D < l → p.coeff l = 0

/-- The coefficient of `p` at `D` (zero when `D < 0`). -/
def cz (p : K[X]) (D : ℤ) : K := if 0 ≤ D then p.coeff D.toNat else 0

lemma DegLe.eq_zero {p : K[X]} {D : ℤ} (h : DegLe p D) (hD : D < 0) : p = 0 :=
  Polynomial.ext fun l ↦ by rw [h l (by omega), coeff_zero]

lemma DegLe.mono {p : K[X]} {D D' : ℤ} (h : DegLe p D) (hD : D ≤ D') : DegLe p D' :=
  fun l hl ↦ h l (by omega)

lemma cz_of_lt {p : K[X]} {D D' : ℤ} (h : DegLe p D) (hD : D < D') : cz p D' = 0 := by
  unfold cz; split_ifs; · exact h _ (by omega)
  rfl

lemma degLe_zero (D : ℤ) : DegLe (0 : K[X]) D := fun _ _ ↦ coeff_zero _

lemma DegLe.add {p q : K[X]} {D : ℤ} (hp : DegLe p D) (hq : DegLe q D) : DegLe (p + q) D :=
  fun l hl ↦ by rw [coeff_add, hp l hl, hq l hl, add_zero]

lemma DegLe.neg {p : K[X]} {D : ℤ} (hp : DegLe p D) : DegLe (-p) D :=
  fun l hl ↦ by rw [coeff_neg, hp l hl, neg_zero]

lemma DegLe.sub {p q : K[X]} {D : ℤ} (hp : DegLe p D) (hq : DegLe q D) : DegLe (p - q) D :=
  fun l hl ↦ by rw [coeff_sub, hp l hl, hq l hl, sub_zero]

lemma cz_add (p q : K[X]) (D : ℤ) : cz (p + q) D = cz p D + cz q D := by
  unfold cz; split_ifs <;> simp

lemma cz_sub (p q : K[X]) (D : ℤ) : cz (p - q) D = cz p D - cz q D := by
  unfold cz; split_ifs <;> simp

lemma degLe_sum {ι : Type*} (s : Finset ι) (f : ι → K[X]) {D : ℤ} (h : ∀ i ∈ s, DegLe (f i) D) :
    DegLe (∑ i ∈ s, f i) D :=
  fun l hl ↦ by rw [finsetSum_coeff]; exact Finset.sum_eq_zero fun i hi ↦ h i hi l hl

lemma cz_sum {ι : Type*} (s : Finset ι) (f : ι → K[X]) (D : ℤ) :
    cz (∑ i ∈ s, f i) D = ∑ i ∈ s, cz (f i) D := by
  unfold cz; split_ifs
  · exact finsetSum_coeff _ _ _
  · simp

lemma DegLe.mul {p q : K[X]} {D1 D2 : ℤ} (hp : DegLe p D1) (hq : DegLe q D2) :
    DegLe (p * q) (D1 + D2) ∧ cz (p * q) (D1 + D2) = cz p D1 * cz q D2 := by
  by_cases h1 : D1 < 0
  · rw [hp.eq_zero h1, zero_mul]; exact ⟨degLe_zero _, by simp [cz]⟩
  by_cases h2 : D2 < 0
  · rw [hq.eq_zero h2, mul_zero]; exact ⟨degLe_zero _, by simp [cz]⟩
  have key : ∀ l : ℕ, D1 + D2 ≤ l → (p * q).coeff l =
      if (l : ℤ) = D1 + D2 then p.coeff D1.toNat * q.coeff D2.toNat else 0 := by
    intro l hl
    rw [coeff_mul]
    split_ifs with he
    · rw [Finset.sum_eq_single (D1.toNat, D2.toNat)]
      · rintro ⟨x, y⟩ hxy hne
        rw [Finset.mem_antidiagonal] at hxy
        rcases lt_or_gt_of_ne (show x ≠ D1.toNat by rintro rfl; exact hne (by simp; omega)) with
          h | h
        · rw [hq y (by omega), mul_zero]
        · rw [hp x (by omega), zero_mul]
      · intro h; exact absurd (Finset.mem_antidiagonal.mpr (by omega)) h
    · refine Finset.sum_eq_zero fun ⟨x, y⟩ hxy ↦ ?_
      rw [Finset.mem_antidiagonal] at hxy
      rcases le_or_gt (x : ℤ) D1 with h | h
      · rw [hq y (by omega), mul_zero]
      · rw [hp x h, zero_mul]
  refine ⟨fun l hl ↦ by rw [key l hl.le, ite_eq_right (by omega)], ?_⟩
  unfold cz
  rw [ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left (by omega),
    key _ (by omega), ite_eq_left (by omega)]

lemma DegLe.mul' {p q : K[X]} {D1 D2 D : ℤ} (hp : DegLe p D1) (hq : DegLe q D2)
    (h : D1 + D2 = D) : DegLe (p * q) D ∧ cz (p * q) D = cz p D1 * cz q D2 := by
  subst h; exact hp.mul hq

variable [Differential K]

lemma DegLe.deriv {y : K[X]} {D : ℤ} (w0 w1 : K) (hy : DegLe y D) :
    DegLe (implicitDeriv (C w0 + C w1 * X) y) D ∧
      cz (implicitDeriv (C w0 + C w1 * X) y) D = (cz y D)′ + (D * w1) * cz y D := by
  by_cases h : D < 0
  · rw [hy.eq_zero h, map_zero]; exact ⟨degLe_zero _, by simp [cz, h.not_ge]⟩
  refine ⟨fun l hl ↦ ?_, ?_⟩
  · rw [coeff_implicitDeriv_lin, hy l hl, hy (l + 1) (by omega)]; simp
  · unfold cz
    rw [ite_eq_left (by omega), ite_eq_left (by omega), coeff_implicitDeriv_lin,
      hy (D.toNat + 1) (by omega), mul_zero, add_zero]
    congr 3
    rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]


/-- **The top coefficient of one coordinate of `a Y′ + b Y`** (times `E`) at weighted degree
`j`: with `yᵢ` of degree `≤ j + eᵢ` and `Mᵢₖ` of degree `≤ deg E + eₖ − eᵢ` (no pole at
infinity), the coordinate `k` has degree `≤ δ + deg E + j + eₖ`, with top coefficient read from the
factors' top coefficients. -/
theorem top_coord (w0 w1 : K) (A B E : K[X]) (Ms ys : ℕ → K[X]) (e : ℕ → ℤ) (n k : ℕ)
    (δ dE j : ℤ) (hA : DegLe A δ) (hB : DegLe B δ) (hE : DegLe E dE)
    (hy : ∀ i < n, DegLe (ys i) (j + e i)) (hM : ∀ i < n, DegLe (Ms i) (dE + e k - e i))
    (hk : k < n) :
    DegLe (A * (E * implicitDeriv (C w0 + C w1 * X) (ys k) + ∑ i ∈ Finset.range n, Ms i * ys i)
        + E * B * ys k) (δ + dE + j + e k) ∧
      cz (A * (E * implicitDeriv (C w0 + C w1 * X) (ys k) + ∑ i ∈ Finset.range n, Ms i * ys i)
        + E * B * ys k) (δ + dE + j + e k) =
      cz A δ * (cz E dE * ((cz (ys k) (j + e k))′ + ((j + e k) * w1) * cz (ys k) (j + e k)) +
        ∑ i ∈ Finset.range n, cz (Ms i) (dE + e k - e i) * cz (ys i) (j + e i)) +
      cz E dE * cz B δ * cz (ys k) (j + e k) := by
  obtain ⟨hd1, hd2⟩ := (hy k hk).deriv w0 w1
  obtain ⟨he1, he2⟩ := hE.mul' hd1 (rfl : dE + (j + e k) = _)
  have hm : ∀ i < n, DegLe (Ms i * ys i) (dE + (j + e k)) ∧
      cz (Ms i * ys i) (dE + (j + e k)) = cz (Ms i) (dE + e k - e i) * cz (ys i) (j + e i) :=
    fun i hi ↦ (hM i hi).mul' (hy i hi) (by ring)
  have hs1 := degLe_sum (Finset.range n) _ fun i hi ↦ (hm i (Finset.mem_range.1 hi)).1
  obtain ⟨ha1, ha2⟩ := hA.mul' (he1.add hs1) (by ring : δ + (dE + (j + e k)) = δ + dE + j + e k)
  obtain ⟨hb1, hb2⟩ := (hE.mul hB).1.mul' (hy k hk)
    (by ring : dE + δ + (j + e k) = δ + dE + j + e k)
  refine ⟨ha1.add hb1, ?_⟩
  rw [cz_add, ha2, hb2, cz_add, he2, hd2, cz_sum, (hE.mul hB).2]
  rw [Finset.sum_congr rfl fun i hi ↦ (hm i (Finset.mem_range.1 hi)).2, Int.cast_add]

end VerifiedRisch
