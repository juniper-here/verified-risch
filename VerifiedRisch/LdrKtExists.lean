import VerifiedRisch.LdrLift
import VerifiedRisch.PolyPrdeSpec
import VerifiedRisch.KtRat
import VerifiedRisch.Base

/-!
# The relation over `K` exists (DESIGN D7)

`IsQL x`: `x = q · W′ / W` with `q` rational and `W ≠ 0`; closed under sums and rational
multiples. `kRel_exists`: if `λ₀ + Σ qₗ λₗ` (in `K`) is such an element of `K(t)`, then `K` has a
relation `n λ₀ = e′ / e + Σ cₗ λₗ (+ c η)`, by `lk_prim` / `lk_exp`. This is what makes `K`'s test
answer in `ldrKt`.
-/

open Polynomial Differential

namespace VerifiedRisch

section QL

variable (L : Type*) [Field L] [Differential L] [CharZero L]

/-- `x = q · W′ / W` with `q` rational, `W ≠ 0`. -/
def IsQL (x : L) : Prop := ∃ (q : ℚ) (W : L), W ≠ 0 ∧ x = (q : L) * logDeriv W

variable {L}

lemma isQL_add {x y : L} (hx : IsQL L x) (hy : IsQL L y) : IsQL L (x + y) := by
  obtain ⟨q₁, W₁, h₁, rfl⟩ := hx
  obtain ⟨q₂, W₂, h₂, rfl⟩ := hy
  obtain ⟨q, W, hW, he⟩ := qlog_add q₁ q₂ W₁ W₂ h₁ h₂
  exact ⟨q, W, hW, he⟩

lemma isQL_qsmul (r : ℚ) {x : L} (hx : IsQL L x) : IsQL L ((r : L) * x) := by
  obtain ⟨q, W, hW, rfl⟩ := hx
  exact ⟨r * q, W, hW, by push_cast; ring⟩

omit [CharZero L] in
lemma isQL_logDeriv {W : L} (hW : W ≠ 0) : IsQL L (logDeriv W) := ⟨1, W, hW, by simp⟩

lemma isQL_zero : IsQL L (0 : L) := ⟨0, 1, one_ne_zero, by simp⟩

lemma isQL_sum {ι : Type*} (s : Finset ι) (f : ι → L) (hf : ∀ i ∈ s, IsQL L (f i)) :
    IsQL L (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isQL_zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact isQL_add (hf a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

end QL

variable {K : Type*} [Field K] [Differential K] [CharZero K]

local notation "ι" => algebraMap K (RatFunc K)

omit [Differential K] [CharZero K] in
lemma combo_range_map2 (k : ℕ) (cs : ℕ → K) (xs : ℕ → K) :
    combo ((List.range k).map cs) ((List.range k).map xs) = ∑ l ∈ Finset.range k, cs l * xs l := by
  rw [combo_eq_sum, List.length_map, List.length_range]
  exact Finset.sum_congr rfl fun l hl ↦ by
    rw [getD_range_map' k l _ 0 (Finset.mem_range.mp hl), getD_range_map' k l _ 0
      (Finset.mem_range.mp hl)]

/-- **`K` has the relation.** -/
theorem kRel_exists (exp : Bool) (b : K) (v : K[X]) (hv : v = if exp then C b * X else C b)
    (k : ℕ) (lam0 : K) (lam : ℕ → K) (qs : ℕ → ℚ)
    (h : letI := ratFuncOfDeriv v
      IsQL (RatFunc K) (ι (lam0 + ∑ l ∈ Finset.range k, (qs l : K) * lam l))) :
    ∃ (nn : ℤ) (cs : List ℚ) (e : K),
      IsLogDerivRel lam0 ((List.range k).map lam ++ if exp then [b] else []) nn cs e := by
  let _ := ratFuncOfDeriv v
  have _ := differentialAlgebra_ratFuncOfDeriv v
  obtain ⟨q, W, hW, hq⟩ := h
  set d : ℕ := q.den
  have hd : (d : K) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
  have hWa : W ^ q.num ≠ 0 := zpow_ne_zero _ hW
  have hκ : logDeriv (W ^ q.num) = ι ((d : K) * (lam0 + ∑ l ∈ Finset.range k, (qs l : K) * lam l)) := by
    rw [logDeriv_zpowZ, map_mul, hq, map_natCast]
    have : (q.num : RatFunc K) = (d : RatFunc K) * (q : RatFunc K) := by
      rw [Rat.cast_def]; field_simp; rfl
    rw [this]; ring
  set cs0 := (List.range k).map fun l ↦ -((d : ℚ) * qs l)
  have hcomb : combo (cs0.map fun c : ℚ ↦ (c : K)) ((List.range k).map lam) =
      -((d : K) * ∑ l ∈ Finset.range k, (qs l : K) * lam l) := by
    rw [List.map_map, combo_range_map2, Finset.mul_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun l _ ↦ by simp; ring
  have hlen : (cs0.map fun c : ℚ ↦ (c : K)).length = ((List.range k).map lam).length := by
    simp [cs0]
  cases exp with
  | false =>
    obtain ⟨e, he, hκe⟩ := lk_prim b v (by simpa using hv) _ hWa _ hκ
    refine ⟨d, cs0, e, Nat.cast_ne_zero.mpr q.den_nz, by simp [cs0], he, ?_⟩
    simp only [Bool.false_eq_true, ite_false, List.append_nil]
    rw [hcomb, Int.cast_natCast, ← hκe]; ring
  | true =>
    obtain ⟨e, nn, he, hκe⟩ := lk_exp b v (by simpa using hv) _ hWa _ hκ
    refine ⟨d, cs0 ++ [(nn : ℚ)], e, Nat.cast_ne_zero.mpr q.den_nz, by simp [cs0], he, ?_⟩
    simp only [ite_true, List.map_append, List.map_cons, List.map_nil]
    rw [combo_append _ _ hlen, hcomb, combo_cons, combo_nil_left, Int.cast_natCast]
    push_cast
    linear_combination hκe

end VerifiedRisch
