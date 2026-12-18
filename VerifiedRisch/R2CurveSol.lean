import VerifiedRisch.R2CurveCode
import VerifiedRisch.R2IdealLat
import VerifiedRisch.R2InfLen

/-!
# Reading the solutions off the output of `rdeAuto` (milestone H6)

`esem_ofW_red`: `ofW o (q, c)` denotes `Σ cₘ wₘ / q`. `sol_sum`: if `q Z = Σ yᵢ wᵢ` with `yᵢ`
the forms `ys` at the parameters `π`, then `Z = Σₚ πₚ zₚ`, `zₚ` the element `ofW o (q, ys[p])`
whose coordinates are the `p`-th coefficients of the forms.
-/

set_option linter.unusedSectionVars false

open Polynomial Differential

namespace VerifiedRisch.R2

open GPoly Ech

section Sol

variable {β : Type*} {Pi : RischOps β} {κ : Type*} [Field κ] [Differential κ]
  [CharZero κ] (R : RischField κ Pi) [Differential (RatFunc κ)]
  {A : Type*} [CommRing A] [Algebra (RatFunc κ) A] [Algebra κ[X] A]
  [IsScalarTower κ[X] (RatFunc κ) A]

local notation "tp" => GPoly.toPoly R.M
local notation "aK" => algebraMap κ[X] (RatFunc κ)

omit [Differential (RatFunc κ)] [IsScalarTower κ[X] (RatFunc κ) A] [Algebra (RatFunc κ) A] in
lemma ev_lcomb_red (θ : A) (n : ℕ) (c : Row β) (rs : List (Row β)) :
    ev R.M θ n (lcomb Pi.O c rs) = ∑ m ∈ Finset.range rs.length,
      algebraMap κ[X] A (rsem R.M c m) * ev R.M θ n (rs.getD m []) := by
  simp only [ev_eq_evF, rsem_eq_sum_getD, Finset.sum_apply, _root_.Pi.smul_apply, smul_eq_mul,
    map_sum,
    map_mul, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

/-- `ofW o (q, c)` denotes `Σ cₘ wₘ / q`. -/
lemma esem_ofW_red (θ : A) (k : ℕ) (o : Ord β) (hl : o.2.length = k + 1) (q : GPoly β)
    (c : Row β) (hq : tp q ≠ 0) (ho : tp o.1 ≠ 0) :
    esem R.M θ k (ofW Pi.O o (q, c)) * algebraMap κ[X] A (tp q) =
      ∑ m ∈ Finset.range (k + 1), algebraMap κ[X] A (rsem R.M c m) * wv R.M θ k o m := by
  have hq' : aK (tp q) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective κ[X] (RatFunc κ))).2 hq
  simp only [esem, ofW]
  rw [ev_lcomb_red R θ (k + 1) c o.2, hl, GPoly.toPoly_mul, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [wv, inverse_alg ho, show algebraMap κ[X] A (tp q * tp o.1) =
      algebraMap κ[X] A (tp q) * algebraMap κ[X] A (tp o.1) from map_mul _ _ _,
    ← map_mul, inverse_alg (mul_ne_zero hq ho)]
  rw [alg_eq' (A := A) (tp q)]
  have ho' : aK (tp o.1) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective κ[X] (RatFunc κ))).2 ho
  have hk : (aK (tp q * tp o.1))⁻¹ * aK (tp q) = (aK (tp o.1))⁻¹ := by
    rw [map_mul]; field_simp
  have h2 : algebraMap (RatFunc κ) A (aK (tp q * tp o.1))⁻¹ *
      algebraMap (RatFunc κ) A (aK (tp q)) = algebraMap (RatFunc κ) A (aK (tp o.1))⁻¹ := by
    rw [← map_mul, hk]
  calc _ = algebraMap κ[X] A (rsem R.M c m) * ev R.M θ (k + 1) (o.2.getD m []) *
        (algebraMap (RatFunc κ) A (aK (tp q * tp o.1))⁻¹ *
          algebraMap (RatFunc κ) A (aK (tp q))) := by ring
    _ = _ := by rw [h2]; ring

omit [Differential (RatFunc κ)] [IsScalarTower κ[X] (RatFunc κ) A] [Algebra (RatFunc κ) A]
  [Algebra κ[X] A] in
/-- The `p`-th column of the forms `ys`, as a vector of polynomials. -/
lemma polyOf_cols (ys : List (List (List β))) (np : ℕ) (hys : ∀ i, FL np (ys.getD i []))
    (π : ℕ → κ) (i : ℕ) :
    polyOf R.M (ys.getD i []) π = ∑ p ∈ Finset.range np, C (π p) *
      tp ((ys.map fun y ↦ y.map fun φ ↦ φ.getD p Pi.O.zero).getD i []) := by
  ext l
  rw [coeff_polyOf, finsetSum_coeff]
  simp only [coeff_C_mul]
  rw [VerifiedRisch.ev_eq_sum R.M _ π np (hys i l)]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  have h1 := List.getD_map (fun y : List (List β) ↦ y.map fun φ ↦ φ.getD p Pi.O.zero)
    (l := ys) (n := i) (d := [])
  have h2 := List.getD_map (fun φ : List β ↦ φ.getD p Pi.O.zero) (l := ys.getD i []) (n := l)
    (d := [])
  simp only [List.map_nil, List.getD_nil] at h1 h2
  rw [coeff_toPoly_sem R.M, h1, h2, mul_comm]

/-- **The solution is the combination of the columns**: `Q Z = Σ yᵢ wᵢ` with `yᵢ` the forms at
`π` gives `Z = Σₚ πₚ zₚ`, `zₚ = ofW o (Q, column p)`. -/
theorem sol_sum [FaithfulSMul κ[X] A] [NzUnit κ A] (θ : A) (k : ℕ) (o : Ord β)
    (hl : o.2.length = k + 1) (ho : tp o.1 ≠ 0) (Q : GPoly β) (hQ : tp Q ≠ 0)
    (ys : List (List (List β))) (np : ℕ) (hys : ∀ i, FL np (ys.getD i [])) (π : ℕ → κ) (Z : A)
    (hZ : algebraMap κ[X] A (tp Q) * Z = ∑ i ∈ Finset.range (k + 1),
      algebraMap κ[X] A (polyOf R.M (ys.getD i []) π) * wv R.M θ k o i) :
    Z = ∑ p ∈ Finset.range np, algebraMap κ[X] A (C (π p)) * esem R.M θ k
      (ofW Pi.O o (Q, ys.map fun y ↦ y.map fun φ ↦ φ.getD p Pi.O.zero)) := by
  refine (NzUnit.isUnit_algebraMap (K := κ) hQ).mul_left_cancel ?_
  rw [hZ, Finset.mul_sum]
  simp only [polyOf_cols R ys np hys π, map_sum, map_mul, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  have := esem_ofW_red R θ k o hl Q (ys.map fun y ↦ y.map fun φ ↦ φ.getD p Pi.O.zero) hQ ho
  rw [mul_left_comm, mul_comm (algebraMap κ[X] A (toPoly R.M Q)), this, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  simp only [rsem, ent]
  rw [mul_assoc]

end Sol

end VerifiedRisch.R2
