import VerifiedRisch.R2InfRun
import VerifiedRisch.R2InfLoopSound

/-!
# The loop at infinity is complete, in `L` (milestone 2, step 7 proofs)

`Lop_coords`: `E (a Y′ + b Y)` has coordinates `Lop y` in the basis `W` (`E Wᵢ′ = Σⱼ Mᵢⱼ Wⱼ`).
`infPrde_complete_L`: a true solution `Y = Σ yᵢ Wᵢ` of `a Y′ + b Y = Σ cₘ Gₘ` in `L`, with `W`
independent over `K[t]` and `yᵢ` of weighted degree `≤ N`, is reproduced by `infPrde`
(`infPrde_complete`).
-/

open Polynomial Differential

set_option linter.unusedSectionVars false

namespace VerifiedRisch.R2

open GPoly Ech

variable {α K : Type*} [Field K] [Differential K] {O : COps α} (M : CField α K O) (n : ℕ)
variable {L : Type*} [CommRing L] [Algebra K[X] L] [Differential L]

local notation "tp" => GPoly.toPoly M
local notation "alg" => algebraMap K[X] L

/-- **`E (a Y′ + b Y)` in the basis `W`.** -/
theorem Lop_coords (w0 w1 : K) (A B E : K[X]) (Ms : ℕ → ℕ → K[X])
    (hD : ∀ p : K[X], (alg p)′ = alg (implicitDeriv (C w0 + C w1 * X) p))
    (W : ℕ → L) (hW : ∀ i < n, alg E * (W i)′ = ∑ j ∈ Finset.range n, alg (Ms i j) * W j)
    (y : ℕ → K[X]) :
    alg E * (alg A * (∑ i ∈ Finset.range n, alg (y i) * W i)′ +
      alg B * ∑ i ∈ Finset.range n, alg (y i) * W i) =
    ∑ k ∈ Finset.range n, alg (Lop w0 w1 A B E Ms n y k) * W k := by
  set D := implicitDeriv (C w0 + C w1 * X)
  have hY : (∑ i ∈ Finset.range n, alg (y i) * W i)′ =
      ∑ i ∈ Finset.range n, (alg (D (y i)) * W i + alg (y i) * (W i)′) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Derivation.leibniz, hD, smul_eq_mul, smul_eq_mul]; ring
  have hEW : alg E * ∑ i ∈ Finset.range n, alg (y i) * (W i)′ =
      ∑ j ∈ Finset.range n, alg (∑ i ∈ Finset.range n, Ms i j * y i) * W j := by
    rw [Finset.mul_sum]
    rw [Finset.sum_congr rfl fun i hi ↦ by
      rw [mul_left_comm, hW i (Finset.mem_range.1 hi), Finset.mul_sum]]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_mul]; ring
  have hr : ∀ s1 s2 s3 : L, alg E * (alg A * (s1 + s2) + alg B * s3) =
      alg A * (alg E * s1) + alg A * (alg E * s2) + alg B * (alg E * s3) := fun _ _ _ ↦ by ring
  rw [hY, Finset.sum_add_distrib, hr, hEW]
  simp only [Lop, Finset.mul_sum, map_add, map_mul, add_mul, Finset.sum_add_distrib]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

/-- Coordinates in an independent family are unique. -/
lemma coords_eq_of_li (W : ℕ → L) (hli : LinearIndependent K[X] fun i : Fin n ↦ W i)
    (u v : ℕ → K[X])
    (h : ∑ k ∈ Finset.range n, alg (u k) * W k = ∑ k ∈ Finset.range n, alg (v k) * W k) :
    ∀ k < n, u k = v k := by
  have h0 : ∑ k : Fin n, (u k - v k) • W k = 0 := by
    simp only [Algebra.smul_def, map_sub, sub_mul, Finset.sum_sub_distrib]
    rw [← Finset.sum_range (fun k ↦ alg (u k) * W k), ← Finset.sum_range (fun k ↦ alg (v k) * W k),
      h, sub_self]
  intro k hk
  exact sub_eq_zero.1 (Fintype.linearIndependent_iff.1 hli _ h0 ⟨k, hk⟩)

/-- **The loop at infinity is complete, in `L`.** -/
theorem infPrde_complete_L [FaithfulSMul K[X] L]
    (prdeR : α → List (List α) → List (List α) × List (List α))
    (w0 w1 : α) (EM : GPoly α × List (Row α)) (e : List ℤ) (a b : GPoly α) (Gs : List (Row α))
    (hD : ∀ p : K[X], (alg p)′ = alg (implicitDeriv (C (M.sem w0) + C (M.sem w1) * X) p))
    (W : ℕ → L) (hW : ∀ i < n, alg (tp EM.1) * (W i)′ =
      ∑ j ∈ Finset.range n, alg (tp (mat EM.2 i j)) * W j)
    (hli : LinearIndependent K[X] fun i : Fin n ↦ W i)
    (y : ℕ → K[X]) (c : ℕ → K)
    (hY : alg (tp a) * (∑ i ∈ Finset.range n, alg (y i) * W i)′ +
      alg (tp b) * ∑ i ∈ Finset.range n, alg (y i) * W i =
      ∑ m ∈ Finset.range Gs.length, alg (C (c m)) *
        ∑ j ∈ Finset.range n, alg (tp (Ech.ent j (Gs.getD m []))) * W j)
    (hE : tp EM.1 ≠ 0)
    (hM : ∀ i < n, ∀ k < n, DegLe (tp (mat EM.2 i k))
      ((tp EM.1).natDegree + e.getD k 0 - e.getD i 0))
    (ha : M.sem (a.getD (a.length - 1) O.zero) ≠ 0)
    (hb : b = [] ∨ M.sem (b.getD (b.length - 1) O.zero) ≠ 0)
    (hO : OSpec M n prdeR (dTop (M.sem w1) (tp EM.1) (fun i k ↦ tp (mat EM.2 i k)) e))
    (N : ℤ) (hc' : ∀ m < Gs.length, (c m)′ = 0) (he : e.length = n)
    (hN : ∀ i < n, DegLe (y i) (N + e.getD i 0)) :
    ∃ π : ℕ → K, (∀ p, (π p)′ = 0) ∧ (∀ m < Gs.length, π m = c m) ∧
      (∀ i < n, y i = polyOf M ((infPrde O n prdeR w0 w1 EM e a b Gs N).ys.getD i []) π) ∧
      ∀ ρ ∈ (infPrde O n prdeR w0 w1 EM e a b Gs N).rows, VerifiedRisch.ev M ρ π = 0 := by
  refine infPrde_complete M n prdeR w0 w1 EM e a b Gs y c ?_ hE hM ha hb hO N hc' he hN
  have h1 := Lop_coords n (M.sem w0) (M.sem w1) (tp a) (tp b) (tp EM.1)
    (fun i k ↦ tp (mat EM.2 i k)) hD W hW y
  rw [hY] at h1
  have h2 : alg (tp EM.1) * ∑ m ∈ Finset.range Gs.length, alg (C (c m)) *
        ∑ j ∈ Finset.range n, alg (tp (Ech.ent j (Gs.getD m []))) * W j =
      ∑ j ∈ Finset.range n, alg (∑ m ∈ Finset.range Gs.length,
        tp EM.1 * tp (Ech.ent j (Gs.getD m [])) * C (c m)) * W j := by
    rw [Finset.mul_sum]
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    simp only [map_mul]; ring
  rw [h2] at h1
  exact fun k hk ↦ (coords_eq_of_li n W hli _ _ h1 k hk).symm

end VerifiedRisch.R2
