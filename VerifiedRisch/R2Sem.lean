import VerifiedRisch.R2Solve
import VerifiedRisch.R2Pow

/-!
# Round 2: what an order `(d, N)` denotes (milestone 2, step 4b)

In a field `L` over `K[t]` with `θ^n = -(f_0 + ⋯ + f_{n-1} θ^{n-1})` and `1, θ, …, θ^{n-1}`
independent over `K[t]` (`Setup`), an order `(d, N)` with `d ≠ 0` and `N` triangular (`Good`)
denotes the `K[t]`-span of `w_i = d⁻¹ Σ_j N_ij θ^j`. The `w_i` are independent (`wv_indep`).
-/

open Polynomial

set_option linter.unusedSectionVars false

namespace VerifiedRisch.R2

/-- Nonzero polynomials act as units on `L` (true for a field with `K[X]` acting faithfully, and
for a reduced finite algebra over `Frac K[X]`). -/
class NzUnit (K : Type*) [Field K] (L : Type*) [CommRing L] [Algebra K[X] L] : Prop where
  isUnit : ∀ p : K[X], p ≠ 0 → IsUnit (algebraMap K[X] L p)

lemma NzUnit.isUnit_algebraMap {K : Type*} [Field K] {L : Type*} [CommRing L] [Algebra K[X] L]
    [NzUnit K L] {p : K[X]} (hp : p ≠ 0) :
    IsUnit (algebraMap K[X] L p) := NzUnit.isUnit p hp

instance (priority := 100) {K : Type*} [Field K] {L : Type*} [Field L] [Algebra K[X] L]
    [FaithfulSMul K[X] L] : NzUnit K L :=
  ⟨fun _ hp ↦ isUnit_iff_ne_zero.2 fun h ↦
    hp ((map_eq_zero_iff _ (FaithfulSMul.algebraMap_injective K[X] L)).1 h)⟩

lemma NzUnit.noZeroSMulDivisors {K : Type*} [Field K] {L : Type*} [CommRing L]
    [Algebra K[X] L] [NzUnit K L] : NoZeroSMulDivisors K[X] L :=
  ⟨fun {c x} h ↦ by
    by_cases hc : c = 0
    · exact Or.inl hc
    · right
      rw [Algebra.smul_def] at h
      exact (NzUnit.isUnit_algebraMap (K := K) hc).mul_right_eq_zero.1 h⟩

open GPoly Ech

variable {α K : Type*} [Field K] [Differential K] {O : COps α} (M : CField α K O)
variable {L : Type*} [CommRing L] [Algebra K[X] L] (θ : L) (k : ℕ)



/-- `Σ_{j<n} f_j θ^j` for a vector `f`. -/
noncomputable def evF (f : ℕ → K[X]) : L :=
  ∑ j ∈ Finset.range (k + 1), algebraMap K[X] L (f j) * θ ^ j

lemma evF_sum {ι : Type*} (s : Finset ι) (c : ι → K[X]) (f : ι → ℕ → K[X]) :
    evF θ k (∑ i ∈ s, c i • f i) = ∑ i ∈ s, algebraMap K[X] L (c i) * evF θ k (f i) := by
  simp only [evF, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum, map_mul,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- The data of the curve: `θ` is a root of the monic `F` and its powers are independent. -/
structure Setup (fs : Row α) : Prop where
  hfs : rsem M fs ∈ supp (k + 1)
  hθ : θ ^ (k + 1) = -∑ j ∈ Finset.range (k + 1), algebraMap K[X] L (rsem M fs j) * θ ^ j
  hli : LinearIndependent K[X] (fun j : Fin (k + 1) ↦ θ ^ (j : ℕ))

variable {M θ k}

lemma Setup.evF_eq_zero {fs : Row α} (S : Setup M θ k fs) {f : ℕ → K[X]} (hf : f ∈ supp (k + 1))
    (h : evF θ k f = 0) : f = 0 := by
  have := Fintype.linearIndependent_iff.1 S.hli (fun j ↦ f j) (by
    rw [Fin.sum_univ_eq_sum_range (fun j ↦ f j • θ ^ j)]
    simpa [Algebra.smul_def, evF] using h)
  funext j
  rcases lt_or_ge j (k + 1) with hj | hj
  · exact this ⟨j, hj⟩
  · exact hf j hj

variable (M θ k)

/-- The basis vector `w_i` of an order. -/
noncomputable def wv (o : Ord α) (i : ℕ) : L :=
  Ring.inverse (algebraMap K[X] L (toPoly M o.1)) * ev M θ (k + 1) (o.2.getD i [])

/-- Over a field, `wv` is the usual `d⁻¹ Σ_j N_ij θ^j`. -/
lemma wv_eq_inv {L : Type*} [Field L] [Algebra K[X] L] (θ : L) (o : Ord α) (i : ℕ) :
    wv M θ k o i = (algebraMap K[X] L (toPoly M o.1))⁻¹ * ev M θ (k + 1) (o.2.getD i []) := by
  rw [wv, Ring.inverse_eq_inv']

/-- The order an `(d, N)` denotes, as a `K[t]`-module. -/
noncomputable def ordOf (o : Ord α) : Submodule K[X] L :=
  Submodule.span K[X] (Set.range fun i : Fin (k + 1) ↦ wv M θ k o i)

/-- A well-formed order: `d ≠ 0`, rows supported on `[0, n)` and triangular. -/
structure Good (o : Ord α) : Prop where
  d0 : toPoly M o.1 ≠ 0
  supp : ∀ r ∈ o.2, rsem M r ∈ supp (k + 1)
  tri : IsTri M (k + 1) 0 o.2

variable {M θ k}

lemma length_of_tri {n j : ℕ} {L' : List (Row α)} (h : IsTri M n j L')
    (hs : ∀ r ∈ L', rsem M r ∈ supp n) (hj : j ≤ n) : j + L'.length = n := by
  induction L' generalizing j with
  | nil => exact le_antisymm (by simpa using hj) (by simpa [IsTri] using h)
  | cons r L' ih =>
    obtain ⟨-, h2, h3⟩ := h
    have : j < n := by
      by_contra hc; exact h2 (hs r (by simp) j (by omega))
    have := ih h3 (fun r hr ↦ hs r (by simp [hr])) (by omega)
    simp; omega

lemma Good.length {o : Ord α} (G : Good M k o) : o.2.length = k + 1 := by
  simpa using length_of_tri G.tri G.supp (Nat.zero_le _)

lemma rsem_getD_supp {o : Ord α} (G : Good M k o) (i : ℕ) :
    rsem M (o.2.getD i []) ∈ supp (k + 1) := by
  rw [List.getD_eq_getElem?_getD]
  cases h : o.2[i]? with
  | none => intro j _; simp [rsem, ent]
  | some r => exact G.supp r (List.mem_of_getElem? h)

lemma ev_eq_evF (n : ℕ) (r : Row α) : ev M θ n r = ∑ j ∈ Finset.range n,
    algebraMap K[X] L (rsem M r j) * θ ^ j := rfl

/-- `d Σ c_i w_i` is `Σ_j (Σ_i c_i N_ij) θ^j`. -/
lemma d_mul_sum_wv (o : Ord α) (hd : toPoly M o.1 ≠ 0) [NzUnit K L]
    (c : ℕ → K[X]) :
    algebraMap K[X] L (toPoly M o.1) * ∑ i ∈ Finset.range (k + 1), c i • wv M θ k o i =
      evF θ k (∑ i ∈ Finset.range (k + 1), c i • rsem M (o.2.getD i [])) := by
  have hd' : IsUnit (algebraMap K[X] L (toPoly M o.1)) := NzUnit.isUnit_algebraMap hd
  rw [evF_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [wv, Algebra.smul_def, ← mul_assoc, mul_comm _ (algebraMap _ _ (c i)), mul_assoc,
    ← mul_assoc _ (Ring.inverse _), Ring.mul_inverse_cancel _ hd', one_mul]
  rfl

/-- **The `w_i` are independent.** -/
theorem wv_indep [NzUnit K L] {fs : Row α} (S : Setup M θ k fs) {o : Ord α}
    (G : Good M k o) (c : ℕ → K[X]) (h : ∑ i ∈ Finset.range (k + 1), c i • wv M θ k o i = 0) :
    ∀ i < k + 1, c i = 0 := by
  have h1 := d_mul_sum_wv (M := M) (θ := θ) (k := k) o G.d0 c
  rw [h, mul_zero] at h1
  have h2 := S.evF_eq_zero (Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _
    (rsem_getD_supp G i)) h1.symm
  intro i hi
  have hL := G.length
  have h0 : rsem M ([] : Row α) = 0 := funext fun j ↦ rsem_nil M j
  have e1 := solve_spec M o.2 (k + 1) [] c G.tri (by rw [hL, h2, h0]) i (by omega)
  have e2 := solve_spec M o.2 (k + 1) [] 0 G.tri (by simp [h0]) i (by omega)
  rw [← e1, e2]; rfl

end VerifiedRisch.R2
