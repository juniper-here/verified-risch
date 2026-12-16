import VerifiedRisch.R2InfLoop

/-!
# The loop at infinity is sound (milestone 2, step 7 proofs)

Polynomials whose coefficients are forms (`fpAdd`, `fpMul`, `fpDer`) evaluate as polynomials
(`polyOf_fpAdd`, `polyOf_fpMul`, `polyOf_fpDer`). `resid_spec`: with `E Wᵢ′ = Σⱼ Mᵢⱼ Wⱼ`
(`derivMat_spec`), `resid` is `E (a Y′ + b Y − Σ cₘ Gₘ)` in the basis `W`. `infPrde` appends every
coefficient of the final `resid` to its conditions, so `infPrde_sound`: constant parameters
meeting the conditions give a solution, whatever the degree bound and the oracle.
-/

open Polynomial Differential

set_option linter.unusedSectionVars false

namespace VerifiedRisch.R2

open GPoly Ech

variable {α K : Type*} [Field K] [Differential K] {O : COps α} (M : CField α K O)

local notation "evF" => VerifiedRisch.ev M

omit M in
lemma fAdd_nil_right (u : List α) : fAdd O u [] = u := by cases u <;> rfl

omit M in
lemma getD_fpAdd : ∀ (p q : List (List α)) (l : ℕ),
    (fpAdd O p q).getD l [] = fAdd O (p.getD l []) (q.getD l [])
  | [], q, l => by simp [fpAdd, fAdd]
  | a :: p, [], l => by
    simp only [fpAdd, List.getD_nil, fAdd_nil_right]
  | a :: p, b :: q, 0 => by simp [fpAdd]
  | a :: p, b :: q, l + 1 => by simp only [fpAdd, List.getD_cons_succ]; exact getD_fpAdd p q l

lemma polyOf_fpAdd (p q : List (List α)) (π : ℕ → K) :
    polyOf M (fpAdd O p q) π = polyOf M p π + polyOf M q π := by
  ext l; rw [coeff_add, coeff_polyOf, coeff_polyOf, coeff_polyOf, getD_fpAdd, ev_fAdd]

lemma polyOf_fpMul (A : GPoly α) (p : List (List α)) (π : ℕ → K) :
    polyOf M (fpMul O A p) π = GPoly.toPoly M A * polyOf M p π := by
  ext k
  rw [coeff_polyOf, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [coeff_polyOf, coeff_toPoly_sem M]
  by_cases hk : k < A.length + p.length
  · rw [fpMul, List.getD_eq_getElem _ _ (by simpa using hk), List.getElem_map,
      List.getElem_range, ev_fSum, List.map_map, sum_map_range]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Function.comp, ev_fSmul]
  · rw [List.getD_eq_default _ _ (by simp [fpMul]; omega), ev_nil]
    refine (Finset.sum_eq_zero fun i hi ↦ ?_).symm
    by_cases hi' : i < A.length
    · rw [List.getD_eq_default p _ (by omega), ev_nil, mul_zero]
    · rw [List.getD_eq_default A _ (by omega), M.sem_zero, zero_mul]

lemma polyOf_fpDer (w0 w1 : α) (p : List (List α)) (π : ℕ → K) (hπ : ∀ q, (π q)′ = 0) :
    polyOf M (fpDer O w0 w1 p) π =
      implicitDeriv (C (M.sem w0) + C (M.sem w1) * X) (polyOf M p π) := by
  ext l
  rw [coeff_polyOf]
  by_cases hl : l < p.length
  · rw [fpDer, List.getD_eq_getElem _ _ (by simpa using hl), List.getElem_map,
      List.getElem_range, ev_dqForm M w0 w1 p π hπ]
  · rw [List.getD_eq_default _ _ (by simp [fpDer]; omega), ev_nil, coeff_implicitDeriv_lin,
      coeff_polyOf, coeff_polyOf, List.getD_eq_default p _ (by omega),
      List.getD_eq_default p _ (by omega)]
    simp

lemma polyOf_unit (m : ℕ) (π : ℕ → K) : polyOf M [fUnit O m] π = C (π m) := by
  ext l
  rw [coeff_polyOf, coeff_C]
  rcases l with _ | l
  · simp [ev_fUnit]
  · simp

lemma polyOf_nil (π : ℕ → K) : polyOf M ([] : List (List α)) π = 0 := by simp [polyOf]

lemma polyOf_foldl_range (f : ℕ → List (List α)) (s0 : List (List α)) (π : ℕ → K) (n : ℕ) :
    polyOf M ((List.range n).foldl (fun s i ↦ fpAdd O s (f i)) s0) π =
      polyOf M s0 π + ∑ i ∈ Finset.range n, polyOf M (f i) π := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, polyOf_fpAdd, ih,
      Finset.sum_range_succ, add_assoc]

variable (n : ℕ)

local notation "tp" => GPoly.toPoly M

/-- The value of a coordinate of `resid`. -/
lemma polyOf_resid (w0 w1 : α) (EM : GPoly α × List (Row α)) (a b : GPoly α)
    (Gs : List (Row α)) (ys : List (List (List α))) (π : ℕ → K) (hπ : ∀ q, (π q)′ = 0)
    (j : ℕ) (hj : j < n) :
    polyOf M ((resid O n w0 w1 EM a b Gs ys).getD j []) π =
      tp a * (tp EM.1 * implicitDeriv (C (M.sem w0) + C (M.sem w1) * X) (polyOf M (ys.getD j []) π)
        + ∑ i ∈ Finset.range n, tp (mat EM.2 i j) * polyOf M (ys.getD i []) π) +
      tp EM.1 * tp b * polyOf M (ys.getD j []) π -
      ∑ m ∈ Finset.range Gs.length, tp EM.1 * tp (Ech.ent j (Gs.getD m [])) * C (π m) := by
  rw [resid, List.getD_eq_getElem _ _ (by simpa using hj), List.getElem_map,
    List.getElem_range]
  simp only [polyOf_fpAdd, polyOf_fpMul, polyOf_fpDer M _ _ _ π hπ, polyOf_foldl_range,
    polyOf_nil, zero_add, polyOf_unit, GPoly.toPoly_neg, GPoly.toPoly_mul]
  rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
  simp only [neg_mul]
  ring

variable {L : Type*} [Field L] [Algebra K[X] L] [Differential L]

local notation "alg" => algebraMap K[X] L

/-- **`resid` is `E (a Y′ + b Y − Σ cₘ Gₘ)` in the basis `W`**, for `E Wᵢ′ = Σⱼ Mᵢⱼ Wⱼ`. -/
theorem resid_spec (w0 w1 : α) (EM : GPoly α × List (Row α)) (a b : GPoly α)
    (Gs : List (Row α)) (ys : List (List (List α))) (π : ℕ → K) (hπ : ∀ q, (π q)′ = 0)
    (hD : ∀ p : K[X], (alg p)′ = alg (implicitDeriv (C (M.sem w0) + C (M.sem w1) * X) p))
    (W : ℕ → L) (hW : ∀ i < n, alg (tp EM.1) * (W i)′ =
      ∑ j ∈ Finset.range n, alg (tp (mat EM.2 i j)) * W j) :
    alg (tp EM.1) * (alg (tp a) * (∑ i ∈ Finset.range n, alg (polyOf M (ys.getD i []) π) * W i)′ +
      alg (tp b) * ∑ i ∈ Finset.range n, alg (polyOf M (ys.getD i []) π) * W i -
      ∑ m ∈ Finset.range Gs.length, alg (C (π m)) *
        ∑ j ∈ Finset.range n, alg (tp (Ech.ent j (Gs.getD m []))) * W j) =
    ∑ j ∈ Finset.range n, alg (polyOf M ((resid O n w0 w1 EM a b Gs ys).getD j []) π) * W j := by
  set D := implicitDeriv (C (M.sem w0) + C (M.sem w1) * X)
  set y : ℕ → K[X] := fun i ↦ polyOf M (ys.getD i []) π
  set E := tp EM.1
  have hR : ∑ j ∈ Finset.range n,
      alg (polyOf M ((resid O n w0 w1 EM a b Gs ys).getD j []) π) * W j =
      ∑ j ∈ Finset.range n, alg (tp a * (E * D (y j) +
        ∑ i ∈ Finset.range n, tp (mat EM.2 i j) * y i) + E * tp b * y j -
        ∑ m ∈ Finset.range Gs.length, E * tp (Ech.ent j (Gs.getD m [])) * C (π m)) * W j :=
    Finset.sum_congr rfl fun j hj ↦ by
      rw [polyOf_resid M n w0 w1 EM a b Gs ys π hπ j (Finset.mem_range.1 hj)]
  rw [hR]
  have hY : (∑ i ∈ Finset.range n, alg (y i) * W i)′ =
      ∑ i ∈ Finset.range n, (alg (D (y i)) * W i + alg (y i) * (W i)′) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Derivation.leibniz, hD, smul_eq_mul, smul_eq_mul]; ring
  have hEW : alg E * ∑ i ∈ Finset.range n, alg (y i) * (W i)′ =
      ∑ j ∈ Finset.range n, alg (∑ i ∈ Finset.range n, tp (mat EM.2 i j) * y i) * W j := by
    rw [Finset.mul_sum]
    rw [Finset.sum_congr rfl fun i hi ↦ by
      rw [mul_left_comm, hW i (Finset.mem_range.1 hi), Finset.mul_sum]]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_mul]; ring
  have hG : alg E * ∑ m ∈ Finset.range Gs.length, alg (C (π m)) *
        ∑ j ∈ Finset.range n, alg (tp (Ech.ent j (Gs.getD m []))) * W j =
      ∑ j ∈ Finset.range n, alg (∑ m ∈ Finset.range Gs.length,
        E * tp (Ech.ent j (Gs.getD m [])) * C (π m)) * W j := by
    rw [Finset.mul_sum]
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    simp only [map_mul]; ring
  have hA : alg E * (alg (tp a) * ∑ i ∈ Finset.range n,
        (alg (D (y i)) * W i + alg (y i) * (W i)′)) =
      ∑ j ∈ Finset.range n, alg (tp a) * (alg (E * D (y j)) * W j) +
        alg (tp a) * ∑ j ∈ Finset.range n,
          alg (∑ i ∈ Finset.range n, tp (mat EM.2 i j) * y i) * W j := by
    rw [← hEW]
    simp only [Finset.sum_add_distrib, mul_add, Finset.mul_sum, map_mul]
    congr 1 <;> exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hY, mul_sub, mul_add, hA, hG]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [map_add, map_sub, map_mul]
  ring

omit M in
lemma mem_flatten_getD (R : List (List (List α))) (j l : ℕ) (hj : j < R.length)
    (hl : l < (R.getD j []).length) : (R.getD j []).getD l [] ∈ R.flatten := by
  refine List.mem_flatten.2 ⟨R.getD j [], ?_, ?_⟩
  · rw [List.getD_eq_getElem _ _ hj]; exact List.getElem_mem _
  · rw [List.getD_eq_getElem _ _ hl]; exact List.getElem_mem _

/-- **Soundness of `infPrde`**: constant parameters meeting every condition give a solution
`Y = Σ yᵢ Wᵢ` of `a Y′ + b Y = Σ cₘ Gₘ` with `cₘ = πₘ`. -/
theorem infPrde_sound [FaithfulSMul K[X] L]
    (prdeR : α → List (List α) → List (List α) × List (List α)) (w0 w1 : α)
    (EM : GPoly α × List (Row α)) (e : List ℤ) (a b : GPoly α) (Gs : List (Row α)) (N : ℤ)
    (π : ℕ → K) (hπ : ∀ q, (π q)′ = 0)
    (hD : ∀ p : K[X], (alg p)′ = alg (implicitDeriv (C (M.sem w0) + C (M.sem w1) * X) p))
    (W : ℕ → L) (hE : tp EM.1 ≠ 0) (hW : ∀ i < n, alg (tp EM.1) * (W i)′ =
      ∑ j ∈ Finset.range n, alg (tp (mat EM.2 i j)) * W j)
    (hrows : ∀ ρ ∈ (infPrde O n prdeR w0 w1 EM e a b Gs N).rows, VerifiedRisch.ev M ρ π = 0) :
    alg (tp a) * (∑ i ∈ Finset.range n, alg (polyOf M
        ((infPrde O n prdeR w0 w1 EM e a b Gs N).ys.getD i []) π) * W i)′ +
      alg (tp b) * ∑ i ∈ Finset.range n, alg (polyOf M
        ((infPrde O n prdeR w0 w1 EM e a b Gs N).ys.getD i []) π) * W i =
      ∑ m ∈ Finset.range Gs.length, alg (C (π m)) *
        ∑ j ∈ Finset.range n, alg (tp (Ech.ent j (Gs.getD m []))) * W j := by
  set st := infPrde O n prdeR w0 w1 EM e a b Gs N
  have h0 : ∀ j < n, polyOf M ((resid O n w0 w1 EM a b Gs st.ys).getD j []) π = 0 := by
    intro j hj
    ext l
    rw [coeff_polyOf, coeff_zero]
    by_cases hl : l < ((resid O n w0 w1 EM a b Gs st.ys).getD j []).length
    · refine hrows _ (List.mem_append_right _ (mem_flatten_getD _ j l ?_ hl))
      simpa [resid] using hj
    · rw [List.getD_eq_default _ _ (by omega), ev_nil]
  have h := resid_spec M n w0 w1 EM a b Gs st.ys π hπ hD W hW
  have hz : ∑ j ∈ Finset.range n,
      alg (polyOf M ((resid O n w0 w1 EM a b Gs st.ys).getD j []) π) * W j = 0 :=
    Finset.sum_eq_zero fun j hj ↦ by rw [h0 j (Finset.mem_range.1 hj), map_zero, zero_mul]
  rw [hz] at h
  have hE' : alg (tp EM.1) ≠ 0 :=
    (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective K[X] L)).2 hE
  exact sub_eq_zero.1 ((mul_eq_zero.1 h).resolve_left hE')

end VerifiedRisch.R2
