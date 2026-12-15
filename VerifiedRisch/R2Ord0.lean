import VerifiedRisch.R2Loop
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic

/-!
# Round 2: the starting order `K[t][θ]` (milestone 2, step 4)

`inv_ord0`: the identity order `ord0` satisfies the Round 2 invariant with `Ō = K[t][θ]`
(`Algebra.adjoin K[t] {θ}`), whose elements are the `K[t]`-combinations of `1, θ, …, θ^(n-1)`.
-/

open Polynomial

set_option linter.unusedSectionVars false

namespace VerifiedRisch.R2

open GPoly Ech Round2

variable {α K : Type*} [Field K] [Differential K] {O : COps α} {M : CField α K O}
variable {L : Type*} [Field L] [Algebra K[X] L] [NoZeroSMulDivisors K[X] L] {θ : L} {k : ℕ}

variable (M) in
lemma toPoly_one : toPoly M [O.one] = 1 := by simp [M.sem_one]

lemma rsem_ord0 (i : ℕ) : rsem M ((ord0 O (k + 1)).2.getD i []) =
    fun j ↦ if i < k + 1 ∧ j = i then 1 else 0 := by
  funext j
  simp only [ord0, List.getD_eq_getElem?_getD, List.getElem?_map]
  rcases lt_or_ge i (k + 1) with hi | hi
  · simp only [List.getElem?_range hi, Option.map_some, Option.getD_some, rsem_mkRow]
    by_cases hj : j = i
    · subst hj; simp [hi, M.sem_one]
    · simp [hj]
  · rw [List.getElem?_eq_none (by simp; omega)]
    simp; omega

lemma isTri_ord0 : ∀ m j, j + m = k + 1 →
    IsTri M (k + 1) j ((List.range' j m).map fun i ↦
      mkRow (k + 1) fun j ↦ if j = i then [O.one] else []) := by
  intro m
  induction m with
  | zero => intro j hj; simp [IsTri]; omega
  | succ m ih =>
    intro j hj
    rw [List.range'_succ, List.map_cons]
    refine ⟨fun i hi ↦ ?_, ?_, ih (j + 1) (by omega)⟩
    · rw [rsem_mkRow]; simp [show i ≠ j by omega]
    · rw [rsem_mkRow]; simp [show j < k + 1 by omega, M.sem_one]

lemma good_ord0 : Good M k (ord0 O (k + 1)) where
  d0 := by simp [ord0, M.sem_one]
  supp r hr := by
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hr
    intro j hj; rw [rsem_mkRow]; simp [show ¬ j < k + 1 by omega]
  tri := by
    have := isTri_ord0 (M := M) (k := k) (k + 1) 0 (by omega)
    simpa [ord0, List.range_eq_range'] using this

lemma wv_ord0 {i : ℕ} (hi : i < k + 1) : wv M θ k (ord0 O (k + 1)) i = θ ^ i := by
  rw [wv, ev_eq_evF, show toPoly M (ord0 O (k + 1)).1 = 1 from by simp [ord0, M.sem_one]]
  simp only [map_one, inv_one, one_mul, rsem_ord0, hi, true_and]
  simp [apply_ite (algebraMap K[X] L), ite_mul, hi]

variable {fs : Row α} (S : Setup M θ k fs)

variable (K) in
/-- The span of `1, θ, …, θ^(n-1)`. -/
noncomputable abbrev powSpan (θ : L) (k : ℕ) : Submodule K[X] L :=
  Submodule.span K[X] (Set.range fun i : Fin (k + 1) ↦ θ ^ (i : ℕ))

lemma pow_mem_powSpan {i : ℕ} (hi : i < k + 1) : θ ^ i ∈ powSpan K θ k :=
  Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩

include S in
lemma mul_mem_powSpan {x : L} (hx : x ∈ powSpan K θ k) : θ * x ∈ powSpan K θ k := by
  induction hx using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨⟨i, hi⟩, rfl⟩ := hv
    rw [← pow_succ']
    rcases lt_or_ge (i + 1) (k + 1) with h | h
    · exact pow_mem_powSpan h
    · rw [show i + 1 = k + 1 by omega, S.hθ]
      refine neg_mem (Submodule.sum_mem _ fun j hj ↦ ?_)
      rw [← Algebra.smul_def]
      exact Submodule.smul_mem _ _ (pow_mem_powSpan (Finset.mem_range.1 hj))
  | zero => simp
  | add a b _ _ ha hb => rw [mul_add]; exact add_mem ha hb
  | smul a v _ hv => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ hv

include S in
lemma pow_mul_mem_powSpan (i : ℕ) {x : L} (hx : x ∈ powSpan K θ k) : θ ^ i * x ∈ powSpan K θ k := by
  induction i with
  | zero => simpa using hx
  | succ i ih => rw [pow_succ', mul_assoc]; exact mul_mem_powSpan S ih

include S in
lemma mul_mem_powSpan' {x y : L} (hx : x ∈ powSpan K θ k) (hy : y ∈ powSpan K θ k) :
    x * y ∈ powSpan K θ k := by
  induction hx using Submodule.span_induction with
  | mem v hv => obtain ⟨⟨i, _⟩, rfl⟩ := hv; exact pow_mul_mem_powSpan S i hy
  | zero => simp
  | add a b _ _ ha hb => rw [add_mul]; exact add_mem ha hb
  | smul a v _ hv => rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ hv

include S in
lemma mem_adjoin_iff_powSpan (x : L) : x ∈ Algebra.adjoin K[X] {θ} ↔ x ∈ powSpan K θ k := by
  let P : Subalgebra K[X] L := (powSpan K θ k).toSubalgebra
    (by simpa using pow_mem_powSpan (θ := θ) (Nat.succ_pos k)) fun x y ↦ mul_mem_powSpan' S
  constructor
  · intro hx
    have hθ : θ ∈ P := show θ ∈ powSpan K θ k by
      simpa using mul_mem_powSpan S (pow_mem_powSpan (K := K) (θ := θ) (Nat.succ_pos k))
    exact (Algebra.adjoin_le (Set.singleton_subset_iff.2 hθ)) hx
  · intro hx
    refine (Submodule.span_le (p := Subalgebra.toSubmodule (Algebra.adjoin K[X] {θ}))).2 ?_ hx
    rintro _ ⟨i, rfl⟩
    exact Subalgebra.pow_mem _ (Algebra.subset_adjoin (Set.mem_singleton θ)) _

include S in
/-- **The start of Round 2.** -/
theorem inv_ord0 : Inv M θ k (ord0 O (k + 1)) (Algebra.adjoin K[X] {θ}) where
  good := good_ord0
  span x := by
    have : (fun i : Fin (k + 1) ↦ wv M θ k (ord0 O (k + 1)) i) = fun i : Fin (k + 1) ↦ θ ^ (i : ℕ) :=
      funext fun i ↦ wv_ord0 i.2
    rw [mem_adjoin_iff_powSpan S, ordOf, this]
  hθ := Algebra.subset_adjoin rfl
  int x hx := by
    have hfg : (Subalgebra.toSubmodule (Algebra.adjoin K[X] {θ})).FG := by
      have : Subalgebra.toSubmodule (Algebra.adjoin K[X] {θ}) = powSpan K θ k :=
        Submodule.ext fun y ↦ mem_adjoin_iff_powSpan S y
      rw [this]
      exact Submodule.fg_span (Set.finite_range _)
    exact IsIntegral.of_mem_of_fg _ hfg x hx

end VerifiedRisch.R2
