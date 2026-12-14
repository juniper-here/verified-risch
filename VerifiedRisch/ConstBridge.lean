import RischTragerBronstein.Elementary.ConstDescent
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure

/-!
# The constants bridge: a monomial stays transcendental over the new constants

Let `L ⊇ K` be differential fields, `t ∈ L` transcendental over `K`, and suppose `L` has no
constants outside `K`. Then in **any** differential extension `E ⊇ L`, `t` is still
transcendental over `K(C)`, where `C` is the field of constants of `E`
(`transcendental_adjoin_constants`).

This is what lets the residue criterion run after the strong Liouville theorem: an elementary
integral gives a Liouville form over `L(C) = K(C)(t)`, and RTB's residue-test step theorems need
`t` transcendental over the base `K(C)` (that base contains every constant of `E`, so it has no new
constants either).

Proof: constants of `E` that are linearly independent over the constants `k` of `L` stay linearly
independent over `L` (RTB's `linearIndependent_constants`). Take a `k`-basis `b` of the constants
of `E`; every element of `K[C]` is a `K`-combination of the `bⱼ` (constants of `L` lie in `K`), so
`∑ aᵢ tⁱ = 0` with `aᵢ ∈ K[C]` reads `∑ⱼ (∑ᵢ aᵢⱼ tⁱ) bⱼ = 0` with `∑ᵢ aᵢⱼ tⁱ ∈ L`; hence every
`∑ᵢ aᵢⱼ tⁱ` vanishes, and every `aᵢⱼ` by transcendence over `K`.
-/

open Polynomial Differential

namespace VerifiedRisch

universe w

variable {K L : Type*} {E : Type w} [Field K] [Field L] [Field E]
variable [Differential K] [Differential L] [Differential E]
variable [Algebra K L] [Algebra L E] [Algebra K E] [IsScalarTower K L E]
variable [DifferentialAlgebra L E]

/-- The constants of `E` as a vector space over a field `k` of constants. -/
def constSubmodule (k : Type*) [Field k] [Algebra k E] (hk : ∀ a : k, (algebraMap k E a)′ = 0) :
    Submodule k E where
  carrier := {c | c′ = 0}
  add_mem' {a b} ha hb := by simp_all
  zero_mem' := by simp
  smul_mem' a c hc := by
    simp only [Set.mem_ofPred_eq] at hc ⊢
    rw [Algebra.smul_def, Derivation.leibniz, hc, hk a, smul_zero, smul_zero, add_zero]

omit [Differential K] in
/-- The constants of `E` are `K`-combinations of a family `b` of constants that is linearly
independent over `L`. -/
theorem exists_constBasis (hconst : ∀ a : L, a′ = 0 → a ∈ Set.range (algebraMap K L)) :
    ∃ (ι : Type w) (b : ι → E), (∀ i, (b i)′ = 0) ∧ LinearIndependent L b ∧
      ∀ c : E, c′ = 0 → c ∈ Submodule.span K (Set.range b) := by
  classical
  let k := constants L
  have hkL : ∀ a : k, (algebraMap k L a)′ = 0 := fun a ↦ a.2
  have hkE : ∀ a : k, (algebraMap k E a)′ = 0 := fun a ↦ by
    rw [IsScalarTower.algebraMap_apply k L E, deriv_algebraMap, hkL, map_zero]
  let V := constSubmodule (E := E) k hkE
  let ℬ := Module.Free.chooseBasis k V
  refine ⟨_, fun i ↦ (ℬ i : E), fun i ↦ (ℬ i).2, ?_, ?_⟩
  · refine linearIndependent_constants (k := k) hkL (fun a ha ↦ ⟨⟨a, ha⟩, rfl⟩) _
      (fun i ↦ (ℬ i).2) ?_
    exact ℬ.linearIndependent.map' V.subtype (by simp)
  · intro c hc
    let cV : V := ⟨c, hc⟩
    have hrepr := ℬ.linearCombination_repr cV
    have hc' : c = (ℬ.repr cV).sum fun i a ↦ algebraMap k E a * (ℬ i : E) := by
      have := congrArg Subtype.val hrepr
      rw [Finsupp.linearCombination_apply] at this
      change _ = c at this
      rw [← this]
      simp [Finsupp.sum, Algebra.smul_def]
    rw [hc']
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    obtain ⟨κ, hκ⟩ := hconst _ (hkL (ℬ.repr cV i))
    have : algebraMap k E (ℬ.repr cV i) = algebraMap K E κ := by
      rw [IsScalarTower.algebraMap_apply k L E, ← hκ, ← IsScalarTower.algebraMap_apply]
    simp only []
    rw [this, ← Algebra.smul_def]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

omit [Differential K] in
/-- **The constants bridge.** If `t ∈ L` is transcendental over `K` and `L` has no constants
outside `K`, then `t` is transcendental over `K[C]`, `C` the constants of any extension `E ⊇ L`. -/
theorem transcendental_algebraAdjoin_constants
    (hconst : ∀ a : L, a′ = 0 → a ∈ Set.range (algebraMap K L)) (t : L)
    (ht : Transcendental K t) :
    Transcendental (Algebra.adjoin K {c : E | c′ = 0}) (algebraMap L E t) := by
  classical
  obtain ⟨ι, b, hb0, hli, hspan⟩ := exists_constBasis (K := K) (E := E) hconst
  set V := Submodule.span K (Set.range b) with hV
  -- `V` is closed under multiplication
  have hmul : ∀ x ∈ V, ∀ y ∈ V, x * y ∈ V := by
    intro x hx y hy
    have h1 : x * y ∈ V * V := Submodule.mul_mem_mul hx hy
    rw [hV, Submodule.span_mul_span] at h1
    refine (Submodule.span_le.2 ?_) h1
    rintro _ ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, rfl⟩
    exact hspan _ (by simp [Derivation.leibniz, hb0])
  -- `K[C] ⊆ V`
  have hA : ∀ a ∈ Algebra.adjoin K {c : E | c′ = 0}, a ∈ V := by
    intro a ha
    induction ha using Algebra.adjoin_induction with
    | mem x hx => exact hspan x hx
    | algebraMap r =>
      rw [Algebra.algebraMap_eq_smul_one]
      exact Submodule.smul_mem _ _ (hspan 1 (by simp))
    | add x y _ _ hx hy => exact Submodule.add_mem _ hx hy
    | mul x y _ _ hx hy => exact hmul x hx y hy
  rintro ⟨p, hp0, hpt⟩
  apply hp0
  choose f hf using fun i ↦ Finsupp.mem_span_range_iff_exists_finsupp.1
    (hA (p.coeff i) (p.coeff i).2)
  set s := p.support.biUnion fun i ↦ (f i).support with hs
  have hcoeff : ∀ i ∈ p.support, ((p.coeff i : E)) = ∑ j ∈ s, f i j • b j := by
    intro i hi
    rw [← hf i, Finsupp.sum_of_support_subset _ (Finset.subset_biUnion_of_mem (fun i ↦ (f i).support) hi)]
    intro j _
    exact zero_smul _ _
  set g : ι → L := fun j ↦ ∑ i ∈ p.support, algebraMap K L (f i j) * t ^ i with hg
  have hsum : ∑ j ∈ s, g j • b j = 0 := by
    rw [← hpt, aeval_def, eval₂_eq_sum, Polynomial.sum_def]
    simp only [hg, Finset.sum_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    change _ = (p.coeff i : E) * _
    rw [hcoeff i hi, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Algebra.smul_def, Algebra.smul_def, map_mul, map_pow, ← IsScalarTower.algebraMap_apply]
    ring
  have hg0 : ∀ j ∈ s, ∀ i ∈ p.support, f i j = 0 := by
    intro j hj
    have hgj := linearIndependent_iff'.1 hli s g hsum j hj
    set q : K[X] := ∑ i ∈ p.support, monomial i (f i j) with hq
    have hq0 : q = 0 := by
      by_contra hne
      refine ht ⟨q, hne, ?_⟩
      rw [hq, map_sum]
      simp only [hg] at hgj
      simpa [aeval_monomial, mul_comm] using hgj
    intro i hi
    have := congrArg (coeff · i) hq0
    simpa [hq, coeff_monomial, Finset.sum_ite_eq', hi] using this
  ext i
  by_cases hi : i ∈ p.support
  · have h0 := hcoeff i hi
    rw [Finset.sum_eq_zero fun j hj ↦ by rw [hg0 j hj i hi, zero_smul]] at h0
    simpa using h0
  · simpa using hi

open scoped IntermediateField.algebraAdjoinAdjoin in
omit [Differential K] in
/-- The same over the field `K(C)`. -/
theorem transcendental_adjoin_constants
    (hconst : ∀ a : L, a′ = 0 → a ∈ Set.range (algebraMap K L)) (t : L)
    (ht : Transcendental K t) :
    Transcendental (IntermediateField.adjoin K {c : E | c′ = 0}) (algebraMap L E t) :=
  IntermediateField.transcendental_adjoin_iff.2
    (transcendental_algebraAdjoin_constants hconst t ht)

end VerifiedRisch
