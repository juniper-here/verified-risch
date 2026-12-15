import VerifiedRisch.AlgLevel

/-!
# Constant procedures over `K[y]/(F)` (step 1.11)

When `L = K[y]/(F)` has no new constants (for a curve: `F` absolutely irreducible), a constant
of `L` is a constant of `K`. Its code reduces modulo `F` to a polynomial of degree `0` in `y`
(`constY`), so `intRoots` and `cRoots` are `K`'s.
-/

open Polynomial Differential

namespace VerifiedRisch

variable {α : Type*}

/-- The `y⁰` coefficient after reduction modulo `F`: the code of a constant. -/
def constY (O : COps α) (Fc : GPoly α) (a : GPoly α) : α := (GPoly.algRed O Fc a).getD 0 O.zero

/-- Integer roots over `K[y]/(F)`, from `K`'s. -/
def algIntRoots (P : RischOps α) (Fc : GPoly α) (p : List (GPoly α)) : List ℤ :=
  P.intRoots (p.map (constY P.O Fc))

/-- Constant roots over `K[y]/(F)`, from `K`'s. -/
def algCRoots (P : RischOps α) (Fc : GPoly α) (p : List (GPoly α)) : List (GPoly α) :=
  (P.cRoots (p.map (constY P.O Fc))).map fun v ↦ [v]

section Sem

variable {O : COps α} {K : Type*} [Field K] [Differential K] [CharZero K]
  (M : CField α K O) (Fc : GPoly α) [Fact (Irreducible (GPoly.toPoly M Fc))]
  [Fact (GPoly.toPoly M Fc).Monic]

local notation "tp" => GPoly.toPoly M

lemma sem_constY (a : GPoly α) (k : K) (h : (algM M Fc).sem a = algebraMap K (AL M Fc) k) :
    M.sem (constY O Fc a) = k := by
  have h1 : AdjoinRoot.mk (tp Fc) (tp (GPoly.algRed O Fc a) - C k) = 0 := by
    rw [map_sub, ← algM_sem, algM_sem_algRed, h, AdjoinRoot.mk_C]; exact sub_self _
  have h2 := alg_min_poly M Fc _ (by
    refine (natDegree_sub_le _ _).trans_lt ?_
    rw [natDegree_C, max_eq_left (Nat.zero_le _)]
    exact natDegree_algRed_lt M Fc a) h1
  rw [constY, ← coeff_toPoly_sem, sub_eq_zero.mp h2, coeff_C_zero]

lemma sem_singleton (v : α) : (algM M Fc).sem [v] = algebraMap K (AL M Fc) (M.sem v) := by
  rw [algM_sem, GPoly.toPoly_cons, GPoly.toPoly_nil, mul_zero, add_zero, AdjoinRoot.mk_C]; rfl

/-- A polynomial over `L` with constant coefficients comes from `K`, when `L` has no new
constants. -/
theorem alg_constPoly (hconst : ∀ a : AL M Fc, a′ = 0 → a ∈ Set.range (algebraMap K (AL M Fc)))
    (p : List (GPoly α)) (hc : ∀ a ∈ p, ((algM M Fc).sem a)′ = 0) :
    GPoly.toPoly (algM M Fc) p = (tp (p.map (constY O Fc))).map (algebraMap K (AL M Fc)) ∧
      ∀ a ∈ p.map (constY O Fc), (M.sem a)′ = 0 := by
  have hcoef : ∀ a ∈ p, (algM M Fc).sem a = algebraMap K (AL M Fc) (M.sem (constY O Fc a)) :=
    fun a ha ↦ by
      obtain ⟨c, hc'⟩ := hconst _ (hc a ha)
      rw [sem_constY M Fc a c hc'.symm]; exact hc'.symm
  refine ⟨?_, ?_⟩
  · ext i
    rw [coeff_map, GPoly.coeff_toPoly, GPoly.coeff_toPoly]
    by_cases hi : i < p.length
    · rw [List.getD_eq_getElem _ _ (by simpa using hi),
        List.getD_eq_getElem _ _ (by simpa using hi)]
      simp only [List.getElem_map]
      exact hcoef _ (List.getElem_mem hi)
    · rw [List.getD_eq_default _ _ (by simpa using hi),
        List.getD_eq_default _ _ (by simpa using hi), map_zero]
  · intro a ha
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
    apply (algebraMap K (AL M Fc)).injective
    rw [← DifferentialAlgebra.deriv_algebraMap, ← hcoef b hb, map_zero]
    exact hc b hb

end Sem

variable {K : Type*} [Field K] [Differential K] [CharZero K] {P : RischOps α} (R : RischField K P)
  (Fc : GPoly α) [Fact (Irreducible (GPoly.toPoly R.M Fc))] [Fact (GPoly.toPoly R.M Fc).Monic]
  (hconst : ∀ a : AL R.M Fc, a′ = 0 → a ∈ Set.range (algebraMap K (AL R.M Fc)))
include hconst

/-- **Integer roots over `K[y]/(F)`**, when it has no new constants. -/
theorem algIntRoots_spec (p : List (GPoly α)) (hc : ∀ a ∈ p, ((algM R.M Fc).sem a)′ = 0)
    (hp : GPoly.toPoly (algM R.M Fc) p ≠ 0) (n : ℤ) :
    n ∈ algIntRoots P Fc p ↔ (GPoly.toPoly (algM R.M Fc) p).eval (n : AL R.M Fc) = 0 := by
  obtain ⟨hmap, hKc⟩ := alg_constPoly R.M Fc hconst p hc
  have hK0 : GPoly.toPoly R.M (p.map (constY P.O Fc)) ≠ 0 :=
    fun h ↦ hp (by rw [hmap, h, Polynomial.map_zero])
  rw [algIntRoots, R.intRoots_spec _ hKc hK0 n, hmap, show (n : AL R.M Fc) =
    algebraMap K (AL R.M Fc) (n : K) from (map_intCast _ n).symm, eval_map, eval₂_hom,
    map_eq_zero_iff _ (algebraMap K (AL R.M Fc)).injective]

/-- **Constant roots over `K[y]/(F)`**, when it has no new constants. -/
theorem algCRoots_spec (p : List (GPoly α)) (hc : ∀ a ∈ p, ((algM R.M Fc).sem a)′ = 0)
    (hp : GPoly.toPoly (algM R.M Fc) p ≠ 0) :
    (∀ u ∈ algCRoots P Fc p, ((algM R.M Fc).sem u)′ = 0 ∧
        (GPoly.toPoly (algM R.M Fc) p).eval ((algM R.M Fc).sem u) = 0) ∧
      ∀ c : AL R.M Fc, c′ = 0 → (GPoly.toPoly (algM R.M Fc) p).eval c = 0 →
        ∃ u ∈ algCRoots P Fc p, (algM R.M Fc).sem u = c := by
  obtain ⟨hmap, hKc⟩ := alg_constPoly R.M Fc hconst p hc
  have hK0 : GPoly.toPoly R.M (p.map (constY P.O Fc)) ≠ 0 :=
    fun h ↦ hp (by rw [hmap, h, Polynomial.map_zero])
  obtain ⟨h1, h2⟩ := R.cRoots_spec _ hKc hK0
  refine ⟨fun u hu ↦ ?_, fun c hc0 hev ↦ ?_⟩
  · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hu
    obtain ⟨hd, he⟩ := h1 v hv
    rw [sem_singleton, DifferentialAlgebra.deriv_algebraMap, hd, map_zero, hmap, eval_map,
      eval₂_hom, he, map_zero]
    exact ⟨rfl, rfl⟩
  · obtain ⟨k, rfl⟩ := hconst c hc0
    have hk : k′ = 0 := (algebraMap K (AL R.M Fc)).injective (by
      rw [← DifferentialAlgebra.deriv_algebraMap, hc0, map_zero])
    rw [hmap, eval_map, eval₂_hom, map_eq_zero_iff _ (algebraMap K (AL R.M Fc)).injective] at hev
    obtain ⟨v, hv, hvk⟩ := h2 k hk hev
    exact ⟨[v], List.mem_map_of_mem hv, by rw [sem_singleton, hvk]⟩

end VerifiedRisch
