import VerifiedRisch.ParSpan
import VerifiedRisch.AlgConst

/-!
# Procedures for all finite extensions of a field

A root above an exponential or a logarithm brings residue fields that are finite extensions of the field below. So the recursion on
towers with roots is not on `K` alone but on `K` with all its finite extensions `K[y]/(F)` (`AL M Fc`, modelled by `algM M Fc`):

* `FacCl M fac`: `fac` factors polynomials over `K`;
* `PrdeCl M sol`: `sol` solves the parametric Risch equation `z′ + a z = Σ cⱼ bⱼ` over every `K[y]/(F)`, for `a`, `bⱼ` in it and `cⱼ` constants of
  `K`. Its answer is a list of pairs `(c, z)` that spans all solutions over the constants of `K` (`SolSpan`). The constants of
  `K[y]/(F)` may be more than those of `K`; solutions that differ by them are separate members of the list.
-/

open Polynomial Differential

namespace VerifiedRisch

variable {α : Type*} {O : COps α} {K : Type*} [Field K] [Differential K]

/-- **`S` spans the solutions** `(c, z)` of `z′ + a z = Σⱼ cⱼ bⱼ`, `z ∈ E` and `cⱼ` constants of `K`, over the constants of `K`. The listed `c`
are constants. -/
def SolSpan (M : CField α K O) {β : Type*} {Q : COps β} {E : Type*} [Field E] [Differential E] [Algebra K E] (N : CField β E Q)
    (a : β) (bs : List β) (S : List (List α × β)) : Prop :=
  (∀ s ∈ S, ∀ j, (M.sem (s.1.getD j O.zero))′ = 0) ∧ ∀ (c : ℕ → K) (z : E), (∀ j < bs.length, (c j)′ = 0) →
    (z′ + N.sem a * z = ∑ j ∈ Finset.range bs.length, algebraMap K E (c j) * N.sem (bs.getD j Q.zero) ↔
      ∃ π : ℕ → K, (∀ p, (π p)′ = 0) ∧
        (∀ j < bs.length, c j = ∑ p ∈ Finset.range S.length, π p * M.sem ((S.getD p ([], Q.zero)).1.getD j O.zero)) ∧
        z = ∑ p ∈ Finset.range S.length, algebraMap K E (π p) * N.sem (S.getD p ([], Q.zero)).2)

/-- A listed pair is a solution. -/
lemma SolSpan.sol {M : CField α K O} {β : Type*} {Q : COps β} {E : Type*} [Field E] [Differential E] [Algebra K E] {N : CField β E Q}
    {a : β} {bs : List β} {S : List (List α × β)} (h : SolSpan M N a bs S) {s : List α × β} (hs : s ∈ S) :
    (N.sem s.2)′ + N.sem a * N.sem s.2 = ∑ j ∈ Finset.range bs.length, algebraMap K E (M.sem (s.1.getD j O.zero)) * N.sem (bs.getD j Q.zero) := by
  classical
  obtain ⟨p, hp, rfl⟩ := List.getElem_of_mem hs
  refine (h.2 (fun j ↦ M.sem (S[p].1.getD j O.zero)) _ fun j _ ↦ h.1 _ hs j).2
    ⟨fun q ↦ if q = p then 1 else 0, fun q ↦ by beta_reduce; split_ifs <;> simp, fun j _ ↦ ?_, ?_⟩
  · rw [Finset.sum_eq_single p (fun q _ hq ↦ by simp [hq]) (fun hn ↦ absurd (Finset.mem_range.2 hp) hn), List.getD_eq_getElem _ _ hp]
    simp
  · rw [Finset.sum_eq_single p (fun q _ hq ↦ by simp [hq]) (fun hn ↦ absurd (Finset.mem_range.2 hp) hn), List.getD_eq_getElem _ _ hp]
    simp

/-- **`sol` solves the parametric Risch equation over every finite extension** `K[y]/(F)`; its arguments are `F`, `a` and the `bⱼ`. -/
def PrdeCl [CharZero K] (M : CField α K O) (sol : GPoly α → GPoly α → List (GPoly α) → List (List α × GPoly α)) : Prop :=
  ∀ (Fc : GPoly α) [Fact (Irreducible (GPoly.toPoly M Fc))] [Fact (GPoly.toPoly M Fc).Monic] (a : GPoly α)
    (bs : List (GPoly α)), SolSpan M (algM M Fc) a bs (sol Fc a bs)

/-- **`fac` lists the monic irreducible factors** of a nonzero polynomial over `K`. -/
structure FacCl (M : CField α K O) (fac : GPoly α → List (GPoly α)) : Prop where
  monic : ∀ p, ∀ q ∈ fac p, (GPoly.toPoly M q).Monic
  irr : ∀ p, ∀ q ∈ fac p, Irreducible (GPoly.toPoly M q)
  dvd : ∀ p, ∀ q ∈ fac p, GPoly.toPoly M q ∣ GPoly.toPoly M p
  complete : ∀ p, GPoly.toPoly M p ≠ 0 → ∀ g : K[X], g.Monic → Irreducible g → g ∣ GPoly.toPoly M p →
    ∃ q ∈ fac p, GPoly.toPoly M q = g

/-- Which of two right factorings is used may depend on the polynomial. -/
lemma FacCl.ite {M : CField α K O} {f g : GPoly α → List (GPoly α)} (hf : FacCl M f) (hg : FacCl M g) (c : GPoly α → Bool) :
    FacCl M fun p ↦ if c p then f p else g p := by
  constructor <;> intro p <;> cases h : c p <;> simp only [Bool.false_eq_true, ↓reduceIte]
  exacts [hg.monic p, hf.monic p, hg.irr p, hf.irr p, hg.dvd p, hf.dvd p, hg.complete p, hf.complete p]

/-- The degree of a (trimmed) polynomial. -/
def degOf {α : Type*} (O : COps α) (p : GPoly α) : ℕ := (GPoly.trim O p).length - 1

/-- `degOf` is the degree. -/
lemma natDegree_eq_degOf (M : CField α K O) (p : GPoly α) (hp : GPoly.toPoly M p ≠ 0) : (GPoly.toPoly M p).natDegree = degOf O p := by
  have : GPoly.trim O p ≠ [] := fun h ↦ hp (by rw [← GPoly.toPoly_trim, h]; rfl)
  exact (GPoly.natDegree_toPoly_of_trim_ne_nil M this).1

end VerifiedRisch
