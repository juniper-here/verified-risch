import VerifiedRisch.CurveDecide

/-!
# A computable bound on the positive rational residues of an integrand on a curve

For the Risch equation `z′ + a z = w` on a curve, the pole bound needs a natural number `Mr`
above every positive rational residue of `a dx` (`rde_poleFin_gen`). The residues are computed
from valid branch data of the problem of `a` over a number field `ℚ[γ]/(M)` containing `K`:

* `ratBound`, `resBound`: the ceiling of a residue that is a rational number, summed over the
  computed residues; `resBound_spec` (every positive rational value of a residue, under any
  embedding, is at most `resBound`);
* `BrK`: branch data over a number field with a root of `f`; `BrK.run` checks it (`valid`) and
  returns `resBound`; `brSearch` runs the first `N` codes;
* `brSearch_exists`: valid branch data exist (`exists_valid_nf`), so the search answers for some
  `N`; `brBound`, the answer at the least such `N` (`Nat.find`), and `brBound_spec`.
-/

open Polynomial CPoly Sup NFC Curves

namespace CurveNF

section RatBound

variable (M : CPoly ℚ) [Fact (Irreducible (toPoly M))]

/-- The constant coefficient of a rational number is that number. -/
lemma getD_ratCast (q : ℚ) : ((q : ℚ) : NF M).1.getD 0 0 = q := by
  have hdeg : (toPoly ([q] : CPoly ℚ)).degree < (toPoly M).degree := by
    have h1 : (toPoly ([q] : CPoly ℚ)).degree ≤ 0 := by
      simp only [toPoly_cons, toPoly_nil, mul_zero, add_zero]
      exact degree_C_le
    exact h1.trans_lt (Polynomial.degree_pos_of_irreducible (Fact.out))
  change (norm M [q]).getD 0 0 = q
  rw [← CPoly.coeff_toPoly, toPoly_norm_of_lt M _ hdeg]
  simp [toPoly_cons]

/-- The ceiling of `c` if `c` is a rational number, else `0`. -/
def ratBound (c : NF M) : ℕ :=
  if c = ((c.1.getD 0 0 : ℚ) : NF M) then ⌈(c.1.getD 0 0 : ℚ)⌉₊ else 0

lemma le_ratBound (q : ℚ) : q ≤ ratBound M (q : NF M) := by
  simp only [ratBound, getD_ratCast, ↓reduceIte]
  exact Nat.le_ceil q

variable [DecidableEq (NF M)]

/-- The sum of the rational ceilings of the computed residues. -/
def resBound (P : CurveProb (NF M)) : ℕ := (P.allRes.map (ratBound M)).sum

/-- **Every positive rational value of a computed residue is at most `resBound`.** -/
theorem resBound_spec {C : Type*} [Field C] [CharZero C] (ψ₀ : NF M →+* C) (P : CurveProb (NF M)) :
    ∀ r ∈ P.allRes, ∀ q : ℚ, 0 < q → ψ₀ r = q → q ≤ resBound M P := by
  intro r hr q _ hq
  have hrq : r = (q : NF M) := ψ₀.injective (by rw [hq, map_ratCast])
  subst hrq
  refine (le_ratBound M q).trans ?_
  have : ratBound M (q : NF M) ≤ resBound M P :=
    List.le_sum_of_mem (List.mem_map.mpr ⟨_, hr, rfl⟩)
  exact_mod_cast this

end RatBound

variable (f : CPoly ℚ) [Fact (Irreducible (toPoly f))]

/-- **Branch data over a number field**: the field `ℚ[γ]/(M)`, a root of `f` in it, and RTB's
branch certificates above the finite points and infinity. -/
abbrev BrK : Type := Σ M : IrrQ,
  haveI : Fact (Irreducible (toPoly M.1)) := ⟨Kron.irredQ_sound _ M.2⟩
  NF M.1 × List (NF M.1 × BranchCert (NF M.1)) × BranchCert (NF M.1)

instance : Encodable (BrK) := by
  refine @Sigma.encodable _ _ _ fun M ↦ ?_
  haveI : Fact (Irreducible (toPoly M.1)) := ⟨Kron.irredQ_sound _ M.2⟩
  exact inferInstance

/-- Check branch data for `P0`: the root and the validity of the base-changed problem; the
answer is `resBound`. -/
def BrK.run (P0 : CurveProb (NF f)) (c : BrK) : Option ℕ :=
  haveI : Fact (Irreducible (toPoly c.1.1)) := ⟨Kron.irredQ_sound _ c.1.2⟩
  if h : EllQuad.evalQK f c.2.1 = 0 then
    let P := P0.baseChange (embC f c.1.1 (r := c.2.1) (by rwa [EllQuad.evalQK_eq] at h)) P0.k
      c.2.2.1 c.2.2.2
    if P.valid then some (resBound c.1.1 P) else none
  else none

/-- The search over the first `N` codes. -/
def brSearch (P0 : CurveProb (NF f)) (N : ℕ) : Option ℕ :=
  (List.range N).findSome? fun k ↦ (Encodable.decode (α := BrK) k).bind (BrK.run f P0)

/-- **What a found bound means**: valid branch data over some number field, with the bound. -/
theorem brSearch_spec (P0 : CurveProb (NF f)) (N m : ℕ) (h : brSearch f P0 N = some m) :
    ∃ (M : CPoly ℚ) (hM : Kron.irredQ M = true),
      haveI : Fact (Irreducible (toPoly M)) := ⟨Kron.irredQ_sound M hM⟩
      ∃ (r : NF M) (hr : aeval r (toPoly f) = 0) (pts : List (NF M × BranchCert (NF M)))
        (inf : BranchCert (NF M)), (P0.baseChange (embC f M hr) P0.k pts inf).valid = true ∧
        m = resBound M (P0.baseChange (embC f M hr) P0.k pts inf) := by
  obtain ⟨k, -, hk⟩ := List.exists_of_findSome?_eq_some h
  obtain ⟨⟨⟨M, hM⟩, r, pts, inf⟩, -, hc⟩ := Option.bind_eq_some_iff.mp hk
  have : Fact (Irreducible (toPoly M)) := ⟨Kron.irredQ_sound _ hM⟩
  unfold BrK.run at hc
  split_ifs at hc with hr0
  dsimp only at hc
  split_ifs at hc with hv
  exact ⟨M, hM, r, _, pts, inf, hv, (Option.some.inj hc).symm⟩

/-- **The search answers** for problems with valid shape. -/
theorem brSearch_exists (P0 : CurveProb (NF f)) (hS : P0.shapeOK = true) :
    ∃ N, (brSearch f P0 N).isSome := by
  classical
  obtain ⟨z, hz, -⟩ := exists_root_comp f (algebraMap (NF f) (AlgebraicClosure (NF f)))
  obtain ⟨M, hM, -, -, -, -, r, hr, -, pts, inf, hv, -⟩ :=
    exists_valid_nf f P0 hS hz (sep_of_shape P0 hS) (sepInf_of_shape P0 hS) ∅
  have : Fact (Irreducible (toPoly M)) := ⟨Kron.irredQ_sound _ hM⟩
  let c : BrK := ⟨⟨M, hM⟩, r, pts, inf⟩
  refine ⟨Encodable.encode c + 1, ?_⟩
  unfold brSearch
  rw [List.findSome?_isSome_iff]
  refine ⟨Encodable.encode c, List.mem_range.mpr (by omega), ?_⟩
  rw [Encodable.encodek]
  have hr0 : EllQuad.evalQK f r = 0 := by rwa [EllQuad.evalQK_eq]
  simp only [Option.bind_some, BrK.run, c, hr0, hv, ↓reduceDIte, ↓reduceIte, Option.isSome_some]

/-- **The bound**: the search's answer at the least bound where it answers. -/
def brBound (P0 : CurveProb (NF f)) (hS : P0.shapeOK = true) : ℕ :=
  (brSearch f P0 (Nat.find (brSearch_exists f P0 hS))).get (Nat.find_spec (brSearch_exists f P0 hS))

theorem brBound_spec (P0 : CurveProb (NF f)) (hS : P0.shapeOK = true) :
    ∃ (M : CPoly ℚ) (hM : Kron.irredQ M = true),
      haveI : Fact (Irreducible (toPoly M)) := ⟨Kron.irredQ_sound M hM⟩
      ∃ (r : NF M) (hr : aeval r (toPoly f) = 0) (pts : List (NF M × BranchCert (NF M)))
        (inf : BranchCert (NF M)), (P0.baseChange (embC f M hr) P0.k pts inf).valid = true ∧
        brBound f P0 hS = resBound M (P0.baseChange (embC f M hr) P0.k pts inf) :=
  brSearch_spec f P0 _ _ (Option.some_get _).symm

end CurveNF
