import VerifiedRisch.R2DivIdeal
import RischTragerBronstein.Torsion.PrincCurve

/-!
# RTB's principality test in the `≥` form, against our branches (milestone 2, N6)

RTB's `DivGE` (`div γ ≥ Γ − c ∞ₓ`) measures the orders of `γ` along the branches of a system `lf j`
of roots of `F(α j + T^{N j}, Y)` in `K((T))`, along the other finite branches, and along the
branches above infinity, through `S.embG (branchSub N a) … r`. That is exactly `Br.emb`
(`Br.emb β = S.embG (branchSub β.N β.a) … β.r β.hr`), so a system `lf j` *is* a family of our
branches (`Br.ofSystem`), with no reparametrisation:

* `divGE_iff_br`: `DivGE` is the three clauses on `Br.ord` and `IBr.emb`, by `Iff.rfl`;
* `Setup.divGE_of_mem_ideal`: an element `u` of an ideal `I` whose order along the branches of
  the systems is `Γ`, which has no pole along the other finite branches, and with order `≥ −N c`
  above infinity, satisfies `DivGE`;
* `Setup.princTest_of_gen`: so RTB's test `princTest` holds (`principal_iff_test`, the `←` is
  not needed).

The converse (`DivGE` gives `γ ∈ I`) needs the orders at *every* finite branch, not only along the
listed systems: see the open question in `PROGRESS.md`.
-/

open Polynomial HahnSeries Curves Differential IntermediateField

namespace Curves

variable {C L K : Type*} [Field C] [Field L] [Algebra C L] [Field K] [Algebra C K]
variable (S : CurveData C L)

/-- The branch of a system of roots of `F(a + T^N, Y)`: RTB's branch data are ours. -/
def Br.ofSystem (a : C) (N : ℕ) (hN : 0 < N) (l : List (LaurentSeries K))
    (hl : S.F.map (branchSub N (algebraMap C K a)) = (l.map fun r ↦ X - Polynomial.C r).prod)
    (r : LaurentSeries K) (hr : r ∈ l) : Br S K :=
  ⟨algebraMap C K a, N, hN.ne', r, S.root_of_mem hl hr⟩

/-- **`DivGE` is a statement about our branches.** -/
theorem divGE_iff_br {J : Type*} (α : J → C) (N : J → ℕ) (hN : ∀ j, 0 < N j)
    (lf : J → List (LaurentSeries K))
    (hlf : ∀ j, S.F.map (branchSub (N j) (algebraMap C K (α j))) =
      ((lf j).map fun r ↦ X - Polynomial.C r).prod)
    (Γ : J → LaurentSeries K → ℕ) (c : ℕ) (γ : C⟮S.x⟯⟮S.y⟯) :
    S.DivGE α N hN lf hlf Γ c γ ↔
      (∀ j r (hr : r ∈ lf j),
        (Γ j r : ℤ) ≤ (Br.ofSystem S (α j) (N j) (hN j) (lf j) (hlf j) r hr).ord γ) ∧
      (∀ b : K, b ∉ Set.range (fun j ↦ algebraMap C K (α j)) → ∀ (N' : ℕ) (hN' : N' ≠ 0)
        (l : List (LaurentSeries K))
        (hl : S.F.map (branchSub N' b) = (l.map fun r ↦ X - Polynomial.C r).prod)
        (r : LaurentSeries K) (hr : r ∈ l),
        0 ≤ (⟨b, N', hN', r, S.root_of_mem hl hr⟩ : Br S K).ord γ) ∧
      (∀ (N' : ℕ) (hN' : N' ≠ 0) (l : List (LaurentSeries K))
        (hl : S.F.map (infSub N') = (l.map fun r ↦ X - Polynomial.C r).prod)
        (r : LaurentSeries K) (hr : r ∈ l),
        -((N' * c : ℕ) : ℤ) ≤ (IBr.emb (⟨N', hN', r, S.root_of_mem hl hr⟩ : IBr S K) γ).order) :=
  Iff.rfl

end Curves

namespace VerifiedRisch.R2

set_option linter.unusedSectionVars false

open GPoly Ech Round2

variable {α K : Type*} [Field K] [CharZero K] [Differential K] {O : COps α} {M : CField α K O}
variable {L : Type*} [Field L] [CharZero L] [Algebra K[X] L] [FaithfulSMul K[X] L]
  [NoZeroSMulDivisors K[X] L] [Algebra K L] [IsScalarTower K K[X] L] {θ : L} {k : ℕ}
  {fs : Row α} (S : Setup M θ k fs)
variable {K' : Type*} [Field K'] [Algebra K K']

include S in
/-- **A function in the ideal satisfies `DivGE`**, when the ideal has order `Γ` along the branches
of the systems, no pole along the other finite branches, and the function has order `≥ −N c`
above infinity. -/
theorem Setup.divGE_of_mem_ideal (I : Submodule K[X] L) {J : Type*} (a : J → K) (N : J → ℕ)
    (hN : ∀ j, 0 < N j) (lf : J → List (LaurentSeries K'))
    (hlf : ∀ j, (S.curve fs).F.map (branchSub (N j) (algebraMap K K' (a j))) =
      ((lf j).map fun r ↦ X - Polynomial.C r).prod)
    (Γ : J → LaurentSeries K' → ℕ) (c : ℕ)
    (hΓ : ∀ j r (hr : r ∈ lf j),
      OrdIs S (Br.ofSystem (S.curve fs) (a j) (N j) (hN j) (lf j) (hlf j) r hr) I (Γ j r))
    (hreg : ∀ β : Br (S.curve fs) K',
      β.a ∉ Set.range (fun j ↦ algebraMap K K' (a j)) → OrdIs S β I 0)
    (u : K⟮(S.curve fs).x⟯⟮(S.curve fs).y⟯) (hu : (u : L) ∈ I) (hu0 : u ≠ 0)
    (hinf : ∀ β : IBr (S.curve fs) K', -((β.N * c : ℕ) : ℤ) ≤ (β.emb u).order) :
    (S.curve fs).DivGE a N hN lf hlf Γ c u :=
  (divGE_iff_br _ a N hN lf hlf Γ c u).2
    ⟨fun j r hr ↦ (hΓ j r hr).1 u hu hu0,
     fun b hb N' hN' _ hl r hr ↦
       (hreg ⟨b, N', hN', r, (S.curve fs).root_of_mem hl hr⟩ hb).1 u hu hu0,
     fun N' hN' _ hl r hr ↦ hinf ⟨N', hN', r, (S.curve fs).root_of_mem hl hr⟩⟩

include S in
/-- **RTB's principality test passes for a generator** (the `≥` form): if the ideal `I` has orders
`ΓK` along the branches of the systems `lmap (rC j k)`, none along the other finite branches, and
contains a nonzero `u` of order `≥ −N c` above infinity, then `princTest` holds
(`principal_iff_test`). -/
theorem Setup.princTest_of_gen [IsAlgClosed K'] {B : Fin (S.curve fs).F.natDegree → K[X][X]}
    {D : K[X]} {δ : Fin (S.curve fs).F.natDegree → ℕ} (hB : (S.curve fs).IsIntBasis K' B D δ)
    (I : Submodule K[X] L) {J : Type*} [Fintype J] (a : J → K) (N : J → ℕ) (hN : ∀ j, 0 < N j)
    (rC : J → Fin (S.curve fs).F.natDegree → LaurentSeries K)
    (hsC : ∀ j, (S.curve fs).F.map (branchSub (C := K) (K := K) (N j) (a j)) =
      ∏ k, (X - Polynomial.C (rC j k)))
    (ΓC : J → Fin (S.curve fs).F.natDegree → ℕ) (ΓK : J → LaurentSeries K' → ℕ)
    (hΓK : ∀ j k, ΓK j (lmap (algebraMap K K') (rC j k)) = ΓC j k) (Mt : ℕ)
    (hΓ : ∀ j r (hr : r ∈ List.ofFn fun k ↦ lmap (algebraMap K K') (rC j k)),
      OrdIs S (Br.ofSystem (S.curve fs) (a j) (N j) (hN j)
        (List.ofFn fun k ↦ lmap (algebraMap K K') (rC j k))
        ((S.curve fs).split_lmap (N j) (a j) (rC j) (hsC j)) r hr) I (ΓK j r))
    (hreg : ∀ β : Br (S.curve fs) K',
      β.a ∉ Set.range (fun j ↦ algebraMap K K' (a j)) → OrdIs S β I 0)
    (u : K⟮(S.curve fs).x⟯⟮(S.curve fs).y⟯) (hu : (u : L) ∈ I) (hu0 : u ≠ 0)
    (hinf : ∀ β : IBr (S.curve fs) K', -((β.N * Mt : ℕ) : ℤ) ≤ (β.emb u).order) :
    princTest δ Mt (Q := J × Fin (S.curve fs).F.natDegree) (fun q ↦ N q.1) (fun q ↦ a q.1)
      (fun q i ↦ basisSer B D (N q.1) (a q.1) (rC q.1 q.2) i) (fun q ↦ ΓC q.1 q.2) :=
  ((S.curve fs).principal_iff_test hB a N hN rC hsC ΓC ΓK hΓK Mt).1
    ⟨u, hu0, S.divGE_of_mem_ideal I a N hN _ (fun j ↦ (S.curve fs).split_lmap (N j) (a j) (rC j)
      (hsC j)) ΓK Mt hΓ hreg u hu hu0 hinf⟩

end VerifiedRisch.R2
