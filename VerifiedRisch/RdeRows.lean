import VerifiedRisch.RdeCodes

/-!
# The rows of `prdeCurve` say that the combination of the columns vanishes

For constants `κⱼ ∈ K`, `Σⱼ κⱼ colⱼ = 0` in `L = K(x)[y]/(F)` exactly when every row of `kRows`
vanishes at `κ` (`kRows_iff`): reduce modulo `F` and expand in powers of `y` (`algRow_iff`,
`expandRows_iff` over `K(x)`), then clear denominators and expand in powers of `x` (`row_iff`,
`expandRows_iff` over `K`).
-/

open Polynomial CPoly Differential

set_option linter.unusedSectionVars false

namespace VerifiedRisch

section Adjoin

variable {α : Type*} {O : COps α} {K : Type*} [Field K] [Differential K] [CharZero K]
  (M : CField α K O) (Pc : GPoly α) (p : K[X]) [Fact (Irreducible p)] [Fact p.Monic]
  (hP : GPoly.toPoly M Pc = p)

include hP in
/-- `algRow_iff` for `adjoinVia`. -/
lemma adjoinVia_row_iff (ρ : List (GPoly α)) (N : ℕ) (c : ℕ → K) :
    ∑ j ∈ Finset.range N, (adjoinVia M Pc p hP).sem (ρ.getD j []) *
        algebraMap K (AdjoinRoot p) (c j) = 0 ↔
      ∑ j ∈ Finset.range N, GPoly.toPoly M ((ρ.map (GPoly.algRed O Pc)).getD j []) * C (c j) = 0 := by
  subst hP
  exact algRow_iff M Pc ρ N c

end Adjoin

namespace CurveBar

open Nf

variable (f : CPoly ℚ) [Fact (Irreducible (toPoly f))] (C0 : Curves.CurveProb (NFC.NF f))
  (hS : C0.shapeOK = true) [Fact (Irreducible (FX f C0))] [Fact (FX f C0).Monic]

lemma MX_sem_eq : (MX f).sem = GFrac.sem (nfRischField f).M := rfl

/-- **The rows over `K`.** -/
theorem kRows_iff (a : GPoly (GFrac (NFK.NF f))) (bs : List (GPoly (GFrac (NFK.NF f))))
    (κ : ℕ → NFK.NF f) :
    (∀ ρ ∈ kRows f C0 hS a bs, ∑ j ∈ Finset.range (colsCode f C0 hS a bs).length,
        (nfRischField f).M.sem (ρ.getD j (nfOps f).O.zero) * κ j = 0) ↔
      ∑ j ∈ Finset.range (colsCode f C0 hS a bs).length,
        (ML f C0).sem ((colsCode f C0 hS a bs).getD j []) *
          algebraMap (NFK.NF f) (LC f C0) (κ j) = 0 := by
  set N := (colsCode f C0 hS a bs).length
  set M0 := (nfRischField f).M
  have hι : ∀ j, algebraMap (NFK.NF f) (LC f C0) (κ j) =
      algebraMap (RatFunc (NFK.NF f)) (LC f C0) (algebraMap (NFK.NF f) (RatFunc (NFK.NF f)) (κ j)) :=
    fun j ↦ IsScalarTower.algebraMap_apply _ _ _ _
  simp only [hι]
  rw [ML, adjoinVia_row_iff, ← expandRows_iff (MX f)]
  unfold kRows kxRows
  simp only [List.mem_flatMap, forall_exists_index, and_imp]
  have key : ∀ row : List (GFrac (NFK.NF f)), (∑ j ∈ Finset.range N, (MX f).sem (row.getD j (OX f).zero) *
      algebraMap (NFK.NF f) (RatFunc (NFK.NF f)) (κ j) = 0) ↔
      ∀ ρ ∈ expandRows (nfOps f).O N (comDen (nfOps f).O (row.map (normFrac (nfOps f).O))).2,
        ∑ j ∈ Finset.range N, M0.sem (ρ.getD j (nfOps f).O.zero) * κ j = 0 := fun row ↦ by
    have e1 : ∀ j, (MX f).sem (row.getD j (OX f).zero) = (row.map (GFrac.sem M0)).getD j 0 :=
      fun j ↦ (getD_map_sem (MX f) row j).symm
    simp only [e1]
    rw [row_iff M0 row N κ, ← expandRows_iff M0]
  constructor
  · intro h row hrow
    exact (key row).2 fun ρ hρ ↦ h ρ row hrow hρ
  · intro h ρ row hrow hρ
    exact (key row).1 (h row hrow) ρ hρ

end CurveBar

end VerifiedRisch
