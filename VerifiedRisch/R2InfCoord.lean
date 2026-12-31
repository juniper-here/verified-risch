import VerifiedRisch.R2InfLocal
import VerifiedRisch.R2InfRing

/-!
# Integral at infinity, in coordinates (milestone 2, step 4e)

`intInf_coord_iff`: with `v_j` the basis of an order at infinity that is maximal at `z`,
`Σ c_j v_j` (`c_j ∈ K(t)`) is integral at infinity exactly when every `c_j` has no pole at
infinity.
-/

open Polynomial

set_option linter.unusedSectionVars false
set_option maxHeartbeats 400000

namespace VerifiedRisch.R2

open GPoly Ech Round2

variable {α K : Type*} [Field K] [Differential K] [CharZero K] {O : COps α} {M : CField α K O}
variable {L : Type*} [CommRing L] [IsReduced L] [Algebra K[X] L] [FaithfulSMul K[X] L] [NzUnit K L]
  {θ : L} {k : ℕ}
variable (F : Type*) [Field F] [Algebra K[X] F] [IsFractionRing K[X] F] [Algebra F L]
  [IsScalarTower K[X] F L] [Algebra.IsSeparable F L]
variable {fs : Row α} (S : Setup M θ k fs)
  (hsp : ⊤ ≤ Submodule.span F (Set.range fun i : Fin (k + 1) ↦ θ ^ (i : ℕ)))

/-- The basis at infinity, in `L`. -/
noncomputable def vInf (o : Ord α) (j : ℕ) : L := ofInf (wv M (etaInf K θ (mC (k + 1) fs)) k o j)

lemma infRing_map {c : F} (hc : c ∈ infRing K F) : algebraMap F L c ∈ infRing K L := by
  obtain ⟨a, b, hb, h⟩ := hc
  refine ⟨a, b, hb, ?_⟩
  rw [← zMap_tower (F := F) b, ← zMap_tower (F := F) a, ← map_mul, h]

include S hsp in
/-- The basis at infinity is independent over `K(t)`. -/
lemma vInf_li {o : Ord α} {Ob : Subalgebra K[X] (AtInf L)} (I : Inv M (etaInf K θ (mC (k + 1) fs)) k o Ob)
    (g : Fin (k + 1) → F)
    (h : ∑ j, algebraMap F L (g j) * vInf (M := M) (θ := θ) (k := k) (fs := fs) o j = 0)
    (j : Fin (k + 1)) : g j = 0 :=
  Fintype.linearIndependent_iff.1 (fbasisOf (AtInf F) (setupInf M F S) (span_inf M F S hsp) I).linearIndependent
    (fun j ↦ toInf (g j)) (Eq.trans (Finset.sum_congr rfl fun j _ ↦ by
      rw [Algebra.smul_def, algebraMap_atInf_tower, fbasisOf_apply, obasis_apply]; rfl) h) j

include S hsp in
/-- **Coordinates at infinity**: integral at infinity iff every coordinate has no pole there. -/
theorem intInf_coord_iff {o : Ord α} {Ob : Subalgebra K[X] (AtInf L)}
    (I : Inv M (etaInf K θ (mC (k + 1) fs)) k o Ob) (hP : PMax Ob X) (c : Fin (k + 1) → F) :
    IntInf K L (∑ j, algebraMap F L (c j) * vInf (M := M) (θ := θ) (k := k) (fs := fs) o j) ↔
      ∀ j, c j ∈ infRing K F := by
  set S' := setupInf M F S
  set B := obasis S' I.good Ob I.span
  constructor
  · intro h
    obtain ⟨s, hs, hmem⟩ := (intInf_iff F S hsp I hP _).1 h
    have hsum := congrArg Subtype.val (B.sum_repr ⟨_, hmem⟩)
    simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul] at hsum
    set a := B.repr ⟨_, hmem⟩
    have hL : ∑ j, algebraMap F L (zMap K F s * c j - zMap K F (a j)) *
        vInf (M := M) (θ := θ) (k := k) (fs := fs) o j = 0 := by
      have h2 : ∑ j, zMap K L (a j) * vInf (M := M) (θ := θ) (k := k) (fs := fs) o j =
          zMap K L s * ∑ j, algebraMap F L (c j) * vInf (M := M) (θ := θ) (k := k) (fs := fs) o j := by
        have := congrArg ofInf hsum
        rw [ofInf_toInf] at this
        rw [← this]
        show _ = ∑ j, ofInf ((a j) • (B j : AtInf L))
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [smul_atInf, ofInf_toInf, obasis_apply]
        rfl
      simp only [map_sub, map_mul, zMap_tower, sub_mul, Finset.sum_sub_distrib, h2, Finset.mul_sum,
        mul_assoc]
      exact sub_self _
    have hli := (fbasisOf (AtInf F) S' (span_inf M F S hsp) I).linearIndependent
    intro j
    have := Fintype.linearIndependent_iff.1 hli
      (fun j ↦ toInf (zMap K F s * c j - zMap K F (a j))) (by
        refine Eq.trans (Finset.sum_congr rfl fun j _ ↦ ?_) hL
        rw [Algebra.smul_def, algebraMap_atInf_tower, fbasisOf_apply, obasis_apply]
        rfl) j
    refine ⟨a j, s, hs, ?_⟩
    have h0 : zMap K F s * c j - zMap K F (a j) = 0 := this
    rw [mul_comm]; exact sub_eq_zero.1 h0
  · intro h
    refine intInf_sum _ _ fun j _ ↦ intInf_mul (infRing_map F (h j)) (intInf_of_isIntegral ?_)
    exact I.int _ (wv_mem Ob I.span j.2)

end VerifiedRisch.R2
