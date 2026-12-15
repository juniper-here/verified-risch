import VerifiedRisch.R2Table
import Mathlib.RingTheory.Trace.Defs

/-!
# Round 2: the basis of an order and its trace form (milestone 2, step 4b)

For a subalgebra `Ō` of `L` whose elements are the `K[t]`-combinations of the `w_i` of a good
order, `obasis` is the basis `w` of `Ō` over `K[t]`, and `traceM_spec`: `traceM` computes
`Tr_{Ō/K[t]}(w_i w_j)`.
-/

open Polynomial

set_option linter.unusedSectionVars false

namespace VerifiedRisch.R2

open GPoly Ech

variable {α K : Type*} [Field K] [Differential K] {O : COps α} {M : CField α K O}
variable {L : Type*} [Field L] [Algebra K[X] L] [NoZeroSMulDivisors K[X] L] {θ : L} {k : ℕ}
variable {fs : Row α} (S : Setup M θ k fs) {o : Ord α} (G : Good M k o)
  (Ob : Subalgebra K[X] L) (hO : ∀ x, x ∈ Ob ↔ x ∈ ordOf M θ k o)

include hO in
lemma wv_mem {i : ℕ} (hi : i < k + 1) : wv M θ k o i ∈ Ob := by
  rw [hO, mem_ordOf_iff]
  refine ⟨fun m ↦ if m = i then 1 else 0, ?_⟩
  simp [Finset.sum_ite_eq', hi]

/-- The vectors `w_i` in `Ō`. -/
noncomputable def ovec (i : Fin (k + 1)) : Ob := ⟨wv M θ k o i, wv_mem Ob hO i.2⟩

lemma sum_fin_eq (c : Fin (k + 1) → K[X]) (f : ℕ → L) :
    ∑ i : Fin (k + 1), c i • f i =
      ∑ i ∈ Finset.range (k + 1), (fun i ↦ if h : i < k + 1 then c ⟨i, h⟩ else 0) i • f i := by
  rw [← Fin.sum_univ_eq_sum_range (fun i ↦ (if h : i < k + 1 then c ⟨i, h⟩ else 0) • f i)]
  simp [Fin.is_le]

include S G in
lemma ovec_li : LinearIndependent K[X] (ovec Ob hO) := by
  refine Fintype.linearIndependent_iff.2 fun g hg ↦ ?_
  have h : ∑ i : Fin (k + 1), g i • wv M θ k o i = 0 := by
    have := congrArg Subtype.val hg
    simpa [ovec] using this
  rw [sum_fin_eq] at h
  intro i
  have := wv_indep S G _ h i i.2
  simpa [Fin.is_le] using this

lemma ovec_sp : ⊤ ≤ Submodule.span K[X] (Set.range (ovec Ob hO)) := by
  rintro ⟨x, hx⟩ -
  obtain ⟨c, hc⟩ := (mem_ordOf_iff o x).1 ((hO x).1 hx)
  rw [Submodule.mem_span_range_iff_exists_fun]
  refine ⟨fun i ↦ c i, Subtype.ext ?_⟩
  simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul, ovec, hc]
  rw [← Fin.sum_univ_eq_sum_range (fun i ↦ c i • wv M θ k o i)]

include S G in
/-- **The basis `w` of `Ō`.** -/
noncomputable def obasis : Module.Basis (Fin (k + 1)) K[X] Ob :=
  Module.Basis.mk (ovec_li S G Ob hO) (ovec_sp Ob hO)

lemma obasis_apply (i : Fin (k + 1)) : (obasis S G Ob hO i : L) = wv M θ k o i := by
  simp [obasis, ovec]

/-- `tab(i, l)_m` as a polynomial. -/
noncomputable def tP (o : Ord α) (i l m : ℕ) : K[X] :=
  toPoly M (ent m (tab (table O (k + 1) fs o) i l))

include S in
lemma obasis_mul (i l : Fin (k + 1)) : obasis S G Ob hO i * obasis S G Ob hO l =
    ∑ m : Fin (k + 1), tP (M := M) (fs := fs) (k := k) o i l m • obasis S G Ob hO m := by
  apply Subtype.ext
  simp only [Subalgebra.coe_mul, AddSubmonoidClass.coe_finsetSum, SetLike.val_smul,
    obasis_apply]
  have hmul : wv M θ k o i * wv M θ k o l ∈ ordOf M θ k o :=
    (hO _).1 (Ob.mul_mem (wv_mem Ob hO i.2) (wv_mem Ob hO l.2))
  rw [table_spec S G i.2 l.2 hmul, ← Fin.sum_univ_eq_sum_range
    (fun m ↦ toPoly M (ent m (tab (table O (k + 1) fs o) i l)) • wv M θ k o m)]
  rfl

include S in
/-- **The trace form**: `traceM` is `Tr(w_i w_j)`. -/
theorem traceM_spec (i j : Fin (k + 1)) :
    toPoly M (mat (traceM O (k + 1) (table O (k + 1) fs o)) i j) =
      Algebra.trace K[X] Ob (obasis S G Ob hO i * obasis S G Ob hO j) := by
  classical
  rw [Algebra.trace_eq_matrix_trace (obasis S G Ob hO), Matrix.trace]
  simp only [Matrix.diag, Algebra.leftMulMatrix_eq_repr_mul]
  have h1 : ∀ l : Fin (k + 1), (obasis S G Ob hO).repr
      (obasis S G Ob hO i * obasis S G Ob hO j * obasis S G Ob hO l) l =
      ∑ m : Fin (k + 1), tP (M := M) (fs := fs) (k := k) o i j m *
        tP (M := M) (fs := fs) (k := k) o m l l := by
    intro l
    rw [obasis_mul S G Ob hO i j, Finset.sum_mul, map_sum, Finsupp.finsetSum_apply]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [smul_mul_assoc, obasis_mul S G Ob hO m l, map_smul, Finsupp.smul_apply,
      (obasis S G Ob hO).repr_sum_self, smul_eq_mul]
  simp only [h1]
  rw [Finset.sum_comm]
  simp only [mat, traceM, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range i.2, Option.map_some, Option.getD_some]
  change rsem M (mkRow (k + 1) _) j = _
  rw [rsem_mkRow]
  simp only [j.isLt, ite_true]
  rw [toPoly_sumN, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [toPoly_mul, trw, toPoly_sumN, ← Fin.sum_univ_eq_sum_range, Finset.mul_sum]
  rfl

end VerifiedRisch.R2
