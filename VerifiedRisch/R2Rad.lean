import VerifiedRisch.R2Trace
import VerifiedRisch.R2Ker
import VerifiedRisch.TraceRad
import VerifiedRisch.Round2Crit

/-!
# Round 2: the radical of `pŌ` from the code (milestone 2, step 4c)

`elt c = Σ_i c_i w_i` in `Ō`. `mem_rad_iff_ker`: `elt c` lies in the radical of `pŌ` exactly
when `c` lies in the span of the rows `kerMod` returns for the trace form modulo `p`.
-/

open Polynomial

set_option linter.unusedSectionVars false

namespace VerifiedRisch.R2

open GPoly Ech Round2

variable {α K : Type*} [Field K] [Differential K] {O : COps α} {M : CField α K O}
variable {L : Type*} [Field L] [Algebra K[X] L] [NoZeroSMulDivisors K[X] L] {θ : L} {k : ℕ}
variable {fs : Row α} (S : Setup M θ k fs) {o : Ord α} (G : Good M k o)
  (Ob : Subalgebra K[X] L) (hO : ∀ x, x ∈ Ob ↔ x ∈ ordOf M θ k o)

/-- `Σ_i c_i w_i` in `Ō`. -/
noncomputable def elt (c : ℕ → K[X]) : Ob := ∑ i : Fin (k + 1), c i • obasis S G Ob hO i

/-- The coordinates of `x ∈ Ō`, as a vector supported on `[0, n)`. -/
noncomputable def crd (x : Ob) : ℕ → K[X] :=
  fun i ↦ if h : i < k + 1 then (obasis S G Ob hO).repr x ⟨i, h⟩ else 0

lemma crd_supp (x : Ob) : crd S G Ob hO x ∈ supp (k + 1) := fun i hi ↦ by
  simp [crd, show ¬ i < k + 1 by omega]

lemma elt_crd (x : Ob) : elt S G Ob hO (crd S G Ob hO x) = x := by
  conv_rhs => rw [← (obasis S G Ob hO).sum_repr x]
  simp [elt, crd, Fin.is_le]

lemma crd_elt {c : ℕ → K[X]} (hc : c ∈ supp (k + 1)) : crd S G Ob hO (elt S G Ob hO c) = c := by
  funext i
  rcases lt_or_ge i (k + 1) with hi | hi
  · simp only [crd, hi, dite_true, elt, (obasis S G Ob hO).repr_sum_self]
  · simp [crd, show ¬ i < k + 1 by omega, hc i hi]

lemma elt_add (c c' : ℕ → K[X]) : elt S G Ob hO (c + c') = elt S G Ob hO c + elt S G Ob hO c' := by
  simp [elt, add_smul, Finset.sum_add_distrib]

lemma elt_smul (a : K[X]) (c : ℕ → K[X]) : elt S G Ob hO (a • c) = a • elt S G Ob hO c := by
  simp [elt, Finset.smul_sum, smul_smul]

lemma coe_elt (c : ℕ → K[X]) :
    (elt S G Ob hO c : L) = ∑ i ∈ Finset.range (k + 1), c i • wv M θ k o i := by
  simp only [elt, AddSubmonoidClass.coe_finsetSum, SetLike.val_smul, obasis_apply]
  exact Fin.sum_univ_eq_sum_range (fun i ↦ c i • wv M θ k o i) (k + 1)

/-- The trace form `T_ij` as a polynomial. -/
noncomputable def trP (o : Ord α) (i j : ℕ) : K[X] :=
  toPoly M (mat (traceM O (k + 1) (table O (k + 1) fs o)) i j)

/-- `Tr(elt c · w_j) = Σ_i c_i T_ij`. -/
lemma trace_elt_mul (c : ℕ → K[X]) (j : Fin (k + 1)) :
    Algebra.trace K[X] Ob (elt S G Ob hO c * obasis S G Ob hO j) =
      ∑ i ∈ Finset.range (k + 1), c i * trP (M := M) (fs := fs) (k := k) o i j := by
  rw [elt, Finset.sum_mul, map_sum, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [smul_mul_assoc, map_smul, smul_eq_mul, trP, traceM_spec S G Ob hO i j]

variable (p : K[X]) [IsReduced (K[X] ⧸ Ideal.span {p})] [Algebra ℚ (K[X] ⧸ Ideal.span {p})]

/-- **The radical in coordinates**: `elt c ∈ rad Ō p` iff `p ∣ (c T)_j` for every `j`. -/
theorem mem_rad_iff_coords (c : ℕ → K[X]) : elt S G Ob hO c ∈ rad Ob p ↔
    ∀ j < k + 1, p ∣ ∑ i ∈ Finset.range (k + 1), c i * trP (M := M) (fs := fs) (k := k) o i j := by
  rw [rad, TraceRad.mem_rad_iff_trace (obasis S G Ob hO) p]
  constructor
  · intro h j hj
    have := h (obasis S G Ob hO ⟨j, hj⟩)
    rwa [Ideal.mem_span_singleton, trace_elt_mul] at this
  · intro h y
    rw [← (obasis S G Ob hO).sum_repr y, Finset.mul_sum, map_sum]
    refine Ideal.sum_mem _ fun j _ ↦ ?_
    rw [mul_smul_comm, map_smul, smul_eq_mul, trace_elt_mul]
    exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton.2 (h j j.2))

/-- **The radical from the code.** -/
theorem mem_rad_iff_ker (pc : GPoly α) (hp : toPoly M pc = p) {c : ℕ → K[X]}
    (hc : c ∈ supp (k + 1)) :
    elt S G Ob hO c ∈ rad Ob p ↔
      c ∈ spanR M (kerMod O (k + 1) (k + 1) (traceM O (k + 1) (table O (k + 1) fs o))
        fun _ ↦ pc) := by
  rw [mem_kerMod, mem_rad_iff_coords, hp]
  exact ⟨fun h ↦ ⟨hc, h⟩, fun h ↦ h.2⟩

end VerifiedRisch.R2
