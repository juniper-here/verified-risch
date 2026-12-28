import VerifiedRisch.Base
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# The rational kernel of a matrix, as a spanning list

`kerBasis G` passes the rows of `G : Fin m → Fin n → ℚ` to the rational null space of `ratOps`
(`constNull`, exact by `ratRischField.ratNull_spec`) and returns the vectors as functions.
**`span_kerBasis`**: they span the kernel of `G` exactly. This turns the exact Gram matrix of points
into the `ℚ`-space of their relations.
-/

open Matrix

namespace VerifiedRisch.KerBasis

/-- The rows of `G`, as lists. -/
def rowsOf {m n : ℕ} (G : Fin m → Fin n → ℚ) : List (List ℚ) := List.ofFn fun i ↦ List.ofFn (G i)

/-- A list as a vector of length `n`. -/
def toVec {n : ℕ} (v : List ℚ) : Fin n → ℚ := fun j ↦ v.getD j.1 0

/-- **A spanning list of the kernel of `G`.** -/
def kerBasis {m n : ℕ} (G : Fin m → Fin n → ℚ) : List (Fin n → ℚ) :=
  (ratOps.ratNull n (rowsOf G)).map toVec

/-- The kernel of `G` as a submodule. -/
def kerG {m n : ℕ} (G : Fin m → Fin n → ℚ) : Submodule ℚ (Fin n → ℚ) :=
  LinearMap.ker (Matrix.mulVecLin (G : Matrix (Fin m) (Fin n) ℚ))

lemma mem_kerG {m n : ℕ} (G : Fin m → Fin n → ℚ) (x : Fin n → ℚ) :
    x ∈ kerG G ↔ ∀ k, ∑ j, G k j * x j = 0 := by
  simp only [kerG, LinearMap.mem_ker, funext_iff, Pi.zero_apply]
  rfl

lemma ratApp_ofFn {n : ℕ} (g : Fin n → ℚ) (x : ℕ → ℚ) :
    ratApp n (List.ofFn g) x = ∑ j : Fin n, g j * x j := by
  rw [ratApp, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn, Rat.cast_id]

lemma mem_rowsOf {m n : ℕ} {G : Fin m → Fin n → ℚ} {ρ : List ℚ} :
    ρ ∈ rowsOf G ↔ ∃ i, List.ofFn (G i) = ρ := by
  simp [rowsOf, List.mem_ofFn]

/-- **The kernel is spanned by `kerBasis`.** -/
theorem span_kerBasis {m n : ℕ} (G : Fin m → Fin n → ℚ) :
    Submodule.span ℚ {v | v ∈ kerBasis G} = kerG G := by
  have hs := ratRischField.ratNull_spec n (rowsOf G)
  have hrows : (rowsOf G).map (fun ρ ↦ ρ.map ratRischField.M.sem) = rowsOf G := by
    conv_rhs => rw [← List.map_id (rowsOf G)]
    congr 1
    funext ρ
    show List.map id ρ = ρ
    exact List.map_id ρ
  rw [hrows] at hs
  obtain ⟨hsol, hspan⟩ := hs
  apply le_antisymm
  · rw [Submodule.span_le]
    intro v hv
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hv
    rw [SetLike.mem_coe, mem_kerG]
    intro k
    have := hsol w hw _ (mem_rowsOf.mpr ⟨k, rfl⟩)
    rw [ratApp_ofFn] at this
    simpa [toVec] using this
  · intro x hx
    rw [mem_kerG] at hx
    obtain ⟨z, hz⟩ := hspan (fun j ↦ if h : j < n then x ⟨j, h⟩ else 0) fun ρ hρ ↦ by
      obtain ⟨k, rfl⟩ := mem_rowsOf.mp hρ
      rw [ratApp_ofFn]
      simpa using hx k
    set vs := ratOps.ratNull n (rowsOf G)
    have hx' : x = ∑ l : Fin vs.length, z l • toVec (vs.get l) := by
      funext j
      have := hz j.1 j.2
      simp only [Fin.is_lt, ↓reduceDIte, Fin.eta] at this
      rw [this, Finset.sum_apply, ← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      simp [toVec]
    rw [hx']
    refine Submodule.sum_mem _ fun l _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    exact List.mem_map.mpr ⟨_, List.get_mem _ _, rfl⟩

end VerifiedRisch.KerBasis
