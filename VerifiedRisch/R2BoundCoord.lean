import VerifiedRisch.R2RdeTComplete
import VerifiedRisch.R2BoundDen
import VerifiedRisch.R2RdeAnsRows

/-!
# Integral elements in coordinates

With `o` a basis of the integral closure of `K[t]` (`hint`, from `normBasis_spec`):
`exists_coords` writes an integral element as `Σ yᵢ wᵢ`, `yᵢ ∈ K[t]`; `denH_mul_mem` shows that the
common denominator `H` that `rdeT` computes clears every right-hand side, so `H G` is integral.
-/

open Polynomial Differential

set_option linter.unusedSectionVars false

namespace VerifiedRisch.R2

open GPoly Ech

variable {α K : Type*} [Field K] [Differential K] {O : COps α} (M : CField α K O)
variable {L : Type*} [Field L] [Algebra K[X] L] [FaithfulSMul K[X] L] [NoZeroSMulDivisors K[X] L]
  {θ : L} {k : ℕ}

local notation "tp" => GPoly.toPoly M
local notation "alg" => algebraMap K[X] L

variable {o : Ord α} (hint : ∀ x, x ∈ ordOf M θ k o ↔ IsIntegral K[X] x)
include hint

lemma sum_mem_intClosure (y : ℕ → K[X]) :
    ∑ i ∈ Finset.range (k + 1), alg (y i) * wv M θ k o i ∈ integralClosure K[X] L := by
  rw [mem_integralClosure_iff, ← hint, mem_ordOf_iff]
  exact ⟨y, by simp [Algebra.smul_def]⟩

/-- **Coordinates of an integral element** in the basis `w`. -/
lemma exists_coords {x : L} (hx : IsIntegral K[X] x) :
    ∃ y : ℕ → K[X], x = ∑ i ∈ Finset.range (k + 1), alg (y i) * wv M θ k o i := by
  obtain ⟨c, hc⟩ := (mem_ordOf_iff o x).1 ((hint x).2 hx)
  exact ⟨c, by simpa [Algebra.smul_def] using hc⟩

/-- **`H` clears every right-hand side.** -/
lemma denH_mul_mem (hl : o.2.length = k + 1) (hs : ∀ r ∈ o.2, rsem M r ∈ supp (k + 1))
    (hd : tp o.1 ≠ 0) (hdet : (matOf M (k + 1) o.2).det ≠ 0) (gs : List (El α))
    (hgs : ∀ g ∈ gs, ElOk M k g) {g : El α} (hg : g ∈ gs) :
    alg (tp (denH O (k + 1) o gs)) * esem M θ k g ∈ integralClosure K[X] L := by
  have hq : ∀ q ∈ gs.map (toW O (k + 1) o), tp q.1 ≠ 0 := by
    intro q hq'
    obtain ⟨g', hg', rfl⟩ := List.mem_map.1 hq'
    exact (toW_spec' (θ := θ) M hl hs hd hdet g' (hgs g' hg')).1
  have h1 : tp [O.one] ≠ 0 := by simp [M.sem_one]
  obtain ⟨u, hu⟩ := (foldl_lcmP M _ [O.one] h1 hq).2.2 _ (List.mem_map_of_mem hg)
  have hw := (toW_spec' (θ := θ) M hl hs hd hdet g (hgs g hg)).2
  have e : alg (tp (denH O (k + 1) o gs)) * esem M θ k g = alg u *
      ∑ i ∈ Finset.range (k + 1), alg (rsem M (toW O (k + 1) o g).2 i) * wv M θ k o i := by
    rw [← hw, denH, hu, map_mul]; ring
  rw [e]
  exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _) (sum_mem_intClosure M hint _)

/-- **`H G` is integral** for `G = Σ cₘ gₘ`. -/
lemma denH_mul_sum_mem (hl : o.2.length = k + 1) (hs : ∀ r ∈ o.2, rsem M r ∈ supp (k + 1))
    (hd : tp o.1 ≠ 0) (hdet : (matOf M (k + 1) o.2).det ≠ 0) (gs : List (El α))
    (hgs : ∀ g ∈ gs, ElOk M k g) (c : ℕ → K) :
    alg (tp (denH O (k + 1) o gs)) * ∑ m ∈ Finset.range gs.length,
      alg (C (c m)) * esem M θ k (gs.getD m ([], [])) ∈ integralClosure K[X] L := by
  rw [Finset.mul_sum]
  refine Subalgebra.sum_mem _ fun m hm ↦ ?_
  have hg : gs.getD m ([], []) ∈ gs := by
    rw [List.getD_eq_getElem _ _ (Finset.mem_range.1 hm)]; exact List.getElem_mem _
  rw [mul_left_comm]
  exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _)
    (denH_mul_mem M hint hl hs hd hdet gs hgs hg)

end VerifiedRisch.R2
