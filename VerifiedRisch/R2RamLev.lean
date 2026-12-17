import VerifiedRisch.R2RamCramer
import VerifiedRisch.R2InfStepInv
import VerifiedRisch.R2PrimEltSpec

/-!
# The coordinate facts of the ramified embedding (milestone 2, step 7)

`RamFacts`: what `ramData` is meant to satisfy, in coordinates: the embedding `ι` (rows of `n`
independent vectors of `n E` coordinates, index `k n + l` = level `k`, basis element `l`) is
injective, and it intertwines the derivation of `R̄` (matrix `d`) with the level derivation
`lev` of `Rₛ`: `D(ε^k b_l)` has diagonal part `δₛ − k w1E` and the coefficient `C j l m` of
`ε^(k+m) b_l` in `D(b_j)` above it.

`hlev_of_sol`: a solution of the equation in `R̄` gives the level equations for `X = ι V`.
-/

open Differential

namespace VerifiedRisch.R2

open Ech

variable {α K : Type*} [Field K] [Differential K] {O : COps α} (M : CField α K O) (n : ℕ)

/-- The entry `m` of the level `k`-coefficient `C j l m` (as an element of `K`). -/
noncomputable def cc (C : List (List (List α))) (j l m : ℕ) : K :=
  M.sem (((C.getD j []).getD l []).getD m O.zero)

/-- The level derivation of `X` (index `k n + l`), `w = s′/s` per level. -/
noncomputable def lev (C : List (List (List α))) (w : K) (X : ℕ → K) (k l : ℕ) : K :=
  (X (k * n + l))′ - k * w * X (k * n + l) +
    ∑ lv ∈ Finset.range (k + 1), ∑ j ∈ Finset.range n, X (lv * n + j) * cc M C j l (k - lv)

/-- **The coordinate facts of `ramData`.** -/
structure RamFacts (E : ℕ) (d : ℕ → ℕ → K) (iota : List (List α)) (C : List (List (List α)))
    (w1E : α) : Prop where
  len : iota.length = n
  rank : ∀ V : ℕ → K, (∀ a < n * E, ∑ i ∈ Finset.range n, V i * ioS M iota i a = 0) →
    ∀ i < n, V i = 0
  inter : ∀ m < n, ∀ k < E, ∀ l < n,
    ∑ i ∈ Finset.range n, d m i * ioS M iota i (k * n + l) =
      lev M n C (M.sem w1E) (ioS M iota m) k l

variable {M n}

lemma gdMapRange {β : Type*} (m : ℕ) (f : ℕ → β) (p : ℕ) (hp : p < m) (d : β) :
    ((List.range m).map f).getD p d = f p := by
  rw [List.getD_eq_getElem _ _ (by simpa using hp), List.getElem_map, List.getElem_range]

lemma gdMapLt {β γ : Type*} (l : List β) (g : β → γ) (p : ℕ) (hp : p < l.length)
    (d : β) (d' : γ) : (l.map g).getD p d' = g (l.getD p d) := by
  rw [List.getD_eq_getElem _ _ (by simpa using hp), List.getElem_map,
    List.getD_eq_getElem _ _ hp]

lemma lev_sum (C : List (List (List α))) (w : K) (V : ℕ → K) (Y : ℕ → ℕ → K) (k l : ℕ) :
    lev M n C w (fun a ↦ ∑ m ∈ Finset.range n, V m * Y m a) k l =
      ∑ m ∈ Finset.range n, ((V m)′ * Y m (k * n + l) + V m * lev M n C w (Y m) k l) := by
  have hd : (∑ m ∈ Finset.range n, V m * Y m (k * n + l))′ =
      ∑ m ∈ Finset.range n, ((V m)′ * Y m (k * n + l) + V m * (Y m (k * n + l))′) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]; ring
  have h3 : ∑ lv ∈ Finset.range (k + 1), ∑ j ∈ Finset.range n,
      (∑ m ∈ Finset.range n, V m * Y m (lv * n + j)) * cc M C j l (k - lv) =
      ∑ m ∈ Finset.range n, V m * ∑ lv ∈ Finset.range (k + 1), ∑ j ∈ Finset.range n,
        Y m (lv * n + j) * cc M C j l (k - lv) := by
    simp only [Finset.sum_mul, Finset.mul_sum]
    refine (Finset.sum_congr rfl fun lv _ ↦ Finset.sum_comm).trans (Finset.sum_comm.trans ?_)
    exact Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun lv _ ↦
      Finset.sum_congr rfl fun j _ ↦ by ring
  have h5 : (k : K) * w * ∑ m ∈ Finset.range n, V m * Y m (k * n + l) =
      ∑ m ∈ Finset.range n, V m * ((k : K) * w * Y m (k * n + l)) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun m _ ↦ by ring
  unfold lev
  rw [hd, h3, h5]
  simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  ring

/-- The `ramHs` vectors in coordinates. -/
lemma sem_ramHs (E : ℕ) (iota hs : List (List α)) (p a : ℕ) (hp : p < hs.length)
    (ha : a < n * E) :
    M.sem (((ramHs O n E iota hs).getD p []).getD a O.zero) =
      ∑ i ∈ Finset.range n, M.sem ((hs.getD p []).getD i O.zero) * ioS M iota i a := by
  have e1 : (ramHs O n E iota hs).getD p [] = (List.range (n * E)).map fun a ↦
      sumA O (fun i ↦ O.mul ((hs.getD p []).getD i O.zero) ((iota.getD i []).getD a O.zero)) n :=
    by rw [ramHs, gdMapLt hs _ p hp [] []]
  rw [e1, gdMapRange _ _ a ha, sem_sumA]
  exact Finset.sum_congr rfl fun i _ ↦ M.sem_mul _ _

end VerifiedRisch.R2
