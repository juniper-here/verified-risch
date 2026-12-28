import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# A spanning set of the kernel of a matrix over a field, computed

`kerBasis G` runs Gaussian elimination column by column on `G : Fin m → Fin n → K` (`K` a field
with decidable equality) and returns a list of vectors. **`span_kerBasis`**: they span the kernel of
`G` exactly. Over `ℚ` this turns the exact Gram matrix of points into the `ℚ`-space of their
relations.

Step for the first column `c`: if `c = 0`, the kernel is `e₀` plus the kernel of the other columns;
otherwise, with `cᵢ ≠ 0`, clear the column against row `i` and lift the kernel of the remaining
columns by `x′ ↦ (−(G′ x′)ᵢ / cᵢ, x′)`.
-/

open Matrix

namespace VerifiedRisch.KerBasis

variable {K : Type*} [Field K] [DecidableEq K]

/-- The first row index where `c` is non-zero. -/
def firstNZ {m : ℕ} (c : Fin m → K) : Option (Fin m) := (List.finRange m).find? (fun i ↦ c i ≠ 0)

lemma firstNZ_some {m : ℕ} {c : Fin m → K} {i : Fin m} (h : firstNZ c = some i) : c i ≠ 0 := by
  have := List.find?_some h
  simpa using this

lemma firstNZ_none {m : ℕ} {c : Fin m → K} (h : firstNZ c = none) : c = 0 := by
  funext i
  have := List.find?_eq_none.mp h i (List.mem_finRange i)
  simpa using this

/-- The lift `x′ ↦ (t, x′)` with `t = −(G′ x′)ᵢ / cᵢ`. -/
def liftV {m n : ℕ} (G' : Fin m → Fin n → K) (c : Fin m → K) (i : Fin m) (x' : Fin n → K) :
    Fin (n + 1) → K :=
  Fin.cons (-(∑ j, G' i j * x' j) / c i) x'

/-- The same matrix, with its entries computed once (stored in an array). -/
def memo {m n : ℕ} (G : Fin m → Fin n → K) : Fin m → Fin n → K :=
  let t : Array (Array K) := Array.ofFn fun i ↦ Array.ofFn (G i)
  fun i j ↦ (t.getD i.1 #[]).getD j.1 0

omit [DecidableEq K] in
lemma memo_eq {m n : ℕ} (G : Fin m → Fin n → K) : memo G = G := by
  funext i j
  simp [memo]

/-- **The kernel spanning set.** -/
def kerBasis : {m n : ℕ} → (Fin m → Fin n → K) → List (Fin n → K)
  | _, 0, _ => []
  | m, n + 1, G₀ =>
    let G := memo G₀
    let c : Fin m → K := fun k ↦ G k 0
    let G' : Fin m → Fin n → K := fun k j ↦ G k j.succ
    match firstNZ c with
    | none => Fin.cons 1 0 :: (kerBasis G').map (Fin.cons 0)
    | some i =>
      (kerBasis (fun k j ↦ G' k j - c k / c i * G' i j)).map (liftV G' c i)

/-- The kernel of `G` as a submodule. -/
def kerG {m n : ℕ} (G : Fin m → Fin n → K) : Submodule K (Fin n → K) :=
  LinearMap.ker (Matrix.mulVecLin (G : Matrix (Fin m) (Fin n) K))

omit [DecidableEq K] in
lemma mem_kerG {m n : ℕ} (G : Fin m → Fin n → K) (x : Fin n → K) :
    x ∈ kerG G ↔ ∀ k, ∑ j, G k j * x j = 0 := by
  simp only [kerG, LinearMap.mem_ker, funext_iff, Pi.zero_apply]
  rfl

omit [DecidableEq K] in
lemma sum_cons {n : ℕ} (f : Fin (n + 1) → K) : ∑ j, f j = f 0 + ∑ j : Fin n, f j.succ :=
  Fin.sum_univ_succ f

/-- The linear map `x′ ↦ (0, x′)`. -/
def consZero (n : ℕ) : (Fin n → K) →ₗ[K] (Fin (n + 1) → K) where
  toFun x := Fin.cons 0 x
  map_add' x y := by
    funext j; refine Fin.cases ?_ (fun j ↦ ?_) j <;> simp
  map_smul' a x := by
    funext j; refine Fin.cases ?_ (fun j ↦ ?_) j <;> simp

/-- The linear map `liftV`. -/
def liftL {m n : ℕ} (G' : Fin m → Fin n → K) (c : Fin m → K) (i : Fin m) :
    (Fin n → K) →ₗ[K] (Fin (n + 1) → K) where
  toFun := liftV G' c i
  map_add' x y := by
    funext j; refine Fin.cases ?_ (fun j ↦ ?_) j
    · simp only [liftV, Fin.cons_zero, Pi.add_apply, mul_add, Finset.sum_add_distrib]; ring
    · simp [liftV]
  map_smul' a x := by
    funext j; refine Fin.cases ?_ (fun j ↦ ?_) j
    · simp only [liftV, Fin.cons_zero, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
      rw [show ∑ j, G' i j * (a * x j) = a * ∑ j, G' i j * x j by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring]
      ring
    · simp [liftV]

/-- **The kernel is spanned by `kerBasis`.** -/
theorem span_kerBasis : ∀ {m n : ℕ} (G : Fin m → Fin n → K),
    Submodule.span K {v | v ∈ kerBasis G} = kerG G
  | m, 0, G => by
    simp only [kerBasis, List.not_mem_nil, Set.ofPred_false, Submodule.span_empty]
    symm
    rw [eq_bot_iff]
    intro x _
    simp only [Submodule.mem_bot]
    funext j; exact j.elim0
  | m, n + 1, G₀ => by
    have hG₀ : memo G₀ = G₀ := memo_eq G₀
    unfold kerBasis
    simp only
    rw [hG₀]
    set G := G₀ with hGdef
    set c : Fin m → K := fun k ↦ G k 0 with hc
    set G' : Fin m → Fin n → K := fun k j ↦ G k j.succ with hG'
    have hG : ∀ k (x : Fin (n + 1) → K), ∑ j, G k j * x j = c k * x 0 + ∑ j, G' k j * x j.succ := by
      intro k x; rw [sum_cons]
    rcases h : firstNZ c with _ | i
    · -- the first column is zero
      have hc0 := firstNZ_none h
      have ih := span_kerBasis G'
      have hset : {v | v ∈ Fin.cons 1 0 :: (kerBasis G').map (Fin.cons 0)} =
          insert (Fin.cons 1 0 : Fin (n + 1) → K) (consZero n '' {v | v ∈ kerBasis G'}) := by
        ext v; simp [consZero, eq_comm]
      rw [hset, Submodule.span_insert, Submodule.span_image, ih]
      apply le_antisymm
      · apply sup_le
        · rw [Submodule.span_le, Set.singleton_subset_iff, SetLike.mem_coe, mem_kerG]
          intro k; rw [hG]; simp [show c k = 0 from congrFun hc0 k]
        · rintro _ ⟨x', hx', rfl⟩
          simp only [SetLike.mem_coe] at hx' ⊢
          rw [mem_kerG] at hx' ⊢
          intro k; rw [hG]; simpa [consZero, show c k = 0 from congrFun hc0 k] using hx' k
      · intro x hx
        rw [mem_kerG] at hx
        have hx' : (fun j ↦ x j.succ) ∈ kerG G' := by
          rw [mem_kerG]; intro k; have := hx k; rw [hG] at this
          simpa [show c k = 0 from congrFun hc0 k] using this
        have e : x = x 0 • (Fin.cons 1 0 : Fin (n + 1) → K) + consZero n (fun j ↦ x j.succ) := by
          funext j; refine Fin.cases ?_ (fun j ↦ ?_) j <;> simp [consZero]
        rw [e]
        exact Submodule.add_mem _ (Submodule.mem_sup_left (Submodule.smul_mem _ _
          (Submodule.subset_span rfl))) (Submodule.mem_sup_right ⟨_, hx', rfl⟩)
    · -- pivot in row `i`
      have hci := firstNZ_some h
      set G'' : Fin m → Fin n → K := fun k j ↦ G' k j - c k / c i * G' i j with hG''
      have ih := span_kerBasis G''
      have hset : {v | v ∈ (kerBasis G'').map (liftV G' c i)} =
          liftL G' c i '' {v | v ∈ kerBasis G''} := by
        ext v; simp [liftL]
      rw [hset, Submodule.span_image, ih]
      have hrow : ∀ k (x' : Fin n → K), ∑ j, G'' k j * x' j =
          ∑ j, G' k j * x' j - c k / c i * ∑ j, G' i j * x' j := by
        intro k x'
        simp only [hG'', sub_mul, Finset.sum_sub_distrib, Finset.mul_sum, mul_assoc]
      apply le_antisymm
      · rintro _ ⟨x', hx', rfl⟩
        rw [SetLike.mem_coe, mem_kerG] at hx'
        rw [mem_kerG]
        intro k
        rw [hG]
        have := hx' k
        rw [hrow] at this
        simp only [liftL, LinearMap.coe_mk, AddHom.coe_mk, liftV, Fin.cons_zero, Fin.cons_succ]
        linear_combination this
      · intro x hx
        rw [mem_kerG] at hx
        refine ⟨fun j ↦ x j.succ, ?_, ?_⟩
        · rw [SetLike.mem_coe, mem_kerG]
          intro k
          rw [hrow]
          have hk := hx k; have hi := hx i
          rw [hG] at hk hi
          have e1 : ∑ j, G' k j * x j.succ = -(c k * x 0) := by linear_combination hk
          have e2 : ∑ j, G' i j * x j.succ = -(c i * x 0) := by linear_combination hi
          rw [e1, e2, show c k / c i * -(c i * x 0) = -(c k * x 0) by field_simp]
          ring
        · have hi := hx i
          rw [hG] at hi
          funext j
          refine Fin.cases ?_ (fun j ↦ ?_) j
          · simp only [liftL, LinearMap.coe_mk, AddHom.coe_mk, liftV, Fin.cons_zero]
            rw [div_eq_iff hci]
            linear_combination -1 * hi
          · simp [liftL, liftV]

end VerifiedRisch.KerBasis
