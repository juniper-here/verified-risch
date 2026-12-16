import VerifiedRisch.R2LinAlgSpec
import VerifiedRisch.R2ResCode

/-!
# The residue polynomial is a determinant (milestone 2, step 6e, bridge T2e, part 1)

`toPoly_resPoly`: `resPoly` is `det(Z Δ + Γ)`, where row `(i, j)` of `Δ` and `Γ` holds the
coordinates of `xʲ wᵢ D′` and `−xʲ wᵢ G` modulo `D` (`resRows`): `resPoly` interpolates the
determinants at `Z = 0, …, n d`, and the determinant has degree at most `n d`.
-/

namespace VerifiedRisch.R2

open GPoly Ech Polynomial

variable {α : Type*} {O : COps α} {K : Type*} [Field K] [Differential K] (M : CField α K O)
variable (n : ℕ)

/-- The coefficient `e` (`0`: constant, `1`: of `Z`) of the matrix of `resRows`. -/
noncomputable def resMat (T : List (List (Row α))) (D : GPoly α) (G : Row α) (e : ℕ) :
    Matrix (Fin (n * (D.length - 1))) (Fin (n * (D.length - 1))) K :=
  Matrix.of fun i j ↦ M.sem ((((resRows O n T D G).getD i []).getD j []).getD e O.zero)

lemma length_resRows (T : List (List (Row α))) (D : GPoly α) (G : Row α) :
    (resRows O n T D G).length = n * (D.length - 1) := by
  simp [resRows, List.length_flatMap]

lemma getD_map_nilG {β γ : Type*} (f : List β → List γ) (hf : f [] = []) (l : List (List β))
    (i : ℕ) : (l.map f).getD i [] = f (l.getD i []) := by
  have := List.getD_map f (l := l) (n := i) (d := [])
  rwa [hf] at this

/-- **`resPoly` is `det(Z Δ + Γ)`.** -/
theorem toPoly_resPoly [CharZero K] (T : List (List (Row α))) (D : GPoly α) (G : Row α) :
    toPoly M (resPoly O n T D G) =
      ((X : K[X]) • (resMat M n T D G 1).map C + (resMat M n T D G 0).map C).det := by
  set m := n * (D.length - 1)
  set s : Finset K := (Finset.range (m + 1)).map (Nat.castEmbedding (R := K))
  have hs : s.card = m + 1 := by rw [Finset.card_map, Finset.card_range]
  refine eq_of_degree_sub_lt_of_eval_finset_eq s ?_ fun x hx ↦ ?_
  · rw [hs]
    refine (degree_sub_le _ _).trans_lt (max_lt ?_ ?_)
    · have := degree_interp_lt M ((List.range (m + 1)).map fun z ↦ detK O m
        ((resRows O n T D G).map fun r ↦ r.map fun e ↦
          O.add (e.getD 0 O.zero) (O.mul (O.natCast z) (e.getD 1 O.zero))))
      simpa [resPoly, m] using this
    · refine (degree_le_natDegree).trans_lt ?_
      have := natDegree_det_X_add_C_le (resMat M n T D G 1) (resMat M n T D G 0)
      rw [Fintype.card_fin] at this
      exact_mod_cast Nat.lt_succ_of_le this
  · obtain ⟨z, hz, rfl⟩ := Finset.mem_map.1 hx
    have hz := Finset.mem_range.1 hz
    rw [show (Nat.castEmbedding z : K) = (z : K) from rfl]
    rw [resPoly, eval_interp _ _ _ (by simpa using hz),
      List.getD_eq_getElem _ _ (by simpa using hz), List.getElem_map, List.getElem_range,
      sem_detK _ _ _ (by simp [length_resRows]), ← Polynomial.coe_evalRingHom, RingHom.map_det]
    congr 1
    ext i j
    simp only [matK, Matrix.of_apply, RingHom.mapMatrix_apply, Matrix.map_apply,
      Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, coe_evalRingHom, eval_add, eval_mul,
      eval_X, eval_C, resMat]
    rw [getD_map_nilG _ rfl]
    set r := (resRows O n T D G).getD i []
    rcases lt_or_ge (j : ℕ) r.length with hj | hj
    · rw [List.getD_eq_getElem _ _ (by simpa using hj), List.getElem_map,
        List.getD_eq_getElem _ _ hj, M.sem_add, M.sem_mul, M.sem_natCast]
      ring
    · rw [List.getD_eq_default _ _ (by simpa using hj), List.getD_eq_default _ _ hj]
      simp [M.sem_zero]

end VerifiedRisch.R2
