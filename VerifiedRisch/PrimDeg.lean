import RischTragerBronstein.Computable.SysDegL

/-!
# The degree bound for `A W′ + B W = G` at a primitive level, `deg B ≤ deg A`

`t′ = w₀`. With `λ = B_δ / A_δ` (`δ = deg A`) and `β = (B_{δ−1} − A_{δ−1} λ) / A_δ`, a solution of
degree `D ≥ 1` beyond the right-hand side has `w′ + λ w = 0` for its top coefficient `w ≠ 0`,
and then `−β − D w₀` is a derivative in `K` (`D` is a *special degree*). So
`deg W ≤ max Bs (N + 1 − δ)` for any bound `Bs` on the special degrees (`deg_bound_prim`).

This is RTB's `sys_deg_primL` for one equation, applied to `t A`, `t B`, `t G` so that the
leading degree is at least `1`.
-/

open Polynomial Differential

namespace VerifiedRisch

open Tower.Sys

variable {K : Type*} [Field K] [Differential K] [CharZero K]

/-- `λ = B_δ / A_δ`. -/
noncomputable def primLam (A B : K[X]) : K := B.coeff A.natDegree / A.coeff A.natDegree

/-- `β = (B_{δ−1} − A_{δ−1} λ) / A_δ` (coefficients below `0` read as `0`). -/
noncomputable def primBeta (A B : K[X]) : K :=
  ((X * B).coeff A.natDegree - (X * A).coeff A.natDegree * primLam A B) / A.coeff A.natDegree

/-- **The degree bound at a primitive level, `deg B ≤ deg A`.** -/
theorem deg_bound_prim (w0 : K) (A B W G : K[X]) (hBA : B.natDegree ≤ A.natDegree) (hA : A ≠ 0)
    (N : ℕ) (hG : ∀ d, N ≤ d → G.coeff d = 0) (Bs : ℕ)
    (hBs : ∀ D : ℕ, 1 ≤ D → (∃ u : K, u′ = -primBeta A B - D * w0) → D ≤ Bs)
    (h : A * DzL w0 0 W + B * W = G) : W.natDegree ≤ max Bs (N + 1 - A.natDegree) := by
  set δ := A.natDegree
  have hA0 : A.coeff δ ≠ 0 := leadingCoeff_ne_zero.mpr hA
  let A' : Fin 1 → Fin 1 → K[X] := fun _ _ ↦ X * A
  let B' : Fin 1 → Fin 1 → K[X] := fun _ _ ↦ X * B
  let PA : Fin 1 → Fin 1 → K := fun _ _ ↦ (A.coeff δ)⁻¹
  have hA' : ∀ i j, (A' i j).natDegree ≤ δ + 1 := fun _ _ ↦ by
    simp only [A', natDegree_X_mul hA]; rfl
  have hB' : ∀ i j, (B' i j).natDegree ≤ δ + 1 := fun _ _ ↦ by
    by_cases hB : B = 0
    · simp [B', hB]
    · simp only [B', natDegree_X_mul hB]; omega
  have hPA : ∀ i l, ∑ j, PA i j * (A' j l).coeff (δ + 1) = if i = l then 1 else 0 := by
    intro i l
    simp only [Fin.sum_univ_one, PA, A', coeff_X_mul, Subsingleton.elim i l, ite_true]
    exact inv_mul_cancel₀ hA0
  have hY : LopV w0 0 A' B' (fun _ ↦ W) = fun _ ↦ X * G := by
    funext i
    simp only [LopV, Fin.sum_univ_one, A', B', ← h]
    ring
  refine sys_deg_primL w0 A' B' δ hA' hB' PA hPA Bs (N + 1) ?_ (fun _ ↦ W) (fun _ ↦ X * G)
    (fun _ d hd ↦ ?_) hY 0
  · rintro D hD ⟨c, hc, hc', y, hy⟩
    have hc0 : c 0 ≠ 0 := fun h0 ↦ hc (funext fun i ↦ by rw [Subsingleton.elim i 0, h0]; rfl)
    have hlam : lamML B' PA δ 0 0 = primLam A B := by
      simp [lamML, Matrix.mul_apply, PA, B', primLam, coeff_X_mul, δ]; ring
    have hbeta : betaML A' B' PA δ 0 0 = primBeta A B := by
      simp only [betaML, Matrix.mul_apply, Matrix.sub_apply, Fin.sum_univ_one, Matrix.of_apply,
        hlam, PA, A', B', primBeta]
      ring
    have e1 := hc' 0
    have e2 := hy 0
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_one, hlam, hbeta] at e1 e2
    refine hBs D hD ⟨y 0 / c 0, ?_⟩
    rw [Derivation.leibniz_div]
    simp only [smul_eq_mul]
    field_simp
    linear_combination (c 0) * e2 - y 0 * e1
  · obtain ⟨d, rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
    rw [coeff_X_mul, hG d (by omega)]

end VerifiedRisch
