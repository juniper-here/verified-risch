import VerifiedRisch.T3NormDet
import RischTragerBronstein.Curves.ResIntegral

/-!
# Roots of the denominator and of the determinant lie among those of the discriminant (N7b, step 5)

RTB's cover polynomial `disc · D · det [Bⱼ,ᵢ]` for the integral basis `Bⱼ/D` must be covered by the
special points. On a curve `S` with an integral basis `bⱼ = Bⱼ(x, y)/D(x)`:

* `den_dvd_res`: `D ∣ Res · (coeff i of Bⱼ)` (`Res_Y(F, F_Y)`: the discriminant), by RTB's
  `res_mul_integral`;
* `root_of_den_root`: if `D` and the `Bⱼ` have no common root, a root of `D` is a root of `Res`;
* `det_mul_det`: if the powers `yⁱ` are combinations of the `bⱼ` (`m`), then
  `det m · det [Bⱼ,ᵢ] = Dⁿ`, so a root of the determinant is a root of `D`.
-/

open Polynomial Curves IntermediateField Matrix

namespace Curves.CurveData

variable {C L : Type*} [Field C] [Field L] [Algebra C L] (S : CurveData C L)

variable {S}

section Disc

variable [CharZero C]

/-- **The denominator divides `Res` times each coefficient of an integral numerator.** -/
theorem den_dvd_res (B : C[X][X]) (D : C[X]) (hD : D ≠ 0) (hdeg : B.natDegree < S.F.natDegree)
    (hint : ∃ M : C[X][X], M.Monic ∧
      (M.map (aeval S.x).toRingHom).eval ((S.fnWQ B D : C⟮S.x⟯⟮S.y⟯) : L) = 0) (i : ℕ) :
    D ∣ B.coeff i * S.discR := by
  obtain ⟨M, hM, hMz⟩ := hint
  obtain ⟨W, hW⟩ := S.res_mul_integral (S.fnWQ B D) M hM hMz
  rw [coe_fnWQ] at hW
  have hxD : aeval S.x D ≠ 0 := aeval_x_ne_zero₀ hD
  set R := S.discR with hR
  have hW' : S.evXY (B * Polynomial.C R) = S.evXY ((W %ₘ S.F) * Polynomial.C D) := by
    have e1 : S.evXY W = S.evXY (W %ₘ S.F) := by
      conv_lhs => rw [← modByMonic_add_div W S.F]
      rw [evXY_add, evXY_mul, evXY_F, zero_mul, add_zero]
    rw [evXY_mul, evXY_mul, evXY_CC', evXY_CC', ← e1, ← hW]
    field_simp
    rfl
  have hdeg1 : (B * Polynomial.C R).natDegree < S.F.natDegree :=
    (natDegree_mul_C_le _ _).trans_lt hdeg
  have hdeg2 : ((W %ₘ S.F) * Polynomial.C D).natDegree < S.F.natDegree := by
    refine (natDegree_mul_C_le _ _).trans_lt ?_
    exact natDegree_modByMonic_lt W S.monic (by
      have := S.natDegree_F_ne_zero
      intro h1; exact this (by rw [h1]; simp))
  have h0 : B * Polynomial.C R - (W %ₘ S.F) * Polynomial.C D = 0 := by
    refine S.irr _ ((natDegree_sub_le _ _).trans_lt (max_lt hdeg1 hdeg2)) ?_
    show S.evXY _ = 0
    rw [evXY_sub, hW', sub_self]
  have := congrArg (fun P : C[X][X] ↦ P.coeff i) (sub_eq_zero.1 h0)
  simp only [coeff_mul_C] at this
  exact ⟨(W %ₘ S.F).coeff i, by rw [this, mul_comm]⟩

/-- **A root of the denominator is a root of the discriminant** when the denominator and the
numerators have no common root. -/
theorem root_of_den_root {ι : Type*} (B : ι → C[X][X]) (D : C[X]) (hD : D ≠ 0)
    (hdeg : ∀ j, (B j).natDegree < S.F.natDegree)
    (hint : ∀ j, ∃ M : C[X][X], M.Monic ∧
      (M.map (aeval S.x).toRingHom).eval ((S.fnWQ (B j) D : C⟮S.x⟯⟮S.y⟯) : L) = 0)
    (hcop : ∀ z : C, D.IsRoot z → ∃ j i, ((B j).coeff i).eval z ≠ 0) {z : C}
    (hz : D.IsRoot z) : S.discR.IsRoot z := by
  by_contra hR
  obtain ⟨j, i, hne⟩ := hcop z hz
  have h := den_dvd_res (S := S) (B j) D hD (hdeg j) (hint j) i
  have h1 := Polynomial.eval_dvd (x := z) h
  rw [hz.eq_zero, zero_dvd_iff, eval_mul] at h1
  exact (mul_ne_zero hne hR) h1

end Disc

section Det

/-- **Independence of the powers of `y`** over `C[x]`. -/
lemma indep_pow (c : Fin S.F.natDegree → C[X])
    (h : ∑ l, aeval S.x (c l) * S.y ^ (l : ℕ) = 0) : c = 0 := by
  have hP : S.evXY (∑ l : Fin S.F.natDegree, Polynomial.C (c l) * X ^ (l : ℕ)) = 0 := by
    rw [evXY_finsetSum]
    simpa [evXY_mul, evXY_CC', evXY] using h
  have hdeg : (∑ l : Fin S.F.natDegree, Polynomial.C (c l) * X ^ (l : ℕ)).natDegree <
      S.F.natDegree := by
    refine (natDegree_sum_le_of_forall_le _ _ fun l _ ↦ ?_).trans_lt
      (Nat.sub_lt (Nat.pos_of_ne_zero S.natDegree_F_ne_zero) one_pos |>.trans_le le_rfl)
    refine (natDegree_C_mul_le _ _).trans ?_
    rw [natDegree_X_pow]
    exact Nat.le_pred_of_lt l.2
  have := S.irr _ hdeg hP
  funext l
  have := congrArg (fun P : C[X][X] ↦ P.coeff l) this
  simpa [finsetSum_coeff, coeff_C_mul, coeff_X_pow, Fin.val_inj] using this

/-- **`det m · det [Bⱼ,ᵢ] = Dⁿ`** when the powers `D yⁱ` are combinations `m` of the numerators. -/
theorem det_mul_det (B : Fin S.F.natDegree → C[X][X]) (D : C[X])
    (hdeg : ∀ j, (B j).natDegree < S.F.natDegree) (m : Matrix (Fin S.F.natDegree)
      (Fin S.F.natDegree) C[X])
    (hm : ∀ i : Fin S.F.natDegree, aeval S.x D * S.y ^ (i : ℕ) =
      ∑ j, aeval S.x (m i j) * S.evXY (B j)) :
    m.det * (coeffMat B).det = D ^ S.F.natDegree := by
  have hev : ∀ j, S.evXY (B j) = ∑ l : Fin S.F.natDegree,
      aeval S.x ((coeffMat B) l j) * S.y ^ (l : ℕ) := fun j ↦ by
    rw [evXY, eval_eq_sum_range' (n := S.F.natDegree) (by
      refine natDegree_map_le.trans_lt (hdeg j))]
    simp only [coeffMat, Matrix.of_apply, Polynomial.coeff_map, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe]
    exact (Finset.sum_range fun l ↦ (aeval S.x) ((B j).coeff l) * S.y ^ l)
  have key : m * (coeffMat B)ᵀ = Matrix.diagonal fun _ ↦ D := by
    ext i l
    have h1 := hm i
    have e1 : aeval S.x D * S.y ^ (i : ℕ) = ∑ l' : Fin S.F.natDegree,
        aeval S.x (D * (if l' = i then 1 else 0)) * S.y ^ (l' : ℕ) := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro b _ hb; simp [hb]
      · simp
    have e2 : aeval S.x D * S.y ^ (i : ℕ) = ∑ l' : Fin S.F.natDegree,
        aeval S.x (∑ j, m i j * (coeffMat B) l' j) * S.y ^ (l' : ℕ) := by
      rw [h1]
      simp only [hev, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun l' _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    have h2 : ∑ l' : Fin S.F.natDegree, aeval S.x (D * (if l' = i then 1 else 0) -
        ∑ j, m i j * (coeffMat B) l' j) * S.y ^ (l' : ℕ) = 0 := by
      simp only [map_sub, sub_mul, Finset.sum_sub_distrib]
      rw [← e1, ← e2, sub_self]
    have h3 := congrFun (indep_pow _ h2) l
    simp only [Pi.zero_apply, sub_eq_zero] at h3
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply]
    rw [← h3]
    by_cases h : i = l
    · subst h; simp
    · simp [h, Ne.symm h]
  have := congrArg Matrix.det key
  rwa [Matrix.det_mul, Matrix.det_transpose, Matrix.det_diagonal, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin] at this

end Det

end Curves.CurveData
