import VerifiedRisch.R2AnsOrd
import VerifiedRisch.R2RbarDef

/-!
# Abhyankar, part A3: a curve over `K(t)` without the `Setup`

`TCurve K L`: an RTB `CurveData` whose `x` is `t`. The three branch lemmas of the `Setup`
(`emb_zV`, `ord_nonneg_of_intInf`, `intInf_of_regInf`) hold for it, with the same proofs: they
used `Setup` only through `curve`, `alg_mem` and `zMap_mem`.
-/

open Polynomial HahnSeries Curves Differential IntermediateField

namespace VerifiedRisch.R2

set_option linter.unusedSectionVars false

variable (K : Type*) [Field K] (L : Type*) [Field L] [Algebra K[X] L] [FaithfulSMul K[X] L]
  [Algebra K L] [IsScalarTower K K[X] L]

/-- A curve `F(t, y) = 0` over `K(t)` (the data of RTB's `CurveData` with `x = t`). -/
structure TCurve where
  S : CurveData K L
  hx : S.x = algebraMap K[X] L X

variable {K L}

/-- `t` evaluates polynomials as the algebra map does. -/
lemma aeval_t' (p : K[X]) : aeval (algebraMap K[X] L X) p = algebraMap K[X] L p := by
  rw [show algebraMap K[X] L X = IsScalarTower.toAlgHom K K[X] L X from rfl,
    aeval_algHom_apply, aeval_X_left_apply]; rfl

namespace TCurve

variable (T : TCurve K L)

lemma alg_mem (p : K[X]) : algebraMap K[X] L p ∈ K⟮T.S.x⟯⟮T.S.y⟯ := by
  rw [← aeval_t', ← T.hx]; exact T.S.aeval_mem p

lemma zMap_mem (q : K[X]) : zMap K L q ∈ K⟮T.S.x⟯⟮T.S.y⟯ := by
  induction q using Polynomial.induction_on with
  | C a => rw [zMap_C]; exact T.alg_mem _
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | monomial n a _ =>
    rw [map_mul, map_pow, zMap_C, zMap_X, Ring.inverse_eq_inv']
    exact mul_mem (T.alg_mem _) (pow_mem (inv_mem (T.alg_mem X)) _)

/-- `q ↦ q(1/x)`, into the function field. -/
noncomputable def zV : K[X] →+* K⟮T.S.x⟯⟮T.S.y⟯ :=
  (zMap K L).codRestrict (K⟮T.S.x⟯⟮T.S.y⟯).toSubring T.zMap_mem

@[simp] lemma coe_zV (q : K[X]) : (T.zV q : L) = zMap K L q := rfl

lemma pE_eq (p : K[X]) : pE T.S p = ⟨algebraMap K[X] L p, T.alg_mem p⟩ :=
  Subtype.ext (by show aeval T.S.x p = algebraMap K[X] L p; rw [T.hx, aeval_t'])


section Branch

variable [Differential K] {K' : Type*} [Field K'] [CharZero K'] [Algebra K K'] [CharZero K] [CharZero L]

/-- Along a branch above infinity, `1/x` is `Tᴺ`. -/
lemma emb_zV (β : IBr T.S K') :
    β.emb.comp (T.zV) = branchSub β.N 0 := by
  have hN := Nat.pos_of_ne_zero β.hN
  refine Polynomial.ringHom_ext (fun a ↦ ?_) ?_
  · rw [RingHom.comp_apply, SuperData.branchSub_C, show T.zV (C a) = pE T.S (C a) by
      rw [T.pE_eq]; exact Subtype.ext (zMap_C a), emb_pE_inf, infSub, coe_eval₂RingHom, eval₂_C,
      RingHom.comp_apply]
  · rw [RingHom.comp_apply, SuperData.branchSub_eq_subst, substHom_apply, Polynomial.map_X,
      aeval_X, map_zero, zero_add,
      show T.zV X = (pE T.S X)⁻¹ by
        rw [T.pE_eq]; exact Subtype.ext (by rw [T.coe_zV, zMap_X, Ring.inverse_eq_inv']; rfl),
      map_inv₀, emb_pE_inf, infSub, coe_eval₂RingHom, eval₂_X]
    refine inv_eq_of_mul_eq_one_left ?_
    rw [single_mul_single, add_neg_cancel, mul_one, single_zero_one]


/-- **Integral at infinity ⇒ order `≥ 0` along every branch above infinity.** -/
theorem ord_nonneg_of_intInf (β : IBr T.S K')
    (v : K⟮T.S.x⟯⟮T.S.y⟯) (hv : IntInf K L (v : L)) :
    0 ≤ (β.emb v).order := by
  obtain ⟨s, hs, p, hp, hev⟩ := hv
  have hN := Nat.pos_of_ne_zero β.hN
  set w : K⟮T.S.x⟯⟮T.S.y⟯ := T.zV s * v
  have hval : ((K⟮T.S.x⟯⟮T.S.y⟯).val : _ →+* L).comp (T.zV) = zMap K L :=
    RingHom.ext fun _ ↦ rfl
  have hw : p.eval₂ (T.zV) w = 0 := by
    apply Subtype.val_injective
    have := Polynomial.hom_eval₂ p (T.zV) ((K⟮T.S.x⟯⟮T.S.y⟯).val : _ →+* L) w
    rw [hval] at this
    exact this.trans hev
  have hroot : (p.map (branchSub β.N 0)).eval (β.emb w) = 0 := by
    rw [eval_map, ← T.emb_zV β, ← Polynomial.hom_eval₂, hw, map_zero]
  have hlb := root_lowerBd _ (hp.map _) 0 le_rfl (fun i _ ↦ by
    rw [coeff_map, zero_mul]; exact CurveData.lowerBd_branchSub_nonneg β.N 0 _) _ hroot
  have hs0 : s ≠ 0 := fun h ↦ hs (by rw [h, Polynomial.coeff_zero])
  have hsb : (branchSub (K := K') β.N 0 s).order = 0 := by
    rw [order_branchSub β.N hN 0 s hs0, rootMultiplicity_eq_zero, mul_zero, Nat.cast_zero]
    rw [IsRoot, ← coeff_zero_eq_eval_zero, coeff_map]
    exact (map_ne_zero_iff _ (algebraMap K K').injective).2 hs
  rcases eq_or_ne (β.emb v) 0 with h0 | h0
  · rw [h0, order_zero]
  have hb0 : branchSub (K := K') β.N 0 s ≠ 0 :=
    (map_ne_zero_iff _ (branchSub_injective β.N hN 0)).2 hs0
  have h1 := nonneg_of_lowerBd hlb
  rw [show w = T.zV s * v from rfl, map_mul, ← RingHom.comp_apply, T.emb_zV β,
    order_mul hb0 h0, hsb, zero_add] at h1
  exact h1


variable [IsAlgClosed K']

/-- **No pole above infinity ⇒ integral at infinity.** -/
theorem intInf_of_regInf (v : K⟮T.S.x⟯⟮T.S.y⟯)
    (hv : ∀ β : IBr T.S K', 0 ≤ (β.emb v).order) : IntInf K L (v : L) := by
  classical
  obtain ⟨W, Q, hQ, hWQ⟩ := T.S.exists_repr v
  obtain ⟨hlead, hhigh, hdegs⟩ := resP_inf T.S v hv W Q hQ hWQ
  set n := T.S.F.natDegree
  set D := n * Q.natDegree
  set P := T.S.resP W Q
  have h0 := T.S.resP_eval (v : L) W Q hWQ
  have hφ : (aeval T.S.x).toRingHom = algebraMap K[X] L := by rw [T.hx]; exact RingHom.ext aeval_t'
  rw [hφ] at h0
  have hPn : P.natDegree < n + 1 :=
    Nat.lt_succ_of_le (natDegree_le_iff_coeff_eq_zero.2 fun j hj ↦ hhigh j (by exact_mod_cast hj))
  rw [eval₂_eq_sum_range' _ hPn] at h0
  set R : ℕ → K[X] := fun j ↦ reflect D (P.coeff j)
  have hR : ∀ j, algebraMap K[X] L (P.coeff j) = zMap K L (R j) * tE K L ^ D := fun j ↦
    (zMap_reflect D _ (hdegs j)).symm
  have h1 : (∑ j ∈ Finset.range (n + 1), zMap K L (R j) * (v : L) ^ j) = 0 := by
    have := pow_ne_zero D (tE_ne_zero (K := K) (E := L))
    apply (mul_left_inj' this).1
    rw [zero_mul, Finset.sum_mul, ← h0]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hR]; ring
  set p : K[X][X] := ∑ j ∈ Finset.range (n + 1), monomial j (R j)
  have hpc : ∀ j, p.coeff j = if j < n + 1 then R j else 0 := by
    intro j
    simp only [p, finsetSum_coeff, coeff_monomial, Finset.sum_ite_eq', Finset.mem_range]
  have hs0 : (R n).coeff 0 ≠ 0 := by
    simp only [R, coeff_reflect, revAt_le (Nat.zero_le D), Nat.sub_zero, hlead]
    rw [show D = (Q ^ n).natDegree by rw [natDegree_pow]]
    rw [← Polynomial.leadingCoeff, leadingCoeff_pow]
    exact pow_ne_zero _ (Polynomial.leadingCoeff_ne_zero.2 hQ)
  have hRn : R n ≠ 0 := fun h ↦ hs0 (by rw [h, Polynomial.coeff_zero])
  have hpn : p.natDegree = n := by
    refine natDegree_eq_of_le_of_coeff_ne_zero (natDegree_le_iff_coeff_eq_zero.2 fun j hj ↦ ?_)
      (by rw [hpc]; simp only [show n < n + 1 by omega, ↓reduceIte]; exact hRn)
    have : n < j := by exact_mod_cast hj
    rw [hpc]; simp only [show ¬ j < n + 1 by omega, ↓reduceIte]
  have hlc : p.leadingCoeff = R n := by
    rw [Polynomial.leadingCoeff, hpn, hpc]; simp only [show n < n + 1 by omega, ↓reduceIte]
  have hev : p.eval₂ (zMap K L) (v : L) = 0 := by
    simp only [p, eval₂_finsetSum, eval₂_monomial]
    exact h1
  refine ⟨R n, hs0, ?_⟩
  have := (zMap K L).isIntegralElem_leadingCoeff_mul p (v : L) hev
  rwa [hlc] at this


end Branch

end TCurve

end VerifiedRisch.R2
