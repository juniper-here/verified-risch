import VerifiedRisch.R2AnsInf
import VerifiedRisch.R2InfRing
import VerifiedRisch.R2Bridge

/-!
# No pole above infinity ⇒ integral at infinity (step 7 proofs, bridge)

`resP_inf`: if `f = W/Q` has order `≥ 0` along every branch above infinity, the resultant
`Res_Y(F, Q Z − W)` (whose root is `f`) has leading coefficient `Qⁿ` and coefficients of degree
`≤ n deg Q`: along a split fibre it is `Q(T⁻ᴺ)ⁿ ∏ (Z − fⱼ)` with every `fⱼ` of order `≥ 0`.
`Setup.intInf_of_regInf`: reflecting the coefficients at `n deg Q` gives an equation in `1/t`
whose leading coefficient does not vanish at `1/t = 0`, so `f` is integral at infinity
(`IntInf`, the notion `normBasis_spec` speaks of).
-/

open Polynomial HahnSeries Curves Differential IntermediateField

namespace VerifiedRisch.R2

set_option linter.unusedSectionVars false

variable {C L : Type*} [Field C] [Field L] [Algebra C L]
variable {K' : Type*} [Field K'] [Algebra C K'] [IsAlgClosed K'] [CharZero K']

/-- **The resultant equation of `f = W/Q` at infinity.** If `f` has order `≥ 0` along every
branch above infinity, the resultant `P(Z) = Res_Y(F, Q Z − W)` has leading coefficient `Qⁿ`
(`n = deg_Y F`) and coefficients of degree `≤ n deg Q`. -/
theorem resP_inf (S : CurveData C L) (f : C⟮S.x⟯⟮S.y⟯)
    (hf : ∀ β : IBr S K', 0 ≤ (β.emb f).order) (W : C[X][X]) (Q : C[X]) (hQ : Q ≠ 0)
    (hWQ : (f : L) * aeval S.x Q = S.evXY W) :
    (S.resP W Q).coeff S.F.natDegree = Q ^ S.F.natDegree ∧
      (∀ j, S.F.natDegree < j → (S.resP W Q).coeff j = 0) ∧
      ∀ j, ((S.resP W Q).coeff j).natDegree ≤ S.F.natDegree * Q.natDegree := by
  classical
  obtain ⟨N, hN, l, hlen, hl⟩ := S.hasBranchesInf (K := K')
  have hN' := Nat.pos_of_ne_zero hN
  have hg := infSub_injective (C := C) (K := K') N hN'
  set g := infSub (C := C) (K := K') N
  set v : LaurentSeries K' → LaurentSeries K' := fun r ↦
    if hr : r ∈ l then S.embG g hg r (S.root_of_mem hl hr) f else 0
  have hv : ∀ r ∈ l, 0 ≤ (v r).order := fun r hr ↦ by
    simp only [v, hr, dite_true]; exact hf ⟨N, hN, r, S.root_of_mem hl hr⟩
  have hmap : (S.resP W Q).map g =
      Polynomial.C (g Q) ^ S.F.natDegree * (l.map fun r ↦ X - Polynomial.C (v r)).prod := by
    rw [S.resP_map g l hl W Q, ← hlen, show Polynomial.C (g Q) ^ l.length =
      (l.map fun _ ↦ Polynomial.C (g Q)).prod by rw [List.map_const', List.prod_replicate],
      ← List.prod_map_mul]
    congr 1
    refine List.map_congr_left fun r hr ↦ ?_
    rw [S.eval_W_branch g hg r (S.root_of_mem hl hr) f W Q hWQ]
    simp only [v, hr, dite_true, map_mul]
    ring
  set Pr := (l.map fun r ↦ X - Polynomial.C (v r)).prod
  obtain ⟨hmon, hdeg⟩ : Pr.Monic ∧ Pr.natDegree = S.F.natDegree := by
    have h := list_prod_X_sub_C (l.map v)
    rw [List.map_map, List.length_map, hlen] at h
    exact h
  have hco : ∀ j, g ((S.resP W Q).coeff j) = g Q ^ S.F.natDegree * Pr.coeff j := by
    intro j
    rw [← coeff_map, hmap, ← Polynomial.C_pow, coeff_C_mul]
  refine ⟨?_, fun j hj ↦ ?_, fun j ↦ ?_⟩
  · apply hg
    rw [hco, map_pow, ← hdeg, hmon.coeff_natDegree, mul_one]
  · apply hg
    rw [hco, coeff_eq_zero_of_natDegree_lt (by omega), mul_zero, map_zero]
  · rcases eq_or_ne ((S.resP W Q).coeff j) 0 with h0 | h0
    · rw [h0, natDegree_zero]; exact Nat.zero_le _
    have hgQ : g Q ≠ 0 := (map_ne_zero_iff _ hg).2 hQ
    have hc0 : Pr.coeff j ≠ 0 := by
      intro h; apply h0; apply hg; rw [hco, h, mul_zero, map_zero]
    have h1 := hco j
    have hord := congrArg HahnSeries.order h1
    rw [order_mul (pow_ne_zero _ hgQ) hc0, order_pow, order_infSub N hN' _ h0,
      order_infSub N hN' _ hQ] at hord
    have h2 : 0 ≤ (Pr.coeff j).order := order_coeff_prod_nonneg (l.map v)
      (fun s hs ↦ by obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hs; exact hv r hr) j |>.trans_eq
      (by rw [List.map_map]; rfl)
    have h3 : (N : ℤ) * ((S.resP W Q).coeff j).natDegree ≤
        N * (S.F.natDegree * Q.natDegree : ℕ) := by
      push_cast; rw [nsmul_eq_mul] at hord; nlinarith
    exact_mod_cast le_of_mul_le_mul_left h3 (by exact_mod_cast hN')

section Setup

open GPoly Ech

variable {α K : Type*} [Field K] [Differential K] {O : COps α} {M : CField α K O}
variable {L : Type*} [Field L] [Algebra K[X] L] [FaithfulSMul K[X] L] [Algebra K L]
  [IsScalarTower K K[X] L] {θ : L} {k : ℕ} {fs : Row α}
variable (K' : Type*) [Field K'] [Algebra K K'] [IsAlgClosed K'] [CharZero K']

/-- **No pole above infinity ⇒ integral at infinity.** -/
theorem Setup.intInf_of_regInf (S : Setup M θ k fs) (v : K⟮(S.curve fs).x⟯⟮(S.curve fs).y⟯)
    (hv : ∀ β : IBr (S.curve fs) K', 0 ≤ (β.emb v).order) : IntInf K L (v : L) := by
  classical
  obtain ⟨W, Q, hQ, hWQ⟩ := (S.curve fs).exists_repr v
  obtain ⟨hlead, hhigh, hdegs⟩ := resP_inf (S.curve fs) v hv W Q hQ hWQ
  set n := (S.curve fs).F.natDegree
  set D := n * Q.natDegree
  set P := (S.curve fs).resP W Q
  have h0 := (S.curve fs).resP_eval (v : L) W Q hWQ
  have hφ : (aeval (S.curve fs).x).toRingHom = algebraMap K[X] L := RingHom.ext aeval_t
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

end Setup

end VerifiedRisch.R2
