import VerifiedRisch.SeidInf3
import VerifiedRisch.R2InfDeg
import VerifiedRisch.R2NormFinal
import VerifiedRisch.R2DerivMat
import VerifiedRisch.WDeg

/-!
# Seidenberg's bound on the derivation matrix (milestone 2, step 7)

`mat_deg_bound`: let `wᵢ` be a basis normal at infinity with exponents `eᵢ`
(`Σ yᵢ wᵢ` is integral at infinity iff every `yᵢ t^(-eᵢ)` has no pole there), and
`E wᵢ′ = Σⱼ Mᵢⱼ wⱼ`. For `t′ = w` with `deg w ≤ 1`, every `Mᵢⱼ` is `0` or has
`deg Mᵢⱼ ≤ deg E + eⱼ − eᵢ`. Proof: `tᵉⁱ wᵢ` is integral at infinity, so is its derivative
(`intInf_deriv`), and its coordinates are `tᵉⁱ Mᵢⱼ / E` plus `eᵢ tᵉⁱ w / t` on the diagonal.
`derivMat_degBound` is the bound `hM` of `infPrde_complete` for `normBasis` and `derivMat`.
-/

open Polynomial Differential

set_option linter.unusedSectionVars false

namespace VerifiedRisch.R2

variable {L : Type*} [Field L] [Differential L]

lemma logDeriv_zpow' {a : L} (ha : a ≠ 0) (e : ℤ) : logDeriv (a ^ e) = e * logDeriv a := by
  obtain ⟨n, rfl | rfl⟩ := e.eq_nat_or_neg
  · rw [zpow_natCast, logDeriv_pow]; push_cast; ring
  · rw [zpow_neg, zpow_natCast, inv_eq_one_div, logDeriv_div _ _ one_ne_zero (pow_ne_zero _ ha),
      logDeriv_one, logDeriv_pow]
    push_cast; ring

lemma deriv_zpow {a : L} (ha : a ≠ 0) (e : ℤ) : (a ^ e)′ = e * a ^ e * (a′ / a) := by
  have h := logDeriv_zpow' ha e
  rw [logDeriv, logDeriv, div_eq_iff (zpow_ne_zero _ ha)] at h
  rw [h]; ring

variable {K : Type*} [Field K] [Differential K] [CharZero K] [Algebra K[X] L]
  [FaithfulSMul K[X] L]
variable (F : Type*) [Field F] [Algebra K[X] F] [Algebra F L] [IsScalarTower K[X] F L]
  [FaithfulSMul K[X] F] [IsFractionRing K[X] F] [FiniteDimensional F L] [Algebra.IsSeparable F L]

/-- **Seidenberg's bound on the derivation matrix.** -/
theorem mat_deg_bound (w : K[X])
    (hD : ∀ p : K[X], (algebraMap K[X] L p)′ = algebraMap K[X] L (implicitDeriv w p))
    (hw : w.natDegree ≤ 1) {n : ℕ} (wv : Fin n → L) (es : Fin n → ℤ)
    (hnorm : ∀ y : Fin n → F, IntInf K L (∑ i, algebraMap F L (y i) * wv i) ↔
      ∀ i, y i * tE K F ^ (-es i) ∈ infRing K F)
    (E : K[X]) (hE : E ≠ 0) (Mx : Fin n → Fin n → K[X])
    (hEq : ∀ i, algebraMap K[X] L E * (wv i)′ = ∑ j, algebraMap K[X] L (Mx i j) * wv j)
    (i j : Fin n) : Mx i j = 0 ∨ ((Mx i j).natDegree : ℤ) ≤ E.natDegree + es j - es i := by
  classical
  set tF := tE K F
  have htF : tF ≠ 0 := tE_ne_zero
  have htL : tE K L ≠ 0 := tE_ne_zero
  set aF := algebraMap K[X] F
  have hEF : aF E ≠ 0 := (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective _ _)).2 hE
  have hEL : algebraMap K[X] L E ≠ 0 :=
    (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective _ _)).2 hE
  have hmap : ∀ p, algebraMap F L (aF p) = algebraMap K[X] L p := fun p ↦
    (IsScalarTower.algebraMap_apply K[X] F L p).symm
  set e := es i
  have hx : IntInf K L (algebraMap F L (tF ^ e) * wv i) := by
    have := (hnorm (Pi.single i (tF ^ e))).2 fun j ↦ by
      by_cases hj : j = i
      · subst hj
        rw [Pi.single_eq_same, ← zpow_add₀ htF, add_neg_cancel, zpow_zero]
        exact one_mem _
      · rw [Pi.single_eq_of_ne hj, zero_mul]; exact zero_mem _
    rwa [Finset.sum_eq_single i (fun j _ hj ↦ by rw [Pi.single_eq_of_ne hj, map_zero, zero_mul])
      (by simp), Pi.single_eq_same] at this
  have hx' := intInf_deriv F w hD hw _ hx
  set c : Fin n → F := fun j ↦ aF (Mx i j) * tF ^ e / aF E +
    (Pi.single i ((e : F) * tF ^ e * (aF w / tF)) : Fin n → F) j
  have htd : (tE K L)′ = algebraMap K[X] L w := by rw [tE, hD, implicitDeriv_X]
  have hwv : (wv i)′ = (algebraMap K[X] L E)⁻¹ * ∑ j, algebraMap K[X] L (Mx i j) * wv j := by
    rw [← hEq, inv_mul_cancel_left₀ hEL]
  have hcx : (algebraMap F L (tF ^ e) * wv i)′ = ∑ j, algebraMap F L (c j) * wv j := by
    have hsplit : ∑ j, algebraMap F L (c j) * wv j =
        ∑ j, algebraMap F L (aF (Mx i j) * tF ^ e / aF E) * wv j +
          algebraMap F L ((e : F) * tF ^ e * (aF w / tF)) * wv i := by
      simp only [c, map_add, add_mul, Finset.sum_add_distrib]
      congr 1
      rw [Finset.sum_eq_single i (fun j _ hj ↦ by rw [Pi.single_eq_of_ne hj, map_zero, zero_mul])
        (by simp), Pi.single_eq_same]
    rw [hsplit]
    simp only [map_mul, map_div₀, map_zpow₀, tF, tE_tower, hmap, map_intCast]
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, deriv_zpow htL, htd, hwv, Finset.mul_sum,
      Finset.mul_sum]
    congr 1
    · exact Finset.sum_congr rfl fun j _ ↦ by ring
    · ring
  have hc := (hnorm c).1 (hcx ▸ hx') j
  have hwt : aF w * tF ^ (-(1 : ℤ)) ∈ infRing K F :=
    (poly_mul_mem_infRing_iff w 1).2 (Or.inr (by exact_mod_cast hw))
  have hmain : aF (Mx i j) * tF ^ (e - es j) / aF E ∈ infRing K F := by
    by_cases hj : j = i
    · subst hj
      have h : c j * tF ^ (-es j) - (e : F) * (aF w * tF ^ (-(1 : ℤ))) =
          aF (Mx j j) * tF ^ (e - es j) / aF E := by
        simp only [c, Pi.single_eq_same, e, sub_self, zpow_zero, zpow_neg, zpow_one]
        have hte : tF ^ es j ≠ 0 := zpow_ne_zero _ htF
        field_simp
        ring
      rw [← h]; exact sub_mem hc (mul_mem (intCast_mem _ _) hwt)
    · have h : c j * tF ^ (-es j) = aF (Mx i j) * tF ^ (e - es j) / aF E := by
        simp only [c, Pi.single_eq_of_ne hj, add_zero]
        rw [sub_eq_add_neg, zpow_add₀ htF]; ring
      rw [← h]; exact hc
  have hE' := (poly_mul_mem_infRing_iff (E := F) E E.natDegree).2 (Or.inr le_rfl)
  have hm := mul_mem hmain hE'
  have heq : aF (Mx i j) * tF ^ (e - es j) / aF E * (aF E * tF ^ (-(E.natDegree : ℤ))) =
      aF (Mx i j) * tF ^ (-((E.natDegree : ℤ) + es j - es i)) := by
    rw [div_mul_eq_mul_div, mul_div_assoc, mul_div_cancel_left₀ _ hEF, mul_assoc,
      ← zpow_add₀ htF]
    congr 2; ring
  rw [heq] at hm
  exact (poly_mul_mem_infRing_iff (E := F) _ _).1 hm

section Glue

open GPoly Ech Round2

variable {α : Type*} {O : COps α} {M : CField α K O} {θ : L} {k : ℕ} {fs : Row α}

/-- **Seidenberg's bound for the computed basis and derivation matrix** (`hM` of
`infPrde_complete`). -/
theorem derivMat_degBound (S : Setup M θ k fs)
    (hsp : ⊤ ≤ Submodule.span F (Set.range fun i : Fin (k + 1) ↦ θ ^ (i : ℕ)))
    (hinv : invOk O (k + 1) fs ([O.one], fYRow O (k + 1) fs) = true) (w : GPoly α)
    (hD : ∀ p : K[X], (algebraMap K[X] L p)′ = algebraMap K[X] L (implicitDeriv (toPoly M w) p))
    (hw : (toPoly M w).natDegree ≤ 1) :
    ∃ o es, normBasis O (k + 1) fs = some (o, es) ∧ ∀ i < k + 1, ∀ j < k + 1,
      DegLe (toPoly M (mat (derivMat O (k + 1) fs w o).2 i j))
        ((toPoly M (derivMat O (k + 1) fs w o).1).natDegree + es.getD j 0 - es.getD i 0) := by
  obtain ⟨o, es, hN, hd, -, ⟨hl, hs⟩, -, hli, hnorm⟩ := normBasis_spec F S hsp
  obtain ⟨hE, hEq⟩ := derivMat_spec M θ k w fs S.hfs S.hθ hD hinv hl hs hd
    (det_ne_zero_of_li M hl hs hd hli)
  refine ⟨o, es, hN, fun i hi j hj ↦ ?_⟩
  have h := mat_deg_bound F (toPoly M w) hD hw (fun i : Fin (k + 1) ↦ wv M θ k o i)
    (fun i ↦ es.getD i 0) hnorm _ hE
    (fun i j ↦ rsem M ((derivMat O (k + 1) fs w o).2.getD i []) j)
    (fun i ↦ by rw [hEq i i.2, Finset.sum_range]) ⟨i, hi⟩ ⟨j, hj⟩
  intro l hl'
  show (rsem M ((derivMat O (k + 1) fs w o).2.getD i []) j).coeff l = 0
  rcases h with h0 | hdeg
  · exact (congrArg (fun p ↦ p.coeff l) h0).trans (coeff_zero l)
  · exact coeff_eq_zero_of_natDegree_lt (by simp only at hdeg; omega)

end Glue

end VerifiedRisch.R2
