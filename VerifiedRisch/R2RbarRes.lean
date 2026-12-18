import VerifiedRisch.R2RbarMat
import VerifiedRisch.R2InfTop

/-!
# `R̄` is what the code computes (W4, part 8)

`resBar_spec`: for the basis `normBasis` computes and `t′ = w` with `deg w ≤ 1`, the algebra
`R̄ = O_∞ / (1/t) O_∞` has `K`-basis `w̄ᵢ` with multiplication table `resTable` (`IsTable`), a
derivation `δ` (Leibniz, `δ(a x) = a′ x + a δ x`) with matrix `resDeriv`.
-/

open Polynomial Differential

set_option linter.unusedSectionVars false

namespace VerifiedRisch.R2

open GPoly Ech Round2

variable {α K : Type*} [Field K] [Differential K] [CharZero K] {O : COps α} {M : CField α K O}
  {L : Type*} [CommRing L] [IsReduced L] [IsArtinianRing L] [Differential L] [Algebra K[X] L]
  [FaithfulSMul K[X] L] [NzUnit K L] [Algebra K L] [IsScalarTower K K[X] L]
  {θ : L} {k : ℕ} {fs : Row α}
  (F : Type*) [Field F] [Algebra K[X] F] [IsFractionRing K[X] F] [Algebra F L]
  [IsScalarTower K[X] F L] [Algebra.IsSeparable F L]

omit [Differential K] [CharZero K] [Differential L] [Algebra K L]
  [IsScalarTower K K[X] L] [Algebra.IsSeparable F L] in
lemma finiteDimensional_of_hsp
    (hsp : ⊤ ≤ Submodule.span F (Set.range fun i : Fin (k + 1) ↦ θ ^ (i : ℕ))) :
    FiniteDimensional F L := by
  have hfg := Submodule.fg_span (R := F) (Set.finite_range fun i : Fin (k + 1) ↦ θ ^ (i : ℕ))
  rw [top_le_iff.1 hsp] at hfg
  exact Module.finite_def.2 hfg

/-- **`normBasis_spec` gives an `ND`.** -/
lemma exists_ND [FiniteDimensional F L] {o : Ord α} {es : List ℤ}
    (hsp : ⊤ ≤ Submodule.span F (Set.range fun i : Fin (k + 1) ↦ θ ^ (i : ℕ)))
    (hli : LinearIndependent K[X] (fun i : Fin (k + 1) ↦ wv M θ k o i))
    (hnorm : ∀ y : Fin (k + 1) → F, IntInf K L (∑ i, algebraMap F L (y i) * wv M θ k o i) ↔
      ∀ i : Fin (k + 1), y i * tE K F ^ (-es.getD i 0) ∈ infRing K F) :
    ∃ N : ND K F L (k + 1), (∀ i, N.b i = wv M θ k o i) ∧ ∀ i, N.e i = es.getD i 0 := by
  have hliF : LinearIndependent F (fun i : Fin (k + 1) ↦ wv M θ k o i) :=
    hli.localization F (nonZeroDivisors K[X])
  have hrk : Fintype.card (Fin (k + 1)) = Module.finrank F L := by
    refine le_antisymm (by simpa using hliF.fintype_card_le_finrank) ?_
    calc Module.finrank F L = Module.finrank F (⊤ : Submodule F L) := finrank_top F L |>.symm
      _ ≤ Module.finrank F (Submodule.span F (Set.range fun i : Fin (k + 1) ↦ θ ^ (i : ℕ))) :=
          Submodule.finrank_mono hsp
      _ ≤ Fintype.card (Fin (k + 1)) := finrank_range_le_card _
  let b := basisOfLinearIndependentOfCardEqFinrank hliF hrk
  have hb : ∀ i, b i = wv M θ k o i := fun i ↦ by simp [b]
  refine ⟨⟨b, fun i ↦ es.getD i 0, fun y ↦ ?_⟩, hb, fun i ↦ rfl⟩
  simp only [hb]
  exact hnorm y

section Deriv

variable {F} (S : Setup M θ k fs)
  (hsp : ⊤ ≤ Submodule.span F (Set.range fun i : Fin (k + 1) ↦ θ ^ (i : ℕ)))

local notation "tp" => GPoly.toPoly M

lemma tp_wOverT_q : tp [O.zero, O.one] = (X : K[X]) := by
  simp [GPoly.toPoly_cons, GPoly.toPoly_nil, M.sem_zero, M.sem_one]

include S hsp in
/-- **`resDeriv` is the matrix of `δ` on `R̄`.** -/
theorem resDeriv_sem [FiniteDimensional F L]
    (hinv : invOk O (k + 1) fs ([O.one], fYRow O (k + 1) fs) = true) (wc : GPoly α)
    (hD : ∀ p : K[X], (algebraMap K[X] L p)′ = algebraMap K[X] L (implicitDeriv (tp wc) p))
    (hw : (tp wc).natDegree ≤ 1) :
    ∃ o es, normBasis O (k + 1) fs = some (o, es) ∧ ∃ N : ND K F L (k + 1),
      (∀ i, N.b i = wv M θ k o i) ∧ (∀ i, N.e i = es.getD i 0) ∧
      ∀ i j : Fin (k + 1),
        M.sem (((resDeriv O (k + 1) fs wc o es).getD i []).getD j O.zero) =
          N.rbarBasis.repr (rbarDeriv F (tp wc) hD hw (N.rbarBasis i)) j := by
  obtain ⟨o, es, hN, hd, hlen, ⟨hl, hs⟩, hint, hli, hnorm⟩ := normBasis_spec F S hsp
  obtain ⟨N, hb, he⟩ := exists_ND (F := F) hsp hli hnorm
  refine ⟨o, es, hN, N, hb, he, fun i j ↦ ?_⟩
  obtain ⟨hE, hEq⟩ := derivMat_spec M θ k wc fs S.hfs S.hθ hD hinv hl hs hd
    (det_ne_zero_of_li M hl hs hd hli)
  set EM := derivMat O (k + 1) fs wc o with hEM
  set E := tp EM.1 with hEdef
  set Mx : Fin (k + 1) → Fin (k + 1) → K[X] := fun i j ↦ rsem M (EM.2.getD i []) j with hMx
  have hEq' : ∀ i : Fin (k + 1), algebraMap K[X] L E * (N.b i)′ =
      ∑ j, algebraMap K[X] L (Mx i j) * N.b j := fun i ↦ by
    have := hEq i i.2
    rw [Finset.sum_range] at this
    simpa only [hb] using this
  have hrep := N.rbarDeriv_basis_repr (tp wc) hD hw E hE Mx hEq' i j
  rw [hrep]
  set aF := algebraMap K[X] F with haF
  have htF : tE K F ≠ 0 := tE_ne_zero
  have hWm : aF (tp wc) / tE K F ∈ infRing K F := by
    have := (poly_mul_mem_infRing_iff (E := F) (tp wc) 1).2 (Or.inr (by exact_mod_cast hw))
    rwa [zpow_neg_one, ← div_eq_mul_inv] at this
  have hWv : M.sem (wOverT O wc) = infVal K (aF (tp wc) / tE K F) := by
    have hq : tp [O.zero, O.one] ≠ 0 := by rw [tp_wOverT_q]; exact X_ne_zero
    have := sem_valInf_div (E := F) M wc [O.zero, O.one] 0 hq (by
      rw [tp_wOverT_q, zpow_zero, mul_one]; exact hWm)
    rw [tp_wOverT_q, zpow_zero, mul_one] at this
    exact this
  have hentry : ((resDeriv O (k + 1) fs wc o es).getD i []).getD j O.zero =
      if (i : ℕ) = j then O.add (valInf O (mat EM.2 i j) EM.1 (es.getD i 0 - es.getD j 0))
        (O.mul (intC O (es.getD i 0)) (wOverT O wc))
      else valInf O (mat EM.2 i j) EM.1 (es.getD i 0 - es.getD j 0) := by
    simp only [resDeriv]
    rw [getD_map_range _ _ _ i.2, getD_map_range _ _ _ j.2]
  have hBm : ((N.e i : ℤ) : F) * (aF (tp wc) / tE K F) ∈ infRing K F :=
    mul_mem (intCast_mem _ _) hWm
  have hDm := N.Dm_mem (tp wc) hD hw E hE Mx hEq' i j
  have hDmeq : N.Dm (tp wc) E Mx i j = aF (Mx i j) * tE K F ^ (N.e i - N.e j) / aF E +
      if j = i then ((N.e i : ℤ) : F) * (aF (tp wc) / tE K F) else 0 := rfl
  have hI : (if j = i then ((N.e i : ℤ) : F) * (aF (tp wc) / tE K F) else 0) ∈ infRing K F := by
    split_ifs
    exacts [hBm, zero_mem _]
  have hAm : aF (Mx i j) * tE K F ^ (N.e i - N.e j) / aF E ∈ infRing K F := by
    have := sub_mem hDm hI
    rwa [hDmeq, add_sub_cancel_right] at this
  have hA : M.sem (valInf O (mat EM.2 i j) EM.1 (es.getD i 0 - es.getD j 0)) =
      infVal K (aF (Mx i j) * tE K F ^ (N.e i - N.e j) / aF E) := by
    rw [he i, he j] at hAm ⊢
    exact sem_valInf_div (E := F) M (mat EM.2 i j) EM.1 _ hE hAm
  rw [hentry, hDmeq]
  have hZ : ∀ z : ℤ, infVal K ((z : ℤ) : F) = (z : K) := fun z ↦ by
    have := infVal_algebraMap_C (K := K) (E := F) (z : K)
    simpa using this
  by_cases h : j = i
  · subst h
    simp only [↓reduceIte, M.sem_add, M.sem_mul, sem_intC, hA, hWv]
    rw [infVal_add hAm hBm, infVal_mul (intCast_mem _ _) hWm, hZ, he j]
  · have hij : ¬ (i : ℕ) = j := fun e ↦ h (Fin.ext e.symm)
    simp only [hij, ↓reduceIte, hA, h, add_zero]

end Deriv

end VerifiedRisch.R2
