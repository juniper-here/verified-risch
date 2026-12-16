import VerifiedRisch.R2AnsCols
import VerifiedRisch.RdeSpec

/-!
# Step 7 proofs: every solution lies in the ansatz span

`ans_exists`: over the constants, a solution `y` of `y′ + (fa/fq) y = Σ κₘ gₘ` (constant `κₘ`)
is a constant combination of the ansatz basis `ansHs`, with the bounds `ansBounds` and the
denominator `ansQ` that `prdeAns` computes. The finite places come from `ans_integral`, the place at
infinity from `ans_intInf` and `lowerBd_comb`, and the span from `ans_span`.
-/

open Polynomial Differential IntermediateField HahnSeries Curves

namespace VerifiedRisch.R2

set_option linter.unusedSectionVars false

open GPoly Ech

variable {α K : Type*} [Field K] [CharZero K] [Differential K] {P : RischOps α}
variable {L : Type*} [Field L] [Algebra K[X] L] [FaithfulSMul K[X] L] [Algebra K L]
  [IsScalarTower K K[X] L] [CharZero L] [Differential L] [DifferentialAlgebra K L]
  {θ : L} {k : ℕ} {fs : Row α}
variable (F : Type*) [Field F] [Algebra K[X] F] [IsFractionRing K[X] F] [Algebra F L]
  [IsScalarTower K[X] F L]

lemma getD_const {l : List L} (h : ∀ x ∈ l, x′ = 0) (j : ℕ) : (l.getD j 0)′ = 0 := by
  rcases lt_or_ge j l.length with hj | hj
  · rw [List.getD_eq_getElem _ _ hj]; exact h _ (List.getElem_mem hj)
  · rw [List.getD_eq_default _ _ hj, map_zero]

/-- Constant values of `L` are values of `K`, entry by entry. -/
lemma exists_kappa (hK : ∀ y : L, y′ = 0 → ∃ c : K, y = algebraMap K L c) (l : List L)
    (h : ∀ x ∈ l, x′ = 0) : ∃ κ : ℕ → K, ∀ j, l.getD j 0 = algebraMap K L (κ j) :=
  ⟨fun j ↦ (hK _ (getD_const h j)).choose, fun j ↦ (hK _ (getD_const h j)).choose_spec⟩

lemma intInf_basis (o : Ord α) (M : CField α K P.O) (es : List ℤ)
    (hnorm : ∀ y : Fin (k + 1) → F, IntInf K L (∑ i, algebraMap F L (y i) * wv M θ k o i) ↔
      ∀ i : Fin (k + 1), y i * tE K F ^ (-es.getD i 0) ∈ infRing K F) (i : ℕ) (hi : i < k + 1) :
    IntInf K L (tE K L ^ es.getD i 0 * wv M θ k o i) := by
  classical
  have h := (hnorm (Pi.single ⟨i, hi⟩ (tE K F ^ es.getD i 0))).2 fun j ↦ by
    by_cases hj : j = ⟨i, hi⟩
    · subst hj
      rw [Pi.single_eq_same, ← zpow_add₀ (tE_ne_zero (K := K) (E := F)), add_neg_cancel,
        zpow_zero]
      exact one_mem _
    · rw [Pi.single_eq_of_ne hj, zero_mul]; exact zero_mem _
  rwa [Finset.sum_eq_single ⟨i, hi⟩ (fun j _ hj ↦ by rw [Pi.single_eq_of_ne hj, map_zero,
    zero_mul]) (by simp), Pi.single_eq_same, map_zpow₀, tE_tower] at h



/-- **Every solution is in the span of the ansatz** (the analytic half of `prdeAns_spec`). -/
theorem ans_exists (R : RischField K P) (S : Setup R.M θ k fs) (hC : ∀ c : K, c′ = 0)
    (hD : ∀ p : K[X], (algebraMap K[X] L p)′ = algebraMap K[X] L (derivative p))
    (hsp : ⊤ ≤ Submodule.span F (Set.range fun i : Fin (k + 1) ↦ θ ^ (i : ℕ)))
    (o : Ord α) (hl : o.2.length = k + 1) (hs : ∀ r ∈ o.2, rsem R.M r ∈ supp (k + 1))
    (hd : toPoly R.M o.1 ≠ 0) (hdet : (matOf R.M (k + 1) o.2).det ≠ 0)
    (hint : ∀ x, x ∈ ordOf R.M θ k o ↔ IsIntegral K[X] x) (es : List ℤ)
    (hnorm : ∀ y : Fin (k + 1) → F, IntInf K L (∑ i, algebraMap F L (y i) * wv R.M θ k o i) ↔
      ∀ i : Fin (k + 1), y i * tE K F ^ (-es.getD i 0) ∈ infRing K F)
    (fr : GPoly α × GPoly α) (gs : List (El α)) (hgs : ∀ g ∈ gs, ElOk R.M k g)
    (y : L) (κ : ℕ → K)
    (hy : y′ + algebraMap K[X] L (toPoly R.M (normFrac P.O fr).1) /
        algebraMap K[X] L (toPoly R.M (normFrac P.O fr).2) * y =
      ∑ m ∈ Finset.range gs.length, algebraMap K L (κ m) * esem R.M θ k (gs.getD m ([], []))) :
    let B := ansBounds (k + 1) P o es fr gs
    let Qc := ansQ P.O (k + 1) o fr gs B.2
    ∃ c : ℕ → ℕ → K, y = combo (ansDs (k + 1) (fun i ↦ (B.1 + degZ P.O Qc + es.getD i 0 + 1).toNat)
      (fun i j ↦ algebraMap K L (c i j))) ((ansHs P.O (k + 1) o es Qc B.1).map (esem R.M θ k)) := by
  intro B Qc
  classical
  set M := R.M
  set r := normFrac P.O fr
  obtain ⟨-, hmon, -⟩ := normFrac_spec M fr
  have hx : (algebraMap K[X] L X)′ = 1 := by rw [hD, derivative_X, map_one]
  have hmem := S.mem_ff fs F hsp
  -- the denominators
  have hgW : ∀ g ∈ gs, toPoly M (toW P.O (k + 1) o g).1 ≠ 0 := fun g hg ↦
    (toW_spec' M (θ := θ) hl hs hd hdet g (hgs g hg)).1
  obtain ⟨hH, hdvH, s, t, hst, hg0, hQ⟩ := ansQ_spec M o fr gs B.2 hgW
  set H := (gs.map (toW P.O (k + 1) o)).foldl (fun h q ↦ lcmP P.O h q.1) [P.O.one]
  set g := toPoly M (GPoly.gcd P.O H (GPoly.derivX P.O H))
  set Q := toPoly M Qc
  have hQ0 : Q ≠ 0 := by
    rw [show Q = _ from hQ]; exact mul_ne_zero hg0 (pow_ne_zero _ hmon.ne_zero)
  -- the right side
  set Gv : L := ∑ m ∈ Finset.range gs.length,
    algebraMap K L (κ m) * esem M θ k (gs.getD m ([], []))
  have hmemg : ∀ m < gs.length, gs.getD m ([], []) ∈ gs := fun m hm ↦ by
    rw [List.getD_eq_getElem _ _ hm]; exact List.getElem_mem hm
  have hwvI : ∀ i < k + 1, IsIntegral K[X] (wv M θ k o i) := fun i hi ↦
    (hint _).1 (Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩)
  have hGH : IsIntegral K[X] (Gv * algebraMap K[X] L (toPoly M H)) := by
    rw [Finset.sum_mul]
    refine IsIntegral.sum _ fun m hm ↦ ?_
    have hm' := Finset.mem_range.1 hm
    obtain ⟨u, hu⟩ := hdvH _ (hmemg m hm')
    obtain ⟨-, hv⟩ := toW_spec' M (θ := θ) hl hs hd hdet _ (hgs _ (hmemg m hm'))
    rw [mul_assoc, hu, map_mul, ← mul_assoc (esem _ _ _ _), hv]
    have h1 : IsIntegral K[X] (algebraMap K L (κ m)) := by
      rw [← alg_C_eq]; exact isIntegral_algebraMap
    have h2 : IsIntegral K[X] (∑ i ∈ Finset.range (k + 1),
        algebraMap K[X] L (rsem M (toW P.O (k + 1) o (gs.getD m ([], []))).2 i) *
          wv M θ k o i) :=
      IsIntegral.sum _ fun i hi ↦ isIntegral_algebraMap.mul (hwvI i (Finset.mem_range.1 hi))
    exact h1.mul (h2.mul isIntegral_algebraMap)
  set Z : K⟮(S.curve fs).x⟯⟮(S.curve fs).y⟯ := ⟨y, hmem y⟩
  set G : K⟮(S.curve fs).x⟯⟮(S.curve fs).y⟯ := ⟨Gv, hmem Gv⟩
  -- `Q Z` is integral
  have hQZ : IsIntegral K[X] (y * algebraMap K[X] L Q) := by
    rw [show Q = _ from hQ]
    exact S.ans_integral fs (AlgebraicClosure K) hC hx Z G _ _ hmon.ne_zero hy _ hH hGH _ s t hg0
      hst B.2 fun e he q _ h ↦ le_ansBi R hC fr e he q h
  -- above infinity
  set wg := (gs.map (toW P.O (k + 1) o)).foldl (fun m q ↦ max m (wdegEl P.O (k + 1) es q)) 0
  have hwg0 : 0 ≤ wg := (le_foldl_max _ _ 0).1
  have hGb : ∀ β : IBr (S.curve fs) (AlgebraicClosure K),
      LowerBd (β.emb G) (-((β.N * wg.toNat : ℕ) : ℤ)) :=
    fun β ↦ by
      have := S.lowerBd_comb fs (AlgebraicClosure K) β o es (intInf_basis F o M es hnorm) hl hs hd
        hdet gs hgs κ G rfl
      convert this using 2
      push_cast; rw [Int.toNat_of_nonneg hwg0]
  set cN := ratRootBound P [coefM1 P.O r.1 r.2, P.O.one]
  have hB : B.1 = max (wg + 1) (cN : ℤ) := rfl
  have hB1 : wg.toNat + 1 ≤ B.1.toNat := by omega
  have hB2 : cN ≤ B.1.toNat := by omega
  have hII := S.ans_intInf fs (AlgebraicClosure K) hC hx Z G _ _ hmon hy wg.toNat hGb cN
    (fun q _ hlt he ↦ le_ansC R r.1 r.2 hmon hlt q he) B.1.toNat hB1 hB2 Q
  obtain ⟨c, hcu⟩ := ans_span F o es hint hnorm _ hQZ _ hII
  have hDeq : (((B.1.toNat + Q.natDegree : ℕ) : ℤ)) = B.1 + degZ P.O Qc := by
    rw [show degZ P.O Qc = (Q.natDegree : ℤ) from degZ_of_ne M Qc hQ0]; push_cast; omega
  rw [hDeq] at hcu
  have hQL : algebraMap K[X] L Q ≠ 0 :=
    (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective K[X] L)).2 hQ0
  refine ⟨fun i j ↦ if h : i < k + 1 then c ⟨i, h⟩ j else 0, ?_⟩
  apply mul_right_cancel₀ hQL
  rw [hcu, combo_ansHs, Finset.sum_mul, Finset.sum_range]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [i.2, ↓reduceDIte, Fin.eta]
  rw [mul_assoc, esem_ansH M o hl Qc hQ0 hd i j i.2, map_mul, alg_C_eq, mul_assoc]

end VerifiedRisch.R2
