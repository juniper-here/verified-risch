import VerifiedRisch.R2AnsHs
import VerifiedRisch.R2AnsOrd
import VerifiedRisch.R2AnsSpan
import VerifiedRisch.R2ToW

/-!
# Step 7 proofs: the ansatz bounds, in the terms of `Setup`

* `Setup.mem_ff`: with `θ`'s powers spanning `L` over `K(x)`, `L = K(x)(θ)`;
* `Setup.ans_integral`: `Q Z` is integral (`ans_fin` along every finite branch);
* `Setup.ans_intInf`: `Q Z t^(−(B + deg Q))` is integral at infinity (`ans_inf` above infinity);
* `Setup.lowerBd_comb`: the order above infinity of `G = Σ κₘ gₘ`, from `toW`'s coordinates.
-/

open Polynomial HahnSeries Curves Differential IntermediateField

namespace VerifiedRisch.R2

set_option linter.unusedSectionVars false

open GPoly Ech

variable {α K : Type*} [Field K] [CharZero K] [Differential K] {O : COps α} {M : CField α K O}
variable {L : Type*} [Field L] [Algebra K[X] L] [FaithfulSMul K[X] L] [Algebra K L]
  [IsScalarTower K K[X] L] [CharZero L] [Differential L] [DifferentialAlgebra K L]
  {θ : L} {k : ℕ} (fs : Row α)

/-- With `θ`'s powers spanning `L` over `K(x)`, every element of `L` is in `K(x)(θ)`. -/
lemma Setup.mem_ff (S : Setup M θ k fs) (F : Type*) [Field F] [Algebra K[X] F]
    [IsFractionRing K[X] F] [Algebra F L] [IsScalarTower K[X] F L]
    (hsp : ⊤ ≤ Submodule.span F (Set.range fun i : Fin (k + 1) ↦ θ ^ (i : ℕ))) (y : L) :
    y ∈ K⟮(S.curve fs).x⟯⟮(S.curve fs).y⟯ := by
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun F).1 (hsp Submodule.mem_top (x := y))
  rw [← hc]
  refine sum_mem fun i _ ↦ ?_
  obtain ⟨p, q, hq, hpq⟩ := IsFractionRing.div_surjective (A := K[X]) (c i)
  rw [← hpq, Algebra.smul_def, map_div₀, ← IsScalarTower.algebraMap_apply,
    ← IsScalarTower.algebraMap_apply]
  exact mul_mem (div_mem (S.alg_mem fs p) (S.alg_mem fs q))
    (pow_mem (S.theta_mem fs) _)

variable (K' : Type*) [Field K'] [Algebra K K'] [IsAlgClosed K'] [CharZero K']

lemma Setup.pE_div_coe (S : Setup M θ k fs) (p q : K[X]) :
    ((pE (S.curve fs) p / pE (S.curve fs) q : K⟮(S.curve fs).x⟯⟮(S.curve fs).y⟯) : L) =
      algebraMap K[X] L p / algebraMap K[X] L q := by
  rw [S.pE_eq, S.pE_eq]; rfl

/-- **`Q Z` is integral** (the finite branches): `Q = g fqᴮⁱ` with `g` a nonzero combination of
`H` and `H′`, `G H` integral and `Bi` bounding the residues at the poles of `f = fa/fq`. -/
theorem Setup.ans_integral (S : Setup M θ k fs) (hC : ∀ c : K, c′ = 0)
    (hx : (algebraMap K[X] L X)′ = 1) (Z G : K⟮(S.curve fs).x⟯⟮(S.curve fs).y⟯) (fa fq : K[X])
    (hfq : fq ≠ 0)
    (hE : (Z : L)′ + algebraMap K[X] L fa / algebraMap K[X] L fq * Z = G)
    (H : K[X]) (hH : H ≠ 0) (hGH : IsIntegral K[X] ((G : L) * algebraMap K[X] L H))
    (g s t : K[X]) (hg0 : g ≠ 0) (hg : g = s * H + t * derivative H) (Bi : ℕ)
    (hBi : ∀ e : K', (fq.map (algebraMap K K')).eval e = 0 → ∀ q : ℚ, 0 < q →
      (fa.map (algebraMap K K')).eval e = q * (fq.map (algebraMap K K')).derivative.eval e →
        q ≤ Bi) :
    IsIntegral K[X] ((Z : L) * algebraMap K[X] L (g * fq ^ Bi)) := by
  classical
  have hm : (Z : L) * algebraMap K[X] L (g * fq ^ Bi) ∈ K⟮(S.curve fs).x⟯⟮(S.curve fs).y⟯ :=
    mul_mem Z.2 (S.alg_mem fs _)
  have hmG : (G : L) * algebraMap K[X] L H ∈ K⟮(S.curve fs).x⟯⟮(S.curve fs).y⟯ :=
    mul_mem G.2 (S.alg_mem fs _)
  have hGr := (S.isIntegral_iff_regAll fs K' ⟨_, hmG⟩).1 hGH
  refine (S.isIntegral_iff_regAll fs K' ⟨_, hm⟩).2 fun β ↦ ?_
  have hE' : (Z : L)′ + ((pE (S.curve fs) fa / pE (S.curve fs) fq :
      K⟮(S.curve fs).x⟯⟮(S.curve fs).y⟯) : L) * Z = G := by rw [S.pE_div_coe]; exact hE
  have hGH' : LowerBd (β.emb (G * pE (S.curve fs) H)) 0 := by
    have := hGr β
    rw [Br.ord, show (⟨(G : L) * algebraMap K[X] L H, hmG⟩ : K⟮(S.curve fs).x⟯⟮(S.curve fs).y⟯) =
      G * pE (S.curve fs) H from Subtype.ext (by rw [MulMemClass.coe_mul, S.pE_eq])] at this
    exact lowerBd_of_order_nonneg this
  have h := ans_fin (S.curve fs) hC hx β Z G fa fq hfq hE' H hH hGH' g s t hg0 hg Bi
    (fun q hq he h ↦ hBi β.a he q hq h)
  have := nonneg_of_lowerBd h
  rw [Br.ord]
  rw [show (⟨(Z : L) * algebraMap K[X] L (g * fq ^ Bi), hm⟩ : K⟮(S.curve fs).x⟯⟮(S.curve fs).y⟯) =
      Z * pE (S.curve fs) (g * fq ^ Bi) from Subtype.ext (by rw [MulMemClass.coe_mul, S.pE_eq])]
  exact this


/-- **`Q Z t^(−(B + deg Q))` is integral at infinity**, from `ans_inf` along every branch above
infinity. -/
theorem Setup.ans_intInf (S : Setup M θ k fs) (hC : ∀ c : K, c′ = 0)
    (hx : (algebraMap K[X] L X)′ = 1) (Z G : K⟮(S.curve fs).x⟯⟮(S.curve fs).y⟯) (fa fq : K[X])
    (hfq : fq.Monic) (hE : (Z : L)′ + algebraMap K[X] L fa / algebraMap K[X] L fq * Z = G)
    (W : ℕ) (hG : ∀ β : IBr (S.curve fs) K', LowerBd (β.emb G) (-((β.N * W : ℕ) : ℤ)))
    (c : ℕ) (hc : ∀ q : ℚ, 0 < q → fa.natDegree < fq.natDegree →
      fa.coeff (fq.natDegree - 1) = -(q : K) → q ≤ c)
    (B : ℕ) (hB1 : W + 1 ≤ B) (hB2 : c ≤ B) (Q : K[X]) :
    IntInf K L ((Z : L) * algebraMap K[X] L Q * tE K L ^ (-((B + Q.natDegree : ℕ) : ℤ))) := by
  have hE' : (Z : L)′ + ((pE (S.curve fs) fa / pE (S.curve fs) fq :
      K⟮(S.curve fs).x⟯⟮(S.curve fs).y⟯) : L) * Z = G := by rw [S.pE_div_coe]; exact hE
  set D : ℤ := ((B + Q.natDegree : ℕ) : ℤ)
  have hv : ((Z * pE (S.curve fs) Q * pE (S.curve fs) X ^ (-D) :
      K⟮(S.curve fs).x⟯⟮(S.curve fs).y⟯) : L) =
      (Z : L) * algebraMap K[X] L Q * tE K L ^ (-D) := by
    change (K⟮(S.curve fs).x⟯⟮(S.curve fs).y⟯).val (Z * pE (S.curve fs) Q *
      pE (S.curve fs) X ^ (-D)) = _
    rw [map_mul, map_mul, map_zpow₀, S.pE_eq, S.pE_eq]; rfl
  rw [← hv]
  refine S.intInf_of_regInf (K' := K') _ fun β ↦ ?_
  have hN := Nat.pos_of_ne_zero β.hN
  have h1 := ans_inf (S.curve fs) hC hx β Z G fa fq hfq hE' W (hG β) c hc B hB1 hB2
  have h2 := CurveData.lowerBd_infSub (K := K') β.N hN Q
  rw [← emb_pE_inf] at h2
  have h3 : β.emb (pE (S.curve fs) X ^ (-D)) = single (β.N * D) 1 := by
    rw [map_zpow₀, S.emb_x fs β, single_neg_zpow, mul_neg, neg_neg]
  refine nonneg_of_lowerBd ?_
  rw [map_mul, map_mul, h3]
  refine ((h1.mul h2).mul (lowerBd_single _ _)).mono (le_of_eq ?_)
  simp only [D]; push_cast; ring


/-- **The right side above infinity**: `G = Σ κₘ gₘ` (constant `κₘ`) has order `≥ −N wg`,
`wg` the weighted degree `rdeBounds` computes from the coordinates `toW` gives. -/
theorem Setup.lowerBd_comb (S : Setup M θ k fs) (β : IBr (S.curve fs) K') (o : Ord α)
    (es : List ℤ) (hw : ∀ i < k + 1, IntInf K L (tE K L ^ es.getD i 0 * wv M θ k o i))
    (hl : o.2.length = k + 1) (hs : ∀ r ∈ o.2, rsem M r ∈ supp (k + 1))
    (hd : GPoly.toPoly M o.1 ≠ 0) (hdet : (matOf M (k + 1) o.2).det ≠ 0)
    (gs : List (El α)) (hgs : ∀ g ∈ gs, ElOk M k g) (κ : ℕ → K)
    (G : K⟮(S.curve fs).x⟯⟮(S.curve fs).y⟯)
    (hG : (G : L) = ∑ m ∈ Finset.range gs.length,
      algebraMap K L (κ m) * esem M θ k (gs.getD m ([], []))) :
    LowerBd (β.emb G) (-(β.N *
      (gs.map (toW O (k + 1) o)).foldl (fun m q ↦ max m (wdegEl O (k + 1) es q)) 0)) := by
  set wg := (gs.map (toW O (k + 1) o)).foldl (fun m q ↦ max m (wdegEl O (k + 1) es q)) 0
  have hmem : ∀ m < gs.length, gs.getD m ([], []) ∈ gs := fun m hm ↦ by
    rw [List.getD_eq_getElem _ _ hm]; exact List.getElem_mem hm
  have hG' : G = ∑ m ∈ Finset.range gs.length, pE (S.curve fs) (Polynomial.C (κ m)) *
      ⟨esem M θ k (gs.getD m ([], [])), S.esem_mem fs _⟩ := by
    apply Subtype.val_injective
    simp only [AddSubmonoidClass.coe_finsetSum, MulMemClass.coe_mul, S.pE_eq, hG]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [IsScalarTower.algebraMap_apply K K[X] L, Polynomial.algebraMap_apply,
      Algebra.algebraMap_self, RingHom.id_apply]
  rw [hG', map_sum]
  refine lowerBd_sum _ _ fun m hm ↦ ?_
  have hm' := Finset.mem_range.1 hm
  set g := gs.getD m ([], [])
  obtain ⟨hh, hv⟩ := toW_spec' M (θ := θ) hl hs hd hdet g (hgs g (hmem m hm'))
  have hg := S.lowerBd_of_wv fs β o es hw ⟨esem M θ k g, S.esem_mem fs _⟩ _ hh
    (rsem M (toW O (k + 1) o g).2) wg (fun i hi hp ↦ (le_wdegEl M (k + 1) es _ hh i hi hp).trans
      ((le_foldl_max _ _ 0).2 _ (List.mem_map.2 ⟨g, hmem m hm', rfl⟩))) hv
  have hc := CurveData.lowerBd_infSub (K := K') β.N (Nat.pos_of_ne_zero β.hN)
    (Polynomial.C (κ m))
  rw [← emb_pE_inf, natDegree_C, mul_zero, Nat.cast_zero, neg_zero] at hc
  rw [map_mul]
  simpa using hc.mul hg

end VerifiedRisch.R2
