import VerifiedRisch.R2InfBridge

/-!
# Step 7 proofs: orders above infinity

Along a branch above infinity (`1/x = Tᴺ`): an element integral at infinity has order `≥ 0`
(`Setup.ord_nonneg_of_intInf`); a basis element `wᵢ` with `tᵉ wᵢ` integral at infinity has
order `≥ N e` (`Setup.wvF_lowerBd`); and `Σ pᵢ wᵢ / h` has order `≥ −N W` when
`deg pᵢ − eᵢ − deg h ≤ W` (`Setup.lowerBd_of_wv`), the bound `ans_inf` takes for the `gₘ`.
-/

open Polynomial HahnSeries Curves Differential IntermediateField

namespace VerifiedRisch.R2

set_option linter.unusedSectionVars false

open GPoly Ech

variable {α K : Type*} [Field K] [CharZero K] [Differential K] {O : COps α} {M : CField α K O}
variable {L : Type*} [Field L] [Algebra K[X] L] [FaithfulSMul K[X] L] [Algebra K L]
  [IsScalarTower K K[X] L] {θ : L} {k : ℕ} (fs : Row α)
variable {K' : Type*} [Field K'] [CharZero K'] [Algebra K K']

lemma Setup.zMap_mem (S : Setup M θ k fs) (q : K[X]) :
    zMap K L q ∈ K⟮(S.curve fs).x⟯⟮(S.curve fs).y⟯ := by
  induction q using Polynomial.induction_on with
  | C a => rw [zMap_C]; exact S.alg_mem fs _
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | monomial n a _ =>
    rw [map_mul, map_pow, zMap_C, zMap_X, Ring.inverse_eq_inv']
    exact mul_mem (S.alg_mem fs _) (pow_mem (inv_mem (S.alg_mem fs X)) _)

/-- `q ↦ q(1/x)`, into the function field. -/
noncomputable def Setup.zV (S : Setup M θ k fs) : K[X] →+* K⟮(S.curve fs).x⟯⟮(S.curve fs).y⟯ :=
  (zMap K L).codRestrict (K⟮(S.curve fs).x⟯⟮(S.curve fs).y⟯).toSubring (S.zMap_mem fs)

@[simp] lemma Setup.coe_zV (S : Setup M θ k fs) (q : K[X]) : (S.zV fs q : L) = zMap K L q := rfl

lemma Setup.pE_eq (S : Setup M θ k fs) (p : K[X]) :
    pE (S.curve fs) p = ⟨algebraMap K[X] L p, S.alg_mem fs p⟩ :=
  Subtype.ext (aeval_t p)

/-- Along a branch above infinity, `1/x` is `Tᴺ`. -/
lemma Setup.emb_zV (S : Setup M θ k fs) (β : IBr (S.curve fs) K') :
    β.emb.comp (S.zV fs) = branchSub β.N 0 := by
  have hN := Nat.pos_of_ne_zero β.hN
  refine Polynomial.ringHom_ext (fun a ↦ ?_) ?_
  · rw [RingHom.comp_apply, SuperData.branchSub_C, show S.zV fs (C a) = pE (S.curve fs) (C a) by
      rw [S.pE_eq]; exact Subtype.ext (zMap_C a), emb_pE_inf, infSub, coe_eval₂RingHom, eval₂_C,
      RingHom.comp_apply]
  · rw [RingHom.comp_apply, SuperData.branchSub_eq_subst, substHom_apply, Polynomial.map_X,
      aeval_X, map_zero, zero_add,
      show S.zV fs X = (pE (S.curve fs) X)⁻¹ by
        rw [S.pE_eq]; exact Subtype.ext (by rw [S.coe_zV, zMap_X, Ring.inverse_eq_inv']; rfl),
      map_inv₀, emb_pE_inf, infSub, coe_eval₂RingHom, eval₂_X]
    refine inv_eq_of_mul_eq_one_left ?_
    rw [single_mul_single, add_neg_cancel, mul_one, single_zero_one]

/-- **Integral at infinity ⇒ order `≥ 0` along every branch above infinity.** -/
theorem Setup.ord_nonneg_of_intInf (S : Setup M θ k fs) (β : IBr (S.curve fs) K')
    (v : K⟮(S.curve fs).x⟯⟮(S.curve fs).y⟯) (hv : IntInf K L (v : L)) :
    0 ≤ (β.emb v).order := by
  obtain ⟨s, hs, p, hp, hev⟩ := hv
  have hN := Nat.pos_of_ne_zero β.hN
  set w : K⟮(S.curve fs).x⟯⟮(S.curve fs).y⟯ := S.zV fs s * v
  have hval : ((K⟮(S.curve fs).x⟯⟮(S.curve fs).y⟯).val : _ →+* L).comp (S.zV fs) = zMap K L :=
    RingHom.ext fun _ ↦ rfl
  have hw : p.eval₂ (S.zV fs) w = 0 := by
    apply Subtype.val_injective
    have := Polynomial.hom_eval₂ p (S.zV fs) ((K⟮(S.curve fs).x⟯⟮(S.curve fs).y⟯).val : _ →+* L) w
    rw [hval] at this
    exact this.trans hev
  have hroot : (p.map (branchSub β.N 0)).eval (β.emb w) = 0 := by
    rw [eval_map, ← S.emb_zV fs β, ← Polynomial.hom_eval₂, hw, map_zero]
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
  rw [show w = S.zV fs s * v from rfl, map_mul, ← RingHom.comp_apply, S.emb_zV fs β,
    order_mul hb0 h0, hsb, zero_add] at h1
  exact h1


lemma single_neg_zpow (N : ℕ) (m : ℤ) :
    (single (-(N : ℤ)) (1 : K')) ^ m = single (-(N * m)) 1 := by
  rw [RatFunc.single_zpow, ← zpow_mul, ← RatFunc.single_zpow, neg_mul]

lemma Setup.wv_mem (S : Setup M θ k fs) (o : Ord α) (i : ℕ) :
    wv M θ k o i ∈ K⟮(S.curve fs).x⟯⟮(S.curve fs).y⟯ := by
  have := S.esem_mem fs (o.1, o.2.getD i [])
  rw [esem_eq_div] at this
  rwa [wv_eq_inv, inv_mul_eq_div]

/-- The `i`-th basis element, in the function field. -/
noncomputable def Setup.wvF (S : Setup M θ k fs) (o : Ord α) (i : ℕ) :
    K⟮(S.curve fs).x⟯⟮(S.curve fs).y⟯ := ⟨wv M θ k o i, S.wv_mem fs o i⟩

lemma Setup.emb_x (S : Setup M θ k fs) (β : IBr (S.curve fs) K') :
    β.emb (pE (S.curve fs) X) = single (-(β.N : ℤ)) 1 := by
  rw [emb_pE_inf, infSub, coe_eval₂RingHom, eval₂_X]

/-- `1/p` along a branch above infinity has a zero of order at least `N deg p`. -/
lemma lowerBd_inv_infSub (N : ℕ) (hN : 0 < N) (p : K[X]) (hp : p ≠ 0) :
    LowerBd (infSub (K := K') N p)⁻¹ ((N * p.natDegree : ℕ) : ℤ) := by
  have hc : (infSub (K := K') N p).coeff (-((N : ℤ) * p.natDegree)) ≠ 0 := by
    rw [coeff_infSub_nat N hN, ← Polynomial.leadingCoeff]
    exact (map_ne_zero_iff _ (algebraMap K K').injective).2 (leadingCoeff_ne_zero.2 hp)
  have h0 : infSub (K := K') N p ≠ 0 := fun h ↦ hc (by rw [h, HahnSeries.coeff_zero])
  refine (lowerBd_inv _ h0).mono ?_
  have := HahnSeries.order_le_of_coeff_ne_zero hc
  push_cast; omega

/-- **The basis at infinity**: `tᵉ wᵢ` integral at infinity gives `ord wᵢ ≥ N e`. -/
theorem Setup.wvF_lowerBd (S : Setup M θ k fs) (β : IBr (S.curve fs) K') (o : Ord α) (e : ℤ)
    (i : ℕ) (hw : IntInf K L (tE K L ^ e * wv M θ k o i)) :
    LowerBd (β.emb (S.wvF fs o i)) (β.N * e) := by
  have hm : tE K L ^ e * wv M θ k o i ∈ K⟮(S.curve fs).x⟯⟮(S.curve fs).y⟯ :=
    mul_mem (zpow_mem (S.alg_mem fs X) e) (S.wv_mem fs o i)
  have h0 := S.ord_nonneg_of_intInf fs β ⟨_, hm⟩ hw
  have hx : S.wvF fs o i = pE (S.curve fs) X ^ (-e) * ⟨_, hm⟩ := by
    apply Subtype.ext
    have ht : tE K L ≠ 0 := tE_ne_zero
    change wv M θ k o i = (K⟮(S.curve fs).x⟯⟮(S.curve fs).y⟯).val (pE (S.curve fs) X ^ (-e)) *
      (tE K L ^ e * wv M θ k o i)
    rw [map_zpow₀, S.pE_eq]
    change _ = tE K L ^ (-e) * _
    rw [← mul_assoc, ← zpow_add₀ ht,
      neg_add_cancel, zpow_zero, one_mul]
  rw [hx, map_mul, map_zpow₀, S.emb_x fs β, single_neg_zpow, mul_neg, neg_neg]
  simpa using (lowerBd_single (β.N * e) (1 : K')).mul (lowerBd_of_order_nonneg h0)


/-- **The pole order above infinity of `v = Σ pᵢ wᵢ / h`**: at least `−N W` when every nonzero
`pᵢ` has `deg pᵢ − eᵢ − deg h ≤ W`. -/
theorem Setup.lowerBd_of_wv (S : Setup M θ k fs) (β : IBr (S.curve fs) K') (o : Ord α)
    (es : List ℤ) (hw : ∀ i < k + 1, IntInf K L (tE K L ^ es.getD i 0 * wv M θ k o i))
    (v : K⟮(S.curve fs).x⟯⟮(S.curve fs).y⟯) (h : K[X]) (hh : h ≠ 0) (p : ℕ → K[X]) (W : ℤ)
    (hp : ∀ i < k + 1, p i ≠ 0 → ((p i).natDegree : ℤ) - es.getD i 0 - h.natDegree ≤ W)
    (hv : (v : L) * algebraMap K[X] L h =
      ∑ i ∈ Finset.range (k + 1), algebraMap K[X] L (p i) * wv M θ k o i) :
    LowerBd (β.emb v) (-(β.N * W)) := by
  have hN := Nat.pos_of_ne_zero β.hN
  have hv' : v * pE (S.curve fs) h =
      ∑ i ∈ Finset.range (k + 1), pE (S.curve fs) (p i) * S.wvF fs o i := by
    apply Subtype.val_injective
    simp only [MulMemClass.coe_mul, AddSubmonoidClass.coe_finsetSum, S.pE_eq]
    exact hv
  have hS : LowerBd (β.emb v * infSub β.N h) (-(β.N * (W + h.natDegree))) := by
    rw [← emb_pE_inf, ← map_mul, hv', map_sum]
    refine lowerBd_sum _ _ fun i hi ↦ ?_
    rw [Finset.mem_range] at hi
    rcases eq_or_ne (p i) 0 with h0 | h0
    · rw [h0, show pE (S.curve fs) 0 = 0 from Subtype.ext (map_zero _), zero_mul, map_zero]
      exact lowerBd_zero _
    rw [map_mul, emb_pE_inf]
    refine ((CurveData.lowerBd_infSub β.N hN (p i)).mul
      (S.wvF_lowerBd fs β o _ i (hw i hi))).mono ?_
    have := mul_le_mul_of_nonneg_left (hp i hi h0) (Int.natCast_nonneg β.N)
    push_cast
    linarith
  have hb : infSub (K := K') β.N h ≠ 0 := (map_ne_zero_iff _ (infSub_injective β.N hN)).2 hh
  have := hS.mul (lowerBd_inv_infSub β.N hN h hh)
  rw [mul_assoc, mul_inv_cancel₀ hb, mul_one] at this
  exact this.mono (by push_cast; linarith)

end VerifiedRisch.R2
