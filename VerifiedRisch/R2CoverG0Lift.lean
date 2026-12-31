import VerifiedRisch.R2ConstBase

/-!
# Genus `0` over `K(γ)` from the exponents computed over `K`

The genus-`0` argument over `L(γ)` (`isRel_of_g0_d`) needs a family `wᵢ` of integral elements, independent over `K'[t]`
(`K' = K(γ)`), with pole bounds read off exponents `eᵢ`, and `Σ (eᵢ + 1) ≥ 1`. The basis normal at infinity that
`rrLat` computes over `K` serves, mapped into `L(γ)`, with the same exponents:

* `isIntegral_lg`, `intInf_lg`: integral elements over `K[t]`, and at infinity, stay integral over `K'[t]`;
* `hpole_lg`: the pole bounds, by the decomposition `p = Σ γˡ pₗ` of the coefficients over `K'` (`eq_sum_comp`);
* `li_lg`: a basis of `L` over `K(t)` stays independent in `L(γ)` (both have degree `k + 1`);
* **`isRel_lg`**: every vector of weighted degree `0` on the places of `L(γ)` over `e` and infinity is a relation,
  when the genus-`0` check passes over `K`. The degree counts use the integral basis over `K'`.
-/

open Polynomial Differential Module

set_option linter.unusedSectionVars false

namespace VerifiedRisch.R2

open GPoly Ech Round2

section Lift

variable {α K : Type} [Field K] [Differential K] [CharZero K] {O : COps α} (M : CField α K O)
  (H : GPoly α) [Fact (Irreducible (GPoly.toPoly M H))] [Fact (GPoly.toPoly M H).Monic]
  {L : Type} [Field L] [Differential L] [CharZero L] [Algebra K L] [DifferentialAlgebra K L]
  [Fact (Irreducible ((GPoly.toPoly M H).map (algebraMap K L)))]
  [Algebra K[X] L] [IsScalarTower K K[X] L] [FaithfulSMul K[X] L]

local notation "tp" => GPoly.toPoly M

lemma algebraMap_lg_map (q : K[X]) :
    algebraMap (AL M H)[X] (LG M H L) (q.map (algebraMap K (AL M H))) = algebraMap L (LG M H L) (algebraMap K[X] L q) :=
  polyMap_map M H L q

lemma algebraMap_lg_X : algebraMap (AL M H)[X] (LG M H L) X = algebraMap L (LG M H L) (algebraMap K[X] L X) := by
  show polyMap M H L X = _
  rw [polyMap, coe_eval₂RingHom, eval₂_X]; rfl

/-- **Integral over `K[t]` is integral over `K'[t]`.** -/
lemma isIntegral_lg {x : L} (hx : IsIntegral K[X] x) : IsIntegral (AL M H)[X] (algebraMap L (LG M H L) x) :=
  hx.map_of_comp_eq (Polynomial.mapRingHom (algebraMap K (AL M H))) (algebraMap L (LG M H L))
    (RingHom.ext fun q ↦ algebraMap_lg_map M H q)

/-- `1/t` and `K[1/t]` in `L(γ)` are those of `L`. -/
lemma zMap_lg (q : K[X]) :
    zMap (AL M H) (LG M H L) (q.map (algebraMap K (AL M H))) = algebraMap L (LG M H L) (zMap K L q) := by
  have hC : ((algebraMap (AL M H)[X] (LG M H L)).comp C).comp (algebraMap K (AL M H)) =
      (algebraMap L (LG M H L)).comp ((algebraMap K[X] L).comp C) :=
    RingHom.ext fun c ↦ by
      simp only [RingHom.comp_apply]
      rw [← Polynomial.map_C, algebraMap_lg_map]
  have ht : Ring.inverse (tE (AL M H) (LG M H L)) = algebraMap L (LG M H L) (Ring.inverse (tE K L)) := by
    rw [Ring.inverse_eq_inv', Ring.inverse_eq_inv', map_inv₀, tE, tE, algebraMap_lg_X]
  rw [zMap, zMap, coe_eval₂RingHom, coe_eval₂RingHom, eval₂_map, hC, ht, ← hom_eval₂]

/-- **Integral at infinity over `K` is integral at infinity over `K'`.** -/
lemma intInf_lg {x : L} (hx : IntInf K L x) : IntInf (AL M H) (LG M H L) (algebraMap L (LG M H L) x) := by
  obtain ⟨s, hs, p, hpm, hp⟩ := hx
  have hz : (zMap (AL M H) (LG M H L)).comp (Polynomial.mapRingHom (algebraMap K (AL M H))) =
      (algebraMap L (LG M H L)).comp (zMap K L) := RingHom.ext fun q ↦ zMap_lg M H q
  refine ⟨s.map (algebraMap K (AL M H)), by rwa [coeff_map, map_ne_zero_iff _ (algebraMap K (AL M H)).injective], ?_⟩
  refine ⟨p.map (Polynomial.mapRingHom (algebraMap K (AL M H))), hpm.map _, ?_⟩
  rw [eval₂_map, hz, zMap_lg, ← map_mul, ← hom_eval₂, hp, map_zero]

/-- The components of a polynomial over `K'` have no larger degree. -/
lemma comp_deg {p : (AL M H)[X]} {N : ℤ} (hp : p = 0 ∨ (p.natDegree : ℤ) ≤ N) (l : ℕ) :
    comp M H p l = 0 ∨ ((comp M H p l).natDegree : ℤ) ≤ N := by
  rcases hp with rfl | hp
  · left; simp [comp]
  · right
    have : (comp M H p l).natDegree ≤ p.natDegree := natDegree_le_iff_coeff_eq_zero.2 fun n hn ↦ by
      rw [coeff_comp, coeff_eq_zero_of_natDegree_lt (p := p) (by exact_mod_cast hn)]; simp
    omega

/-- **The pole bounds over `K'`**, from those over `K`. -/
lemma hpole_lg {n : ℕ} (w : Fin n → L) (es : Fin n → ℤ)
    (hpole : ∀ (m : ℕ) (p : Fin n → K[X]), (∀ i, p i = 0 ∨ ((p i).natDegree : ℤ) ≤ m + es i) →
      IntInf K L ((algebraMap K[X] L X ^ m)⁻¹ * ∑ i, algebraMap K[X] L (p i) * w i))
    (m : ℕ) (p : Fin n → (AL M H)[X]) (hp : ∀ i, p i = 0 ∨ ((p i).natDegree : ℤ) ≤ m + es i) :
    IntInf (AL M H) (LG M H L) ((algebraMap (AL M H)[X] (LG M H L) X ^ m)⁻¹ *
      ∑ i, algebraMap (AL M H)[X] (LG M H L) (p i) * algebraMap L (LG M H L) (w i)) := by
  have : NzUnit (AL M H) (LG M H L) := nzUnit_field
  set ι := algebraMap L (LG M H L)
  have key : (algebraMap (AL M H)[X] (LG M H L) X ^ m)⁻¹ *
      ∑ i, algebraMap (AL M H)[X] (LG M H L) (p i) * ι (w i) =
      ∑ l ∈ Finset.range (dH M H), algebraMap (AL M H) (LG M H L) (AdjoinRoot.root (tp H) ^ l) *
        ι ((algebraMap K[X] L X ^ m)⁻¹ * ∑ i, algebraMap K[X] L (comp M H (p i) l) * w i) := by
    have hp' : ∀ i, algebraMap (AL M H)[X] (LG M H L) (p i) =
        ∑ l ∈ Finset.range (dH M H), ι (algebraMap K[X] L (comp M H (p i) l)) * gm M H L ^ l :=
      fun i ↦ polyMap_eq_sum M H L (p i)
    have hg : ∀ l, algebraMap (AL M H) (LG M H L) (AdjoinRoot.root (tp H) ^ l) = gm M H L ^ l := fun l ↦ by
      rw [map_pow]; exact congrArg (· ^ l) (kgMap_root M H L)
    simp only [hp', hg, algebraMap_lg_X, map_mul, map_inv₀, map_pow, map_sum, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
  rw [key]
  refine (oInf (AL M H) (LG M H L)).sum_mem fun l _ ↦ (oInf (AL M H) (LG M H L)).mul_mem
    ((oInf (AL M H) (LG M H L)).algebraMap_mem _) ?_
  exact intInf_lg M H (hpole m _ fun i ↦ comp_deg M H (hp i) l)

/-- A family independent over `R` and spanning over its fraction field `F` has `finrank` its size. -/
lemma finrank_of_li {R F V : Type*} [CommRing R] [Field F] [Algebra R F] [IsFractionRing R F] [AddCommGroup V]
    [Module R V] [Module F V] [IsScalarTower R F V] {n : ℕ} {b : Fin n → V} (hli : LinearIndependent R b)
    (hsp : ⊤ ≤ Submodule.span F (Set.range b)) : finrank F V = n := by
  have h := finrank_span_eq_card ((LinearIndependent.iff_fractionRing R F).1 hli)
  rwa [top_le_iff.1 hsp, finrank_top, Fintype.card_fin] at h

variable [Algebra (RatFunc K) L] [IsScalarTower K[X] (RatFunc K) L] [FiniteDimensional (RatFunc K) L]

/-- **A family independent over `K[t]` in `L` stays independent over `K'[t]` in `L(γ)`.** -/
lemma li_lg {θ : L} {k : ℕ} {fs : Row α} (S : Setup M θ k fs)
    (hsp : ⊤ ≤ Submodule.span (RatFunc K) (Set.range fun i : Fin (k + 1) ↦ θ ^ (i : ℕ)))
    {w : Fin (k + 1) → L} (hli : LinearIndependent K[X] w) :
    LinearIndependent (AL M H)[X] (fun i ↦ algebraMap L (LG M H L) (w i)) := by
  have hn := finrank_of_li S.hli hsp
  have hnG := finrank_of_li (setup_lg (H := H) (L := L) S).hli (span_lg hsp)
  have h1 := (LinearIndependent.iff_fractionRing K[X] (RatFunc K)).1 hli
  have h2 := h1.span_eq_top_of_card_eq_finrank' (by rw [hn, Fintype.card_fin])
  have h3 := span_lg_of (M := M) (H := H) (v := w) h2.ge
  exact (LinearIndependent.iff_fractionRing (AL M H)[X] (RatFunc (AL M H))).2
    (linearIndependent_of_top_le_span_of_card_eq_finrank h3 (by rw [hnG, Fintype.card_fin]))

/-- **Genus `0` over `K' = K(γ)` from the check over `K`.** The genus-`0` check on the exponents that `rrLat` computes over
`K` (`hI`, `hr`, `hgen`, on the integral basis `oW₀` over `K`) makes every vector of weighted degree `0` on the places of
`L(γ)` over `e` and infinity a relation. `hOW`: an integral basis of `L(γ)` over `K'[t]`. -/
theorem isRel_lg (hHc : ∀ n, ((tp H).coeff n)′ = 0)
    {θ : L} {k : ℕ} {fs : Row α} (S : Setup M θ k fs)
    (hsp : ⊤ ≤ Submodule.span (RatFunc K) (Set.range fun i : Fin (k + 1) ↦ θ ^ (i : ℕ)))
    {oW₀ : Ord α} (G₀ : Good M k oW₀) (Ob₀ : Subalgebra K[X] L) (hO₀ : ∀ x, x ∈ Ob₀ ↔ x ∈ ordOf M θ k oW₀)
    (hOb₀ : ∀ x, x ∈ Ob₀ ↔ IsIntegral K[X] x) {oI o : Ord α} {es : List ℤ}
    (hI : infBasis O (k + 1) fs = some oI) (hr : rrLat O (k + 1) fs oW₀ oI (idOne O (k + 1)) = some (o, es))
    (hgen : 1 ≤ ∑ i : Fin (k + 1), (es.getD i 0 + 1))
    {oW : Ord (GPoly α)} (hOW : ∀ x, x ∈ ordOf (algM M H) (thG M H L θ) k oW ↔ IsIntegral (AL M H)[X] x)
    (hclG : ∀ x : LG M H L, IsIntegral (AL M H) x → ∃ c : AL M H, x = algebraMap (AL M H)[X] (LG M H L) (C c))
    {e : (AL M H)[X]} (he : e ≠ 0) {dg : Plc (AL M H) (LG M H L) e → ℕ}
    {r : (s : Plc (AL M H) (LG M H L) e) → Fin (dg s) → LG M H L} (hR : PlcResD (AL M H) (LG M H L) e dg r)
    {p : ℕ} (pl : Fin p ≃ Plc (AL M H) (LG M H L) e) (D : Plc (AL M H) (LG M H L) e → ℤ)
    (hD : ∑ i, (dg (pl i) : ℤ) * D (pl i) = 0) :
    IsRel (algebraMap (AL M H)[X] (LG M H L)) e (plcOrd (AL M H) (LG M H L) e) D := by
  classical
  have : DifferentialAlgebra (AL M H) (LG M H L) := diffAlg_kg hHc
  have : NzUnit K L := nzUnit_field
  have : NoZeroSMulDivisors K[X] L := NzUnit.noZeroSMulDivisors (K := K)
  have : Algebra.IsSeparable (RatFunc K) L := Algebra.IsSeparable.of_integral _ _
  have := (intClosure_insts (K := K) (L := L) (RatFunc K)).1
  have := (intClosure_insts (K := K) (L := L) (RatFunc K)).2.2
  have := (atInf_inst (K := K) (RatFunc K) (E := L)).1
  have := (atInf_inst (K := K) (RatFunc K) (E := L)).2.1
  have := (atInf_inst (K := K) (RatFunc K) (E := L)).2.2
  have : NzUnit (AL M H) (LG M H L) := nzUnit_field
  have : Finite (Plc (AL M H) (LG M H L) e) := finite_plc he
  have : Fintype (PlcF (AL M H) (LG M H L) e) :=
    @Fintype.ofFinite _ (Finite.of_injective (β := Plc (AL M H) (LG M H L) e) _ Sum.inl_injective)
  have : Fintype (PlcI (AL M H) (LG M H L)) :=
    @Fintype.ofFinite _ (Finite.of_injective (β := Plc (AL M H) (LG M H L) e) _ Sum.inr_injective)
  have hD' : ∑ s, (dg s : ℤ) * D s = 0 := by
    rw [← Equiv.sum_comp pl (fun s ↦ (dg s : ℤ) * D s)]; exact hD
  obtain ⟨w, hw, hli, -, hpole⟩ := rrLat_basis (RatFunc K) S hsp G₀ Ob₀ hO₀ hOb₀ hI hr
  obtain ⟨hwG, hspanG⟩ := wv_basis hOW
  obtain ⟨_, -, _, II, hPI⟩ := infBasis_spec (algM M H) (RatFunc (AL M H)) (setup_lg S) (span_lg hsp)
  exact isRel_of_g0_d (setup_lg S) (RatFunc (AL M H)) (span_lg hsp) hclG he hR
    (fun i ↦ algebraMap L (LG M H L) (w i)) (fun i ↦ es.getD i 0) (fun i ↦ isIntegral_lg M H (hw i))
    (li_lg M H S hsp hli) (hpole_lg M H w _ hpole) hgen (sum_plcN_fin_le_d he hR _ hwG hspanG)
    (sum_plcN_inf_le_d (RatFunc (AL M H)) (setup_lg S) (span_lg hsp) e hR II hPI) D hD'

end Lift

section Cover

variable {α K : Type} [Field K] [Differential K] [CharZero K] {O : COps α} (M : CField α K O)
  (H : GPoly α) [Fact (Irreducible (GPoly.toPoly M H))] [Fact (GPoly.toPoly M H).Monic]
  {L : Type} [Field L] [Differential L] [CharZero L] [Algebra K L] [DifferentialAlgebra K L]
  [Fact (Irreducible ((GPoly.toPoly M H).map (algebraMap K L)))]
  [Algebra K[X] L] [IsScalarTower K K[X] L] [FaithfulSMul K[X] L] [Algebra (RatFunc K) L] [IsScalarTower K[X] (RatFunc K) L]

local notation "tp" => GPoly.toPoly M

variable (θ : L) (k : ℕ)

open scoped Classical in
/-- **Genus `0` over `K' = K(γ)`, as `ConstCovers` asks.** The hypotheses on `L` are those of `decideL_spec` (`hD`, `hconstL`,
`hcl`, `S`, `hsp`) and constant coefficients of `H` (`hHc`). What the computation over `K'` delivers, for the curve `L(γ)` with
the generator `θ` and the row `fs` over `K'[t]`: the integral basis `oW` (`G`, `hO`, `hOb`), the genus-`0` check over `K` (`hI`, `hr`, `hgen`, on the integral basis `oW₀` of `L`), the residue fields of the places over `e` and infinity (`hR`, `hres`), and the codes `Js` of the divisors
`deg(P₀) Pᵢ − deg(Pᵢ) P₀` (`hJ`, `hIv`, `hJv`). Then the `S(γ)`, `S` the parts of `relUs` (`splitEl`), cover. -/
theorem constCovers_g0 [FiniteDimensional (RatFunc K) L] (hHc : ∀ n, ((tp H).coeff n)′ = 0)
    (hconstL : ∀ x : L, x′ = 0 → x ∈ Set.range (algebraMap K L))
    (hcl : ∀ x : L, IsIntegral K x → ∃ c : K, x = algebraMap K[X] L (C c))
    {fs : Row α} (S : Setup M θ k fs) (hsp : ⊤ ≤ Submodule.span (RatFunc K) (Set.range fun i : Fin (k + 1) ↦ θ ^ (i : ℕ)))
    (e : GPoly α) (he : tp e ≠ 0)
    {oW : Ord (GPoly α)} (G : Good (algM M H) k oW) (Ob : Subalgebra (AL M H)[X] (LG M H L))
    (hO : ∀ x, x ∈ Ob ↔ x ∈ ordOf (algM M H) (thG M H L θ) k oW) (hOb : ∀ x, x ∈ Ob ↔ IsIntegral (AL M H)[X] x)
    {oW₀ : Ord α} (G₀ : Good M k oW₀) (Ob₀ : Subalgebra K[X] L) (hO₀ : ∀ x, x ∈ Ob₀ ↔ x ∈ ordOf M θ k oW₀)
    (hOb₀ : ∀ x, x ∈ Ob₀ ↔ IsIntegral K[X] x) {oI o : Ord α} {es : List ℤ}
    (hI : infBasis O (k + 1) fs = some oI) (hr : rrLat O (k + 1) fs oW₀ oI (idOne O (k + 1)) = some (o, es))
    (hgen : 1 ≤ ∑ i : Fin (k + 1), (es.getD i 0 + 1))
    (dg : Plc (AL M H) (LG M H L) (GPoly.toPoly (algM M H) (liftK e)) → ℕ)
    (r : (s : Plc (AL M H) (LG M H L) (GPoly.toPoly (algM M H) (liftK e))) → Fin (dg s) → LG M H L)
    (hR : PlcResD (AL M H) (LG M H L) (GPoly.toPoly (algM M H) (liftK e)) dg r)
    (hres : PlcResCl (AL M H) (LG M H L) (GPoly.toPoly (algM M H) (liftK e)))
    (Js : List (Idl (GPoly α) × Ord (GPoly α))) (hJ : ∀ J ∈ Js, RelCodeOk (codeOf (algM M H)) k J)
    (pl : Fin Js.length ≃ Plc (AL M H) (LG M H L) (GPoly.toPoly (algM M H) (liftK e)))
    (s0 : Plc (AL M H) (LG M H L) (GPoly.toPoly (algM M H) (liftK e)))
    (hIv : ∀ i (hi : i < Js.length), ∀ x, x ∈ fracI (algM M H) (setup_lg S) G Ob hO Js[i].1 ↔
      ∀ v : IsDedekindDomain.HeightOneSpectrum (integralClosure (AL M H)[X] (LG M H L)), v.valuation (LG M H L) x ≤
        WithZero.exp (-finPart (wRel pl dg s0 i) v))
    (hJv : ∀ i (hi : i < Js.length), ∀ c : Fin (k + 1) → RatFunc (AL M H),
      InfBound (wRel pl dg s0 i)
        (∑ j, algebraMap (RatFunc (AL M H)) (LG M H L) (c j) *
          vInf (M := algM M H) (θ := thG M H L θ) (k := k) (fs := fs.map liftK) Js[i].2 j) ↔
        ∀ j, c j ∈ infRing (AL M H) (RatFunc (AL M H))) :
    ConstCovers M θ k e H ((relUs (O.algExt H) (k + 1) (fs.map liftK) oW Js).map (splitEl O (k + 1) H)) := by
  haveI : DifferentialAlgebra (AL M H) (LG M H L) := diffAlg_kg hHc
  have hcl' : ∀ x : L, IsIntegral K x → x ∈ Set.range (algebraMap K L) := fun x hx ↦ by
    obtain ⟨c, hc⟩ := hcl x hx
    exact ⟨c, by rw [hc, IsScalarTower.algebraMap_apply K K[X] L]; rfl⟩
  have he' : GPoly.toPoly (algM M H) (liftK e) ≠ 0 := by
    rw [toPoly_liftK]; exact (Polynomial.map_ne_zero_iff (algebraMap K (AL M H)).injective).2 he
  refine constCovers_of_lg M H θ k hHc ?_
  exact covers_g0_relUs_w (codeOf (algM M H)) (liftK e) (setup_lg S) (span_lg hsp) G Ob hO hOb (cl_lg hcl')
    (const_lg hHc hconstL) hres Js hJ pl dg s0 (hR.res.ne_zero s0)
    (fun v hv ↦ isRel_lg M H hHc S hsp G₀ Ob₀ hO₀ hOb₀ hI hr hgen (fun x ↦ (hO x).symm.trans (hOb x)) (cl_lg hcl') he' hR
      pl v hv) hIv hJv

end Cover

end VerifiedRisch.R2
