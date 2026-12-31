import VerifiedRisch.R2CoverG0D
import VerifiedRisch.R2CoverRelFun

/-!
# Genus `0` with places of any degree: the relations `deg(P₀) P − deg(P) P₀`

On a curve of genus `0` every divisor of degree `0` is principal. With places of degree `> 1` the
degree is `Σ_P deg(P) D_P`, so the functions `gᵢ` with divisor `deg(P₀) Pᵢ − deg(Pᵢ) P₀` exist
(`isRel_of_rrLat_d`) and replace those with divisor `Pᵢ − P₀`.

* **`wHyperplane_of_base`**: a vector `D` of weighted degree `0` satisfies
  `deg(P₀) D = Σ_i D_{Pᵢ} (deg(P₀) Pᵢ − deg(Pᵢ) P₀)`: a power `deg(P₀)` absorbs the factor;
* **`relSpan_of_wHyperplane`**: these vectors then span the relations modulo torsion. No product
  formula: if `u` has divisor `D`, then `u^{n deg P₀} / Π gᵢ^{mᵢ}` has its divisor on `P₀` alone,
  so it has no pole or no zero anywhere, is a constant, and its order at `P₀` is `0`;
* **`covers_g0_relUs_w`**: `Covers` for the functions `relUs` of the codes of these divisors,
  when the residue fields add no constants (`PlcResCl`, which gives `ExtSplit`);
* **`covers_g0_weighted`**: the same from the hypotheses of `decideL_spec`, the genus-`0` check on
  the exponents of `rrLat`, and the residue fields of the places (`PlcResD`), in place of
  "every place has residue field `K`".
-/

open Polynomial Differential IsDedekindDomain WithZero HahnSeries Curves IntermediateField

set_option linter.unusedSectionVars false

namespace VerifiedRisch.R2

open GPoly Ech Round2

/-! ### Weighted degree `0` -/

section Gen

variable {K L ι : Type*} [Field K] [Field L] {φ : K[X] →+* L} {e : K[X]} {ord : ι → L → ℤ}

/-- **Weighted genus `0`: the relations are the vectors of weighted degree `0`.** If every vector
`v` with `Σ wt s · v s = 0` is, up to a multiple, a combination of the order vectors `rel`, these
span the relations. -/
theorem relSpan_of_wHyperplane [Fintype ι] (hP : PlaceOrds φ e ord)
    (hcl : ∀ x : L, (φ.comp C).IsIntegralElem x → ∃ c : K, x = φ (C c))
    (hord0 : ∀ s (a : K), a ≠ 0 → ord s (φ (C a)) = 0) (wt : ι → ℕ) (s0 : ι) (hs0 : wt s0 ≠ 0)
    {r : ℕ} {rel : ℕ → ι → ℤ} (hrel : ∀ i < r, IsRel φ e ord (rel i))
    (h0 : ∀ v : ι → ℤ, ∑ s, (wt s : ℤ) * v s = 0 → ∃ n : ℕ, n ≠ 0 ∧ ∃ m : ℕ → ℤ,
      ∀ s, (n : ℤ) * v s = ∑ i ∈ Finset.range r, m i * rel i s) :
    RelSpan φ e ord r rel := by
  classical
  rintro v ⟨u, hu, hvu⟩
  obtain rfl : v = fun s ↦ ord s u := funext fun s ↦ (hvu s).symm
  clear hvu
  set d := ∑ s, (wt s : ℤ) * ord s u with hd
  set v : ι → ℤ := fun s ↦ wt s0 * ord s u - if s = s0 then d else 0 with hv
  have hv0 : ∑ s, (wt s : ℤ) * v s = 0 := by
    simp only [hv, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
    rw [hd, Finset.mul_sum]
    simp only [mul_left_comm (wt s0 : ℤ)]
    ring
  obtain ⟨n, hn, m, hm⟩ := h0 v hv0
  choose g hg hgo using hrel
  have hg' : ∀ i ∈ Finset.range r, AwayUnit φ e (if h : i < r then g i h else 1) := fun i hi ↦ by
    rw [dif_pos (Finset.mem_range.1 hi)]; exact hg i _
  set P := ∏ i ∈ Finset.range r, (if h : i < r then g i h else 1) ^ m i with hPdef
  have hPu : AwayUnit φ e P := awayUnit_prod_zpow _ _ _ hg'
  set w := u ^ (n * wt s0) * P⁻¹ with hwdef
  have hw : AwayUnit φ e w := (hu.pow _).mul hPu.inv
  have hPs : ∀ s, ord s P = ∑ i ∈ Finset.range r, m i * rel i s := fun s ↦ by
    rw [hPdef, hP.ord_prod_zpow s _ _ _ fun i hi ↦ (hg' i hi).1]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [dif_pos (Finset.mem_range.1 hi), hgo]
  have hord : ∀ s, ord s w = n * (if s = s0 then d else 0) := fun s ↦ by
    rw [hwdef, hP.1 s _ _ (pow_ne_zero _ hu.1) (inv_ne_zero hPu.1), hP.ord_pow s hu.1,
      hP.ord_inv s hPu.1, hPs, ← hm s, hv]
    push_cast; ring
  -- the order at `s₀` is `0`
  have hconst : ∀ x, AwayUnit φ e x → (∀ s, 0 ≤ ord s x) → ord s0 x = 0 := fun x hx hx0 ↦ by
    obtain ⟨a, ha⟩ := hcl _ (hP.2 x hx hx0)
    rw [ha]
    exact hord0 s0 a fun h0 ↦ hx.1 (by rw [ha, h0, C_0, map_zero])
  have hnd : (n : ℤ) * d = 0 := by
    rcases le_total 0 ((n : ℤ) * d) with h | h
    · have := hconst w hw fun s ↦ by rw [hord]; split_ifs <;> simp [h]
      rwa [hord, if_pos rfl] at this
    · have := hconst w⁻¹ hw.inv fun s ↦ by
        rw [hP.ord_inv s hw.1, hord]; split_ifs <;> simp [h]
      rw [hP.ord_inv s0 hw.1, hord, if_pos rfl] at this
      omega
  have hd0 : d = 0 := by
    rcases mul_eq_zero.1 hnd with h | h
    · exact absurd (by exact_mod_cast h) hn
    · exact h
  refine ⟨n * wt s0, mul_ne_zero hn hs0, m, fun s ↦ ?_⟩
  rw [← hm s, hv]
  simp [hd0]; ring

/-- **The divisors `deg(P₀) Pᵢ − deg(Pᵢ) P₀` span the vectors of weighted degree `0`**, up to the
factor `deg(P₀)`. -/
theorem wHyperplane_of_base [Fintype ι] [DecidableEq ι] {p : ℕ} (pl : Fin p ≃ ι) (wt : ι → ℕ)
    (s0 : ι) {rel : ℕ → ι → ℤ}
    (hrel : ∀ (i : Fin p) s, rel i s =
      (wt s0 : ℤ) * (if s = pl i then 1 else 0) - (wt (pl i) : ℤ) * (if s = s0 then 1 else 0))
    (v : ι → ℤ) (hv : ∑ s, (wt s : ℤ) * v s = 0) :
    ∃ m : ℕ → ℤ, ∀ s, (wt s0 : ℤ) * v s = ∑ i ∈ Finset.range p, m i * rel i s := by
  refine ⟨fun i ↦ if h : i < p then v (pl ⟨i, h⟩) else 0, fun s ↦ ?_⟩
  rw [Finset.sum_range (fun i ↦ (if h : i < p then v (pl ⟨i, h⟩) else 0) * rel i s)]
  simp only [Fin.is_lt, dite_true, Fin.eta, hrel, mul_sub, Finset.sum_sub_distrib]
  have h1 : ∑ i : Fin p, v (pl i) * ((wt s0 : ℤ) * if s = pl i then 1 else 0) = wt s0 * v s := by
    rw [Equiv.sum_comp pl (fun t ↦ v t * ((wt s0 : ℤ) * if s = t then 1 else 0))]
    simp [mul_comm]
  have h2 : ∑ i : Fin p, v (pl i) * ((wt (pl i) : ℤ) * if s = s0 then 1 else 0) = 0 := by
    rw [Equiv.sum_comp pl (fun t ↦ v t * ((wt t : ℤ) * if s = s0 then 1 else 0))]
    simp_rw [← mul_assoc, mul_comm (v _) (wt _ : ℤ)]
    rw [← Finset.sum_mul, hv, zero_mul]
  rw [h1, h2, sub_zero]

end Gen

/-! ### Codes -/

section Codes

variable (T : CodeField) {L : Type} [Field L] [Differential L] [CharZero L] [Algebra T.K[X] L]
  [FaithfulSMul T.K[X] L] [NoZeroSMulDivisors T.K[X] L] [Algebra T.K L] [IsScalarTower T.K T.K[X] L]
  [Algebra (RatFunc T.K) L] [IsScalarTower T.K[X] (RatFunc T.K) L]
  [FiniteDimensional (RatFunc T.K) L] [DifferentialAlgebra T.K L]
  [IsDedekindDomain (integralClosure T.K[X] L)] [IsFractionRing (integralClosure T.K[X] L) L]
  [IsDedekindDomain (integralClosure T.K[X] (AtInf L))]
  [IsFractionRing (integralClosure T.K[X] (AtInf L)) (AtInf L)]
  [Module.Finite T.K[X] (integralClosure T.K[X] (AtInf L))] {θ : L} {k : ℕ} {fs : Row T.α}

local notation "tp" => GPoly.toPoly T.M

open scoped Classical in
/-- **The weighted divisor of the `i`-th relation**: `deg(P₀) Pᵢ − deg(Pᵢ) P₀`. -/
noncomputable def wRel {ι : Type*} {p : ℕ} (pl : Fin p ≃ ι) (dg : ι → ℕ) (s0 : ι) (i : ℕ) (s : ι) :
    ℤ :=
  if hi : i < p then (dg s0 : ℤ) * (if s = pl ⟨i, hi⟩ then 1 else 0) -
    (dg (pl ⟨i, hi⟩) : ℤ) * (if s = s0 then 1 else 0) else 0

open scoped Classical in
lemma wRel_of_lt {ι : Type*} {p : ℕ} (pl : Fin p ≃ ι) (dg : ι → ℕ) (s0 : ι) {i : ℕ} (hi : i < p) :
    wRel pl dg s0 i = fun s ↦ (dg s0 : ℤ) * (if s = pl ⟨i, hi⟩ then 1 else 0) -
      (dg (pl ⟨i, hi⟩) : ℤ) * (if s = s0 then 1 else 0) := by
  funext s; simp only [wRel, dif_pos hi]

open scoped Classical in
/-- The weighted divisors have weighted degree `0`. -/
lemma sum_wRel {ι : Type*} [Fintype ι] {p : ℕ} (pl : Fin p ≃ ι) (dg : ι → ℕ) (s0 : ι) (i : ℕ) :
    ∑ t, (dg t : ℤ) * wRel pl dg s0 i t = 0 := by
  by_cases hi : i < p
  · rw [wRel_of_lt pl dg s0 hi]
    simp only [mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
    ring
  · simp [wRel, hi]

open scoped Classical in
/-- **`Covers` in genus `0` at places of any degree, from the codes of the divisors
`deg(P₀) Pᵢ − deg(Pᵢ) P₀`.** `pl` enumerates the places over `e` and infinity, `s₀` is one of
them, `dg` are their degrees, and the `i`-th entry of `Js` codes the divisor `wRel i` (`hIv`,
`hJv`). Genus `0` enters as `hg0`: every vector of weighted degree `0` is a relation. The residue
fields add no constants (`hres`). -/
theorem covers_g0_relUs_w (e : GPoly T.α) (S : Setup T.M θ k fs)
    (hsp : ⊤ ≤ Submodule.span (RatFunc T.K) (Set.range fun i : Fin (k + 1) ↦ θ ^ (i : ℕ)))
    {oW : Ord T.α} (G : Good T.M k oW) (Ob : Subalgebra T.K[X] L)
    (hO : ∀ x, x ∈ Ob ↔ x ∈ ordOf T.M θ k oW) (hOb : ∀ x, x ∈ Ob ↔ IsIntegral T.K[X] x)
    (hcl : ∀ x : L, IsIntegral T.K x → ∃ c : T.K, x = algebraMap T.K[X] L (C c))
    (hconstL : ∀ x : L, x′ = 0 → x ∈ Set.range (algebraMap T.K L))
    (hres : PlcResCl T.K L (tp e)) (Js : List (Idl T.α × Ord T.α))
    (hJ : ∀ J ∈ Js, RelCodeOk T k J) (pl : Fin Js.length ≃ Plc T.K L (tp e))
    (dg : Plc T.K L (tp e) → ℕ) (s0 : Plc T.K L (tp e)) (hs0 : dg s0 ≠ 0)
    (hg0 : ∀ v : Plc T.K L (tp e) → ℤ, ∑ i, (dg (pl i) : ℤ) * v (pl i) = 0 →
      IsRel (algebraMap T.K[X] L) (tp e) (plcOrd T.K L (tp e)) v)
    (hIv : ∀ i (hi : i < Js.length), ∀ x, x ∈ fracI T.M S G Ob hO Js[i].1 ↔
      ∀ v : HeightOneSpectrum (integralClosure T.K[X] L), v.valuation L x ≤
        exp (-finPart (wRel pl dg s0 i) v))
    (hJv : ∀ i (hi : i < Js.length), ∀ c : Fin (k + 1) → RatFunc T.K,
      InfBound (wRel pl dg s0 i)
        (∑ j, algebraMap (RatFunc T.K) L (c j) *
          vInf (M := T.M) (θ := θ) (k := k) (fs := fs) Js[i].2 j) ↔
        ∀ j, c j ∈ infRing T.K (RatFunc T.K)) :
    Covers T.M θ k e (relUs T.O (k + 1) fs oW Js) := by
  have : NzUnit T.K L := nzUnit_field
  let _ := Fintype.ofEquiv _ pl
  have hrel : ∀ i < Js.length, IsRel (algebraMap T.K[X] L) (tp e) (plcOrd T.K L (tp e))
      (wRel pl dg s0 i) := fun i _ ↦ hg0 _ (by
    rw [Equiv.sum_comp pl (fun t ↦ (dg t : ℤ) * wRel pl dg s0 i t)]; exact sum_wRel pl dg s0 i)
  obtain ⟨hok, hlen, hspec⟩ := relUs_spec T e S hsp G Ob hO hOb hcl Js hJ (wRel pl dg s0) hrel
    hIv hJv
  have hP := placeOrds_plc S (RatFunc T.K) hsp (tp e)
  refine covers_of_rel_plc_cl T e S hsp hcl hconstL hres _ hok (fun i hi ↦ (hspec i (hlen ▸ hi)).1)
    (rel := wRel pl dg s0) (fun i hi s ↦ (hspec i (hlen ▸ hi)).2 s) ?_
  rw [hlen]
  refine relSpan_of_wHyperplane hP (hcl_comp T hcl) (fun s a ha ↦ plcOrd_const _ s ha) dg s0 hs0
    hrel fun v hv ↦ ⟨dg s0, hs0, ?_⟩
  exact wHyperplane_of_base pl dg s0 (fun i s ↦ by
    simp only [wRel_of_lt pl dg s0 i.2, Fin.eta]; congr)
    v hv

end Codes

/-! ### Genus `0` at places of any degree, from the hypotheses of `decideL_spec` -/

section Decide

variable (T : CodeField) {L : Type} [Field L] [Differential L] [Algebra T.K[X] L]
  [FaithfulSMul T.K[X] L] [NoZeroSMulDivisors T.K[X] L] [Algebra T.K L] [IsScalarTower T.K T.K[X] L]
  [Algebra (RatFunc T.K) L] [IsScalarTower T.K[X] (RatFunc T.K) L]
  [FiniteDimensional (RatFunc T.K) L]
  [IsDedekindDomain (integralClosure T.K[X] L)] [IsFractionRing (integralClosure T.K[X] L) L]
  [IsDedekindDomain (integralClosure T.K[X] (AtInf L))]
  [IsFractionRing (integralClosure T.K[X] (AtInf L)) (AtInf L)]
  [Module.Finite T.K[X] (integralClosure T.K[X] (AtInf L))] {θ : L} {k : ℕ} {fs : Row T.α}

local notation "tp" => GPoly.toPoly T.M

open scoped Classical in
/-- **Genus `0` at places of any degree: the logarithms for `decideL_spec`.** Under the hypotheses
of `decideL_spec` (`hconst`, `S`, `hsp`, `hD`, `hcl`), with `Ō` the integral closure (`hOb`), the
genus-`0` check on the exponents of `rrLat` (`hI`, `hr`, `hgen`), residue fields of the places
over `e` and infinity of degrees `dg` with bases `r` (`hR`) that add no constants (`hres`), and the
codes `Js` of the divisors `deg(P₀) Pᵢ − deg(Pᵢ) P₀` (`hIv`, `hJv`), the functions `relUs` cover
the units away from `e`. -/
theorem covers_g0_weighted (W : GPoly T.α)
    (hconst : letI := ratFuncOfDeriv (tp W)
      ∀ a : RatFunc T.K, a′ = 0 → a ∈ Set.range (algebraMap T.K (RatFunc T.K)))
    (S : Setup T.M θ k fs)
    (hsp : ⊤ ≤ Submodule.span (RatFunc T.K) (Set.range fun i : Fin (k + 1) ↦ θ ^ (i : ℕ)))
    (hD : ∀ p : T.K[X], (algebraMap T.K[X] L p)′ =
      algebraMap T.K[X] L (implicitDeriv (tp W) p))
    (hcl : ∀ x : L, IsIntegral T.K x → ∃ c : T.K, x = algebraMap T.K[X] L (C c))
    (e : GPoly T.α) (he : tp e ≠ 0) {oW : Ord T.α} (G : Good T.M k oW)
    (Ob : Subalgebra T.K[X] L) (hO : ∀ x, x ∈ Ob ↔ x ∈ ordOf T.M θ k oW)
    (hOb : ∀ x, x ∈ Ob ↔ IsIntegral T.K[X] x)
    {oI o : Ord T.α} {es : List ℤ} (hI : infBasis T.O (k + 1) fs = some oI)
    (hr : rrLat T.O (k + 1) fs oW oI (idOne T.O (k + 1)) = some (o, es))
    (hgen : 1 ≤ ∑ i : Fin (k + 1), (es.getD i 0 + 1))
    (dg : Plc T.K L (tp e) → ℕ) (r : (s : Plc T.K L (tp e)) → Fin (dg s) → L)
    (hR : PlcResD T.K L (tp e) dg r) (hres : PlcResCl T.K L (tp e))
    (Js : List (Idl T.α × Ord T.α)) (hJ : ∀ J ∈ Js, RelCodeOk T k J)
    (pl : Fin Js.length ≃ Plc T.K L (tp e)) (s0 : Plc T.K L (tp e))
    (hIv : ∀ i (hi : i < Js.length), ∀ x, x ∈ fracI T.M S G Ob hO Js[i].1 ↔
      ∀ v : HeightOneSpectrum (integralClosure T.K[X] L), v.valuation L x ≤
        exp (-finPart (wRel pl dg s0 i) v))
    (hJv : ∀ i (hi : i < Js.length), ∀ c : Fin (k + 1) → RatFunc T.K,
      InfBound (wRel pl dg s0 i)
        (∑ j, algebraMap (RatFunc T.K) L (c j) *
          vInf (M := T.M) (θ := θ) (k := k) (fs := fs) Js[i].2 j) ↔
        ∀ j, c j ∈ infRing T.K (RatFunc T.K)) :
    Covers T.M θ k e (relUs T.O (k + 1) fs oW Js) := by
  have : NzUnit T.K L := nzUnit_field
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap T.K L).injective
  have hKL : ∀ c : T.K, algebraMap T.K L c = algebraMap T.K[X] L (C c) := fun c ↦
    IsScalarTower.algebraMap_apply T.K T.K[X] L c
  have : DifferentialAlgebra T.K L := ⟨fun c ↦ by rw [hKL, hKL, hD, implicitDeriv_C]⟩
  let _ : Differential (RatFunc T.K) := ratFuncOfDeriv (tp W)
  have : DifferentialAlgebra (RatFunc T.K) L := differentialAlgebra_ratFunc _ hD
  have : IsScalarTower T.K (RatFunc T.K) L := IsScalarTower.of_algebraMap_eq fun c ↦ by
    rw [hKL, IsScalarTower.algebraMap_apply T.K[X] (RatFunc T.K) L, RatFunc.algebraMap_C]; rfl
  have hconstL : ∀ x : L, x′ = 0 → x ∈ Set.range (algebraMap T.K L) :=
    constL_of (F := RatFunc T.K) hconst hcl
  have hsep : Algebra.IsSeparable (RatFunc T.K) L := Algebra.IsSeparable.of_integral _ _
  exact covers_g0_relUs_w T e S hsp G Ob hO hOb hcl hconstL hres Js hJ pl dg s0
    (hR.res.ne_zero s0)
    (fun v hv ↦ isRel_of_rrLat_d (RatFunc T.K) S hsp G Ob hO hOb hcl he hR hI hr hgen pl v hv)
    hIv hJv

end Decide

end VerifiedRisch.R2
