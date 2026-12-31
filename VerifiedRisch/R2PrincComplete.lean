import VerifiedRisch.R2Princ
import VerifiedRisch.R2AnsOrd

/-!
# The principality test finds every generator (milestone 2, step 6e, bridge T2c)

`Setup.isIntegral_of_reg`: a function with no pole anywhere (integral over `K[t]`, order `≥ 0`
along every branch above infinity) is algebraic over `K` (RTB's `algebraic_of_regular`).

`princGen_complete`: if the ideal is `u Ō` for a function `u` of order `0` along every branch
above infinity, `princGen` returns a generator. Proof: `u` lies in `L(I)`, so some exponent
`eᵢ ≥ 0`; if every `eᵢ ≠ 0`, some `eᵢ ≥ 1`, and then `wᵢ/u` and `t wᵢ/u` have no pole anywhere,
so both are algebraic over `K` and so is `t`, which is transcendental.
-/

open Polynomial HahnSeries Curves Differential IntermediateField

namespace VerifiedRisch.R2

set_option linter.unusedSectionVars false

open GPoly Ech Round2

variable {α K : Type*} [Field K] [CharZero K] [Differential K] {O : COps α} {M : CField α K O}
variable {L : Type*} [Field L] [CharZero L] [Algebra K[X] L] [FaithfulSMul K[X] L]
  [NoZeroSMulDivisors K[X] L] [Algebra K L] [IsScalarTower K K[X] L] {θ : L} {k : ℕ}
  {fs : Row α}

/-- **No pole anywhere ⇒ algebraic over the constants.** -/
theorem Setup.isIntegral_of_reg (S : Setup M θ k fs) (v : K⟮(S.curve fs).x⟯⟮(S.curve fs).y⟯)
    (hfin : IsIntegral K[X] (v : L))
    (hinf : ∀ β : IBr (S.curve fs) (AlgebraicClosure K), 0 ≤ (β.emb v).order) :
    IsIntegral K (v : L) := by
  have h1 := (S.isIntegral_iff_regular fs (AlgebraicClosure K) v).1 hfin
  have h2 : (S.curve fs).RegularInf (AlgebraicClosure K) v := fun N hN l hl r hr ↦
    hinf ⟨N, hN, r, (S.curve fs).root_of_mem hl hr⟩
  obtain ⟨M0, hM, hev⟩ := (S.curve fs).algebraic_of_regular v h1 h2
  exact ⟨M0, hM, by rwa [aeval_def] at hev⟩

/-- **`t` is not algebraic over `K`.** -/
lemma Setup.not_isIntegral_t (S : Setup M θ k fs) : ¬ IsIntegral K (algebraMap K[X] L X) := by
  intro h
  exact (S.curve fs).htr h.isAlgebraic

variable (F : Type*) [Field F] [Algebra K[X] F] [IsFractionRing K[X] F] [Algebra F L]
  [IsScalarTower K[X] F L] [Algebra.IsSeparable F L]
variable (S : Setup M θ k fs)
  (hsp : ⊤ ≤ Submodule.span F (Set.range fun i : Fin (k + 1) ↦ θ ^ (i : ℕ)))
  {oW : Ord α} (G : Good M k oW) (Ob : Subalgebra K[X] L) (hO : ∀ x, x ∈ Ob ↔ x ∈ ordOf M θ k oW)

include hO in
/-- Elements of the order are integral over `K[t]`. -/
lemma isIntegral_of_mem_Ob {x : L} (hx : x ∈ Ob) : IsIntegral K[X] x := by
  have hfg : Ob.toSubmodule.FG := by
    have : Ob.toSubmodule = ordOf M θ k oW := Submodule.ext fun y ↦ hO y
    rw [this, ordOf]
    exact Submodule.fg_span (Set.finite_range _)
  exact IsIntegral.of_mem_of_fg Ob hfg x hx

/-- The order of `a/u` along a branch, when `u` has order `0` there. -/
lemma order_div_nonneg {K' : Type*} [Field K'] (a u : LaurentSeries K') (hu : u ≠ 0)
    (hu0 : u.order = 0) (ha : 0 ≤ a.order) : 0 ≤ (a * u⁻¹).order := by
  rcases eq_or_ne a 0 with rfl | ha0
  · rw [zero_mul, order_zero]
  have hm := order_mul (mul_ne_zero ha0 (inv_ne_zero hu)) hu
  rw [mul_assoc, inv_mul_cancel₀ hu, mul_one, hu0, add_zero] at hm
  rw [← hm]; exact ha

include hsp hO in
/-- **Completeness of the principality test.** If `I = u Ō` with `u` of order `0` along every
branch above infinity, `princGen` finds a generator. -/
theorem princGen_complete {oI : Ord α} (hI : infBasis O (k + 1) fs = some oI) {I : Idl α}
    (hIr : RowsOK M (k + 1) I) (hl : I.2.length = k + 1) (hd : toPoly M I.1 ≠ 0)
    (hq : (matOf M (k + 1) I.2).det ≠ 0) (u : K⟮(S.curve fs).x⟯⟮(S.curve fs).y⟯) (hu : u ≠ 0)
    (hgen : ∀ x, x ∈ fracI M S G Ob hO I ↔ x * (u : L)⁻¹ ∈ Ob)
    (hinf : ∀ β : IBr (S.curve fs) (AlgebraicClosure K), (β.emb u).order = 0) :
    ∃ g, princGen O (k + 1) fs oW oI I = some (some g) := by
  classical
  obtain ⟨o, es, hr, hlen, -, hsp', hli, hrr⟩ := rrLat_spec F S hsp G Ob hO hI hIr hl hd hq
  simp only [princGen, hr, Option.map_some, Option.some.injEq, Option.map_eq_some_iff]
  by_contra hno
  have hall : ∀ i : Fin (k + 1), es.getD i 0 ≠ 0 := by
    intro i h0
    have hi : (i : ℕ) < es.length := by rw [hlen]; exact i.2
    have hfind : (es.findIdx? (· == 0)).isSome := by
      rw [List.findIdx?_isSome, List.any_eq_true]
      exact ⟨_, List.getElem_mem hi, by rw [List.getD_eq_getElem _ _ hi] at h0; simp [h0]⟩
    obtain ⟨j, hj⟩ := Option.isSome_iff_exists.1 hfind
    exact hno ⟨_, j, hj, rfl⟩
  have hu' : (u : L) ≠ 0 := fun h ↦ hu (Subtype.ext h)
  -- `u` lies in `L(I)`
  have huI : (u : L) ∈ fracI M S G Ob hO I := by
    rw [hgen, mul_inv_cancel₀ hu']; exact Ob.one_mem
  have huinf : IntInf K L (u : L) :=
    S.intInf_of_regInf (AlgebraicClosure K) u fun β ↦ (hinf β).symm.le
  obtain ⟨p, hp, hsum⟩ := (hrr _).1 ⟨huI, huinf⟩
  obtain ⟨i, hpi⟩ : ∃ i, p i ≠ 0 := by
    by_contra h; push Not at h
    exact hu' (by rw [hsum]; exact Finset.sum_eq_zero fun i _ ↦ by rw [h i, map_zero, zero_mul])
  have he1 : 1 ≤ es.getD i 0 := by
    have := (hp i).resolve_left hpi
    have := hall i
    omega
  -- `wᵢ` and `t wᵢ` lie in `I` and are integral at infinity
  set w := wv M θ k o i
  have hw0 : w ≠ 0 := hli.ne_zero i
  have hmem : ∀ c : K[X], algebraMap K[X] L c * w ∈ fracI M S G Ob hO I := fun c ↦ by
    rw [← hsp', ← Algebra.smul_def]
    exact Submodule.smul_mem _ c (Submodule.subset_span ⟨i, rfl⟩)
  have hinfc : ∀ c : K[X], (c.natDegree : ℤ) ≤ es.getD i 0 →
      IntInf K L (algebraMap K[X] L c * w) := fun c hc ↦ by
    refine ((hrr _).2 ⟨Pi.single i c, fun j ↦ ?_, ?_⟩).2
    · rcases eq_or_ne j i with rfl | hj
      · right; rw [Pi.single_eq_same]; exact hc
      · left; rw [Pi.single_eq_of_ne hj]
    · rw [Finset.sum_eq_single i (fun j _ hj ↦ by rw [Pi.single_eq_of_ne hj, map_zero, zero_mul])
        (fun h ↦ absurd (Finset.mem_univ i) h), Pi.single_eq_same]
  -- `c wᵢ / u` has no pole anywhere, for `c = 1, t`
  have hreg : ∀ c : K[X], (c.natDegree : ℤ) ≤ es.getD i 0 →
      IsIntegral K (algebraMap K[X] L c * w * (u : L)⁻¹) := fun c hc ↦ by
    set v : K⟮(S.curve fs).x⟯⟮(S.curve fs).y⟯ :=
      ⟨algebraMap K[X] L c, S.alg_mem fs c⟩ * S.wvF fs o i * u⁻¹
    have hv : (v : L) = algebraMap K[X] L c * w * (u : L)⁻¹ := by
      simp only [v, IntermediateField.coe_mul, IntermediateField.coe_inv]; rfl
    rw [← hv]
    refine S.isIntegral_of_reg v ?_ fun β ↦ ?_
    · rw [hv]; exact isIntegral_of_mem_Ob Ob hO ((hgen _).1 (hmem c))
    · have hcw := S.ord_nonneg_of_intInf fs β
        (⟨algebraMap K[X] L c, S.alg_mem fs c⟩ * S.wvF fs o i) (hinfc c hc)
      have hbu : β.emb u ≠ 0 := (map_ne_zero_iff _ β.emb.injective).2 hu
      simp only [v, map_mul, map_inv₀] at hcw ⊢
      exact order_div_nonneg _ _ hbu (hinf β) hcw
  have h1 := hreg 1 (by rw [natDegree_one]; omega)
  have hX := hreg X (by rw [natDegree_X]; exact_mod_cast he1)
  rw [map_one, one_mul] at h1
  have hz : w * (u : L)⁻¹ ≠ 0 := mul_ne_zero hw0 (inv_ne_zero hu')
  apply S.not_isIntegral_t
  have hinv : IsIntegral K (w * (u : L)⁻¹)⁻¹ :=
    (isAlgebraic_iff_isIntegral.1 (IsAlgebraic.inv_iff.2 h1.isAlgebraic))
  have := hX.mul hinv
  rwa [mul_assoc (algebraMap K[X] L X) w, mul_assoc (algebraMap K[X] L X), mul_inv_cancel₀ hz,
    mul_one] at this

end VerifiedRisch.R2
