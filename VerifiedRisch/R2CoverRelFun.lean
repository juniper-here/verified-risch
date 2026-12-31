import VerifiedRisch.R2CoverPlaces
import VerifiedRisch.R2PrincComplete
import VerifiedRisch.R2Decide

/-!
# Functions for relations, by the principality test

A relation between the places over `e` and infinity is the order vector `r` of a unit `u` away from
`e`. Its divisor is given by two codes: an ideal code `I` of the finite part (the `x` with
`ord_v x ≥ r_v` at every finite place, `r_v = 0` away from `e`), and a lattice code `oJ` at
infinity of the part at infinity (`InfBound r`: order `≥ r_P` at the places `P` over infinity).
`princGen` with the lattice `oJ` in place of `infBasis`'s order finds a function with exactly the
orders `r`:

* `princGen_of`: if `I = u Ō` and `oJ` codes "`x / u` has no pole at infinity", `princGen`
  returns a code of `c u` with `c ∈ K*`. The elements of `I` with that property are the constant
  multiples of `u`; so some exponent of the normal basis is `0` (were it `≥ 1`, `t` would be a
  constant), and its basis vector is a nonzero multiple of `u`;
* `fracI_eq_of_val`: `I = u Ō` follows from `I = {x : v(x) ≤ v(u) at every finite place}` when `Ō`
  is the integral closure; `infBound_iff` is the same at infinity;
* **`relFun_spec`**: `relFun` (the generator, as a code) has the orders `r` of the relation. For a
  relation without part at infinity, `oJ` can be `infBasis`'s order (`infBound_infBasis`);
* **`covers_relUs`**: `relUs` (one generator per relation) gives `Covers`, from: the relations span
  all relations modulo torsion (`RelSpan`), every place over `e` and infinity has residue field `K`
  (`PlcResK`), and the codes of the relations.

What is assumed of the codes (`hIv`, `hJv`) is the interface to the computation of the prime
ideals over `e` and over infinity.
-/

open Polynomial Differential IsDedekindDomain WithZero HahnSeries Curves IntermediateField

set_option linter.unusedSectionVars false

namespace VerifiedRisch.R2

open GPoly Ech Round2

/-! ### The code -/

section Code

variable {α : Type*} (O : COps α)

/-- **The function of a relation**: the generator that `princGen` finds for the ideal code `I` of
its divisor (`1` if there is none). -/
def relFun (n : ℕ) (fs : Row α) (oW oI : Ord α) (I : Idl α) : El α :=
  match princGen O n fs oW oI I with
  | some (some g) => g
  | _ => ([O.one], [[O.one]])

/-- **The functions of a list of relations**, from the codes of their divisors: for each, the
ideal code `I` of the finite part and the lattice code `oJ` of the part at infinity. -/
def relUs (n : ℕ) (fs : Row α) (oW : Ord α) (Js : List (Idl α × Ord α)) : List (El α) :=
  Js.map fun J ↦ relFun O n fs oW J.2 J.1

lemma relFun_of_some {n : ℕ} {fs : Row α} {oW oI : Ord α} {I : Idl α} {g : El α}
    (h : princGen O n fs oW oI I = some (some g)) : relFun O n fs oW oI I = g := by
  simp [relFun, h]

end Code

/-! ### What `princGen` returns -/

section Gen

variable {α K : Type*} [Field K] [CharZero K] [Differential K] {O : COps α} {M : CField α K O}
variable {L : Type*} [Field L] [CharZero L] [Differential L] [Algebra K[X] L]
  [FaithfulSMul K[X] L] [NoZeroSMulDivisors K[X] L] [Algebra K L] [IsScalarTower K K[X] L]
  [DifferentialAlgebra K L]
  {θ : L} {k : ℕ} {fs : Row α}
variable (F : Type*) [Field F] [Algebra K[X] F] [IsFractionRing K[X] F] [Algebra F L]
  [IsScalarTower K[X] F L] [Algebra.IsSeparable F L]
variable (S : Setup M θ k fs)
  (hsp : ⊤ ≤ Submodule.span F (Set.range fun i : Fin (k + 1) ↦ θ ^ (i : ℕ)))
  {oW : Ord α} (G : Good M k oW) (Ob : Subalgebra K[X] L) (hO : ∀ x, x ∈ Ob ↔ x ∈ ordOf M θ k oW)

include hsp in
/-- **The principality test on `u Ō`, for any lattice at infinity.** `oJ` is a lattice at
infinity with predicate `Q` (`hv`, as in `rrLat_spec_of`), the ideal is `I = u Ō`, and `Q x` says
that `x / u` has no pole at infinity. Then `princGen` returns a code of `c u` with `c ∈ K*`.

The elements `x` of `I` with `Q x` are the constant multiples of `u` (`x / u` has no pole
anywhere). `u` is one of them, so some exponent `eᵢ` is `≥ 0`; it is `0`, since otherwise `wᵢ` and
`t wᵢ` would both be constant multiples of `u`, and `t` would be a constant. So `princGen` finds a
basis vector of exponent `0`, which is then a nonzero constant multiple of `u`. -/
theorem princGen_of (hcl : ∀ x : L, IsIntegral K x → ∃ c : K, x = algebraMap K[X] L (C c))
    {oJ : Ord α} (hJd : toPoly M oJ.1 ≠ 0)
    (hli : ∀ g : Fin (k + 1) → F,
      ∑ j, algebraMap F L (g j) * vInf (M := M) (θ := θ) (k := k) (fs := fs) oJ j = 0 →
        ∀ j, g j = 0)
    (Q : L → Prop) (hv : ∀ c : Fin (k + 1) → F,
      Q (∑ j, algebraMap F L (c j) * vInf (M := M) (θ := θ) (k := k) (fs := fs) oJ j) ↔
        ∀ j, c j ∈ infRing K F) {I : Idl α}
    (hIr : RowsOK M (k + 1) I) (hl : I.2.length = k + 1) (hd : toPoly M I.1 ≠ 0)
    (hq : (matOf M (k + 1) I.2).det ≠ 0) {u : L} (hu : u ≠ 0)
    (hgen : ∀ x, x ∈ fracI M S G Ob hO I ↔ x * u⁻¹ ∈ Ob)
    (hQ : ∀ x, Q x ↔ IntInf K L (x * u⁻¹)) :
    ∃ g, princGen O (k + 1) fs oW oJ I = some (some g) ∧ ElOk M k g ∧
      ∃ c : K, c ≠ 0 ∧ esem M θ k g = algebraMap K[X] L (C c) * u := by
  classical
  obtain ⟨o, es, hr, hlen, ⟨ho1, ho2, ho3⟩, hsp', hli', hrr⟩ :=
    rrLat_spec_of F S G Ob hO hJd hli Q hv hIr hl hd hq
  -- the elements of `L(D)` are constant multiples of `u`
  have hK : ∀ x, x ∈ fracI M S G Ob hO I → Q x → IsIntegral K (x * u⁻¹) := fun x hx hQx ↦
    S.isIntegral_K_of_intInf fs ⟨_, S.mem_ff fs F hsp _⟩
      (isIntegral_of_mem_Ob Ob hO ((hgen x).1 hx)) ((hQ x).1 hQx)
  have hmem : ∀ (i : Fin (k + 1)) (c : K[X]), (c.natDegree : ℤ) ≤ es.getD i 0 →
      algebraMap K[X] L c * wv M θ k o i ∈ fracI M S G Ob hO I ∧
        Q (algebraMap K[X] L c * wv M θ k o i) := fun i c hc ↦ by
    refine (hrr _).2 ⟨Pi.single i c, fun j ↦ ?_, ?_⟩
    · rcases eq_or_ne j i with rfl | hj
      · right; rw [Pi.single_eq_same]; exact hc
      · left; rw [Pi.single_eq_of_ne hj]
    · rw [Finset.sum_eq_single i (fun j _ hj ↦ by rw [Pi.single_eq_of_ne hj, map_zero, zero_mul])
        (fun h ↦ absurd (Finset.mem_univ i) h), Pi.single_eq_same]
  -- `u` lies in `L(D)`, so some exponent is `≥ 0`
  have huD : u ∈ fracI M S G Ob hO I ∧ Q u :=
    ⟨by rw [hgen, mul_inv_cancel₀ hu]; exact Ob.one_mem,
      by rw [hQ, mul_inv_cancel₀ hu]; exact intInf_of_isIntegral_K isIntegral_one⟩
  obtain ⟨p, hp, hsum⟩ := (hrr u).1 huD
  obtain ⟨i, hpi⟩ : ∃ i, p i ≠ 0 := by
    by_contra h; push Not at h
    exact hu (by rw [hsum]; exact Finset.sum_eq_zero fun i _ ↦ by rw [h i, map_zero, zero_mul])
  have hw0 : wv M θ k o i ≠ 0 := hli'.ne_zero i
  -- that exponent is `0`
  have he : es.getD i 0 = 0 := by
    have h0 : (0 : ℤ) ≤ es.getD i 0 := le_trans (Nat.cast_nonneg _) ((hp i).resolve_left hpi)
    by_contra hne
    have h1 := hK _ (hmem i 1 (by rw [natDegree_one]; omega)).1 (hmem i 1 (by
      rw [natDegree_one]; omega)).2
    have hX := hK _ (hmem i X (by rw [natDegree_X]; omega)).1 (hmem i X (by
      rw [natDegree_X]; omega)).2
    rw [map_one, one_mul] at h1
    have hz : wv M θ k o i * u⁻¹ ≠ 0 := mul_ne_zero hw0 (inv_ne_zero hu)
    apply S.not_isIntegral_t
    have hinv : IsIntegral K (wv M θ k o i * u⁻¹)⁻¹ :=
      isAlgebraic_iff_isIntegral.1 (IsAlgebraic.inv_iff.2 h1.isAlgebraic)
    have := hX.mul hinv
    rwa [mul_assoc (algebraMap K[X] L X) (wv M θ k o i), mul_assoc (algebraMap K[X] L X),
      mul_inv_cancel₀ hz, mul_one] at this
  -- `princGen` finds a basis vector of exponent `0`
  have hi : (i : ℕ) < es.length := by rw [hlen]; exact i.2
  have hfind : (es.findIdx? (· == 0)).isSome := by
    rw [List.findIdx?_isSome, List.any_eq_true]
    exact ⟨_, List.getElem_mem hi, by rw [List.getD_eq_getElem _ _ hi] at he; simp [he]⟩
  obtain ⟨j, hj⟩ := Option.isSome_iff_exists.1 hfind
  obtain ⟨hjl, hj0, -⟩ := List.findIdx?_eq_some_iff_getElem.1 hj
  have hjk : j < k + 1 := hlen ▸ hjl
  have hes : es.getD j 0 = 0 := by
    rw [List.getD_eq_getElem _ _ hjl]; simpa using hj0
  have hwv : esem M θ k (o.1, o.2.getD j []) = wv M θ k o ((⟨j, hjk⟩ : Fin (k + 1)) : ℕ) := by
    show _ = wv M θ k o j
    rw [esem_eq_div, wv_eq_inv, div_eq_mul_inv, mul_comm]
  refine ⟨(o.1, o.2.getD j []), by simp [princGen, hr, hj], ⟨ho1, ho3 _ ?_⟩, ?_⟩
  · rw [List.getD_eq_getElem _ _ (by rw [ho2]; exact hjk)]; exact List.getElem_mem _
  · have hD := hmem ⟨j, hjk⟩ 1 (by rw [natDegree_one]; exact hes.symm.le)
    rw [map_one, one_mul] at hD
    obtain ⟨c, hc⟩ := hcl _ (hK _ hD.1 hD.2)
    have hwj := hli'.ne_zero (⟨j, hjk⟩ : Fin (k + 1))
    refine ⟨c, fun h0 ↦ hwj ?_, ?_⟩
    · rw [h0, C_0, map_zero] at hc
      simpa [hu] using hc
    · rw [hwv, ← hc, mul_assoc, inv_mul_cancel₀ hu, mul_one]

include hO in
/-- **`I = u Ō` from valuations**, when `Ō` is the integral closure: `I` is the set of `x` with
`v(x) ≤ v(u)` at every finite place. -/
lemma fracI_eq_of_val [IsDedekindDomain (integralClosure K[X] L)]
    [IsFractionRing (integralClosure K[X] L) L]
    (hOb : ∀ x, x ∈ Ob ↔ IsIntegral K[X] x) {I : Idl α} {u : L} (hu : u ≠ 0)
    (hI : ∀ x, x ∈ fracI M S G Ob hO I ↔
      ∀ v : HeightOneSpectrum (integralClosure K[X] L), v.valuation L x ≤ v.valuation L u)
    (x : L) : x ∈ fracI M S G Ob hO I ↔ x * u⁻¹ ∈ Ob := by
  have hvu : ∀ v : HeightOneSpectrum (integralClosure K[X] L), v.valuation L u ≠ 0 := fun v ↦
    (Valuation.ne_zero_iff _).2 hu
  rw [hI, hOb]
  constructor
  · intro h
    obtain ⟨b, hb⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one
      (R := integralClosure K[X] L) L (x * u⁻¹) fun v ↦ by
        rw [map_mul, map_inv₀, mul_inv_le_iff₀ (zero_lt_iff.2 (hvu v)), one_mul]; exact h v
    rw [← hb]; exact b.2
  · intro h v
    have h1 := v.valuation_le_one (K := L) (⟨_, h⟩ : integralClosure K[X] L)
    change v.valuation L (x * u⁻¹) ≤ 1 at h1
    rwa [map_mul, map_inv₀, mul_inv_le_iff₀ (zero_lt_iff.2 (hvu v)), one_mul] at h1

end Gen

/-! ### Relation vectors -/

section Rel

variable {α K : Type*} [Field K] [CharZero K] [Differential K] {O : COps α} {M : CField α K O}
variable {L : Type*} [Field L] [CharZero L] [Differential L] [Algebra K[X] L]
  [FaithfulSMul K[X] L] [NoZeroSMulDivisors K[X] L] [Algebra K L] [IsScalarTower K K[X] L]
  [DifferentialAlgebra K L] {θ : L} {k : ℕ} {fs : Row α}
  [IsDedekindDomain (integralClosure K[X] L)] [IsFractionRing (integralClosure K[X] L) L]
  [IsDedekindDomain (integralClosure K[X] (AtInf L))]
  [IsFractionRing (integralClosure K[X] (AtInf L)) (AtInf L)]
  [Module.Finite K[X] (integralClosure K[X] (AtInf L))]
variable (F : Type*) [Field F] [Algebra K[X] F] [IsFractionRing K[X] F] [Algebra F L]
  [IsScalarTower K[X] F L] [Algebra.IsSeparable F L]
variable (S : Setup M θ k fs)
  (hsp : ⊤ ≤ Submodule.span F (Set.range fun i : Fin (k + 1) ↦ θ ^ (i : ℕ)))
  {oW : Ord α} (G : Good M k oW) (Ob : Subalgebra K[X] L) (hO : ∀ x, x ∈ Ob ↔ x ∈ ordOf M θ k oW)

open scoped Classical in
/-- The finite part of a vector on the places over `e` and infinity, at every finite place
(`0` away from `e`). -/
noncomputable def finPart {e : K[X]} (r : Plc K L e → ℤ)
    (v : HeightOneSpectrum (integralClosure K[X] L)) : ℤ :=
  if hv : algebraMap K[X] (integralClosure K[X] L) e ∈ v.asIdeal then r (.inl ⟨v, hv⟩) else 0

/-- **The part at infinity of a vector, as pole bounds**: `x` has order `≥ r_P` at every place `P`
over infinity. A lattice code `oJ` of this part is one with `InfBound r (Σ c_j v_j)` exactly when
no `c_j` has a pole at infinity (`relFun_spec`'s `hJv`). -/
def InfBound {e : K[X]} (r : Plc K L e → ℤ) (x : L) : Prop :=
  ∀ v (hv : AtZ v), plcVal K L e (.inr ⟨v, hv⟩) x ≤ exp (-r (.inr ⟨v, hv⟩))

/-- A nonzero constant is a unit away from every `e`. -/
lemma awayUnit_C (e : K[X]) {c : K} (hc : c ≠ 0) :
    AwayUnit (algebraMap K[X] L) e (algebraMap K[X] L (C c)) := by
  have h1 : algebraMap K[X] L (C c) * algebraMap K[X] L (C c⁻¹) = 1 := by
    rw [← map_mul, ← C_mul, mul_inv_cancel₀ hc, C_1, map_one]
  refine ⟨left_ne_zero_of_mul_eq_one h1, awayInt_base _ e _, ?_⟩
  rw [inv_eq_of_mul_eq_one_right h1]
  exact awayInt_base _ e _

/-- The valuation from the order. -/
lemma val_eq_exp_of_neg_log {x : ℤᵐ⁰} (hx : x ≠ 0) {r : ℤ} (h : -log x = r) : x = exp (-r) := by
  rw [← h, neg_neg, exp_log hx]

/-- **Pole bounds at infinity are "no pole of `x / u`"** when `u` has the orders `r`. -/
lemma infBound_iff {e : K[X]} {r : Plc K L e → ℤ} {u : L} (hu : u ≠ 0)
    (hur : ∀ s, plcOrd K L e s u = r s) (x : L) :
    InfBound r x ↔ IntInf K L (x * u⁻¹) := by
  have hval : ∀ s, plcVal K L e s u = exp (-r s) := fun s ↦
    val_eq_exp_of_neg_log ((Valuation.ne_zero_iff _).2 hu) (by rw [← plcOrd_eq]; exact hur s)
  have hpos : ∀ s, 0 < plcVal K L e s u := fun s ↦ zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hu)
  have hq : ∀ s, plcVal K L e s (x * u⁻¹) ≤ 1 ↔ plcVal K L e s x ≤ exp (-r s) := fun s ↦ by
    rw [map_mul, map_inv₀, mul_inv_le_iff₀ (hpos s), one_mul, hval s]
  constructor
  · intro h
    exact intInf_of_val fun v hv ↦ (hq (.inr ⟨v, hv⟩)).2 (h v hv)
  · intro h v hv
    exact (hq (.inr ⟨v, hv⟩)).1 (val_le_one_of_intInf h v hv)

omit [Algebra.IsSeparable F L] in
/-- **The basis of a lattice code at infinity is independent**: a relation `Σ g_j v_j = 0` with
`g_j ≠ 0` would give `Σ (t g_i / g_j) v_i = 0`, so `t` would have no pole at infinity. -/
lemma li_of_infBound {e : K[X]} {r : Plc K L e → ℤ} {oJ : Ord α}
    (hJv : ∀ c : Fin (k + 1) → F,
      InfBound r (∑ j, algebraMap F L (c j) * vInf (M := M) (θ := θ) (k := k) (fs := fs) oJ j) ↔
        ∀ j, c j ∈ infRing K F)
    (g : Fin (k + 1) → F)
    (h : ∑ j, algebraMap F L (g j) * vInf (M := M) (θ := θ) (k := k) (fs := fs) oJ j = 0)
    (j : Fin (k + 1)) : g j = 0 := by
  by_contra hj
  have h0 : InfBound r (∑ i, algebraMap F L (tE K F / g j * g i) *
      vInf (M := M) (θ := θ) (k := k) (fs := fs) oJ i) := by
    simp_rw [map_mul, mul_assoc, ← Finset.mul_sum, h, mul_zero]
    intro v hv
    rw [map_zero]; exact zero_le
  have := (hJv _).1 h0 j
  rw [div_mul_cancel₀ _ hj] at this
  exact tE_pow_not_mem (K := K) (E := F) one_pos (by rwa [pow_one])

include S hsp in
/-- **The order at infinity codes the relations without part at infinity**: `infBasis`'s lattice
satisfies `relFun_spec`'s `hJv` for every `r` that vanishes at the places over infinity. -/
theorem infBound_infBasis {oI : Ord α} (hI : infBasis O (k + 1) fs = some oI) {e : K[X]}
    {r : Plc K L e → ℤ} (hr0 : ∀ v (hv : AtZ v), r (.inr ⟨v, hv⟩) = 0) :
    toPoly M oI.1 ≠ 0 ∧ ∀ c : Fin (k + 1) → F,
      InfBound r (∑ j, algebraMap F L (c j) * vInf (M := M) (θ := θ) (k := k) (fs := fs) oI j) ↔
        ∀ j, c j ∈ infRing K F := by
  obtain ⟨oI', hI', ObI, II, hPI⟩ := infBasis_spec M F S hsp
  rw [hI, Option.some.injEq] at hI'
  subst hI'
  refine ⟨II.good.d0, fun c ↦ ?_⟩
  rw [← intInf_coord_iff F S hsp II hPI]
  have h1 : ∀ v (hv : AtZ v), exp (-r (.inr ⟨v, hv⟩)) = 1 := fun v hv ↦ by
    rw [hr0 v hv, neg_zero, exp_zero]
  constructor
  · intro h; exact intInf_of_val fun v hv ↦ (h1 v hv) ▸ h v hv
  · intro h v hv; rw [h1 v hv]; exact val_le_one_of_intInf h v hv

include hsp hO in
/-- **The function of a relation vector.** If `r` is a relation (`IsRel`), `I` is an ideal code of
its finite part (`hIv`: `x ∈ I` iff `v(x) ≤ exp(−r_v)` at every finite place) and `oJ` a lattice
code of its part at infinity (`hJv`), then `relFun` returns a code of a unit away from `e` with
order vector exactly `r`. `Ō` must be the integral closure (`hOb`) and `K` the constants algebraic
in `L` (`hcl`). For a relation without part at infinity, `oJ` can be `infBasis`'s lattice
(`infBound_infBasis`). -/
theorem relFun_spec (e : K[X])
    (hcl : ∀ x : L, IsIntegral K x → ∃ c : K, x = algebraMap K[X] L (C c))
    (hOb : ∀ x, x ∈ Ob ↔ IsIntegral K[X] x) {oJ : Ord α} (hJd : toPoly M oJ.1 ≠ 0) {I : Idl α}
    (hIr : RowsOK M (k + 1) I) (hl : I.2.length = k + 1) (hd : toPoly M I.1 ≠ 0)
    (hq : (matOf M (k + 1) I.2).det ≠ 0) {r : Plc K L e → ℤ}
    (hr : IsRel (algebraMap K[X] L) e (plcOrd K L e) r)
    (hIv : ∀ x, x ∈ fracI M S G Ob hO I ↔
      ∀ v : HeightOneSpectrum (integralClosure K[X] L), v.valuation L x ≤ exp (-finPart r v))
    (hJv : ∀ c : Fin (k + 1) → F,
      InfBound r (∑ j, algebraMap F L (c j) * vInf (M := M) (θ := θ) (k := k) (fs := fs) oJ j) ↔
        ∀ j, c j ∈ infRing K F) :
    ElOk M k (relFun O (k + 1) fs oW oJ I) ∧
      AwayUnit (algebraMap K[X] L) e (esem M θ k (relFun O (k + 1) fs oW oJ I)) ∧
      ∀ s, plcOrd K L e s (esem M θ k (relFun O (k + 1) fs oW oJ I)) = r s := by
  classical
  obtain ⟨u, hu, hur⟩ := hr
  have hfin : ∀ v : HeightOneSpectrum (integralClosure K[X] L),
      v.valuation L u = exp (-finPart r v) := fun v ↦ by
    have hv0 : v.valuation L u ≠ 0 := (Valuation.ne_zero_iff _).2 hu.1
    by_cases hv : algebraMap K[X] (integralClosure K[X] L) e ∈ v.asIdeal
    · rw [finPart, dif_pos hv]
      exact val_eq_exp_of_neg_log hv0 (hur (.inl ⟨v, hv⟩))
    · rw [finPart, dif_neg hv, neg_zero, exp_zero]
      have h1 := hu.2.1.val_le_one v hv
      have h2 := hu.2.2.val_le_one v hv
      rw [map_inv₀] at h2
      exact le_antisymm h1 (by
        by_contra hlt; push Not at hlt
        exact absurd h2 (not_le.2 (one_lt_inv_iff₀.2 ⟨zero_lt_iff.2 hv0, hlt⟩)))
  have hgen := fracI_eq_of_val S G Ob hO hOb hu.1 fun x ↦ by
    rw [hIv]; simp_rw [hfin]
  obtain ⟨g, hg, hok, c, hc0, hgc⟩ := princGen_of F S hsp G Ob hO hcl hJd (li_of_infBound F hJv)
    (InfBound r) hJv hIr hl hd hq hu.1 hgen (infBound_iff hu.1 hur)
  rw [relFun_of_some _ hg]
  have hC := awayUnit_C (L := L) e hc0
  refine ⟨hok, hgc ▸ hC.mul hu, fun s ↦ ?_⟩
  rw [hgc, (placeOrds_plc S F hsp e).1 s _ _ hC.1 hu.1, plcOrd_const e s hc0, zero_add, hur s]

end Rel

/-! ### `Covers` from the codes of the relations -/

section Codes

variable (T : CodeField) {L : Type} [Field L] [Differential L] [CharZero L] [Algebra T.K[X] L]
  [FaithfulSMul T.K[X] L] [NoZeroSMulDivisors T.K[X] L] [Algebra T.K L]
  [IsScalarTower T.K T.K[X] L]
  [Algebra (RatFunc T.K) L] [IsScalarTower T.K[X] (RatFunc T.K) L]
  [FiniteDimensional (RatFunc T.K) L] [DifferentialAlgebra T.K L]
  [IsDedekindDomain (integralClosure T.K[X] L)] [IsFractionRing (integralClosure T.K[X] L) L]
  [IsDedekindDomain (integralClosure T.K[X] (AtInf L))]
  [IsFractionRing (integralClosure T.K[X] (AtInf L)) (AtInf L)]
  [Module.Finite T.K[X] (integralClosure T.K[X] (AtInf L))] {θ : L} {k : ℕ} {fs : Row T.α}

local notation "tp" => GPoly.toPoly T.M

/-- The shape of a relation's codes: an ideal code (rows over `K[t]`, a nonzero denominator, a
nonsingular matrix) and a lattice code at infinity with a nonzero denominator. -/
def RelCodeOk (k : ℕ) (J : Idl T.α × Ord T.α) : Prop :=
  RowsOK T.M (k + 1) J.1 ∧ J.1.2.length = k + 1 ∧ tp J.1.1 ≠ 0 ∧
    (matOf T.M (k + 1) J.1.2).det ≠ 0 ∧ tp J.2.1 ≠ 0

/-- **What `relUs` returns, entry by entry.** -/
theorem relUs_spec (e : GPoly T.α) (S : Setup T.M θ k fs)
    (hsp : ⊤ ≤ Submodule.span (RatFunc T.K) (Set.range fun i : Fin (k + 1) ↦ θ ^ (i : ℕ)))
    {oW : Ord T.α} (G : Good T.M k oW) (Ob : Subalgebra T.K[X] L)
    (hO : ∀ x, x ∈ Ob ↔ x ∈ ordOf T.M θ k oW) (hOb : ∀ x, x ∈ Ob ↔ IsIntegral T.K[X] x)
    (hcl : ∀ x : L, IsIntegral T.K x → ∃ c : T.K, x = algebraMap T.K[X] L (C c))
    (Js : List (Idl T.α × Ord T.α)) (hJ : ∀ J ∈ Js, RelCodeOk T k J)
    (rel : ℕ → Plc T.K L (tp e) → ℤ)
    (hrel : ∀ i < Js.length, IsRel (algebraMap T.K[X] L) (tp e) (plcOrd T.K L (tp e)) (rel i))
    (hIv : ∀ i (hi : i < Js.length), ∀ x, x ∈ fracI T.M S G Ob hO Js[i].1 ↔
      ∀ v : HeightOneSpectrum (integralClosure T.K[X] L), v.valuation L x ≤ exp (-finPart (rel i) v))
    (hJv : ∀ i (hi : i < Js.length), ∀ c : Fin (k + 1) → RatFunc T.K,
      InfBound (rel i) (∑ j, algebraMap (RatFunc T.K) L (c j) *
        vInf (M := T.M) (θ := θ) (k := k) (fs := fs) Js[i].2 j) ↔
        ∀ j, c j ∈ infRing T.K (RatFunc T.K)) :
    (∀ u ∈ relUs T.O (k + 1) fs oW Js, ElOk T.M k u) ∧
      (relUs T.O (k + 1) fs oW Js).length = Js.length ∧
      ∀ i < Js.length,
        AwayUnit (algebraMap T.K[X] L) (tp e)
          (esem T.M θ k ((relUs T.O (k + 1) fs oW Js).getD i ([], []))) ∧
        ∀ s, plcOrd T.K L (tp e) s
          (esem T.M θ k ((relUs T.O (k + 1) fs oW Js).getD i ([], []))) = rel i s := by
  have : NzUnit T.K L := nzUnit_field
  have hsep : Algebra.IsSeparable (RatFunc T.K) L := Algebra.IsSeparable.of_integral _ _
  have hspec : ∀ i (hi : i < Js.length), _ := fun i hi ↦ by
    obtain ⟨h1, h2, h3, h4, h5⟩ := hJ _ (List.getElem_mem hi)
    exact relFun_spec (RatFunc T.K) S hsp G Ob hO (tp e) hcl hOb h5 h1 h2 h3 h4
      (hrel i hi) (hIv i hi) (hJv i hi)
  have hget : ∀ i (hi : i < Js.length), (relUs T.O (k + 1) fs oW Js).getD i ([], []) =
      relFun T.O (k + 1) fs oW Js[i].2 Js[i].1 := fun i hi ↦ by
    rw [relUs, List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map]
  refine ⟨fun u hu ↦ ?_, List.length_map _, fun i hi ↦ ?_⟩
  · obtain ⟨J, hJ', rfl⟩ := List.mem_map.1 hu
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hJ'
    exact (hspec i hi).1
  · rw [hget i hi]; exact (hspec i hi).2

/-- **`Covers` from the codes of relations that span (any genus).** `Js` are the codes of the
divisors of relations `rel i` (`hIv` for the finite part, `hJv` for the part at infinity), the
relations span all relations modulo torsion (`hspan`), every place over `e` and infinity has
residue field `K` (`hres`), and `K` is the field of constants of `L` (`hconstL`, `hcl`). Then the
functions `relUs` that `princGen` returns cover. -/
theorem covers_relUs (e : GPoly T.α) (S : Setup T.M θ k fs)
    (hsp : ⊤ ≤ Submodule.span (RatFunc T.K) (Set.range fun i : Fin (k + 1) ↦ θ ^ (i : ℕ)))
    {oW : Ord T.α} (G : Good T.M k oW) (Ob : Subalgebra T.K[X] L)
    (hO : ∀ x, x ∈ Ob ↔ x ∈ ordOf T.M θ k oW) (hOb : ∀ x, x ∈ Ob ↔ IsIntegral T.K[X] x)
    (hcl : ∀ x : L, IsIntegral T.K x → ∃ c : T.K, x = algebraMap T.K[X] L (C c))
    (hconstL : ∀ x : L, x′ = 0 → x ∈ Set.range (algebraMap T.K L))
    (hres : PlcResK T.K L (tp e)) (Js : List (Idl T.α × Ord T.α))
    (hJ : ∀ J ∈ Js, RelCodeOk T k J) (rel : ℕ → Plc T.K L (tp e) → ℤ)
    (hrel : ∀ i < Js.length, IsRel (algebraMap T.K[X] L) (tp e) (plcOrd T.K L (tp e)) (rel i))
    (hIv : ∀ i (hi : i < Js.length), ∀ x, x ∈ fracI T.M S G Ob hO Js[i].1 ↔
      ∀ v : HeightOneSpectrum (integralClosure T.K[X] L), v.valuation L x ≤ exp (-finPart (rel i) v))
    (hJv : ∀ i (hi : i < Js.length), ∀ c : Fin (k + 1) → RatFunc T.K,
      InfBound (rel i) (∑ j, algebraMap (RatFunc T.K) L (c j) *
        vInf (M := T.M) (θ := θ) (k := k) (fs := fs) Js[i].2 j) ↔
        ∀ j, c j ∈ infRing T.K (RatFunc T.K))
    (hspan : RelSpan (algebraMap T.K[X] L) (tp e) (plcOrd T.K L (tp e)) Js.length rel) :
    Covers T.M θ k e (relUs T.O (k + 1) fs oW Js) := by
  obtain ⟨hok, hlen, hspec⟩ := relUs_spec T e S hsp G Ob hO hOb hcl Js hJ rel hrel hIv hJv
  exact covers_of_rel_plc T e S hsp hcl hconstL hres _ hok (fun i hi ↦ (hspec i (hlen ▸ hi)).1)
    (rel := rel) (fun i hi s ↦ (hspec i (hlen ▸ hi)).2 s) (hlen ▸ hspan)

end Codes

/-! ### Genus `0`, from the hypotheses of `decideL_spec` -/

end VerifiedRisch.R2
