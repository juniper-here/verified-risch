import VerifiedRisch.R2ElTr
import VerifiedRisch.R2HermL
import VerifiedRisch.R2LogHaltCover
import VerifiedRisch.CodeEval

/-!
# Integration on a curve over an exponential or logarithmic level

Let `T` be a level of a tower, `F = K(t)` the next level (`t = log u` or `t = exp u`) and
`L = F(θ)` a curve over it in which `K` is algebraically closed. `decideL us f` integrates `f ∈ L`,
given elements `us = [u₁, …, u_r]` of `L`:

1. `integrateL` solves `f − Tr(f)/n = Z′ + Σ cᵢ (uᵢ′/uᵢ − Tr(uᵢ′/uᵢ)/n)` for `Z ∈ L` and constants
   `cᵢ`;
2. what is left, `Tr(f)/n − Σ cᵢ Tr(uᵢ′/uᵢ)/n`, lies in `F` and is integrated there.

`decideL_spec`: if the `us` cover the units away from `poleDen f` (`Covers`), then `decideL` meets
the specification of an integrator: an antiderivative of `f`, or a proof that there is no
elementary one. `poleDen f` is the denominator of `f`, times `t` at an exponential level.

The `us` are the only thing this file does not provide. They come from the integer relations
between the points of the curve over `poleDen f` and over infinity, once the constants contain
the constants of the residue fields of these points.
-/

open Polynomial Differential

set_option linter.unusedSectionVars false

namespace VerifiedRisch.R2

open GPoly Ech

/-! ### Two answers -/

section Answers

universe v

variable {F : Type v} [Field F] [Differential F]

/-- `Σ cᵢ uᵢ′/uᵢ` with constant `cᵢ` is its own answer. -/
theorem holds_logs (r : ℕ) (c u : ℕ → F) (hc : ∀ i < r, (c i)′ = 0) :
    Holds (∑ i ∈ Finset.range r, c i * Differential.logDeriv (u i)) 0
      ((List.range r).map fun i ↦ ⟨X, C (c i), C (u i)⟩) := by
  induction r with
  | zero => simpa using holds_deriv (0 : F)
  | succ r ih =>
    rw [Finset.sum_range_succ, List.range_succ, List.map_append, ← add_zero (0 : F)]
    refine holds_add (ih fun i hi ↦ hc i (by omega)) ?_
    intro E _ _ _ _ _
    have h0 : (c r)′ = 0 := hc r (by omega)
    refine ⟨fun l hl γ _ ↦ ?_, ?_⟩
    · simp only [List.map_cons, List.map_nil, List.mem_singleton] at hl
      subst hl
      simp [deriv_algebraMap, h0]
    · simp [LogPoly.value, LogPoly.roots, logDeriv_algebraMap]

end Answers

/-! ### What the integrator relies on, for fields -/

section Pure

/-- `K(t) → L` commutes with the derivations when `K[t] → L` does. -/
lemma differentialAlgebra_ratFunc {K L : Type*} [Field K] [Differential K] [Field L]
    [Differential L] [Algebra K[X] L] [Algebra (RatFunc K) L] [IsScalarTower K[X] (RatFunc K) L]
    (W : K[X])
    (hD : ∀ p : K[X], (algebraMap K[X] L p)′ = algebraMap K[X] L (implicitDeriv W p)) :
    letI := ratFuncOfDeriv W
    DifferentialAlgebra (RatFunc K) L := by
  let _ := ratFuncOfDeriv W
  refine ⟨fun x ↦ ?_⟩
  obtain ⟨p, q, hq, hx⟩ := IsFractionRing.div_surjective (A := K[X]) x
  have hq0 : algebraMap K[X] (RatFunc K) q ≠ 0 :=
    RatFunc.algebraMap_ne_zero (nonZeroDivisors.ne_zero hq)
  have key : ∀ r : K[X], (algebraMap (RatFunc K) L (algebraMap K[X] (RatFunc K) r))′ =
      algebraMap (RatFunc K) L (algebraMap K[X] (RatFunc K) r)′ := fun r ↦ by
    rw [← IsScalarTower.algebraMap_apply, hD, ratFuncOfDeriv_algebraMap,
      ← IsScalarTower.algebraMap_apply]
  have h1 : x * algebraMap K[X] (RatFunc K) q = algebraMap K[X] (RatFunc K) p := by
    rw [← hx, div_mul_cancel₀ _ hq0]
  have h2 := congrArg (fun y ↦ algebraMap (RatFunc K) L y′) h1
  have h3 := congrArg (fun y ↦ (algebraMap (RatFunc K) L y)′) h1
  simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul, key] at h2 h3
  have h4 : algebraMap (RatFunc K) L (algebraMap K[X] (RatFunc K) q) ≠ 0 :=
    (_root_.map_ne_zero _).2 hq0
  refine mul_left_cancel₀ h4 ?_
  linear_combination h3 - h2

variable {F L : Type} [Field F] [Differential F] [CharZero F] [Field L] [Differential L]
  [Algebra F L] [DifferentialAlgebra F L] [FiniteDimensional F L]

/-- `Tr(x)/[L : F]`. -/
noncomputable def ntr (F : Type*) {L : Type*} [Field F] [Field L] [Algebra F L] (x : L) : F :=
  (Module.finrank F L : F)⁻¹ * Algebra.trace F L x

omit [Differential F] [Differential L] [CharZero F] [DifferentialAlgebra F L]
  [FiniteDimensional F L] in
lemma traceless_eq (x : L) : traceless F x = x - algebraMap F L (ntr F x) := rfl

omit [Differential F] [Differential L] [CharZero F] [DifferentialAlgebra F L]
  [FiniteDimensional F L] in
lemma ntr_mul (a : F) (x : L) : ntr F (algebraMap F L a * x) = a * ntr F x := by
  rw [ntr, ntr, ← Algebra.smul_def, map_smul, smul_eq_mul, mul_left_comm]

omit [Differential F] [Differential L] [CharZero F] [DifferentialAlgebra F L]
  [FiniteDimensional F L] in
lemma ntr_neg (x : L) : ntr F (-x) = -ntr F x := by rw [ntr, ntr, map_neg, mul_neg]

omit [Differential F] [Differential L] [CharZero F] [DifferentialAlgebra F L]
  [FiniteDimensional F L] in
lemma ntr_sum {ι : Type*} (s : Finset ι) (x : ι → L) :
    ntr F (∑ i ∈ s, x i) = ∑ i ∈ s, ntr F (x i) := by
  simp only [ntr, map_sum, Finset.mul_sum]

lemma hasElementaryIntegral_ntr {x : L} (h : HasElementaryIntegral x) :
    HasElementaryIntegral (ntr F x) :=
  (hasElementaryIntegral_trace h).const_mul _
    (by rw [Derivation.leibniz_inv, Derivation.map_natCast, smul_zero])

lemma hasElementaryIntegral_logDeriv {E : Type*} [Field E] [Differential E] {u : E} (hu : u ≠ 0) :
    HasElementaryIntegral (Differential.logDeriv u) := by
  have := hasElementaryIntegral_of_liouville_form (0 : E) [(1, u)] (by simpa using hu)
  simpa using this

/-- What is left for the level below is elementary when `f` is. -/
lemma hasElementaryIntegral_rest {f : L} (h : HasElementaryIntegral f) (r : ℕ) (c : ℕ → F)
    (us : ℕ → L) (hc : ∀ i < r, (c i)′ = 0) (hu : ∀ i < r, us i ≠ 0) :
    HasElementaryIntegral (ntr F f -
      ∑ i ∈ Finset.range r, c i * ntr F (Differential.logDeriv (us i))) := by
  refine (hasElementaryIntegral_ntr h).sub (HasElementaryIntegral.sum _ _ fun i hi ↦ ?_)
  have hi := Finset.mem_range.1 hi
  exact (hasElementaryIntegral_ntr (hasElementaryIntegral_logDeriv (hu i hi))).const_mul _ (hc i hi)

/-- The two halves of an answer put together. -/
lemma holds_of_parts {f Z : L} (r : ℕ) (c : ℕ → F) (us : ℕ → L) (hc : ∀ i < r, (c i)′ = 0)
    (hZ : traceless F f = Z′ + ∑ i ∈ Finset.range r,
      algebraMap F L (c i) * traceless F (Differential.logDeriv (us i)))
    {g : F} {logs : List (LogPoly F)}
    (hg : Holds (ntr F f - ∑ i ∈ Finset.range r, c i * ntr F (Differential.logDeriv (us i)))
      g logs) :
    Holds f (Z + algebraMap F L g) (logs.map (LogPoly.mapAlg (L := L)) ++
      (List.range r).map fun i ↦ ⟨X, C (algebraMap F L (c i)), C (us i)⟩) := by
  have h1 := holds_add (holds_add (holds_deriv Z) (holds_map (L := L) hg))
    (holds_logs r (fun i ↦ algebraMap F L (c i)) us fun i hi ↦ by
      rw [deriv_algebraMap, hc i hi, map_zero])
  rw [List.nil_append, add_zero] at h1
  convert h1 using 1
  simp only [traceless_eq, mul_sub, Finset.sum_sub_distrib] at hZ
  simp only [map_sub, map_sum, map_mul]
  linear_combination hZ

/-- **An elementary integrand is found by `integrateL`** with the covering logarithms. -/
lemma exists_primitive {K : Type} [Field K] [Differential K] [CharZero K]
    [Algebra K[X] L] [FaithfulSMul K[X] L] [Algebra K L] [IsScalarTower K K[X] L]
    [Algebra K[X] F] [IsFractionRing K[X] F] [IsScalarTower K[X] F L] (w : K[X])
    (hD : ∀ p : K[X], (algebraMap K[X] L p)′ = algebraMap K[X] L (implicitDeriv w p))
    (hconst : ∀ a : F, a′ = 0 → ∃ c : K, a = algebraMap K[X] F (C c))
    (hcl : ∀ x : L, IsIntegral K x → ∃ c : K, x = algebraMap K[X] L (C c))
    {e : K[X]} (he : e ≠ 0) (hnorm : ∀ p : K[X], Irreducible p → ¬ p ∣ e → ¬ p ∣ implicitDeriv w p)
    {r : ℕ} {us : ℕ → L} (hus : LogCover K e r us) {f : L}
    (hf : AwayInt (algebraMap K[X] L) e f) (hel : HasElementaryIntegral f) :
    ∃ (Z : L) (c : ℕ → K), (∀ i < r, (c i)′ = 0) ∧
      traceless F f = Z′ + ∑ i ∈ Finset.range r, algebraMap K[X] L (C (c i)) *
        traceless F (Differential.logDeriv (us i)) := by
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap F L).injective
  have hn : (Module.finrank F L : F) ≠ 0 := by exact_mod_cast Module.finrank_pos.ne'
  refine exists_primitive_of_trace_zero (F := F) w hD hconst hcl he hnorm hus ?_ ?_ ?_
  · -- the trace is integral away from `e` as well
    obtain ⟨N, hN⟩ := hf
    have h1 : IsIntegral K[X] (algebraMap K[X] L e ^ N * f) := hN
    have h2 : IsIntegral K[X] (algebraMap F L (Algebra.trace F L (algebraMap K[X] L e ^ N * f))) :=
      (Algebra.isIntegral_trace h1).algebraMap
    have h3 : IsIntegral K[X] (algebraMap F L (Module.finrank F L : F)⁻¹) := by
      have : algebraMap F L (Module.finrank F L : F)⁻¹ =
          algebraMap K[X] L (C (Module.finrank F L : K)⁻¹) := by
        have hK : (Module.finrank F L : K) ≠ 0 := by exact_mod_cast Module.finrank_pos.ne'
        rw [map_inv₀]
        refine (eq_inv_of_mul_eq_one_left ?_).symm
        rw [map_natCast, ← map_natCast (algebraMap K[X] L), ← map_mul, ← C_eq_natCast, ← C_mul,
          inv_mul_cancel₀ hK, C_1, map_one]
      rw [this]; exact isIntegral_algebraMap
    refine ⟨N, ?_⟩
    have h4 : algebraMap K[X] L e ^ N * traceless F f = algebraMap K[X] L e ^ N * f -
        algebraMap F L (Module.finrank F L : F)⁻¹ *
          algebraMap F L (Algebra.trace F L (algebraMap K[X] L e ^ N * f)) := by
      have h5 : algebraMap K[X] L e ^ N * f = (algebraMap K[X] F e ^ N) • f := by
        rw [Algebra.smul_def, map_pow, ← IsScalarTower.algebraMap_apply]
      have h6 : algebraMap F L (Algebra.trace F L (algebraMap K[X] L e ^ N * f)) =
          algebraMap K[X] L e ^ N * algebraMap F L (Algebra.trace F L f) := by
        rw [h5, map_smul, smul_eq_mul, map_mul, map_pow, ← IsScalarTower.algebraMap_apply]
      rw [h6, traceless, map_mul]; ring
    rw [h4]
    exact h1.sub (h3.mul h2)
  · rw [traceless, map_sub, Algebra.trace_algebraMap, nsmul_eq_mul, mul_inv_cancel_left₀ hn,
      sub_self]
  · rw [traceless_eq]
    exact hel.sub ((hasElementaryIntegral_ntr hel).over_ext L)

end Pure

/-! ### The integrator -/

section Code

variable {α : Type*}

/-- The polynomial that the logarithms may live over: the denominator of `f`, times `t` at an
exponential level. -/
def poleDen (O : COps α) (exp : Bool) (f : El α) : GPoly α :=
  if exp then GPoly.mul O [O.zero, O.one] f.1 else f.1

/-- `u′/u`. -/
def elLd (O : COps α) (n : ℕ) (fs : Row α) (w : GPoly α) (u : El α) : El α :=
  elMul O n fs (elDeriv O n fs w (thetaD O n fs w) u) (elInv O n fs u)

/-- What is left for the level below: `Tr(f)/n − Σ cᵢ Tr(vᵢ)/n`. -/
def restC (O : COps α) (n : ℕ) (fs : Row α) (Q : COps (GFrac α)) (f : El α) (vs : List (El α))
    (cs : List α) : GFrac α :=
  Q.add (elTr O n fs f) (Q.neg (CodeEval.sumC Q ((List.range vs.length).map fun i ↦
    Q.mul ([cs.getD i O.zero], [O.one]) (elTr O n fs (vs.getD i ([], []))))))

/-- The log terms of an answer: those of the level below, and `Σ cᵢ log uᵢ`. -/
def logsC (O : COps α) (n : ℕ) (logs : List (LogTerm (GFrac α))) (us : List (El α))
    (cs : List α) : List (LogTerm (El α)) :=
  (logs.map fun l ↦ ⟨l.R.map (elFrac O n), l.C.map (elFrac O n), l.S.map (elFrac O n)⟩) ++
    (List.range us.length).map fun i ↦ ⟨[elPoly O n [], elPoly O n [O.one]],
      [elPoly O n [cs.getD i O.zero]], [us.getD i ([], [])]⟩

/-- **An answer on `L`** from a solution `(Z, cs)` of `f − Tr(f)/n = Z′ + Σ cᵢ (uᵢ′/uᵢ − Tr(uᵢ′/uᵢ)/n)`: the rest lies in `K(t)`, with the arithmetic
`Q` and the integrator `int`. -/
def finishL (O : COps α) (n : ℕ) (fs : Row α) (w : GPoly α) (Q : COps (GFrac α)) (int : GFrac α → IntResult (GFrac α))
    (us : List (El α)) (f : El α) : Option (El α × List α) → IntResult (El α)
  | none => .nonElem
  | some (Z, cs) =>
    match int (restC O n fs Q f (us.map (elLd O n fs w)) cs) with
    | .nonElem => .nonElem
    | .elem g logs => .elem (elAdd O Z (elFrac O n g)) (logsC O n logs us cs)

/-- **The integrator on `L`**, given the logarithms `us` to try. -/
def decideL (n : ℕ) (fs : Row α) (P : RischOps α)
    (orc : ℕ → Row α → Ord α → List ℤ → α → List (List α) → List (List α) × List (List α))
    (exp : Bool) (u : α) (us : List (El α)) (f : El α) : IntResult (El α) :=
  let w := ktW P.O exp (ktEta P.O exp u)
  finishL P.O n fs w (ktOps P exp u).O (ktOps P exp u).integrate us f
    (integrateL n fs P orc exp (ktEta P.O exp u) (elTl P.O n fs f) ((us.map (elLd P.O n fs w)).map (elTl P.O n fs)))

end Code

/-! ### The specification -/

/-- `elLd` is the logarithmic derivative. -/
lemma elLd_spec {α K : Type*} [Field K] [Differential K] [CharZero K] {O : COps α}
    (M : CField α K O) {L : Type*} [Field L] [Algebra K[X] L] [FaithfulSMul K[X] L]
    [Differential L] {θ : L} {k : ℕ} {fs : Row α} (S : Setup M θ k fs) (w : GPoly α)
    (hD : ∀ p : K[X], (algebraMap K[X] L p)′ =
      algebraMap K[X] L (implicitDeriv (GPoly.toPoly M w) p))
    (hinv : invOk O (k + 1) fs ([O.one], fYRow O (k + 1) fs) = true)
    (u : El α) (hu : ElOk M k u) (hu0 : esem M θ k u ≠ 0) :
    ElOk M k (elLd O (k + 1) fs w u) ∧
      esem M θ k (elLd O (k + 1) fs w u) = Differential.logDeriv (esem M θ k u) := by
  have : NzUnit K L := nzUnit_field
  obtain ⟨t1, t2⟩ := thetaD_spec_w M θ k w fs S.hfs S.hθ hD hinv
  obtain ⟨d1, d2⟩ := elDeriv_spec M θ k w hD fs S.hfs S.hθ _ u t1 t2 hu
  have hev : ev M θ (k + 1) u.2 ≠ 0 := fun h ↦ hu0 (by rw [esem, h, zero_mul])
  obtain ⟨i1, i2⟩ := invOk_spec M θ k fs S.hfs S.hθ u hu
    (invOk_of_isUnit M S u hu (isUnit_iff_ne_zero.2 hev))
  obtain ⟨m1, m2⟩ := elMul_spec M θ k fs S.hfs S.hθ _ _ d1 i1
  have h := eq_inv_of_mul_eq_one_right i2
  unfold elLd
  exact ⟨m1, by rw [m2, d2, Differential.logDeriv, div_eq_mul_inv, h]⟩

section Values

variable {α K : Type*} [Field K] [Differential K] [CharZero K] {O : COps α} (M : CField α K O)
  {L : Type*} [Field L] [Algebra K[X] L] [FaithfulSMul K[X] L] [Differential L]
  [Algebra (RatFunc K) L] [IsScalarTower K[X] (RatFunc K) L] {θ : L} {k : ℕ} {fs : Row α}

omit [Algebra (RatFunc K) L] [IsScalarTower K[X] (RatFunc K) L] in
/-- An element is integral away from every multiple of its denominator. -/
lemma awayInt_esem (S : Setup M θ k fs) {f : El α} (hf : ElOk M k f) {e : K[X]}
    (hfe : GPoly.toPoly M f.1 ∣ e) : AwayInt (algebraMap K[X] L) e (esem M θ k f) := by
  classical
  have : NzUnit K L := nzUnit_field
  have : CharZero L :=
    charZero_of_injective_algebraMap (FaithfulSMul.algebraMap_injective K[X] L)
  obtain ⟨q, hq⟩ := hfe
  have hf0 : algebraMap K[X] L (GPoly.toPoly M f.1) ≠ 0 :=
    (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective K[X] L)).2 hf.1
  refine ⟨1, ?_⟩
  have h1 : algebraMap K[X] L e ^ 1 * esem M θ k f =
      algebraMap K[X] L q * ev M θ (k + 1) f.2 := by
    rw [esem_eq_div, hq, map_mul]; field_simp
  rw [h1]
  have : NoZeroSMulDivisors K[X] L := NzUnit.noZeroSMulDivisors (K := K)
  let _ := algKL K L
  have := towerKL (K := K) (L := L)
  have hθi : IsIntegral K[X] θ := S.isIntegral_theta fs
  exact (isIntegral_algebraMap (R := K[X])).mul
    (IsIntegral.sum _ fun j _ ↦ (isIntegral_algebraMap (R := K[X])).mul (hθi.pow j))

/-- The logarithmic derivatives of the `uᵢ`, and these without their traces. -/
lemma logs_spec (S : Setup M θ k fs)
    (hsp : ⊤ ≤ Submodule.span (RatFunc K) (Set.range fun i : Fin (k + 1) ↦ θ ^ (i : ℕ)))
    (w : GPoly α) (hD : ∀ p : K[X], (algebraMap K[X] L p)′ =
      algebraMap K[X] L (implicitDeriv (GPoly.toPoly M w) p))
    (hinv : invOk O (k + 1) fs ([O.one], fYRow O (k + 1) fs) = true) (us : List (El α))
    (hus : ∀ u ∈ us, ElOk M k u) (hu0 : ∀ i < us.length, esem M θ k (us.getD i ([], [])) ≠ 0) :
    (∀ v ∈ us.map (elLd O (k + 1) fs w), ElOk M k v) ∧
      (∀ v ∈ (us.map (elLd O (k + 1) fs w)).map (elTl O (k + 1) fs), ElOk M k v) ∧
      ∀ i < us.length,
        esem M θ k ((us.map (elLd O (k + 1) fs w)).getD i ([], [])) =
          Differential.logDeriv (esem M θ k (us.getD i ([], []))) ∧
        esem M θ k (((us.map (elLd O (k + 1) fs w)).map (elTl O (k + 1) fs)).getD i ([], [])) =
          traceless (RatFunc K) (Differential.logDeriv (esem M θ k (us.getD i ([], [])))) := by
  have hv : ∀ i (hi : i < us.length), ElOk M k (elLd O (k + 1) fs w us[i]) ∧
      esem M θ k (elLd O (k + 1) fs w us[i]) = Differential.logDeriv (esem M θ k us[i]) :=
    fun i hi ↦ elLd_spec M S w hD hinv _ (hus _ (List.getElem_mem hi)) (by
      have := hu0 i hi; rwa [List.getD_eq_getElem _ _ hi] at this)
  have ht := fun i (hi : i < us.length) ↦ elTl_spec M S hsp _ (hv i hi).1
  refine ⟨fun v h ↦ ?_, fun v h ↦ ?_, fun i hi ↦ ?_⟩
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem h
    rw [List.getElem_map]; exact (hv i (by simpa using hi)).1
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem h
    rw [List.getElem_map, List.getElem_map]; exact (ht i (by simpa using hi)).1
  · rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getD_eq_getElem _ _ (by simpa using hi),
      List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map, List.getElem_map,
      List.getElem_map]
    exact ⟨(hv i hi).2, by rw [(ht i hi).2, (hv i hi).2]⟩

/-- What is left for the level below. -/
lemma restC_spec (S : Setup M θ k fs)
    (hsp : ⊤ ≤ Submodule.span (RatFunc K) (Set.range fun i : Fin (k + 1) ↦ θ ^ (i : ℕ)))
    (w : GPoly α) (f : El α) (hf : ElOk M k f) (vs : List (El α))
    (hvs : ∀ v ∈ vs, ElOk M k v) (cs : List α) :
    GFrac.sem M (restC O (k + 1) fs (O.nmonomial w) f vs cs) =
      ntr (RatFunc K) (esem M θ k f) - ∑ i ∈ Finset.range vs.length,
        algebraMap K[X] (RatFunc K) (C (M.sem (cs.getD i O.zero))) *
          ntr (RatFunc K) (esem M θ k (vs.getD i ([], []))) := by
  let _ := ratFuncOfDeriv (GPoly.toPoly M w)
  let N := CField.nmonomial M w
  change N.sem _ = _
  rw [restC, N.sem_add, N.sem_neg, CodeEval.sem_sumC, List.map_map, ← sub_eq_add_neg]
  congr 1
  · exact elTr_spec M S hsp f hf
  · have h1 : ∀ i ∈ Finset.range vs.length, (N.sem ∘ fun i ↦ (O.nmonomial w).mul
        ([cs.getD i O.zero], [O.one]) (elTr O (k + 1) fs (vs.getD i ([], [])))) i =
        algebraMap K[X] (RatFunc K) (C (M.sem (cs.getD i O.zero))) *
          ntr (RatFunc K) (esem M θ k (vs.getD i ([], []))) := fun i hi ↦ by
      rw [Function.comp_apply, N.sem_mul]
      congr 1
      · change GFrac.sem M _ = _
        simp [GFrac.sem, M.sem_one]
      · refine elTr_spec M S hsp _ (hvs _ ?_)
        rw [List.getD_eq_getElem _ _ (Finset.mem_range.1 hi)]
        exact List.getElem_mem _
    rw [← Finset.sum_congr rfl h1]
    rfl

/-- The value of a list of coefficient codes. -/
noncomputable def elPolyL (θ : L) (k : ℕ) (p : List (El α)) : L[X] :=
  p.foldr (fun a q ↦ C (esem M θ k a) + X * q) 0

/-- Coefficient codes read off a list of fractions. -/
lemma elPolyL_map_elFrac (w : GPoly α) (p : List (GFrac α)) :
    letI := ratFuncOfDeriv (GPoly.toPoly M w)
    elPolyL M θ k (p.map (elFrac O (k + 1))) =
      (GPoly.toPoly (CField.nmonomial M w) p).map (algebraMap (RatFunc K) L) := by
  let _ := ratFuncOfDeriv (GPoly.toPoly M w)
  induction p with
  | nil => simp [elPolyL]
  | cons a p ih =>
    rw [List.map_cons, elPolyL, List.foldr_cons, ← elPolyL, ih, GPoly.toPoly_cons,
      Polynomial.map_add, Polynomial.map_mul, map_C, map_X,
      (elFrac_spec M (θ := θ) (k := k) a).2]
    rfl

/-- The log terms of an answer. -/
lemma logsC_spec (w : GPoly α) (logs : List (LogTerm (GFrac α))) (us : List (El α))
    (cs : List α) :
    letI := ratFuncOfDeriv (GPoly.toPoly M w)
    ((logsC O (k + 1) logs us cs).map fun l ↦
        (⟨elPolyL M θ k l.R, elPolyL M θ k l.C, elPolyL M θ k l.S⟩ : LogPoly L)) =
      (logs.map fun l ↦ (⟨GPoly.toPoly (CField.nmonomial M w) l.R,
        GPoly.toPoly (CField.nmonomial M w) l.C,
        GPoly.toPoly (CField.nmonomial M w) l.S⟩ : LogPoly (RatFunc K))).map
          (LogPoly.mapAlg (L := L)) ++
      (List.range us.length).map fun i ↦ ⟨X, C (algebraMap (RatFunc K) L
        (algebraMap K[X] (RatFunc K) (C (M.sem (cs.getD i O.zero))))),
        C (esem M θ k (us.getD i ([], [])))⟩ := by
  have : NzUnit K L := nzUnit_field
  rw [logsC, List.map_append, List.map_map, List.map_map, List.map_map]
  congr 1
  · refine List.map_congr_left fun l _ ↦ ?_
    let _ := ratFuncOfDeriv (GPoly.toPoly M w)
    simp only [Function.comp_apply, LogPoly.mapAlg, elPolyL_map_elFrac M w]
  · refine List.map_congr_left fun i _ ↦ ?_
    simp only [Function.comp_apply, elPolyL, List.foldr_cons, List.foldr_nil, mul_zero, add_zero,
      (elPoly_spec M θ k _).2, ← IsScalarTower.algebraMap_apply]
    simp [M.sem_one]

end Values

section Spec

variable {α K : Type} [Field K] [Differential K] [CharZero K] {O : COps α} (M : CField α K O) {L : Type} [Field L] [Differential L]
  [Algebra K[X] L] [FaithfulSMul K[X] L] [Algebra K L] [IsScalarTower K K[X] L] [Algebra (RatFunc K) L] [IsScalarTower K[X] (RatFunc K) L]
  [FiniteDimensional (RatFunc K) L] {θ : L} {k : ℕ} {fs : Row α}

local notation "tp" => GPoly.toPoly M

/-- **What the logarithms have to do**: they are codes of elements that cover the units away
from `e`. -/
def Covers (θ : L) (k : ℕ) (e : GPoly α) (us : List (El α)) : Prop :=
  (∀ u ∈ us, ElOk M k u) ∧
    LogCover K (tp e) us.length fun i ↦ esem M θ k (us.getD i ([], []))

/-- **Integration on a curve over `K(t)`**, given an integrator of `K(t)`, the logarithms that cover the units away from the poles, and
a solver `r` for the traceless part. -/
theorem finishL_spec (exp : Bool) (η : α) (hconst : NoNewConst (tp (ktW O exp η)))
    (S : Setup M θ k fs)
    (hsp : ⊤ ≤ Submodule.span (RatFunc K) (Set.range fun i : Fin (k + 1) ↦ θ ^ (i : ℕ)))
    (hD : ∀ p : K[X], (algebraMap K[X] L p)′ = algebraMap K[X] L (implicitDeriv (tp (ktW O exp η)) p))
    (hcl : ∀ x : L, IsIntegral K x → ∃ c : K, x = algebraMap K[X] L (C c))
    {int : GFrac α → IntResult (GFrac α)}
    (hint : letI := ratFuncOfDeriv (tp (ktW O exp η))
      ∀ g, IntSpec (GFrac.sem M) (GPoly.toPoly (CField.nmonomial M (ktW O exp η))) (GFrac.sem M g) (int g))
    (f : El α) (hf : ElOk M k f) {us : List (El α)} (hcover : Covers M θ k (poleDen O exp f) us) {r : Option (El α × List α)}
    (hr : ∀ Z cs, r = some (Z, cs) → ElOk M k Z ∧ (∀ i, (M.sem (cs.getD i O.zero))′ = 0) ∧
      traceless (RatFunc K) (esem M θ k f) = (esem M θ k Z)′ + ∑ i ∈ Finset.range us.length,
        algebraMap K[X] L (C (M.sem (cs.getD i O.zero))) * traceless (RatFunc K) (Differential.logDeriv (esem M θ k (us.getD i ([], [])))))
    (hr0 : ∀ (Z : L) (c : ℕ → K), (∀ i < us.length, (c i)′ = 0) →
      traceless (RatFunc K) (esem M θ k f) = Z′ + ∑ i ∈ Finset.range us.length,
        algebraMap K[X] L (C (c i)) * traceless (RatFunc K) (Differential.logDeriv (esem M θ k (us.getD i ([], [])))) → r.isSome) :
    IntSpec (esem M θ k) (elPolyL M θ k) (esem M θ k f)
      (finishL O (k + 1) fs (ktW O exp η) (O.nmonomial (ktW O exp η)) int us f r) := by
  classical
  have : NzUnit K L := nzUnit_field
  let _ : Differential (RatFunc K) := ratFuncOfDeriv (tp (ktW O exp η))
  have hDA : DifferentialAlgebra (RatFunc K) L := differentialAlgebra_ratFunc _ hD
  have hinv := invOk_of_sep M (RatFunc K) S
  -- the logarithms
  set e := poleDen O exp f with he
  have he0 : tp e ≠ 0 := by
    rw [he, poleDen]
    split_ifs
    · rw [toPoly_mul]
      exact mul_ne_zero (by simp [M.sem_one, M.sem_zero]) hf.1
    · exact hf.1
  have heX : exp = true → X ∣ tp e := fun h ↦ by
    rw [he, poleDen, ite_eq_left h, toPoly_mul]
    exact dvd_mul_of_dvd_left (by simp [M.sem_one, M.sem_zero]) _
  have hef : tp f.1 ∣ tp e := by
    rw [he, poleDen]
    split_ifs
    · rw [toPoly_mul]; exact dvd_mul_left _ _
    · exact dvd_rfl
  obtain ⟨hus, hcov⟩ := hcover
  obtain ⟨hvok, -, hval⟩ := logs_spec M S hsp _ hD hinv us hus hcov.1
  have hnorm : ∀ p : K[X], Irreducible p → ¬ p ∣ tp e →
      ¬ p ∣ implicitDeriv (tp (ktW O exp η)) p := fun p hp hpe ↦
    normal_of_not_X M exp η hconst p hp fun h hX ↦
      hpe ((irreducible_X.associated_of_dvd hp hX).symm.dvd.trans (heX h))
  have hconst' : ∀ a : RatFunc K, a′ = 0 →
      ∃ c : K, a = algebraMap K[X] (RatFunc K) (C c) := fun a ha ↦ by
    obtain ⟨c, rfl⟩ := hconst a ha
    exact ⟨c, (RatFunc.algebraMap_C c).symm⟩
  have haway := awayInt_esem M S hf hef
  have hFL : ∀ c : K, algebraMap (RatFunc K) L (algebraMap K[X] (RatFunc K) (C c)) =
      algebraMap K[X] L (C c) := fun c ↦ (IsScalarTower.algebraMap_apply _ _ _ _).symm
  set vs := us.map (elLd O (k + 1) fs (ktW O exp η)) with hvs
  have hlen : vs.length = us.length := by simp [hvs]
  set cu : ℕ → L := fun i ↦ esem M θ k (us.getD i ([], [])) with hcu
  rcases r with _ | ⟨Z, cs⟩
  · -- no solution on `L`
    intro hel
    obtain ⟨Z, c, hc, hZ⟩ := exists_primitive (F := RatFunc K) (tp (ktW O exp η)) hD hconst'
      hcl he0 hnorm hcov haway hel
    exact absurd (hr0 Z c hc hZ) (by simp)
  obtain ⟨hZ1, hcs, hZ⟩ := hr Z cs rfl
  have hZ' : traceless (RatFunc K) (esem M θ k f) = (esem M θ k Z)′ +
      ∑ i ∈ Finset.range us.length, algebraMap (RatFunc K) L
        (algebraMap K[X] (RatFunc K) (C (M.sem (cs.getD i O.zero)))) *
          traceless (RatFunc K) (Differential.logDeriv (cu i)) := by
    rw [hZ]
    simp only [hFL, hcu]
  have hcF : ∀ i < us.length,
      (algebraMap K[X] (RatFunc K) (C (M.sem (cs.getD i O.zero))))′ = 0 := fun i _ ↦ by
    rw [ratFuncOfDeriv_algebraMap, implicitDeriv_C, hcs i, C_0, map_zero]
  have hrest := restC_spec M S hsp (ktW O exp η) f hf vs hvok cs
  rw [hlen, Finset.sum_congr rfl fun i hi ↦ by
    rw [(hval i (Finset.mem_range.1 hi)).1]] at hrest
  have hint := hint (restC O (k + 1) fs (O.nmonomial (ktW O exp η)) f vs cs)
  rw [show GFrac.sem M (restC O (k + 1) fs (O.nmonomial (ktW O exp η)) f vs cs) = _ from hrest]
    at hint
  rcases hJ : int (restC O (k + 1) fs (O.nmonomial (ktW O exp η)) f vs cs) with
    ⟨g, logs⟩ | _
  · have hdec : finishL O (k + 1) fs (ktW O exp η) (O.nmonomial (ktW O exp η)) int us f (some (Z, cs)) =
        .elem (elAdd O Z (elFrac O (k + 1) g)) (logsC O (k + 1) logs us cs) := by
      simp only [finishL, ← hvs, hJ]
    rw [hJ] at hint
    rw [hdec]
    obtain ⟨g1, g2⟩ := elFrac_spec M (θ := θ) (k := k) g
    have h := holds_of_parts us.length _ cu hcF hZ' hint
    rw [IntSpec, logsC_spec M (ktW O exp η), (elAdd_spec M θ k _ _ hZ1 g1).2, g2]
    exact h
  · have hdec : finishL O (k + 1) fs (ktW O exp η) (O.nmonomial (ktW O exp η)) int us f (some (Z, cs)) = .nonElem := by
      simp only [finishL, ← hvs, hJ]
    rw [hJ] at hint
    rw [hdec]
    exact fun hel ↦ hint (hasElementaryIntegral_rest hel _ _ cu hcF hcov.1)

/-- **Integration on a curve over an exponential or logarithmic level is decided**, given the
logarithms that cover the units away from the poles. -/
theorem decideL_spec (T : XLevel) {L : Type} [Field L] [Differential L] [Algebra T.K[X] L]
    [FaithfulSMul T.K[X] L] [Algebra T.K L] [IsScalarTower T.K T.K[X] L]
    [Algebra (RatFunc T.K) L] [IsScalarTower T.K[X] (RatFunc T.K) L]
    [FiniteDimensional (RatFunc T.K) L] {θ : L} {k : ℕ} {fs : Row T.α}
    (exp : Bool) (u : T.α) (hu : exp = false → T.R.M.sem u ≠ 0)
    (hconst : letI := ratFuncOfDeriv (GPoly.toPoly T.R.M (ktW T.P.O exp (ktEta T.P.O exp u)))
      ∀ a : RatFunc T.K, a′ = 0 → a ∈ Set.range (algebraMap T.K (RatFunc T.K)))
    (S : Setup T.R.M θ k fs)
    (hsp : ⊤ ≤ Submodule.span (RatFunc T.K) (Set.range fun i : Fin (k + 1) ↦ θ ^ (i : ℕ)))
    (hD : ∀ p : T.K[X], (algebraMap T.K[X] L p)′ =
      algebraMap T.K[X] L (implicitDeriv (GPoly.toPoly T.R.M (ktW T.P.O exp (ktEta T.P.O exp u))) p))
    (hcl : ∀ x : L, IsIntegral T.K x → ∃ c : T.K, x = algebraMap T.K[X] L (C c))
    (f : El T.α) (hf : ElOk T.R.M k f) {us : List (El T.α)}
    (hcover : Covers T.R.M θ k (poleDen T.P.O exp f) us) :
    IntSpec (esem T.R.M θ k) (elPolyL T.R.M θ k) (esem T.R.M θ k f)
      (decideL (k + 1) fs T.P (T.orc exp (ktEta T.P.O exp u)) exp u us f) := by
  have hinv := invOk_of_sep T.R.M (RatFunc T.K) S
  obtain ⟨hus, hcov⟩ := id hcover
  obtain ⟨-, htok, hval⟩ := logs_spec T.R.M S hsp _ hD hinv us hus hcov.1
  obtain ⟨hf1, hf2⟩ := elTl_spec T.R.M S hsp f hf
  set vt := (us.map (elLd T.P.O (k + 1) fs (ktW T.P.O exp (ktEta T.P.O exp u)))).map (elTl T.P.O (k + 1) fs) with hvt
  have hlen : vt.length = us.length := by simp [hvt]
  have hval' : ∀ c : ℕ → T.K, ∑ i ∈ Finset.range us.length, algebraMap T.K[X] L (C (c i)) * esem T.R.M θ k (vt.getD i ([], [])) =
      ∑ i ∈ Finset.range us.length, algebraMap T.K[X] L (C (c i)) *
        traceless (RatFunc T.K) (Differential.logDeriv (esem T.R.M θ k (us.getD i ([], [])))) := fun c ↦
    Finset.sum_congr rfl fun i hi ↦ by rw [(hval i (Finset.mem_range.1 hi)).2]
  refine finishL_spec T.R.M exp _ hconst S hsp hD hcl (ktIntegrate_spec T.R exp u hu hconst) f hf hcover (fun Z cs h ↦ ?_) fun Z c hc hZ ↦ ?_
  · obtain ⟨h1, -, h2, h3⟩ := integrateL_sound T.R.M θ k (RatFunc T.K) rfl S hsp (T.orc exp _) exp _ hD hconst _ hf1 _ htok h
    rw [hlen, hval', hf2] at h3
    exact ⟨h1, h2, h3⟩
  · exact integrateL_complete T (RatFunc T.K) S hsp exp _ hD hconst (fun _ ↦ ktEta_ok T.R exp u) _ hf1 _ htok Z c
      (fun i hi ↦ hc i (hlen ▸ hi)) (by rw [hlen, hval', hf2, hZ])

end Spec

end VerifiedRisch.R2
