import VerifiedRisch.PlaceInfCurve
import VerifiedRisch.R2SpecialBound
import VerifiedRisch.R2AutoPrim
import VerifiedRisch.R2ElTr

/-!
# The order of a solution at one place over infinity, computed

For `y′ + a y = g` on a curve over `K(t)`, `t` a logarithm or an exponential, and one place over infinity: `cutoff` is an element `E` close to `1`
at the place and to `0` at the others, and `infB` a bound from the first two coefficients at infinity of `Tr(E a)` (`inf_bound`).
-/

open Polynomial Differential IsDedekindDomain WithZero VerifiedRisch.CodeEval

set_option linter.unusedSectionVars false

namespace VerifiedRisch.R2

open GPoly Ech

section Code

variable {α β : Type*}

/-- `1 - (1 - uᵐ)ᵐ`. -/
def cutoff (Q : COps β) (u : β) (m : ℕ) : β :=
  Q.add Q.one (Q.neg (powC Q (Q.add Q.one (Q.neg (powC Q u m))) m))

/-- The value at infinity of `q`, in lowest terms with a monic denominator, without a pole there. -/
def coef0 (O : COps α) (q : GFrac α) : α := if degZ O q.1 = degZ O q.2 then lcP O q.1 else O.zero

/-- The rational number that bounds the order at a place over infinity, from `q = Tr(E a) / n`. -/
def infQ (P : RischOps α) (exp : Bool) (η : α) (n : ℕ) (q : GFrac α) : ℚ :=
  (if exp then expS P (P.O.mul (P.O.natCast n) (coef0 P.O q)) η
    else primK P η (P.O.mul (P.O.natCast n) (coefM1 P.O q.1 q.2))).getD 0

/-- **The bound at one place over infinity**; `u` is `1` at the place and `0` at the others. -/
def infB (P : RischOps α) (exp : Bool) (η : α) (n : ℕ) (fs : Row α) (T : ElCode α β) (Q : COps β) (R : ResCode α β) (u a : β) : ℕ :=
  ⌈|infQ P exp η n (elTr P.O n fs (T.toEl (Q.mul (cutoff Q u (n * (2 + R.bnd a))) a)))|⌉₊

end Code

section Field

variable {K : Type*} [Field K] {F : Type*} [Field F] [Algebra K[X] F] [FaithfulSMul K[X] F]
  [IsDedekindDomain (integralClosure K[X] F)] [IsFractionRing (integralClosure K[X] F) F]
  [Differential K] [CharZero K] [Differential F] [Module.Finite K[X] (integralClosure K[X] F)]
  {Kz : Type*} [Field Kz] [Algebra K[X] Kz] [IsFractionRing K[X] Kz] [Algebra Kz F] [IsScalarTower K[X] Kz F]

local notation "BI" => integralClosure K[X] F
local notation "aX" => algebraMap K[X] (integralClosure K[X] F) X
local notation "alg" => algebraMap K[X] F

/-- The trace of an element without poles over `X` has no pole over `X`. -/
lemma trace_val_le_one {Y : F} (hY : ∀ w' ∈ placesX (K := K) (F := F), w'.valuation F Y ≤ 1) (v : HeightOneSpectrum BI) (hv : aX ∈ v.asIdeal) :
    v.valuation F (algebraMap Kz F (Algebra.trace Kz F Y)) ≤ 1 := by
  obtain ⟨s, g, hs, h⟩ := trace_small (Kz := Kz) (K := K) (F := F) 0 (Y := alg X * Y) fun w' hw' ↦ by
    rw [pow_zero, Valuation.map_mul]
    exact mul_lt_one_of_lt_of_le ((w'.valuation_lt_one_iff_mem (K := F) aX).2 (mem_placesX.1 hw')) (hY w' hw')
  have h1 := val_of_mul_eq (F := F) v hv hs h
  rw [IsScalarTower.algebraMap_apply K[X] Kz F, ← Algebra.smul_def, LinearMap.map_smul, smul_eq_mul, map_mul, ← IsScalarTower.algebraMap_apply,
    Valuation.map_mul, zero_add, pow_one] at h1
  have hX0 : 0 < v.valuation F (alg X) := by
    rw [zero_lt_iff, Ne, map_eq_zero, map_eq_zero_iff _ (FaithfulSMul.algebraMap_injective K[X] F)]; exact X_ne_zero
  exact (mul_le_iff_le_one_right hX0).1 h1

/-- With `a` a pole and `val y′ ≤ val y`, `y′ + a y` is not smaller than `y`. -/
lemma val_le_of_pole (w c0 : K[X]) (hD : ∀ p : K[X], (alg p)′ = alg (implicitDeriv w p)) (hc0 : implicitDeriv w X = X * c0)
    (v : HeightOneSpectrum BI) (hv : aX ∈ v.asIdeal) {a : F} (ha : 1 < v.valuation F a) (y : F) :
    v.valuation F y ≤ v.valuation F (y′ + a * y) := by
  rcases eq_or_ne y 0 with rfl | hy
  · simp
  have hy0 : 0 < v.valuation F y := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hy)
  have h1 : v.valuation F y < v.valuation F (a * y) := by rw [Valuation.map_mul]; exact (lt_mul_iff_one_lt_left hy0).2 ha
  rw [Valuation.map_add_eq_of_lt_right _ ((val_deriv_le w hD c0 hc0 v hv y).trans_lt h1)]
  exact h1.le

end Field

section Inf

variable {K : Type*} [Field K] [Differential K] [CharZero K] {L : Type*} [Field L] [Differential L] [Algebra K[X] L] [FaithfulSMul K[X] L]
  [IsDedekindDomain (integralClosure K[X] (AtInf L))] [IsFractionRing (integralClosure K[X] (AtInf L)) (AtInf L)]

local notation "BI" => integralClosure K[X] (AtInf L)
local notation "alg" => algebraMap K[X] L
local notation "algI" => algebraMap K[X] (AtInf L)

/-- **The first two coefficients at infinity** of a fraction without a pole there. -/
lemma val_expand (v : HeightOneSpectrum BI) (hv : AtZ v) {fa fq : K[X]} (hfq : fq.Monic) (h : v.valuation (AtInf L) (toInf (alg fa / alg fq)) ≤ 1) :
    fa.natDegree ≤ fq.natDegree ∧
      v.valuation (AtInf L) (toInf (alg fa / alg fq) - algI (C (fa.coeff fq.natDegree) + C (coefM1Inf K fa fq) * X)) ≤
        v.valuation (AtInf L) (algI X) ^ 2 := by
  have h1 := modByMonic_add_div fa fq
  have hq0 : alg fq ≠ 0 := (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective K[X] L)).2 hfq.ne_zero
  have e : toInf (alg fa / alg fq) = toInf (alg (fa %ₘ fq) / alg fq) + toInf (alg (fa /ₘ fq)) := by
    change alg fa / alg fq = alg (fa %ₘ fq) / alg fq + alg (fa /ₘ fq)
    conv_lhs => rw [← h1, map_add, map_mul]
    field_simp
  have hd : (fa /ₘ fq).natDegree = 0 := by
    by_contra hd
    have h2 := one_lt_val_pole v hv (Q := fa /ₘ fq) (by omega) (L := L)
    have h3 := (val_proper_le v hv (fa := fa) hfq (L := L)).trans_lt (val_X_lt_one v hv)
    rw [e, Valuation.map_add_eq_of_lt_right _ (h3.trans h2)] at h
    exact absurd h (not_le.2 h2)
  have hdeg := degree_modByMonic_lt fa hfq
  have hc : fa /ₘ fq = C (fa.coeff fq.natDegree) := by
    rw [eq_C_of_natDegree_eq_zero hd]
    congr 1
    conv_rhs => rw [← h1]
    rw [coeff_add, coeff_eq_zero_of_degree_lt (hdeg.trans_le degree_le_natDegree), zero_add, eq_C_of_natDegree_eq_zero hd, coeff_mul_C,
      hfq.coeff_natDegree, one_mul, coeff_C_zero]
  refine ⟨?_, ?_⟩
  · rw [← h1, hc]
    refine (natDegree_add_le _ _).trans (max_le (natDegree_le_natDegree hdeg.le) ?_)
    exact (natDegree_mul_le).trans (by rw [natDegree_C, add_zero])
  · have h2 : toInf (alg (fa /ₘ fq)) = algI (C (fa.coeff fq.natDegree)) := by
      rw [hc]; change alg (C _) = zMap K L (C _); simp [zMap]
    rw [e, h2, map_add, show ∀ x y z : AtInf L, x + y - (y + z) = x - z from fun _ _ _ ↦ by ring]
    exact val_proper_sub v hv hfq

end Inf

section Cutoff

variable {K : Type*} [Field K] [Differential K] [CharZero K] {L : Type*} [Field L] [Differential L] [Algebra K[X] L] [FaithfulSMul K[X] L]
  [NzUnit K L] [Algebra K L] [IsScalarTower K K[X] L]
  [IsDedekindDomain (integralClosure K[X] (AtInf L))] [IsFractionRing (integralClosure K[X] (AtInf L)) (AtInf L)]
  [Module.Finite K (RBar K L)]

local notation "BI" => integralClosure K[X] (AtInf L)
local notation "aX" => algebraMap K[X] (integralClosure K[X] (AtInf L)) X

/-- `E = 1 - (1 - uᵐ)ᵐ` in `O_∞`. -/
def cutO (u : oInf K L) (m : ℕ) : oInf K L := 1 - (1 - u ^ m) ^ m

local notation "val" => HeightOneSpectrum.valuation (R := integralClosure K[X] (AtInf L)) (AtInf L)

lemma val_oInf_le (v : HeightOneSpectrum BI) (hv : aX ∈ v.asIdeal) (x : oInf K L) : val v (toInf (x : L)) ≤ 1 := val_le_one_of_intInf x.2 v (atZ_of_mem hv)

lemma val_oInf_pow (v : HeightOneSpectrum BI) (x : oInf K L) (m : ℕ) : val v (toInf ((x ^ m : oInf K L) : L)) = val v (toInf (x : L)) ^ m := map_pow (val v) (toInf (x : L)) m

/-- High powers of an element that vanishes at the place. -/
lemma val_pow_le_pow (v : HeightOneSpectrum BI) (hv : aX ∈ v.asIdeal) {x : oInf K L} (hx : val v (toInf (x : L)) < 1) {n m j : ℕ} (hn : Module.finrank K (RBar K L) ≤ n) (hm : n * j ≤ m) :
    val v (toInf (x : L)) ^ m ≤ val v (toInf (zO K L : L)) ^ j :=
  calc val v (toInf (x : L)) ^ m ≤ val v (toInf (x : L)) ^ (n * j) := pow_le_pow_right_of_le_one' hx.le hm
    _ = (val v (toInf (x : L)) ^ n) ^ j := pow_mul _ _ _
    _ ≤ _ := pow_le_pow_left' (val_pow_le hv hx hn) j

/-- `E` is close to `1` where `u` is `1`. -/
lemma cutO_near (v : HeightOneSpectrum BI) (hv : aX ∈ v.asIdeal) {u : oInf K L} (hu : val v (toInf ((1 - u : oInf K L) : L)) < 1) {n m j : ℕ} (hn : Module.finrank K (RBar K L) ≤ n) (hm : n * j ≤ m) :
    val v (toInf ((cutO u m : oInf K L) : L) - 1) ≤ val v (toInf (zO K L : L)) ^ j := by
  have h1 : val v (toInf ((1 - u ^ m : oInf K L) : L)) < 1 := by
    obtain ⟨c, hc⟩ := sub_dvd_pow_sub_pow (1 : oInf K L) u m
    rw [one_pow] at hc
    have : val v (toInf ((1 - u ^ m : oInf K L) : L)) = val v (toInf ((1 - u : oInf K L) : L)) * val v (toInf (c : L)) := by
      rw [hc]; exact Valuation.map_mul (val v) _ _
    rw [this]; exact mul_lt_one_of_lt_of_le hu (val_oInf_le v hv c)
  have h2 : toInf ((cutO u m : oInf K L) : L) - 1 = -toInf (((1 - u ^ m) ^ m : oInf K L) : L) := by
    change ((cutO u m : oInf K L) : L) - 1 = -(((1 - u ^ m) ^ m : oInf K L) : L)
    rw [cutO]; push_cast; ring
  rw [h2, Valuation.map_neg, val_oInf_pow v]
  exact val_pow_le_pow v hv h1 hn hm

/-- `E` is close to `0` where `u` is `0`. -/
lemma cutO_far (v : HeightOneSpectrum BI) (hv : aX ∈ v.asIdeal) {u : oInf K L} (hu : val v (toInf (u : L)) < 1) {n m j : ℕ} (hn : Module.finrank K (RBar K L) ≤ n) (hm : n * j ≤ m) :
    val v (toInf ((cutO u m : oInf K L) : L)) ≤ val v (toInf (zO K L : L)) ^ j := by
  obtain ⟨c, hc⟩ := sub_dvd_pow_sub_pow (1 : oInf K L) (1 - u ^ m) m
  rw [one_pow, sub_sub_cancel] at hc
  have : val v (toInf ((cutO u m : oInf K L) : L)) = val v (toInf (u : L)) ^ m * val v (toInf (c : L)) := by
    rw [cutO, hc, ← val_oInf_pow v]; exact Valuation.map_mul (val v) _ _
  rw [this]
  exact (mul_le_of_le_one_right' (val_oInf_le v hv c)).trans (val_pow_le_pow v hv hu hn hm)

end Cutoff

section Deriv

variable {α K : Type*} [Field K] [Differential K] [CharZero K] {P : RischOps α} (R : RischField K P) {L : Type*} [Field L] [Differential L]
  [Algebra K[X] L] [FaithfulSMul K[X] L] {exp : Bool} {η : α}
  (hD : ∀ p : K[X], (algebraMap K[X] L p)′ = algebraMap K[X] L (implicitDeriv (GPoly.toPoly R.M (ktW P.O exp η)) p))

include hD in
/-- The derivation in the variable `X = 1/t`: `X ∣ X′`. -/
lemma exists_deriv_atInf : ∃ w c0 : K[X], (∀ p : K[X], (algebraMap K[X] (AtInf L) p)′ = algebraMap K[X] (AtInf L) (implicitDeriv w p)) ∧
    implicitDeriv w X = X * c0 := by
  cases exp with
  | true =>
    rw [toPoly_ktW_true, C_0, zero_add] at hD
    exact ⟨_, C (-R.M.sem η), deriv_atInf_exp _ hD, by rw [implicitDeriv_X]; ring⟩
  | false =>
    rw [toPoly_ktW_false, C_0, zero_mul, add_zero] at hD
    exact ⟨_, -C (R.M.sem η) * X, deriv_atInf_prim _ hD, by rw [implicitDeriv_X]; ring⟩

end Deriv

section Read

variable {α K : Type*} [Field K] [Differential K] [CharZero K] {P : RischOps α} (R : RischField K P)

local notation "tp" => GPoly.toPoly R.M

/-- `infQ` at an exponential level. -/
lemma infQ_exp {η : α} (hW : NoNewConst (tp (ktW P.O true η))) (hη : R.ldrOk (R.M.sem η)) (n : ℕ) {q : GFrac α} (hq : (tp q.2).Monic)
    (hle : (tp q.1).natDegree ≤ (tp q.2).natDegree) {m j : ℤ} {u : K} (hm : m ≠ 0) (hu : u ≠ 0)
    (h : m * -(n * (tp q.1).coeff (tp q.2).natDegree) = logDeriv u + j * -R.M.sem η) : infQ P true η n q = -(j / m : ℚ) := by
  have h0 : R.M.sem (coef0 P.O q) = (tp q.1).coeff (tp q.2).natDegree := by
    rw [coef0, sem_fInf R.M _ _ hq hle, hq.leadingCoeff, div_one]
  rw [toPoly_ktW_true, C_0, zero_add] at hW
  have hs := R.logDerivRel_spec (P.O.neg (P.O.mul (P.O.natCast n) (coef0 P.O q))) [η] (by simpa using hη)
  simp only [List.map_cons, List.map_nil, R.M.sem_neg, R.M.sem_mul, R.M.sem_natCast, h0] at hs
  obtain ⟨x, hx, hx'⟩ := logDerivRel_ratio (R.M.sem η) (fun j y hj hy hl ↦ (noNewConst_exp_iff _).1 hW j y hj hy hl) _ _ hs m (-j) hm u hu
    (by rw [h]; push_cast; ring)
  obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.1 hx
  simp only [infQ, ↓reduceIte, expS, hr, Option.map_some, Option.getD_some]
  rw [hx']; push_cast; ring

/-- `infQ` at a primitive level. -/
lemma infQ_prim {η : α} (hW : NoNewConst (tp (ktW P.O false η))) (n : ℕ) {q : GFrac α} (hq : (tp q.2).Monic) {r : ℚ} {z : K}
    (h : n * coefM1Inf K (tp q.1) (tp q.2) = r * -R.M.sem η - z′) : infQ P false η n q = -r := by
  rw [toPoly_ktW_false, C_0, zero_mul, add_zero] at hW
  have := primK_eq R η (P.O.mul (P.O.natCast n) (coefM1 P.O q.1 q.2)) ((noNewConst_prim_iff _).1 hW) (-r) z
    (by rw [R.M.sem_mul, R.M.sem_natCast, sem_coefM1_inf R.M _ _ hq, h]; push_cast; ring)
  simp [infQ, this]

end Read

section Main

variable {α β κ K : Type*} [Field K] [Differential K] [CharZero K] {P : RischOps α} (R : RischField K P) {L : Type*} [Field L] [Differential L]
  [Algebra K[X] L] [FaithfulSMul K[X] L] [NzUnit K L] [Algebra K L] [IsScalarTower K K[X] L]
  [IsDedekindDomain (integralClosure K[X] (AtInf L))] [IsFractionRing (integralClosure K[X] (AtInf L)) (AtInf L)]
  [Module.Finite K[X] (integralClosure K[X] (AtInf L))] [Algebra (RatFunc K) L] [IsScalarTower K[X] (RatFunc K) L]
  {E : LinOps α β} {N : CField β L E.Q} {C' : ResCode α β} {k : ℕ} {b : Module.Basis (Fin (k + 1)) K (RBar K L)}
  (hC : ResModel R.M C' N b) (hE : LinModel R.M E N) {kr : Type*} [Field kr] [Algebra K kr] [Differential kr] {F : LinOps α κ}
  {Nk : CField κ kr F.Q} {ρ : RBar K L →ₐ[K] kr} {zs : List κ} {u : List α} (hk : ResFieldModel R.M b Nk ρ zs u) {θ : L} {fs : Row α}
  (S : Setup R.M θ k fs) (hsp : ⊤ ≤ Submodule.span (RatFunc K) (Set.range fun i : Fin (k + 1) ↦ θ ^ (i : ℕ))) {T : ElCode α β}
  (hT : ElModel R.M N θ k T) {exp : Bool} {η : α}
  (hD : ∀ p : K[X], (algebraMap K[X] L p)′ = algebraMap K[X] L (implicitDeriv (GPoly.toPoly R.M (ktW P.O exp η)) p))
  (hW : NoNewConst (GPoly.toPoly R.M (ktW P.O exp η))) (hη : R.ldrOk (R.M.sem η))

local notation "BI" => integralClosure K[X] (AtInf L)
local notation "aX" => algebraMap K[X] (integralClosure K[X] (AtInf L)) X
local notation "alg" => algebraMap K[X] L
local notation "algI" => algebraMap K[X] (AtInf L)
local notation "ν" => valOfRes (rhoO_z ρ)

lemma sem_cutoff {Q : COps β} (N : CField β L Q) (x : β) (U : oInf K L) (hx : N.sem x = U) (m : ℕ) :
    N.sem (cutoff Q x m) = ((cutO U m : oInf K L) : L) := by
  rw [cutoff, cutO, N.sem_add, N.sem_neg, sem_powC, N.sem_add, N.sem_neg, sem_powC, N.sem_one, hx]
  push_cast; ring

include hC hE hk S hsp hT hD hW hη in
/-- **The bound at one place over infinity.** -/
theorem inf_bound (a : β) (y : L) :
    ν y ≤ max (ν (y′ + N.sem a * y) * (ν (zO K L : L) ^ (if exp then 0 else 1))⁻¹)
      (ν (zO K L : L) ^ infB P exp η (k + 1) fs T E.Q C' (E.comb P.O u C'.wt) a)⁻¹ := by
  have hfin := Module.Finite.of_basis b
  have hrk : Module.finrank K (RBar K L) ≤ k + 1 := by rw [finrank_rbar hC, hC.len]
  set v := placeOfRes (rhoO ρ) (rhoO_z ρ)
  have hv : aX ∈ v.asIdeal := rhoO_z ρ
  have hvz : AtZ v := atZ_of_mem hv
  set U := uO hC hE (u := u)
  set B := C'.bnd a
  set m := (k + 1) * (2 + B)
  set A := N.sem a
  have hzX : ∀ w' : HeightOneSpectrum BI, w'.valuation (AtInf L) (toInf (zO K L : L)) = w'.valuation (AtInf L) (algI X) := fun _ ↦ rfl
  have hz1 : v.valuation (AtInf L) (algI X) < 1 := val_X_lt_one v hvz
  have hz0 : ∀ w' : HeightOneSpectrum BI, 0 < w'.valuation (AtInf L) (algI X) := fun w' ↦ by
    rw [zero_lt_iff, Ne, map_eq_zero]; exact algI_X_ne_zero
  obtain ⟨w, c0, hD', hc0⟩ := exists_deriv_atInf R hD
  rcases lt_or_ge 1 (v.valuation (AtInf L) (toInf A)) with ha | ha
  · refine le_max_of_le_left ((val_le_of_pole w c0 hD' hc0 v hv ha (toInf y)).trans (le_mul_of_one_le_right' ?_))
    exact (one_le_inv₀ (pow_pos (hz0 v) _)).2 (pow_le_one₀ zero_le hz1.le)
  -- the cut-off
  set Eo := cutO U m
  have hEs : N.sem (E.Q.mul (cutoff E.Q (E.comb P.O u C'.wt) m) a) = (Eo : L) * A := by
    rw [N.sem_mul, sem_cutoff N _ U rfl]
  have hnear : v.valuation (AtInf L) (toInf (Eo : L) - 1) ≤ v.valuation (AtInf L) (algI X) ^ 2 := by
    refine (cutO_near v hv (u := U) (j := 2 + B) ?_ hrk le_rfl).trans (pow_le_pow_right_of_le_one' hz1.le (by omega))
    exact (val_oInf_lt_one_iff (rhoO_z ρ) _).2 (by rw [map_sub, map_one, uO_one hC hE hk, sub_self])
  have hfar : ∀ w' ∈ placesX (K := K) (F := AtInf L), w' ≠ v → w'.valuation (AtInf L) (toInf (Eo : L)) ≤ w'.valuation (AtInf L) (algI X) ^ 2 ∧
      w'.valuation (AtInf L) (toInf (Eo : L) * toInf A) ≤ w'.valuation (AtInf L) (algI X) ^ 2 := fun w' hw' hne ↦ by
    have hw := mem_placesX.1 hw'
    have h1 := cutO_far w' hw (u := U) (j := 2 + B) (m := m) (uO_zero hC hE hk w' hw hne) hrk le_rfl
    have hz := (val_X_lt_one w' (atZ_of_mem hw) (L := L)).le
    refine ⟨h1.trans (pow_le_pow_right_of_le_one' hz (by omega)), ?_⟩
    have h2 : w'.valuation (AtInf L) (algI X) ^ B * w'.valuation (AtInf L) (toInf A) ≤ 1 := by
      have := val_le_one_of_intInf (hC.bnd a) w' (atZ_of_mem hw)
      rwa [show toInf ((zO K L : L) ^ C'.bnd a * N.sem a) = algI X ^ B * toInf A from rfl, Valuation.map_mul, map_pow] at this
    rw [Valuation.map_mul]
    calc _ ≤ w'.valuation (AtInf L) (algI X) ^ (2 + B) * w'.valuation (AtInf L) (toInf A) := mul_le_mul_left h1 _
      _ = w'.valuation (AtInf L) (algI X) ^ 2 * (w'.valuation (AtInf L) (algI X) ^ B * w'.valuation (AtInf L) (toInf A)) := by
        rw [pow_add, mul_assoc]
      _ ≤ _ := mul_le_of_le_one_right' h2
  -- the trace
  have hEo : ∀ w' : HeightOneSpectrum BI, w'.valuation (AtInf L) (toInf A) ≤ 1 → aX ∈ w'.asIdeal →
      w'.valuation (AtInf L) (toInf (Eo : L) * toInf A) ≤ 1 := fun w' h hw ↦ by
    rw [Valuation.map_mul]; exact mul_le_one' (val_oInf_le w' hw Eo) h
  have hreg := trace_val_le_one (K := K) (F := AtInf L) (Kz := AtInf (RatFunc K)) (Y := toInf (Eo : L) * toInf A) (fun w' hw' ↦ by
    have hw := mem_placesX.1 hw'
    by_cases h : w' = v
    · rw [h]; exact hEo v ha hv
    · exact (hfar w' hw' h).2.trans (pow_le_one₀ zero_le (val_X_lt_one w' (atZ_of_mem hw) (L := L)).le)) v hv
  set q := elTr P.O (k + 1) fs (T.toEl (E.Q.mul (cutoff E.Q (E.comb P.O u C'.wt) m) a)) with hq
  have hqm : (GPoly.toPoly R.M q.2).Monic := (normFrac_spec R.M _).2.1
  set fa := GPoly.toPoly R.M q.1
  set fq := GPoly.toPoly R.M q.2
  have hk0 : ((k + 1 : ℕ) : RatFunc K) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
  have hTr : algebraMap (AtInf (RatFunc K)) (AtInf L) (Algebra.trace (AtInf (RatFunc K)) (AtInf L) (toInf (Eo : L) * toInf A)) =
      algI (C ((k + 1 : ℕ) : K)) * toInf (alg fa / alg fq) := by
    have h1 := elTr_spec R.M S hsp _ (hT.to_ok (E.Q.mul (cutoff E.Q (E.comb P.O u C'.wt) m) a))
    rw [hT.to_sem, hEs, finrank_curve R.M S hsp, eq_inv_mul_iff_mul_eq₀ hk0] at h1
    have h2 := congrArg (algebraMap (RatFunc K) L) h1
    rw [map_mul, map_natCast, GFrac.sem, map_div₀, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply] at h2
    rw [C_eq_natCast, map_natCast]
    exact h2.symm
  have hn1 : v.valuation (AtInf L) (algI (C ((k + 1 : ℕ) : K))) = 1 :=
    val_algI_unit v hvz (by rw [coeff_C_zero]; exact_mod_cast Nat.succ_ne_zero k)
  rw [hTr, Valuation.map_mul, hn1, one_mul] at hreg
  obtain ⟨hdeg, hexp⟩ := val_expand v hvz hqm hreg
  set f0 : K := (k + 1 : ℕ) * fa.coeff fq.natDegree
  set f1 : K := (k + 1 : ℕ) * coefM1Inf K fa fq
  have hf : v.valuation (AtInf L) (algebraMap (AtInf (RatFunc K)) (AtInf L)
      (Algebra.trace (AtInf (RatFunc K)) (AtInf L) (toInf (Eo : L) * toInf A)) - algI (C f0 + C f1 * X)) ≤ v.valuation (AtInf L) (algI X) ^ 2 := by
    rw [hTr, show C f0 + C f1 * X = C ((k + 1 : ℕ) : K) * (C (fa.coeff fq.natDegree) + C (coefM1Inf K fa fq) * X) by
      simp only [f0, f1, map_mul]; ring, map_mul, ← mul_sub, Valuation.map_mul, hn1, one_mul]
    exact hexp
  have hB : infB P exp η (k + 1) fs T E.Q C' (E.comb P.O u C'.wt) a = ⌈|infQ P exp η (k + 1) q|⌉₊ := rfl
  have hX2 : v.valuation (AtInf L) (algI X) ^ 2 < v.valuation (AtInf L) (algI X) := by
    rw [pow_two]; exact mul_lt_of_lt_one_left (hz0 v) hz1
  have hsm : ∀ w' ∈ placesX (K := K) (F := AtInf L), w'.valuation (AtInf L) (algI X) ^ 2 < w'.valuation (AtInf L) (algI X) ∧
      w'.valuation (AtInf L) (algI X) < 1 := fun w' hw' ↦ by
    have h1 := val_X_lt_one w' (atZ_of_mem (mem_placesX.1 hw')) (L := L)
    exact ⟨by rw [pow_two]; exact mul_lt_of_lt_one_left (hz0 w') h1, h1⟩
  cases exp with
  | true =>
    have hDe := hD
    rw [toPoly_ktW_true, C_0, zero_add] at hDe
    have h := special_exp (F := AtInf L) _ (deriv_atInf_exp _ hDe) (AtInf (RatFunc K)) rfl v hv (y := toInf y) (a := toInf A)
      (E := toInf (Eo : L)) ha (hnear.trans_lt (hX2.trans hz1))
      (fun w' hw' hne ↦ ⟨(hfar w' hw' hne).1.trans_lt ((hsm w' hw').1.trans (hsm w' hw').2),
        (hfar w' hw' hne).2.trans_lt ((hsm w' hw').1.trans (hsm w' hw').2)⟩) (f0 := f0) ?_
      (B := infB P true η (k + 1) fs T E.Q C' (E.comb P.O u C'.wt) a) (fun n j u hn hu h ↦ ?_)
    · simp only [↓reduceIte, pow_zero, inv_one, mul_one]; exact h
    · have h1 : ∀ x : AtInf L, x - algI (C f0) = (x - algI (C f0 + C f1 * X)) + algI (C f1) * algI X := fun x ↦ by
        rw [map_add algI, map_mul algI]; ring
      rw [h1]
      refine (Valuation.map_add _ _ _).trans (max_le (hf.trans hX2.le) ?_)
      rw [Valuation.map_mul]; exact mul_le_of_le_one_left' (val_algI_le v _)
    · rw [hB, infQ_exp R hW hη (k + 1) hqm hdeg hn hu h, abs_neg]
      exact Nat.le_ceil _
  | false =>
    have hDp := hD
    rw [toPoly_ktW_false, C_0, zero_mul, add_zero] at hDp
    have h := special_prim (F := AtInf L) _ (deriv_atInf_prim _ hDp) (AtInf (RatFunc K)) (c := -R.M.sem η) (by rw [C_neg]) v hv (y := toInf y)
      (a := toInf A) (E := toInf (Eo : L)) ha (hnear.trans_lt hX2)
      (fun w' hw' hne ↦ ⟨(hfar w' hw' hne).1.trans_lt (hsm w' hw').1, (hfar w' hw' hne).2.trans_lt (hsm w' hw').1⟩) hf
      (B := infB P false η (k + 1) fs T E.Q C' (E.comb P.O u C'.wt) a) (fun r z h ↦ ?_)
    · simp only [Bool.false_eq_true, ↓reduceIte, pow_one]; exact h
    · rw [hB, infQ_prim R hW (k + 1) hqm h, abs_neg]
      exact Nat.le_ceil _

end Main

end VerifiedRisch.R2
