import VerifiedRisch.CurveInf
import VerifiedRisch.R2InfSetup

/-!
# A curve over `K(t)` in the variable `1/t`

`AtInf L` is `L` with `K[X]` acting through `X ↦ 1/t`. The curve of `θ / tᵐ` over `K[1/t]` has the coefficients `infFs`; `flipCode` gives its codes from those of
the curve of `θ` over `K[t]` (`curve_flip`). At an exponential level `1/t` is again an exponential, so what holds at infinity for this curve is a
statement about the places over `t = 0` of the first one (`mem_oInf_atInf_iff`).
-/

open Polynomial Differential

set_option linter.unusedSectionVars false

namespace VerifiedRisch.R2

open GPoly Ech

section Code

variable {α β : Type*} (O : COps α)

/-- `Σ cⱼ(t) θʲ / d(t)` in the variables `1/t` and `θ / tᵐ`. -/
def flipEl (n m : ℕ) (a : El α) : El α :=
  let N := mInf (a.1 :: a.2) + m * n
  (revPad O N a.1, mkRow n fun j ↦ revPad O (N - m * j) (ent j a.2))

/-- The codes for `1/t` and `θ / tᵐ`. -/
def flipCode (n m : ℕ) (T : ElCode α β) : ElCode α β where
  toEl y := flipEl O n m (T.toEl y)
  ofEl a := T.ofEl (flipEl O n m a)

end Code

section Spec

variable {α K : Type*} [Field K] [Differential K] [CharZero K] {O : COps α} (M : CField α K O) {L : Type*} [Field L] [Differential L]
  [Algebra K[X] L] [FaithfulSMul K[X] L] [NzUnit K L]

local notation "tp" => GPoly.toPoly M

/-- **The value of a flipped code.** -/
lemma flipEl_spec (θ : L) (k m : ℕ) (a : El α) (ha : ElOk M k a) :
    ElOk M k (flipEl O (k + 1) m a) ∧ esem M (etaInf K θ m) k (flipEl O (k + 1) m a) = toInf (esem M θ k a) := by
  set N := mInf (a.1 :: a.2) + m * (k + 1) with hN
  have hd : (tp a.1).natDegree ≤ N := (natDegree_le_mInf M (a.1 :: a.2) 0).trans (Nat.le_add_right _ _)
  have hcj : ∀ j < k + 1, (rsem M a.2 j).natDegree ≤ N - m * j := fun j hj ↦ by
    have h1 : (rsem M a.2 j).natDegree ≤ mInf (a.1 :: a.2) := (natDegree_le_mInf M a.2 j).trans (le_max_right _ _)
    have h2 : m * j ≤ m * (k + 1) := Nat.mul_le_mul_left _ hj.le
    omega
  have hden : tp (flipEl O (k + 1) m a).1 = reflect N (tp a.1) := toPoly_revPad M N a.1 hd
  have hrow : ∀ j < k + 1, rsem M (flipEl O (k + 1) m a).2 j = reflect (N - m * j) (rsem M a.2 j) := fun j hj ↦ by
    rw [flipEl, rsem_mkRow]; simp only [hj, ↓reduceIte]
    exact toPoly_revPad M _ _ (hcj j hj)
  refine ⟨⟨?_, rsem_mkRow_supp _⟩, ?_⟩
  · rw [hden]; exact fun h ↦ ha.1 (by have := congrArg (reflect N) h; rwa [reflect_reflect, reflect_zero] at this)
  have hz : Ring.inverse (tE K L) ≠ 0 := by rw [Ring.inverse_eq_inv']; exact inv_ne_zero tE_ne_zero
  rw [esem_eq_div, hden, esem_eq_div]
  change _ / zMap K L _ = ev M θ (k + 1) a.2 / algebraMap K[X] L (tp a.1)
  have hnum : ev M (etaInf K θ m) (k + 1) (flipEl O (k + 1) m a).2 = Ring.inverse (tE K L) ^ N * ev M θ (k + 1) a.2 := by
    rw [ev, ev, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj := Finset.mem_range.1 hj
    rw [hrow j hj]
    change zMap K L _ * (Ring.inverse (tE K L) ^ m * θ) ^ j = _
    have h2 : m * j ≤ N := (Nat.mul_le_mul_left m hj.le).trans (Nat.le_add_left _ _)
    rw [zMap_reflect' _ _ (hcj j hj), mul_pow, ← pow_mul, ← Nat.sub_add_cancel h2, Nat.add_sub_cancel, pow_add]
    ring
  rw [hnum, zMap_reflect' _ _ hd, mul_comm (algebraMap K[X] L _)]
  exact mul_div_mul_left _ _ (pow_ne_zero _ hz)

/-- Twice `1/t` is `t`. -/
lemma algebraMap_atInf_atInf (p : K[X]) : algebraMap K[X] (AtInf (AtInf L)) p = toInf (toInf (algebraMap K[X] L p)) := by
  change zMap K (AtInf L) p = algebraMap K[X] L p
  have h : zMap K (AtInf L) = algebraMap K[X] L := by
    refine Polynomial.ringHom_ext (fun a ↦ ?_) ?_
    · rw [zMap_C]; exact zMap_C (E := L) a
    · rw [zMap_X, tE]
      change Ring.inverse (zMap K L X) = _
      rw [zMap_X]; exact Ring.inverse_inverse tE_isUnit
  exact congrFun (congrArg DFunLike.coe h) p

lemma etaInf_etaInf (θ : L) (m : ℕ) : etaInf K (etaInf K θ m) m = toInf (toInf θ) := by
  have h : Ring.inverse (tE K (AtInf L)) = toInf (tE K L) := by
    rw [← zMap_X]; exact algebraMap_atInf_atInf X
  change Ring.inverse (tE K (AtInf L)) ^ m * toInf (Ring.inverse (tE K L) ^ m * θ) = toInf θ
  rw [h]
  change tE K L ^ m * (Ring.inverse (tE K L) ^ m * θ) = θ
  rw [← mul_assoc, ← mul_pow, Ring.mul_inverse_cancel _ tE_isUnit, one_pow, one_mul]

lemma esem_atInf_atInf (θ : L) (k : ℕ) (a : El α) : esem M (toInf (toInf θ) : AtInf (AtInf L)) k a = toInf (toInf (esem M θ k a)) := by
  rw [esem_eq_div, esem_eq_div, ev, ev]
  simp only [algebraMap_atInf_atInf]
  rfl

/-- **What is regular at infinity for the flipped curve**: regular at `t = 0`. -/
lemma mem_oInf_atInf_iff (x : L) : IntInf K (AtInf L) (toInf x) ↔ ∃ s : K[X], s.coeff 0 ≠ 0 ∧ IsIntegral K[X] (algebraMap K[X] L s * x) := by
  have h : zMap K (AtInf L) = algebraMap K[X] L := RingHom.ext fun p ↦ algebraMap_atInf_atInf p
  rw [IntInf, h]
  rfl

variable (K L) in
/-- `K` acts on `AtInf L` as on `L`. -/
@[instance_reducible] noncomputable def algKFlip [Algebra K L] : Algebra K (AtInf L) := inferInstanceAs (Algebra K L)

variable (K L) in
/-- `K(t)` acts on `AtInf L` through `t ↦ 1/t`. -/
@[instance_reducible] noncomputable def algFlip : Algebra (RatFunc K) (AtInf L) :=
  (IsFractionRing.lift (K := RatFunc K) (FaithfulSMul.algebraMap_injective K[X] (AtInf L))).toAlgebra

lemma towerKFlip [Algebra K L] [IsScalarTower K K[X] L] : letI := algKFlip K L; IsScalarTower K K[X] (AtInf L) := by
  let _ := algKFlip K L
  refine IsScalarTower.of_algebraMap_eq fun a ↦ ?_
  change algebraMap K L a = zMap K L (C a)
  rw [zMap_C, IsScalarTower.algebraMap_apply K K[X] L]; rfl

lemma towerFlip : letI := algFlip K L; IsScalarTower K[X] (RatFunc K) (AtInf L) := by
  let _ := algFlip K L
  exact IsScalarTower.of_algebraMap_eq fun p ↦ (IsFractionRing.lift_algebraMap _ p).symm

omit [Algebra K[X] L] [FaithfulSMul K[X] L] [NzUnit K L] in
/-- The codes of `L`, for `AtInf L`. -/
abbrev flipField {β : Type*} {Q : COps β} (N : CField β L Q) : CField β (AtInf L) Q := N

variable {M} [Algebra K L] [IsScalarTower K K[X] L] [Algebra (RatFunc K) L] [IsScalarTower K[X] (RatFunc K) L] {β : Type*} {E : LinOps α β}
  {N : CField β L E.Q} {T : ElCode α β} {θ : L} {k : ℕ} {fs : Row α} (hc : CurveOk M E N T θ k fs)

include hc in
/-- **The curve in the variable `1/t`.** -/
theorem curve_flip : letI := algKFlip K L; letI := algFlip K L; haveI := towerKFlip (K := K) (L := L); haveI := towerFlip (K := K) (L := L);
    CurveOk (L := AtInf L) M E (flipField N) (flipCode O (k + 1) (mC (k + 1) fs) T) (etaInf K θ (mC (k + 1) fs)) k (infFs O (k + 1) fs) := by
  let _ := algKFlip K L; let _ := algFlip K L; have _ := towerKFlip (K := K) (L := L); have _ := towerFlip (K := K) (L := L)
  have S := setupInf M (RatFunc K) hc.setup
  refine ⟨⟨hc.lin.emb, hc.lin.rows⟩, ⟨fun y ↦ ?_, fun y ↦ ?_, fun a ha ↦ ?_⟩, S, ?_⟩
  · exact (flipEl_spec M θ k _ _ (hc.el.to_ok y)).1
  · exact (flipEl_spec M θ k _ _ (hc.el.to_ok y)).2.trans (hc.el.to_sem y)
  · obtain ⟨h1, h2⟩ := flipEl_spec M (etaInf K θ (mC (k + 1) fs)) k (mC (k + 1) fs) a ha
    rw [etaInf_etaInf, esem_atInf_atInf] at h2
    exact (hc.el.of_sem _ h1).trans h2
  · have hli := S.hli.localization (RatFunc K) (nonZeroDivisors K[X])
    have h0 : Module.finrank (RatFunc K) L = k + 1 := finrank_curve M hc.setup hc.span
    have hrk : Module.finrank (RatFunc K) (AtInf L) = k + 1 := by
      rw [IsLocalization.finrank_eq (R := K[X]) (S := RatFunc K) (N := AtInf L) (nonZeroDivisors K[X]) le_rfl,
        ← IsLocalization.finrank_eq (R := K[X]) (S := AtInf (RatFunc K)) (N := AtInf L) (nonZeroDivisors K[X]) le_rfl]
      exact h0
    have := Module.finite_of_finrank_pos (R := RatFunc K) (M := AtInf L) (by rw [hrk]; exact Nat.succ_pos k)
    exact (hli.span_eq_top_of_card_eq_finrank' (by rw [Fintype.card_fin, hrk])).ge

end Spec

end VerifiedRisch.R2
