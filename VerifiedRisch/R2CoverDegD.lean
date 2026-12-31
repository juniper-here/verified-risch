import VerifiedRisch.R2CoverDeg
import VerifiedRisch.R2CoverCountD
import VerifiedRisch.R2CoverExtCl

/-!
# Residue fields of finite degree at the places over `e` and infinity

`PlcResD e dg r`: the residue field of the place `s` has the basis `r s 0, …, r s (dg s − 1)`
over `K`, made of elements of `Ō` (at the places over `e`) or without pole at infinity (at the
places over infinity). `dg s` is the degree of `s`.

The degree bounds, weighted by the degrees (with the elements of exact order of `R2CoverDeg`):

* **`sum_plcN_fin_le_d`**: `Σ_s deg(s) ord_s(e) ≤ n deg e` over the places over `e`;
* **`sum_plcN_inf_le_d`**: `Σ_P deg(P) ord_P(z) ≤ n` over the places over infinity.

The elements used are `z rⱼ`, `z` of order exactly `i` at `s` and of large order elsewhere
(`exists_fin_val`, `exists_inf_val`): a nonzero combination `Σ cⱼ z rⱼ` has order exactly `i` at
`s`, as `Σ cⱼ rⱼ` is a unit there.
-/

open Polynomial Differential IsDedekindDomain WithZero Module

set_option linter.unusedSectionVars false

namespace VerifiedRisch.R2

open GPoly Ech Round2

variable {α K : Type*} [Field K] [CharZero K] [Differential K] {O : COps α} {M : CField α K O}
variable {L : Type*} [Field L] [CharZero L] [Differential L] [Algebra K[X] L] [FaithfulSMul K[X] L]
  [NoZeroSMulDivisors K[X] L] [Algebra K L] [IsScalarTower K K[X] L] [DifferentialAlgebra K L]
  {θ : L} {k : ℕ} {fs : Row α}
  [IsDedekindDomain (integralClosure K[X] L)] [IsFractionRing (integralClosure K[X] L) L]
  [IsDedekindDomain (integralClosure K[X] (AtInf L))]
  [IsFractionRing (integralClosure K[X] (AtInf L)) (AtInf L)]
  [Module.Finite K[X] (integralClosure K[X] (AtInf L))]

local notation "BI" => integralClosure K[X] (AtInf L)

variable (K L) in
/-- Integral at the ring of a place: in `Ō` over `e`, without pole at infinity over infinity. -/
def PlcInt {e : K[X]} : Plc K L e → L → Prop
  | .inl _, x => IsIntegral K[X] x
  | .inr _, x => IntInf K L x

variable (K L) in
/-- **The residue fields of the places over `e` and infinity**: the residue field of `s` has the
basis `r s` over `K`, of elements integral at the ring of `s`; `dg s` is the degree of `s`. -/
structure PlcResD (e : K[X]) (dg : Plc K L e → ℕ) (r : (s : Plc K L e) → Fin (dg s) → L) :
    Prop where
  res : ResD (K := K) (plcVal K L e) dg r
  int : ∀ s j, PlcInt K L s (r s j)

/-- An element integral at the ring of a place is integral at every place of the same kind. -/
lemma PlcInt.val_le_one {e : K[X]} {s : Plc K L e} {x : L} (hx : PlcInt K L s x) :
    ∀ s', s'.isLeft = s.isLeft → plcVal K L e s' x ≤ 1 := by
  rcases s with a | b <;> rintro (a' | b') h
  · exact val_le_one_of_isIntegral hx a'.1
  · simp at h
  · simp at h
  · exact val_le_one_of_intInf hx b'.1 b'.2

/-- A nonzero combination of a residue basis is a unit at its place. -/
lemma PlcResD.val_sum_eq_one {e : K[X]} {dg : Plc K L e → ℕ} {r : (s : Plc K L e) → Fin (dg s) → L}
    (h : PlcResD K L e dg r) (s : Plc K L e) {c : Fin (dg s) → K} (hc : c ≠ 0) :
    plcVal K L e s (∑ j, c j • r s j) = 1 := by
  refine le_antisymm (Valuation.map_sum_le _ fun j _ ↦
    (val_smul_le_of_one h.res.one s _ _).trans (h.res.le s j)) ?_
  by_contra hlt
  exact hc (h.res.indep s c (not_le.1 hlt))

/-- The elements `z rⱼ` of the degree bounds: `z` of order `i` at `s` and `≥ m` at the others of
its kind. -/
lemma blk_props {e : K[X]} {dg : Plc K L e → ℕ} {r : (s : Plc K L e) → Fin (dg s) → L}
    (h : PlcResD K L e dg r) (s : Plc K L e) {z : L} {i : ℕ}
    (hz : plcVal K L e s z = exp (-(i : ℤ))) :
    (∀ j, plcVal K L e s (z * r s j) ≤ exp (-(i : ℤ))) ∧
      ∀ c : Fin (dg s) → K, c ≠ 0 → plcVal K L e s (∑ j, c j • (z * r s j)) = exp (-(i : ℤ)) := by
  refine ⟨fun j ↦ ?_, fun c hc ↦ ?_⟩
  · rw [map_mul, hz]
    exact (mul_le_mul' le_rfl (h.res.le s j)).trans (by rw [mul_one])
  · have : ∑ j, c j • (z * r s j) = z * ∑ j, c j • r s j := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by rw [mul_smul_comm]
    rw [this, map_mul, hz, h.val_sum_eq_one s hc, mul_one]

section Fin

variable {e : K[X]}

/-- **`Σ_s deg(s) ord_s(e) ≤ n deg e`** over the places over `e`, when `w₀, …, w_{n−1}` span `Ō`
over `K[t]`. -/
theorem sum_plcN_fin_le_d (he : e ≠ 0) {dg : Plc K L e → ℕ} {r : (s : Plc K L e) → Fin (dg s) → L}
    (hR : PlcResD K L e dg r) [Fintype (PlcF K L e)] {n : ℕ}
    (w : Fin n → L) (hw : ∀ i, IsIntegral K[X] (w i))
    (hspan : ∀ x, IsIntegral K[X] x → ∃ p : Fin n → K[X], x = ∑ i, algebraMap K[X] L (p i) * w i) :
    ∑ a : PlcF K L e, (plcN K L e (.inl a) * dg (.inl a) : ℤ) ≤ n * e.natDegree := by
  classical
  set d := e.natDegree
  set v : PlcF K L e → Valuation L ℤᵐ⁰ := fun a ↦ plcVal K L e (.inl a) with hv
  have hone : ∀ a (c : K), c ≠ 0 → v a (algebraMap K L c) = 1 := fun a c hc ↦ hR.res.one _ c hc
  set g : Fin n × Fin d → L := fun q ↦ algebraMap K[X] L (X ^ (q.2 : ℕ)) * w q.1
  set u : Fin (n * d) → L := g ∘ finProdFinEquiv.symm
  have hgu : Submodule.span K (Set.range g) ≤ Submodule.span K (Set.range u) :=
    Submodule.span_mono fun _ ⟨q, hq⟩ ↦ ⟨finProdFinEquiv q, by simp [u, hq]⟩
  set ε := algebraMap K[X] L e with hε
  set Z := Submodule.span K {x | ∃ y, IsIntegral K[X] y ∧ x = ε * y} with hZdef
  set m : PlcF K L e → ℕ := fun a ↦ plcN K L e (.inl a) with hm
  have hZ : ∀ x ∈ Z, ∀ a, v a x ≤ exp (-(m a : ℤ)) := fun x hx a ↦ by
    induction hx using Submodule.span_induction with
    | mem x hx' =>
      obtain ⟨y, hy, hxy⟩ := hx'
      rw [hxy, map_mul]
      calc v a ε * v a y ≤ exp (-(m a : ℤ)) * 1 := by
            refine mul_le_mul' (le_of_eq (plcVal_inl_e he a)) ?_
            exact val_le_one_of_isIntegral hy a.1
        _ = _ := mul_one _
    | zero => simp
    | add x y _ _ hx hy => exact (Valuation.map_add _ _ _).trans (max_le hx hy)
    | smul c x _ hx => exact (val_smul_le_of_one hone a c x).trans hx
  choose z hzI hzv hzo using fun (a : PlcF K L e) (i : Fin (m a)) ↦ exists_fin_val he a i
  set y : (a : PlcF K L e) → Fin (m a) → Fin (dg (.inl a)) → L := fun a i j ↦ z a i * r (.inl a) j
  have hsum := sum_le_of_span_d (d := fun a ↦ dg (.inl a)) hone u Z m hZ y
    (fun a i j ↦ by
      obtain ⟨p, hp⟩ := hspan _ ((hzI a i).mul (hR.int (.inl a) j))
      rw [show y a i j = z a i * r (.inl a) j from rfl, hp]
      exact sup_le_sup_right hgu Z (mem_span_add_eOb he w hw p))
    (fun a i j ↦ (blk_props hR (.inl a) (hzv a i)).1 j)
    (fun a i c hc ↦ (blk_props hR (.inl a) (hzv a i)).2 c hc)
    (fun a i j a' ha' ↦ by
      show plcVal K L e (.inl a') (z a i * r (.inl a) j) ≤ _
      rw [map_mul]
      exact (mul_le_mul' (hzo a i a' ha') (val_le_one_of_isIntegral (hR.int (.inl a) j) a'.1)).trans
        (by rw [mul_one]))
  exact_mod_cast hsum

end Fin

section Inf

variable (F : Type*) [Field F] [Algebra K[X] F] [IsFractionRing K[X] F] [Algebra F L]
  [IsScalarTower K[X] F L] [Algebra.IsSeparable F L]
variable (S : Setup M θ k fs)
  (hsp : ⊤ ≤ Submodule.span F (Set.range fun i : Fin (k + 1) ↦ θ ^ (i : ℕ)))

include S hsp in
/-- **`Σ_P deg(P) ord_P(z) ≤ n`** over the places over infinity. -/
theorem sum_plcN_inf_le_d (e : K[X]) {dg : Plc K L e → ℕ} {r : (s : Plc K L e) → Fin (dg s) → L}
    (hR : PlcResD K L e dg r) [Fintype (PlcI K L)] {o : Ord α}
    {Ob : Subalgebra K[X] (AtInf L)} (I : Inv M (etaInf K θ (mC (k + 1) fs)) k o Ob)
    (hP : PMax Ob X) :
    ∑ b : PlcI K L, (plcN K L e (.inr b) * dg (.inr b) : ℤ) ≤ k + 1 := by
  classical
  set v : PlcI K L → Valuation L ℤᵐ⁰ := fun b ↦ plcVal K L e (.inr b) with hv
  have hone : ∀ b (c : K), c ≠ 0 → v b (algebraMap K L c) = 1 := fun b c hc ↦ hR.res.one _ c hc
  set u : Fin (k + 1) → L := fun j ↦ vInf (M := M) (θ := θ) (k := k) (fs := fs) o j
  set Z := Submodule.span K {y | ∃ y', IntInf K L y' ∧ y = zMap K L X * y'} with hZdef
  set m : PlcI K L → ℕ := fun b ↦ plcN K L e (.inr b) with hm
  have hZ : ∀ x ∈ Z, ∀ b, v b x ≤ exp (-(m b : ℤ)) := fun x hx b ↦ by
    induction hx using Submodule.span_induction with
    | mem x hx' =>
      obtain ⟨y, hy, hxy⟩ := hx'
      rw [hxy, map_mul]
      calc v b (zMap K L X) * v b y ≤ exp (-(m b : ℤ)) * 1 := by
            refine mul_le_mul' (le_of_eq (val_inr_z (e := e) b)) ?_
            exact val_le_one_of_intInf hy b.1 b.2
        _ = _ := mul_one _
    | zero => simp
    | add x y _ _ hx hy => exact (Valuation.map_add _ _ _).trans (max_le hx hy)
    | smul c x _ hx => exact (val_smul_le_of_one hone b c x).trans hx
  choose z hzI hzv hzo using fun (b : PlcI K L) (i : Fin (m b)) ↦ exists_inf_val (e := e) b i
  set y : (b : PlcI K L) → Fin (m b) → Fin (dg (.inr b)) → L := fun b i j ↦ z b i * r (.inr b) j
  have hint : ∀ b i j, IntInf K L (y b i j) := fun b i j ↦ intInf_of_val fun w hw ↦ by
    change w.valuation (AtInf L) (toInf (z b i) * toInf (r (.inr b) j)) ≤ 1
    rw [Valuation.map_mul]
    exact mul_le_one' (val_le_one_of_intInf (hzI b i) w hw)
      (val_le_one_of_intInf (hR.int (.inr b) j) w hw)
  have hsum := sum_le_of_span_d (d := fun b ↦ dg (.inr b)) hone u Z m hZ y
    (fun b i j ↦ mem_span_add_zInt F S hsp I hP (hint b i j))
    (fun b i j ↦ (blk_props hR (.inr b) (hzv b i)).1 j)
    (fun b i c hc ↦ (blk_props hR (.inr b) (hzv b i)).2 c hc)
    (fun b i j b' hb' ↦ by
      show plcVal K L e (.inr b') (z b i * r (.inr b) j) ≤ _
      rw [map_mul]
      exact (mul_le_mul' (hzo b i b' hb')
        (val_le_one_of_intInf (hR.int (.inr b) j) b'.1 b'.2)).trans (by rw [mul_one]))
  exact_mod_cast hsum

end Inf

end VerifiedRisch.R2
