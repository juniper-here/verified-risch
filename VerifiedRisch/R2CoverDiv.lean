import VerifiedRisch.R2CoverRelFun
import VerifiedRisch.R2TorsOrd

/-!
# Codes of divisors at the finite places, from codes of prime ideals

`relFun_spec` needs, for a relation `r`, an ideal code `I` of its finite part:
`x ∈ I ↔ v(x) ≤ exp (−r v)` at every finite place `v` (`DivCode r I`). This file builds such codes
from codes of prime ideals by `idInv` and `idMul`, using valuations only.

* `exists_val_eq` (approximation): if `r` vanishes away from the places containing `ε ≠ 0`, every
  place `v` has an element `y` with `w(y) ≤ exp (−r w)` everywhere and `v(y) = exp (−r v)` (the
  Chinese remainder theorem for `b`, then `y = b / εᴺ`);
* `divCode_idInv`: if every element of `J` has orders `≥ r` and each bound is attained, `(Ō : J)`
  is exactly the set of orders `≥ −r`;
* **`relCode_spec`**: from codes of `r` and `r₀` (vanishing away from `e`), `relCode I I₀ =
  (Ō : (Ō : I) I₀)` codes `r − r₀`, with the code facts that `princGen` needs;
* `divCode_of_prime`: a prime ideal code codes its place; `divCode_idOne`: `idOne` codes `0`.

What is left as an interface is the prime ideal code of each place over `e`
(`DivCode (finPart δ_P) F` with `IdlOk F`), and the lattice codes at infinity (`InfBound`).
-/

open Polynomial Differential IsDedekindDomain WithZero

set_option linter.unusedSectionVars false

namespace VerifiedRisch.R2

open GPoly Ech Round2

/-! ### Approximation -/

section Approx

variable {B L : Type*} [CommRing B] [IsDedekindDomain B] [Field L] [Algebra B L]
  [IsFractionRing B L]

local notation "ι" => algebraMap B L

/-- The valuation of a nonzero element of `B` is `exp (−n)` for a natural number `n`. -/
lemma val_eq_exp_nat (v : HeightOneSpectrum B) {x : B} (hx : x ≠ 0) :
    v.valuation L (ι x) = exp (-((-log (v.valuation L (ι x))).toNat : ℤ)) := by
  have h0 : v.valuation L (ι x) ≠ 0 :=
    (Valuation.ne_zero_iff _).2 ((map_ne_zero_iff _ (IsFractionRing.injective B L)).2 hx)
  have hle : log (v.valuation L (ι x)) ≤ 0 := by
    rw [← exp_le_one_iff, exp_log h0]; exact v.valuation_le_one (K := L) x
  rw [Int.toNat_of_nonneg (by omega), neg_neg, exp_log h0]

/-- **Approximation with an exact valuation at one place.** Let `r` vanish away from the places
containing `ε ≠ 0`. For every place `v` there is `y` with `w(y) ≤ exp (−r w)` at every place `w`
and `v(y) = exp (−r v)`: `y = b / εᴺ` with `b` from the Chinese remainder theorem. -/
theorem exists_val_eq {ε : B} (hε : ε ≠ 0) (r : HeightOneSpectrum B → ℤ)
    (hr : ∀ w, ε ∉ w.asIdeal → r w = 0) (v : HeightOneSpectrum B) :
    ∃ y : L, (∀ w, w.valuation L y ≤ exp (-r w)) ∧ v.valuation L y = exp (-r v) := by
  classical
  set S := (finite_setOf_mem hε).toFinset with hS
  have hmemS : ∀ w, w ∈ S ↔ ε ∈ w.asIdeal := fun w ↦ by simp [hS]
  set N : ℕ := ∑ w ∈ S, (r w).natAbs with hN
  set n : HeightOneSpectrum B → ℕ := fun w ↦ (-log (w.valuation L (ι ε))).toNat with hn
  have hεv : ∀ w, w.valuation L (ι ε) = exp (-(n w : ℤ)) := fun w ↦ val_eq_exp_nat w hε
  have hn1 : ∀ w ∈ S, 1 ≤ n w := fun w hw ↦ by
    have h1 := (w.valuation_lt_one_iff_mem (K := L) ε).2 ((hmemS w).1 hw)
    rw [hεv, ← exp_zero, exp_lt_exp] at h1
    omega
  have hn0 : ∀ w ∉ S, n w = 0 := fun w hw ↦ by
    have h1 := (w.valuation_eq_one_iff_notMem (K := L)).2 (fun h ↦ hw ((hmemS w).2 h))
    rw [hεv, ← exp_zero, exp_inj] at h1
    omega
  have hrN : ∀ w ∈ S, (r w).natAbs ≤ N := fun w hw ↦
    Finset.single_le_sum (f := fun w ↦ (r w).natAbs) (fun _ _ ↦ Nat.zero_le _) hw
  -- the exponents
  set m : HeightOneSpectrum B → ℕ := fun w ↦ (r w + N * n w).toNat with hm
  have hmeq : ∀ w, (m w : ℤ) = r w + N * n w := fun w ↦ by
    by_cases hw : w ∈ S
    · have h1 := hn1 w hw
      have h2 := hrN w hw
      have h3 : (N : ℤ) ≤ N * n w := by exact_mod_cast Nat.le_mul_of_pos_right N h1
      have : 0 ≤ r w + N * n w := by omega
      exact Int.toNat_of_nonneg this
    · have h1 := hr w fun h ↦ hw ((hmemS w).2 h)
      have h2 := hn0 w hw
      simp [hm, h1, h2]
  -- the Chinese remainder theorem
  obtain ⟨π, hπ⟩ := v.intValuation_exists_uniformizer
  obtain ⟨b, hb⟩ := IsDedekindDomain.exists_forall_sub_mem_ideal (s := insert v S)
    (fun w : HeightOneSpectrum B ↦ w.asIdeal) (fun w ↦ if w = v then m v + 1 else m w)
    (fun w _ ↦ Ideal.prime_of_isPrime w.ne_bot w.isPrime)
    (fun w _ w' _ h h' ↦ h (HeightOneSpectrum.ext h'))
    (fun w ↦ if (w : HeightOneSpectrum B) = v then π ^ m v else 0)
  have hbv : v.valuation L (ι b) = exp (-(m v : ℤ)) := by
    have h1 := hb v (Finset.mem_insert_self v S)
    simp only [ite_true] at h1
    have hlt : v.intValuation (b - π ^ m v) < v.intValuation (π ^ m v) := by
      rw [map_pow, hπ, ← exp_nsmul]
      refine lt_of_le_of_lt ((v.intValuation_le_pow_iff_mem _ _).2 h1) ?_
      rw [exp_lt_exp]; push_cast; simp
    rw [v.valuation_of_algebraMap, Valuation.map_eq_of_sub_lt _ hlt, map_pow, hπ, ← exp_nsmul]
    congr 1; simp
  have hbw : ∀ w ∈ S, w ≠ v → w.valuation L (ι b) ≤ exp (-(m w : ℤ)) := fun w hw hwv ↦ by
    have h1 := hb w (Finset.mem_insert_of_mem hw)
    simp only [hwv, ite_false, sub_zero] at h1
    rw [w.valuation_of_algebraMap]
    exact (w.intValuation_le_pow_iff_mem _ _).2 h1
  -- `y = b / εᴺ`
  have hy : ∀ w, w.valuation L (ι b / ι ε ^ N) =
      w.valuation L (ι b) * exp ((N * n w : ℕ) : ℤ) := fun w ↦ by
    rw [map_div₀, map_pow, hεv, ← exp_nsmul, div_eq_mul_inv, ← exp_neg]
    congr 2; push_cast; ring
  refine ⟨ι b / ι ε ^ N, fun w ↦ ?_, ?_⟩
  · rw [hy]
    by_cases hwv : w = v
    · subst hwv
      rw [hbv, ← exp_add]; push_cast; rw [hmeq]; ring_nf; exact le_rfl
    by_cases hw : w ∈ S
    · calc w.valuation L (ι b) * exp ((N * n w : ℕ) : ℤ)
          ≤ exp (-(m w : ℤ)) * exp ((N * n w : ℕ) : ℤ) := by
            gcongr; exact hbw w hw hwv
        _ = exp (-r w) := by rw [← exp_add, hmeq]; push_cast; ring_nf
    · rw [hn0 w hw, hr w fun h ↦ hw ((hmemS w).2 h)]
      simpa using w.valuation_le_one (K := L) b
  · rw [hy, hbv, ← exp_add]; push_cast; rw [hmeq]; ring_nf

end Approx

/-! ### Divisor codes -/

section Code

variable {α : Type*} (O : COps α)

/-- **The code of `r − r₀`**: `(Ō : (Ō : I) I₀)`. -/
def relCode (n : ℕ) (T : List (List (Row α))) (I I0 : Idl α) : Idl α :=
  idInv O n T (idMul O n T (idInv O n T I) I0)

end Code

section Div

variable {α K : Type*} [Field K] [CharZero K] [Differential K] {O : COps α} {M : CField α K O}
variable {L : Type*} [Field L] [CharZero L] [Algebra K[X] L] [FaithfulSMul K[X] L]
  [NoZeroSMulDivisors K[X] L] [Algebra K L] [IsScalarTower K K[X] L] {θ : L} {k : ℕ}
  {fs : Row α} [IsDedekindDomain (integralClosure K[X] L)]
  [IsFractionRing (integralClosure K[X] L) L]
variable (S : Setup M θ k fs) {oW : Ord α} (G : Good M k oW) (Ob : Subalgebra K[X] L)
  (hO : ∀ x, x ∈ Ob ↔ x ∈ ordOf M θ k oW) (hOb : ∀ x, x ∈ Ob ↔ IsIntegral K[X] x)

local notation "Hs" => HeightOneSpectrum (integralClosure K[X] L)
local notation "εe" => algebraMap K[X] (integralClosure K[X] L)

/-- `x` has order `≥ r v` at every finite place `v`. -/
def DivMem (r : Hs → ℤ) (x : L) : Prop := ∀ v : Hs, v.valuation L x ≤ exp (-r v)

lemma DivMem.add {r : Hs → ℤ} {x y : L} (hx : DivMem r x) (hy : DivMem r y) :
    DivMem r (x + y) := fun v ↦ (Valuation.map_add _ _ _).trans (max_le (hx v) (hy v))

lemma DivMem.mul {r r' : Hs → ℤ} {x y : L} (hx : DivMem r x) (hy : DivMem r' y) :
    DivMem (r + r') (x * y) := fun v ↦ by
  rw [map_mul, Pi.add_apply, neg_add, exp_add]; exact mul_le_mul' (hx v) (hy v)

include hOb in
/-- `Ō` is the set of elements with no finite pole. -/
lemma mem_Ob_iff_val (x : L) : x ∈ Ob ↔ ∀ v : Hs, v.valuation L x ≤ 1 := by
  rw [hOb]
  constructor
  · intro h v; exact v.valuation_le_one (K := L) (⟨x, h⟩ : integralClosure K[X] L)
  · intro h
    obtain ⟨b, hb⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one
      (R := integralClosure K[X] L) L x h
    rw [← hb]; exact b.2

/-- **`I` codes the divisor `r` at the finite places**: `x ∈ I` iff `v(x) ≤ exp (−r v)` at every
finite place (`relFun_spec`'s `hIv`). -/
def DivCode (r : Hs → ℤ) (I : Idl α) : Prop := ∀ x, x ∈ fracI M S G Ob hO I ↔ DivMem r x

/-- The facts of an ideal code that `idInv` needs (`mem_fracI_idInv`). -/
def IdlOk (I : Idl α) : Prop :=
  RowsOK M (k + 1) I ∧ I.2.length = k + 1 ∧ toPoly M I.1 ≠ 0 ∧ toPoly M (detL O (k + 1) I.2) ≠ 0

omit [IsDedekindDomain (integralClosure K[X] L)] [IsFractionRing (integralClosure K[X] L) L] in
lemma idOne_idlOk : IdlOk (M := M) (k := k) (idOne O (k + 1)) := by
  obtain ⟨h1, h2, h3, h4⟩ := idOne_ok (M := M) (k := k)
  exact ⟨h1, h2, h3, by rw [toPoly_detL]; exact h4⟩

include hOb in
/-- **`idOne` codes the zero divisor.** -/
lemma divCode_idOne : DivCode S G Ob hO 0 (idOne O (k + 1)) := fun x ↦ by
  rw [fracI_idOne S G Ob hO, Subalgebra.mem_toSubmodule, mem_Ob_iff_val Ob hOb]
  simp [DivMem]

include hOb in
/-- **`(Ō : J)` by valuations.** If every element of `J` has orders `≥ r` (`hle`) and at every
place some element has order exactly `r` (`hat`), then `(Ō : J)` codes `−r`. -/
theorem divCode_idInv {J : Idl α} (hJ : IdlOk (M := M) (k := k) J) {r : Hs → ℤ}
    (hle : ∀ z ∈ fracI M S G Ob hO J, DivMem r z)
    (hat : ∀ v : Hs, ∃ z ∈ fracI M S G Ob hO J, v.valuation L z = exp (-r v)) :
    DivCode S G Ob hO (-r) (idInv O (k + 1) (table O (k + 1) fs oW) J) := by
  intro x
  rw [mem_fracI_idInv S G Ob hO hJ.1 hJ.2.1 hJ.2.2.1 hJ.2.2.2]
  constructor
  · intro h v
    obtain ⟨z, hz, hzv⟩ := hat v
    have h1 := (mem_Ob_iff_val Ob hOb _).1 (h z hz) v
    rw [map_mul, hzv] at h1
    rw [Pi.neg_apply, neg_neg]
    calc v.valuation L x = v.valuation L x * exp (-r v) * exp (r v) := by
          rw [mul_assoc, ← exp_add, neg_add_cancel, exp_zero, mul_one]
      _ ≤ 1 * exp (r v) := mul_le_mul' h1 le_rfl
      _ = exp (r v) := one_mul _
  · intro h z hz
    refine (mem_Ob_iff_val Ob hOb _).2 fun v ↦ ?_
    rw [map_mul]
    calc _ ≤ exp (-(-r) v) * exp (-r v) := mul_le_mul' (h v) (hle z hz v)
      _ = 1 := by rw [← exp_add, Pi.neg_apply]; simp

open scoped Classical in
include hOb in
/-- **A prime ideal code codes its place**: if `F` codes the prime `v` of `Ō` (the elements of
`Ō` with `v(x) < 1`), it codes the divisor `v`. -/
theorem divCode_of_prime (v : Hs) {F : Idl α}
    (hF : ∀ x, x ∈ fracI M S G Ob hO F ↔ x ∈ Ob ∧ v.valuation L x < 1) :
    DivCode S G Ob hO (fun w ↦ if w = v then 1 else 0) F := by
  intro x
  rw [hF, mem_Ob_iff_val Ob hOb]
  constructor
  · rintro ⟨h1, h2⟩ w
    by_cases hw : w = v
    · subst hw; simpa using Seid.le_exp_neg_one h2
    · simpa [hw] using h1 w
  · intro h
    refine ⟨fun w ↦ (h w).trans ?_, ?_⟩
    · by_cases hw : w = v <;> simp [hw]
    · exact lt_of_le_of_lt (by simpa using h v) (by rw [← exp_zero, exp_lt_exp]; omega)

omit [CharZero K] [Differential K] [CharZero L] [Algebra K L] [IsScalarTower K K[X] L]
  [NoZeroSMulDivisors K[X] L] in
lemma algebraMap_intClosure_ne {e : K[X]} (he : e ≠ 0) : εe e ≠ 0 := fun h ↦
  he (FaithfulSMul.algebraMap_injective K[X] L (by
    rw [IsScalarTower.algebraMap_apply K[X] (integralClosure K[X] L) L, h, map_zero, map_zero]))

/-- **A divisor code attains its bounds**, when the divisor vanishes away from `e ≠ 0`. -/
theorem attain_of_divCode {e : K[X]} (he : e ≠ 0) {r : Hs → ℤ}
    (hr : ∀ w : Hs, εe e ∉ w.asIdeal → r w = 0) {I : Idl α} (hI : DivCode S G Ob hO r I)
    (v : Hs) : ∃ z ∈ fracI M S G Ob hO I, v.valuation L z = exp (-r v) := by
  obtain ⟨y, hy, hyv⟩ := exists_val_eq (L := L) (algebraMap_intClosure_ne he) r hr v
  exact ⟨y, (hI y).2 hy, hyv⟩

include hOb in
/-- **A divisor code contains `eᴺ Ō`**, when the divisor vanishes away from `e ≠ 0`. -/
theorem mulOb_le_of_divCode {e : K[X]} (he : e ≠ 0) {r : Hs → ℤ}
    (hr : ∀ w : Hs, εe e ∉ w.asIdeal → r w = 0) {I : Idl α} (hI : DivCode S G Ob hO r I) :
    ∃ d : K[X], d ≠ 0 ∧ mulOb Ob (algebraMap K[X] L d) ≤ fracI M S G Ob hO I := by
  classical
  have hε := algebraMap_intClosure_ne (L := L) he
  set T := (finite_setOf_mem hε).toFinset with hT
  set N : ℕ := ∑ w ∈ T, (r w).natAbs
  refine ⟨e ^ N, pow_ne_zero _ he, fun x hx ↦ (hI x).2 fun w ↦ ?_⟩
  obtain ⟨y, hy, rfl⟩ := (mem_mulOb Ob).1 hx
  have hy1 : w.valuation L y ≤ 1 := (mem_Ob_iff_val Ob hOb y).1 hy w
  have he' : algebraMap K[X] L e = algebraMap (integralClosure K[X] L) L (εe e) :=
    IsScalarTower.algebraMap_apply K[X] (integralClosure K[X] L) L e
  rw [map_mul, map_pow, he', map_pow]
  by_cases hw : εe e ∈ w.asIdeal
  · have hlt := (w.valuation_lt_one_iff_mem (K := L) (εe e)).2 hw
    have h1 := Seid.le_exp_neg_one hlt
    have hrN : r w ≤ N := by
      have := Finset.single_le_sum (f := fun w ↦ (r w).natAbs) (fun _ _ ↦ Nat.zero_le _)
        (show w ∈ T by simpa [hT] using hw)
      omega
    calc _ ≤ exp (-1) ^ N * 1 := mul_le_mul' (pow_le_pow_left₀ zero_le h1 N) hy1
      _ = exp (-(N : ℤ)) := by rw [mul_one, ← exp_nsmul]; simp
      _ ≤ exp (-r w) := by rw [exp_le_exp]; omega
  · rw [hr w hw, neg_zero, exp_zero]
    exact mul_le_one' (pow_le_one₀ zero_le (w.valuation_le_one (K := L) _)) hy1

include hOb in
/-- **`relCode` codes `r − r₀`**, from codes `I` of `r` and `I₀` of `r₀`, both vanishing away
from `e ≠ 0`, with the code facts that `idInv` and `princGen` need. -/
theorem relCode_spec {e : K[X]} (he : e ≠ 0) {r r0 : Hs → ℤ}
    (hr : ∀ w : Hs, εe e ∉ w.asIdeal → r w = 0) (hr0 : ∀ w : Hs, εe e ∉ w.asIdeal → r0 w = 0)
    {I I0 : Idl α} (hI : IdlOk (M := M) (k := k) I) (hI0 : IdlOk (M := M) (k := k) I0)
    (hIc : DivCode S G Ob hO r I) (hI0c : DivCode S G Ob hO r0 I0) :
    IdlOk (M := M) (k := k) (relCode O (k + 1) (table O (k + 1) fs oW) I I0) ∧
      DivCode S G Ob hO (r - r0) (relCode O (k + 1) (table O (k + 1) fs oW) I I0) := by
  set T := table O (k + 1) fs oW
  -- `A = (Ō : I)` codes `−r`
  set A := idInv O (k + 1) T I with hAdef
  have hA : DivCode S G Ob hO (-r) A :=
    divCode_idInv S G Ob hO hOb hI (fun z hz ↦ (hIc z).1 hz) (attain_of_divCode S G Ob hO he hr hIc)
  obtain ⟨hA1, hA2, hA3, hA4⟩ := codeOK_idInv S G Ob hO hI.1 hI.2.1 hI.2.2.1 hI.2.2.2
  have hnr : ∀ w : Hs, εe e ∉ w.asIdeal → (-r) w = 0 := fun w hw ↦ by
    rw [Pi.neg_apply, hr w hw, neg_zero]
  -- `P = A I₀` has orders `≥ −r + r₀`, attained
  set P := idMul O (k + 1) T A I0 with hPdef
  have hPf : fracI M S G Ob hO P = fracI M S G Ob hO A * fracI M S G Ob hO I0 :=
    fracI_idMul M S G Ob hO A I0
  have hPle : ∀ z ∈ fracI M S G Ob hO P, DivMem (-r + r0) z := fun z hz ↦ by
    rw [hPf] at hz
    exact Submodule.mul_induction_on hz (fun a ha b hb ↦ ((hA a).1 ha).mul ((hI0c b).1 hb))
      fun x y hx hy ↦ hx.add hy
  have hPat : ∀ v : Hs, ∃ z ∈ fracI M S G Ob hO P, v.valuation L z = exp (-(-r + r0) v) :=
    fun v ↦ by
      obtain ⟨a, ha, hav⟩ := attain_of_divCode S G Ob hO he hnr hA v
      obtain ⟨b, hb, hbv⟩ := attain_of_divCode S G Ob hO he hr0 hI0c v
      refine ⟨a * b, hPf ▸ Submodule.mul_mem_mul ha hb, ?_⟩
      rw [map_mul, hav, hbv, ← exp_add, Pi.add_apply]; ring_nf
  obtain ⟨d0, hd0, hle0⟩ := mulOb_le_of_divCode S G Ob hO hOb he hr0 hI0c
  have hPok : IdlOk (M := M) (k := k) P := by
    refine codeOK_idMul S G Ob hO A I0 hA3 hI0.2.2.1 (mul_ne_zero hI.2.2.1 hd0) ?_
    rw [fracI_idMul M S G Ob hO]
    exact mulOb_le_mul Ob hO (mulOb_le_idInv S G Ob hO hI.1 hI.2.1 hI.2.2.1 hI.2.2.2) hle0
  -- `(Ō : P)` codes `r − r₀`
  have hR := divCode_idInv S G Ob hO hOb hPok hPle hPat
  obtain ⟨hR1, hR2, hR3, hR4⟩ := codeOK_idInv S G Ob hO hPok.1 hPok.2.1 hPok.2.2.1 hPok.2.2.2
  refine ⟨⟨hR1, hR2, hR3, by rw [toPoly_detL]; exact hR4⟩, ?_⟩
  have : -(-r + r0) = r - r0 := by ring
  rw [← this]
  exact hR

end Div

/-! ### Genus `0` from codes of the places -/

end VerifiedRisch.R2
