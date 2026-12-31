import VerifiedRisch.R2RRSpace

/-!
# The principality test (milestone 2, step 6c)

`princGen` looks for a basis vector `w'_i` of the ideal with exponent `e_i = 0`: for an ideal of a
divisor of degree `0`, that vector generates it. `rr_eq_zero`: when every exponent is negative,
the ideal has no nonzero element without a pole at infinity (`L(D) = 0`).
-/

open Polynomial

set_option linter.unusedSectionVars false

namespace VerifiedRisch.R2

open GPoly Ech Round2

variable {α : Type*} (O : COps α)

/-- The generator of a principal ideal of degree `0`, as `(d, r)` for `(1/d) Σ r_j θ^j`: `none`
when `rrLat` fails, `some none` when no exponent is `0`. -/
def princGen (n : ℕ) (fs : Row α) (oW oI : Ord α) (I : Idl α) :
    Option (Option (GPoly α × Row α)) :=
  (rrLat O n fs oW oI I).map fun r ↦ (r.2.findIdx? (· == 0)).map fun i ↦ (r.1.1, r.1.2.getD i [])

variable {K : Type*} [Field K] [Differential K] [CharZero K] {O} {M : CField α K O}
variable {L : Type*} [Field L] [Algebra K[X] L] [FaithfulSMul K[X] L]
  [NoZeroSMulDivisors K[X] L] {θ : L} {k : ℕ}
variable (F : Type*) [Field F] [Algebra K[X] F] [IsFractionRing K[X] F] [Algebra F L]
  [IsScalarTower K[X] F L] [Algebra.IsSeparable F L]
variable {fs : Row α} (S : Setup M θ k fs)
  (hsp : ⊤ ≤ Submodule.span F (Set.range fun i : Fin (k + 1) ↦ θ ^ (i : ℕ)))
  {oW : Ord α} (G : Good M k oW) (Ob : Subalgebra K[X] L) (hO : ∀ x, x ∈ Ob ↔ x ∈ ordOf M θ k oW)

include hsp in
/-- **All exponents negative: `L(D) = 0`.** -/
theorem rr_eq_zero {oI : Ord α} (hI : infBasis O (k + 1) fs = some oI) {I : Idl α}
    (hIr : RowsOK M (k + 1) I) (hl : I.2.length = k + 1) (hd : toPoly M I.1 ≠ 0)
    (hq : (matOf M (k + 1) I.2).det ≠ 0) {o : Ord α} {es : List ℤ}
    (hr : rrLat O (k + 1) fs oW oI I = some (o, es)) (hneg : ∀ e ∈ es, e < 0) (x : L)
    (hx : x ∈ fracI M S G Ob hO I) (hinf : IntInf K L x) : x = 0 := by
  obtain ⟨o', es', hr', hlen, -, -, -, hrr⟩ := rrLat_spec F S hsp G Ob hO hI hIr hl hd hq
  rw [hr, Option.some.injEq, Prod.mk.injEq] at hr'
  obtain ⟨rfl, rfl⟩ := hr'
  obtain ⟨p, hp, rfl⟩ := (hrr x).1 ⟨hx, hinf⟩
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have hi : (i : ℕ) < es.length := by rw [hlen]; exact i.2
  have hn : es.getD i 0 < 0 := by
    rw [List.getD_eq_getElem _ _ hi]; exact hneg _ (List.getElem_mem hi)
  rcases hp i with h | h
  · rw [h, map_zero, zero_mul]
  · omega

end VerifiedRisch.R2
