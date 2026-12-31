import VerifiedRisch.R2CoverEnumP
import VerifiedRisch.R2CoverG0C

/-!
# Codes of the weighted divisors `deg(P₀) P − deg(P) P₀`

`addCode P D = (Ō : (Ō : D) (Ō : P))` codes `D + P` and `subCode P D = relCode D P` codes `D − P`
(`divCode_addCode`, `divCode_subCode`, from `relCode_spec` and `divCode_idInv`). Iterating them gives the
codes of `a P − b P₀` for prime codes `P`, `P₀` (`divCode_iter`), the divisors that `covers_g0_weighted` asks
for: `wJs` lists, for each place over `e` and then each place at infinity, the finite code and the lattice
code at infinity of `deg(P₀) P − deg(P) P₀`, `P₀` the first place at infinity.
-/

open Polynomial IsDedekindDomain WithZero

set_option linter.unusedSectionVars false

namespace VerifiedRisch.R2

open GPoly Ech Round2

section Code

variable {α : Type*} (O : COps α) (n : ℕ)

/-- `D + P`. -/
def addCode (T : List (List (Row α))) (P D : Idl α) : Idl α := relCode O n T D (idInv O n T P)

/-- `D − P`. -/
def subCode (T : List (List (Row α))) (P D : Idl α) : Idl α := relCode O n T D P

/-- The places over `e` (codes and degrees). -/
def finW (fac : GPoly α → List (GPoly α)) (fs : Row α) (oW : Ord α) (e : GPoly α) : List (Idl α × ℕ) :=
  codesOverP O n fac fs oW (ResF.dedupP O (fac e))

/-- The places at infinity (codes over the integral closure of `K[1/t]`, and degrees). -/
def infW (fac : GPoly α → List (GPoly α)) (fs : Row α) : List (Idl α × ℕ) :=
  codesOverP O n fac (infFs O n fs) (oBInf O n fs) [[O.zero, O.one]]

/-- **The codes of the weighted divisors** `deg(P₀) P − deg(P) P₀`: finite part, lattice at infinity. -/
def wJs (fac : GPoly α → List (GPoly α)) (fs : Row α) (oW : Ord α) (e : GPoly α) : List (Idl α × Ord α) :=
  let T := table O n fs oW
  let TI := table O n (infFs O n fs) (oBInf O n fs)
  let P0 := (infW O n fac fs).getD 0 (idOne O n, 1)
  ((finW O n fac fs oW e).map fun P ↦ ((addCode O n T P.1)^[P0.2] (idOne O n),
      idLat O n (oBInf O n fs) ((subCode O n TI P0.1)^[P.2] (idOne O n)))) ++
    ((infW O n fac fs).map fun P ↦ (idOne O n,
      idLat O n (oBInf O n fs) ((subCode O n TI P0.1)^[P.2] ((addCode O n TI P.1)^[P0.2] (idOne O n)))))

/-- **The covering logarithms of a genus-`0` curve, places of any degree**: functions with divisor
`deg(P₀) P − deg(P) P₀`. -/
def wUs (fac : GPoly α → List (GPoly α)) (fs : Row α) (oW : Ord α) (e : GPoly α) : List (El α) :=
  relUs O n fs oW (wJs O n fac fs oW e)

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

/-- A divisor supported over `e`. -/
def SuppE (e : K[X]) (r : Hs → ℤ) : Prop := ∀ w : Hs, εe e ∉ w.asIdeal → r w = 0

lemma SuppE.add {e : K[X]} {r r' : Hs → ℤ} (h : SuppE e r) (h' : SuppE e r') : SuppE e (r + r') := fun w hw ↦ by
  rw [Pi.add_apply, h w hw, h' w hw, add_zero]

lemma SuppE.nsmul {e : K[X]} {r : Hs → ℤ} (h : SuppE e r) (m : ℕ) : SuppE e (m • r) := fun w hw ↦ by
  rw [Pi.smul_apply, h w hw, smul_zero]

include hOb in
/-- **`addCode` codes `D + P`.** -/
theorem divCode_addCode {e : K[X]} (he : e ≠ 0) {r rP : Hs → ℤ} (hr : SuppE e r) (hrP : SuppE e rP) {P D : Idl α}
    (hP : IdlOk (M := M) (k := k) P) (hPc : DivCode S G Ob hO rP P) (hD : IdlOk (M := M) (k := k) D)
    (hDc : DivCode S G Ob hO r D) :
    IdlOk (M := M) (k := k) (addCode O (k + 1) (table O (k + 1) fs oW) P D) ∧
      DivCode S G Ob hO (r + rP) (addCode O (k + 1) (table O (k + 1) fs oW) P D) := by
  have hA : DivCode S G Ob hO (-rP) (idInv O (k + 1) (table O (k + 1) fs oW) P) :=
    divCode_idInv S G Ob hO hOb hP (fun z hz ↦ (hPc z).1 hz) (attain_of_divCode S G Ob hO he hrP hPc)
  obtain ⟨hA1, hA2, hA3, hA4⟩ := codeOK_idInv S G Ob hO hP.1 hP.2.1 hP.2.2.1 hP.2.2.2
  have hAok : IdlOk (M := M) (k := k) (idInv O (k + 1) (table O (k + 1) fs oW) P) :=
    ⟨hA1, hA2, hA3, by rw [toPoly_detL]; exact hA4⟩
  obtain ⟨h1, h2⟩ := relCode_spec S G Ob hO hOb he hr (fun w hw ↦ by rw [Pi.neg_apply, hrP w hw, neg_zero]) hD hAok hDc hA
  exact ⟨h1, DivCode.of_eq (fun w ↦ by simp [sub_eq_add_neg]) h2⟩

include hOb in
/-- **`subCode` codes `D − P`.** -/
theorem divCode_subCode {e : K[X]} (he : e ≠ 0) {r rP : Hs → ℤ} (hr : SuppE e r) (hrP : SuppE e rP) {P D : Idl α}
    (hP : IdlOk (M := M) (k := k) P) (hPc : DivCode S G Ob hO rP P) (hD : IdlOk (M := M) (k := k) D)
    (hDc : DivCode S G Ob hO r D) :
    IdlOk (M := M) (k := k) (subCode O (k + 1) (table O (k + 1) fs oW) P D) ∧
      DivCode S G Ob hO (r - rP) (subCode O (k + 1) (table O (k + 1) fs oW) P D) :=
  relCode_spec S G Ob hO hOb he hr hrP hD hP hDc hPc

include hOb in
/-- **Iterates**: `addCode P` `a` times codes `D + a P`, `subCode P` `b` times codes `D − b P`. -/
theorem divCode_iter {e : K[X]} (he : e ≠ 0) {rP : Hs → ℤ} (hrP : SuppE e rP) {P : Idl α}
    (hP : IdlOk (M := M) (k := k) P) (hPc : DivCode S G Ob hO rP P) (m : ℕ) :
    (∀ {r : Hs → ℤ} {D : Idl α}, SuppE e r → IdlOk (M := M) (k := k) D → DivCode S G Ob hO r D →
      IdlOk (M := M) (k := k) ((addCode O (k + 1) (table O (k + 1) fs oW) P)^[m] D) ∧
        DivCode S G Ob hO (r + m • rP) ((addCode O (k + 1) (table O (k + 1) fs oW) P)^[m] D)) ∧
    (∀ {r : Hs → ℤ} {D : Idl α}, SuppE e r → IdlOk (M := M) (k := k) D → DivCode S G Ob hO r D →
      IdlOk (M := M) (k := k) ((subCode O (k + 1) (table O (k + 1) fs oW) P)^[m] D) ∧
        DivCode S G Ob hO (r - m • rP) ((subCode O (k + 1) (table O (k + 1) fs oW) P)^[m] D)) := by
  induction m with
  | zero => exact ⟨fun _ hD hDc ↦ ⟨hD, by simpa using hDc⟩, fun _ hD hDc ↦ ⟨hD, by simpa using hDc⟩⟩
  | succ m ih =>
    refine ⟨fun {r D} hr hD hDc ↦ ?_, fun {r D} hr hD hDc ↦ ?_⟩
    · obtain ⟨h1, h2⟩ := divCode_addCode S G Ob hO hOb he hr hrP hP hPc hD hDc
      obtain ⟨h3, h4⟩ := ih.1 (hr.add hrP) h1 h2
      rw [Function.iterate_succ_apply]
      exact ⟨h3, DivCode.of_eq (fun w ↦ by simp [add_smul]; ring) h4⟩
    · obtain ⟨h1, h2⟩ := divCode_subCode S G Ob hO hOb he hr hrP hP hPc hD hDc
      obtain ⟨h3, h4⟩ := ih.2 (fun w hw ↦ by rw [Pi.sub_apply, hr w hw, hrP w hw, sub_zero]) h1 h2
      rw [Function.iterate_succ_apply]
      exact ⟨h3, DivCode.of_eq (fun w ↦ by simp [add_smul]; ring) h4⟩

end Div

end VerifiedRisch.R2
