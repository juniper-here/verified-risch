import VerifiedRisch.R2CoverDeg

/-!
# Genus `0` from the Riemann–Roch lattice of `Ō`

`rrLat … (idOne)` is a basis `w₀, …, w_k` of `Ō` normal at infinity, with exponents `eᵢ`: the
elements of `Ō` with no pole at infinity are the `Σ pᵢ wᵢ` with `deg pᵢ ≤ eᵢ`. The genus of the
curve is `1 − Σ (eᵢ + 1)`; **genus `0`** is `1 ≤ Σ (eᵢ + 1)` (`hgen`, a check on the computed
exponents).

* **`rrLat_basis`**: the basis `rrLat` computes is integral, independent over `K[t]` and spans `Ō`,
  and `Σ pᵢ wᵢ` has pole order `≤ m` at infinity when `deg pᵢ ≤ m + eᵢ`. With genus `0` this gives
  the relations of `R2CoverG0D` (`isRel_of_rrLat_d`).
-/

open Polynomial Differential IsDedekindDomain WithZero Module

set_option linter.unusedSectionVars false

namespace VerifiedRisch.R2

open GPoly Ech Round2

section Bridge

variable {α K : Type*} [Field K] [CharZero K] [Differential K] {O : COps α} {M : CField α K O}
variable {L : Type*} [Field L] [CharZero L] [Differential L] [Algebra K[X] L] [FaithfulSMul K[X] L]
  [NoZeroSMulDivisors K[X] L] [Algebra K L] [IsScalarTower K K[X] L] [DifferentialAlgebra K L]
  {θ : L} {k : ℕ} {fs : Row α}
  [IsDedekindDomain (integralClosure K[X] L)] [IsFractionRing (integralClosure K[X] L) L]
  [IsDedekindDomain (integralClosure K[X] (AtInf L))]
  [IsFractionRing (integralClosure K[X] (AtInf L)) (AtInf L)]
  [Module.Finite K[X] (integralClosure K[X] (AtInf L))]
variable (F : Type*) [Field F] [Algebra K[X] F] [IsFractionRing K[X] F] [Algebra F L]
  [IsScalarTower K[X] F L] [Algebra.IsSeparable F L]
variable (S : Setup M θ k fs)
  (hsp : ⊤ ≤ Submodule.span F (Set.range fun i : Fin (k + 1) ↦ θ ^ (i : ℕ)))
  {oW : Ord α} (G : Good M k oW) (Ob : Subalgebra K[X] L) (hO : ∀ x, x ∈ Ob ↔ x ∈ ordOf M θ k oW)

/-- **The vectors of an order that is `Ō`**: integral, and every integral element is a combination over
`K[t]`. -/
lemma wv_basis {o : Ord α} (h : ∀ x, x ∈ ordOf M θ k o ↔ IsIntegral K[X] x) :
    (∀ i : Fin (k + 1), IsIntegral K[X] (wv M θ k o i)) ∧
      ∀ x, IsIntegral K[X] x → ∃ q : Fin (k + 1) → K[X], x = ∑ i, algebraMap K[X] L (q i) * wv M θ k o i := by
  refine ⟨fun i ↦ (h _).1 ((mem_ordOf_iff o _).2 ⟨fun m ↦ if m = i then 1 else 0, by
      have := i.2
      simp only [Finset.sum_ite_eq', ite_smul, one_smul, zero_smul, Finset.mem_range]
      rw [if_pos this]⟩), fun x hx ↦ ?_⟩
  obtain ⟨c, hc⟩ := (mem_ordOf_iff o x).1 ((h x).2 hx)
  refine ⟨fun i ↦ c i, ?_⟩
  rw [hc, ← Fin.sum_univ_eq_sum_range (fun m ↦ c m • wv M θ k o m)]
  simp [Algebra.smul_def]

include S G hsp hO in
/-- **The basis of `Ō` normal at infinity that `rrLat` computes**: `w₀, …, w_k` integral and
independent over `K[t]`, spanning `Ō`, with `Σ pᵢ wᵢ` of pole order `≤ m` at infinity when
`deg pᵢ ≤ m + eᵢ`. -/
theorem rrLat_basis (hOb : ∀ x, x ∈ Ob ↔ IsIntegral K[X] x) {oI : Ord α}
    (hI : infBasis O (k + 1) fs = some oI) {o : Ord α} {es : List ℤ}
    (hr : rrLat O (k + 1) fs oW oI (idOne O (k + 1)) = some (o, es)) :
    ∃ w : Fin (k + 1) → L, (∀ i, IsIntegral K[X] (w i)) ∧ LinearIndependent K[X] w ∧
      (∀ x, IsIntegral K[X] x → ∃ q : Fin (k + 1) → K[X], x = ∑ i, algebraMap K[X] L (q i) * w i) ∧
      ∀ (m : ℕ) (q : Fin (k + 1) → K[X]),
        (∀ i, q i = 0 ∨ ((q i).natDegree : ℤ) ≤ m + es.getD i 0) →
        IntInf K L ((algebraMap K[X] L X ^ m)⁻¹ * ∑ i, algebraMap K[X] L (q i) * w i) := by
  classical
  have : NzUnit K L := nzUnit_field
  obtain ⟨oI', hI', ObI, II, hPI⟩ := infBasis_spec M F S hsp
  rw [hI, Option.some.injEq] at hI'
  subst hI'
  obtain ⟨h1, h2, h3, h4⟩ := idOne_ok (M := M) (k := k)
  have hWd : toPoly M (idLat O (k + 1) oW (idOne O (k + 1))).1 ≠ 0 := by
    simp only [idLat, toPoly_mul]; exact mul_ne_zero h3 G.d0
  obtain ⟨o', es', ho', -, -, -, hspan', hli', hnorm⟩ := normLat_spec (fs := fs) F
    (idLat O (k + 1) oW (idOne O (k + 1))) oI hWd II.good.d0 (li_idLat S G Ob hO h1 h3 h4)
    (fun g h j ↦ vInf_li F S hsp II g h j) (IntInf K L) (intInf_coord_iff F S hsp II hPI)
  have hoe : (o', es') = (o, es) := by
    rw [rrLat, ho'] at hr; exact Option.some.inj hr
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hoe
  have hordOb : ∀ x, x ∈ ordOf M θ k o' ↔ IsIntegral K[X] x := fun x ↦ by
    rw [hspan', ordOf_idLat S G Ob hO _ h2, fracI_idOne S G Ob hO, Subalgebra.mem_toSubmodule, hOb]
  set w : Fin (k + 1) → L := fun i ↦ wv M θ k o' i
  obtain ⟨hw, hspan⟩ := wv_basis hordOb
  have htE : tE K F ≠ 0 := by
    rw [tE]; exact (map_ne_zero_iff _ (IsFractionRing.injective K[X] F)).2 X_ne_zero
  have hpole : ∀ (m : ℕ) (q : Fin (k + 1) → K[X]),
      (∀ i, q i = 0 ∨ ((q i).natDegree : ℤ) ≤ m + es'.getD i 0) →
      IntInf K L ((algebraMap K[X] L X ^ m)⁻¹ * ∑ i, algebraMap K[X] L (q i) * w i) := by
    intro m q hq
    have h := (hnorm fun i ↦ algebraMap K[X] F (q i) * tE K F ^ (-(m : ℤ))).2 fun i ↦ by
      rw [mul_assoc, ← zpow_add₀ htE, show -(m : ℤ) + -es'.getD i 0 = -(m + es'.getD i 0) by ring]
      exact (poly_mul_mem_infRing_iff (q i) _).2 (hq i)
    convert h using 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_mul, map_zpow₀, tE_tower, ← IsScalarTower.algebraMap_apply, zpow_neg, zpow_natCast]
    simp only [tE, w]; ring
  exact ⟨w, hw, hli', hspan, hpole⟩

end Bridge

/-! ### Genus `0`, end to end -/

end VerifiedRisch.R2
