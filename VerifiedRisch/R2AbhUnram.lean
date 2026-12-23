import VerifiedRisch.R2AbhOfRoot
import VerifiedRisch.R2AbhOrbit
import VerifiedRisch.R2AbhExpand
import VerifiedRisch.R2AbhLcm

/-!
# Abhyankar, part A5: the spread curve is unramified at infinity

`TCurve.dvd_order_emb`: if the curve's equation divides `G(t^E, Y)` (`E = lcm(1, …, deg G)`), then
along a branch `x ↦ T^{-N}` every element of the function field has order divisible by `N`.
-/

open Polynomial HahnSeries Differential Curves IntermediateField

namespace VerifiedRisch.R2

variable {K : Type*} [Field K] {K' : Type*} [Field K'] [Algebra K K']

/-- `infSub N` after `X ↦ X^E` is `infSub (N E)`. -/
lemma infSub_expand (N E : ℕ) (p : K[X]) :
    infSub (C := K) (K := K') N (expand K E p) = infSub (N * E) p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | monomial n a =>
    rw [expand_monomial, infSub, infSub, coe_eval₂RingHom, coe_eval₂RingHom, eval₂_monomial,
      eval₂_monomial, single_pow, single_pow, one_pow]
    congr 3 <;> try rfl
    · simp only [nsmul_eq_mul]; push_cast; ring
    · simp

/-- A polynomial with coefficients and argument in a subfield evaluates in it. -/
lemma eval_mem_subfield {A : Type*} [Field A] (R : Subfield A) (P : A[X]) (x : A)
    (hc : ∀ i, P.coeff i ∈ R) (hx : x ∈ R) : P.eval x ∈ R := by
  rw [eval_eq_sum_range]
  exact sum_mem fun i _ ↦ mul_mem (hc i) (pow_mem hx _)

set_option linter.unusedSectionVars false

variable [IsAlgClosed K'] [CharZero K']
variable {L : Type*} [Field L] [Algebra K[X] L] [FaithfulSMul K[X] L] [Algebra K L]
  [IsScalarTower K K[X] L]

/-- **Unramified along every branch.** If `F ∣ G(t^E, Y)` (`G` monic, `E = lcm(1, …, deg G)`),
then along a branch `x ↦ T^{-N}` every element of `K(x)(y)` has order divisible by `N`. -/
theorem TCurve.dvd_order_emb (T : TCurve K L) (G : K[X][X]) (hG : G.Monic)
    (hdvd : T.S.F ∣ G.map (expand K (lcmUpTo G.natDegree) : K[X] →+* K[X]))
    (β : IBr T.S K') (v : K⟮T.S.x⟯⟮T.S.y⟯) : (β.N : ℤ) ∣ (β.emb v).order := by
  have hN := Nat.pos_of_ne_zero β.hN
  obtain ⟨q, hq⟩ := hdvd
  have hr : (G.map (infSub (C := K) (K := K') (β.N * lcmUpTo G.natDegree))).eval β.r = 0 := by
    have h : ((G.map (expand K (lcmUpTo G.natDegree) : K[X] →+* K[X])).map
        (infSub (C := K) (K := K') β.N)).eval β.r = 0 := by
      rw [hq, Polynomial.map_mul, eval_mul, β.hr, zero_mul]
    rw [Polynomial.map_map] at h
    convert h using 3
    exact RingHom.ext fun p ↦ (infSub_expand _ _ p).symm
  obtain ⟨φ, hφ⟩ := exists_expandL_of_dvd β.N hN β.r (spread_root_dvd G hG β.N hN β.r hr)
  set R := (expandL (K' := K') β.N hN).fieldRange
  have hmem : ∀ s : LaurentSeries K', (∀ k ∈ s.support, (β.N : ℤ) ∣ k) → s ∈ R := fun s hs ↦ by
    obtain ⟨ψ, rfl⟩ := exists_expandL_of_dvd β.N hN s hs
    exact ⟨ψ, rfl⟩
  have hsub : ∀ p : K[X], infSub (C := K) (K := K') β.N p ∈ R := fun p ↦
    hmem _ (infSub_support_dvd hN p)
  obtain ⟨W, Q, hQ, hWQ⟩ := T.S.exists_repr v
  have h1 : v * pE T.S Q = T.S.evT W := Subtype.ext (by rw [T.S.coe_evT]; exact hWQ)
  have h2 : β.emb v * infSub β.N Q = (W.map (infSub (C := K) (K := K') β.N)).eval β.r := by
    rw [← emb_pE_inf, ← map_mul, h1]
    exact T.S.embG_evT _ _ _ _ W
  have hQ0 : infSub (C := K) (K := K') β.N Q ≠ 0 :=
    (map_ne_zero_iff _ (infSub_injective β.N hN)).2 hQ
  have hv : β.emb v ∈ R := by
    rw [eq_div_of_mul_eq hQ0 h2]
    exact div_mem (eval_mem_subfield R _ _ (fun i ↦ by rw [coeff_map]; exact hsub _)
      (hφ ▸ ⟨φ, rfl⟩)) (hsub Q)
  exact dvd_order_of_mem_range β.N hN hv

end VerifiedRisch.R2
