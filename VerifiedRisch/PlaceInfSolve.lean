import VerifiedRisch.PlaceInfTop
import VerifiedRisch.PlaceInfBound
import VerifiedRisch.SolSpace

/-!
# The equation on a space of candidates, solved at one place over infinity

`infSolve` solves `y′ + a y = Σ cⱼ bⱼ` for the `y` with `D y` integral over `K[t]` and `t⁻ᴺ y` without a pole over infinity, order by order at one place over
infinity: the orders there are at least `-n max(N, …)`, and at most `n (n (N + deg D) + 1)` for `y ≠ 0` (`infSolve_spec`).
-/

open Polynomial Differential IsDedekindDomain WithZero

set_option linter.unusedSectionVars false

namespace VerifiedRisch.R2

open GPoly Ech

/-- The lowest order at the place: that of the candidates and of the right-hand sides. -/
def infLow {α β : Type*} (C : ResCode α β) (n N : ℕ) (bs : List β) : ℕ := n * (bs.map C.bnd).foldr max N

/-- **The solutions among the candidates `B`**, at the place `P`. -/
def infSolve {α β κ : Type*} (O : COps α) (P : PlaceOps α β κ) (C : ResCode α β) (n : ℕ) (D : GPoly α) (N : ℕ) (B : List β) (a : β) (bs : List β) :
    List (List α × β) :=
  let i := infLow C n N bs
  P.solve O a (P.poleOrd a (n * C.bnd a)) (-i) (i + n * (n * (N + (degZ O D).toNat) + 1)) B bs

variable {α β κ K : Type*} [Field K] [Differential K] [CharZero K] {O : COps α} {M : CField α K O} {L : Type*} [Field L] [Differential L]
  [Algebra K[X] L] [FaithfulSMul K[X] L] [NzUnit K L] [Algebra K L] [IsScalarTower K K[X] L]
  [IsDedekindDomain (integralClosure K[X] (AtInf L))] [IsFractionRing (integralClosure K[X] (AtInf L)) (AtInf L)]
  [Module.Finite K[X] (integralClosure K[X] (AtInf L))]

local notation "BI" => integralClosure K[X] (AtInf L)
local notation "aX" => algebraMap K[X] (integralClosure K[X] (AtInf L)) X
local notation "algI" => algebraMap K[X] (AtInf L)

/-- The ramification index is at most the dimension of the residue algebra. -/
lemma exp_neg_le_val_X [Module.Finite K (RBar K L)] (v : HeightOneSpectrum BI) (hv : aX ∈ v.asIdeal) {n : ℕ} (hn : Module.finrank K (RBar K L) ≤ n) :
    exp (-(n : ℤ)) ≤ v.valuation (AtInf L) (algI X) := by
  obtain ⟨π, hπ⟩ := v.intValuation_exists_uniformizer
  have h1 : v.valuation (AtInf L) (toInf (biO π : L)) = exp (-1) := (v.valuation_of_algebraMap (K := AtInf L) π).trans hπ
  have h2 := val_pow_le hv (u := biO π) (by rw [h1, ← exp_zero, exp_lt_exp]; norm_num) hn
  rw [h1, ← exp_nsmul] at h2
  simp only [smul_neg, nsmul_eq_mul, mul_one] at h2
  exact h2

/-- A pole over infinity of order at most `B`. -/
lemma val_le_of_bnd [Module.Finite K (RBar K L)] (v : HeightOneSpectrum BI) (hv : aX ∈ v.asIdeal) {n : ℕ} (hn : Module.finrank K (RBar K L) ≤ n) {B : ℕ}
    {y : L} (hy : (zO K L : L) ^ B * y ∈ oInf K L) {m : ℕ} (hm : n * B ≤ m) : v.valuation (AtInf L) (toInf y) ≤ exp (m : ℤ) := by
  have h1 := val_le_one_of_intInf hy v (atZ_of_mem hv)
  rw [show toInf ((zO K L : L) ^ B * y) = algI X ^ B * toInf y from rfl, Valuation.map_mul, map_pow] at h1
  have h2 : exp (-(m : ℤ)) ≤ v.valuation (AtInf L) (algI X) ^ B := by
    refine le_trans ?_ (pow_le_pow_left' (exp_neg_le_val_X v hv hn) B)
    rw [← exp_nsmul, exp_le_exp]
    have : (n * B : ℤ) ≤ m := by exact_mod_cast hm
    simp only [smul_neg, nsmul_eq_mul]; linarith
  have h3 : exp (-(m : ℤ)) * v.valuation (AtInf L) (toInf y) ≤ 1 := (mul_le_mul_left h2 _).trans h1
  calc v.valuation (AtInf L) (toInf y) = exp (m : ℤ) * (exp (-(m : ℤ)) * v.valuation (AtInf L) (toInf y)) := by
        rw [← mul_assoc, ← exp_add, add_neg_cancel, exp_zero, one_mul]
    _ ≤ _ := mul_le_of_le_one_right' h3

variable {E : LinOps α β} {N : CField β L E.Q} {C : ResCode α β} {k : ℕ} {bR : Module.Basis (Fin (k + 1)) K (RBar K L)}
  (hC : ResModel M C N bR) (hE : LinModel M E N) {kr : Type*} [Field kr] [Algebra K kr] [Differential kr] [DifferentialAlgebra K kr]
  [Algebra.IsAlgebraic K kr] [DifferentialAlgebra K L] {F : LinOps α κ} {Nk : CField κ kr F.Q} (hF : LinModel M F Nk) {ρ : RBar K L →ₐ[K] kr} {zs : List κ}
  {u : List α} (hk : ResFieldModel M bR Nk ρ zs u)
  (Fr : Type*) [Field Fr] [Algebra K[X] Fr] [IsFractionRing K[X] Fr] [FaithfulSMul K[X] Fr] [Algebra Fr L] [IsScalarTower K[X] Fr L]
  (hFr : Module.finrank Fr L = k + 1) {w c0 : K[X]} (hD : ∀ p : K[X], (algebraMap K[X] (AtInf L) p)′ = algebraMap K[X] (AtInf L) (implicitDeriv w p)) (hc0 : implicitDeriv w X = X * c0)
  {sol : κ → List κ → List (List α × κ)} (hsol : ∀ f hs, SolSpan M Nk f hs (sol f hs))

include hC hE hF hk hFr hD hc0 hsol in
/-- **`infSolve` finds all solutions among the candidates.** -/
theorem infSolve_spec {D : GPoly α} (hD0 : toPoly M D ≠ 0) (Nn : ℕ) {B : List β} (hB : ∀ b ∈ B, N.sem b ∈ solSub K L (toPoly M D) Nn)
    (hspan : ∀ y ∈ solSub K L (toPoly M D) Nn, ∃ x : ℕ → K, y = ysum N x B) (a : β) (bs : List β) :
    (∀ s ∈ infSolve O (C.place O E F zs u sol) C (k + 1) D Nn B a bs, (∀ j, (vec M s.1 j)′ = 0) ∧
        (N.sem s.2)′ + N.sem a * N.sem s.2 = ysum N (vec M s.1) bs) ∧
      ∀ (c : ℕ → K) (y : L), (∀ j, (c j)′ = 0) → y ∈ solSub K L (toPoly M D) Nn → y′ + N.sem a * y = ysum N c bs →
        ∃ π : ℕ → K, (∀ p, (π p)′ = 0) ∧
          (∀ j < bs.length, c j = bval M ((infSolve O (C.place O E F zs u sol) C (k + 1) D Nn B a bs).map Prod.fst) π j) ∧
          y = ysum N π ((infSolve O (C.place O E F zs u sol) C (k + 1) D Nn B a bs).map Prod.snd) := by
  have hfin := Module.Finite.of_basis bR
  have hrk : Module.finrank K (RBar K L) ≤ k + 1 := by rw [finrank_rbar hC, hC.len]
  have hP := place_model hC hE hF hk hD hc0 hsol
  set P := C.place O E F zs u sol
  set v := placeOfRes (rhoO ρ) (rhoO_z ρ)
  have hv : aX ∈ v.asIdeal := rhoO_z ρ
  set l := infLow C (k + 1) Nn bs with hl
  have hNl : (k + 1) * Nn ≤ l := by
    refine Nat.mul_le_mul_left _ ?_
    generalize bs.map C.bnd = ls
    induction ls with
    | nil => exact le_rfl
    | cons a ls ih => exact ih.trans (le_max_right _ _)
  have hbl : ∀ b ∈ bs, (k + 1) * C.bnd b ≤ l := fun b hb ↦ by
    refine Nat.mul_le_mul_left _ ?_
    have := List.mem_map_of_mem (f := C.bnd) hb
    generalize bs.map C.bnd = ls at this ⊢
    induction ls with
    | nil => exact absurd this (by simp)
    | cons a ls ih =>
      rcases List.mem_cons.1 this with h | h
      · rw [h]; exact le_max_left _ _
      · exact (ih h).trans (le_max_right _ _)
  obtain ⟨ha, hφ⟩ := poleOrd_spec hP a ((k + 1) * C.bnd a) (by
    change valOfRes (rhoO_z ρ) (N.sem a) ≤ exp (- -_)
    rw [neg_neg]
    exact val_le_of_bnd v hv hrk (hC.bnd a) le_rfl)
  have h := VerifiedRisch.solve_spec hP ha hφ (bs := bs) (B := B) (VV := solSub K L (toPoly M D) Nn) (i := -(l : ℤ))
    (n := l + (k + 1) * ((k + 1) * (Nn + (degZ O D).toNat) + 1)) hB hspan (fun y hy ↦ ?_) (fun b hb ↦ ?_) ?_
  · exact ⟨fun s hs ↦ ⟨(h.1 s hs).1, (h.1 s hs).2.2⟩, h.2⟩
  · change valOfRes (rhoO_z ρ) y ≤ exp (- -_)
    rw [neg_neg]
    exact val_le_of_bnd v hv hrk hy.2 hNl
  · change valOfRes (rhoO_z ρ) (N.sem b) ≤ exp _
    refine (val_le_of_bnd v hv hrk (hC.bnd b) (hbl b hb)).trans (exp_le_exp.2 ?_)
    omega
  · rw [eq_bot_iff]
    rintro y ⟨⟨hy1, hy2⟩, hy3⟩
    change valOfRes (rhoO_z ρ) y ≤ exp _ at hy3
    refine eq_zero_of_val_le Fr v hv (atZ_of_mem hv) hD0 hy1 (N := Nn) (m := (k + 1) * (Nn + (degZ O D).toNat) + 1) (fun w' hw' ↦ ?_) ?_ ?_
    · exact val_le_one_of_intInf hy2 w' (atZ_of_mem (mem_placesX.1 hw'))
    · rw [hFr, degZ_of_ne M D hD0, Int.toNat_natCast]; omega
    · refine hy3.trans (le_trans ?_ (pow_le_pow_left' (exp_neg_le_val_X v hv hrk) _))
      rw [← exp_nsmul, exp_le_exp]
      simp only [smul_neg, nsmul_eq_mul]; push_cast; linarith

end VerifiedRisch.R2
