import VerifiedRisch.PuiseuxCert
import RischTragerBronstein.Torsion.ValidBase

/-!
# A branch certificate at a point, built

`certAt rm Fc n a pmin h`: the first `(N, j)` (in the order of `Nat.unpair`) where `brE` on
`G(a + Tᴺ, Y)` at depth `pmin N + 2j + 1` either reports a polynomial that does not split over `F`
or gives branches passing `certCheck` at precision `pmin N + j + 1`. The search stops
(`stopAt_exists`, the argument `h`) for a monic separable curve: at the ramification of the
Newton–Puiseux theorem and `j` beyond the bound of `certCheck_of_trunc`.

* `certAt_ok`: a returned certificate passes `certCheck`, with precision above `pmin N`.
-/

open Polynomial

namespace Puis

open CPoly Sup Curves

set_option linter.unusedSectionVars false

variable {F : Type*} [Field F] [DecidableEq F]

/-- `G(a + Tᴺ, Y)`. -/
def atPt (Fc : BPoly F) (a : F) (N : ℕ) : BPoly F := Fc.map fun q ↦ compC q (shiftC a N)

lemma map_atPt {K : Type*} [Field K] (ψ : F →+* K) (Fc : BPoly F) (a : F) (N : ℕ) :
    (toB (atPt Fc a N)).map (thetaT ψ) = repEq ψ Fc a N := by
  ext1 l
  rw [coeff_map, coeff_toB, repEq, coeff_map, coeff_map, coeff_toB]
  have e : (atPt Fc a N).getD l [] = compC (Fc.getD l []) (shiftC a N) := by
    unfold atPt
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
    rcases h : Fc[l]? with _ | q <;> simp [compC]
  rw [e, toPoly_compC_shiftC, thetaT_apply, psSubR, RingHom.comp_apply, coe_compRingHom_apply,
    coe_mapRingHom, map_comp]
  simp

/-- The ramification, the precision and the depth tried at step `k`. -/
def pAt (pmin : ℕ → ℕ) (k : ℕ) : ℕ × ℕ × ℕ :=
  (k.unpair.1 + 1, pmin (k.unpair.1 + 1) + k.unpair.2 + 1, pmin (k.unpair.1 + 1) + 2 * k.unpair.2 + 1)

/-- Stop at a missing root or at a certificate. -/
def stopAt (rm : RootsM F) (Fc : BPoly F) (n : ℕ) (a : F) (pmin : ℕ → ℕ) (k : ℕ) : Bool :=
  match brE rm (pAt pmin k).2.2 (atPt Fc a (pAt pmin k).1) with
  | .error (some _) => true
  | .error none => false
  | .ok ys => certCheck Fc n a ⟨(pAt pmin k).1, ys, (pAt pmin k).2.1⟩

/-- **The branch certificate at `a`**, or a polynomial with a root missing from `F`. -/
def certAt (rm : RootsM F) (Fc : BPoly F) (n : ℕ) (a : F) (pmin : ℕ → ℕ)
    (h : ∃ k, stopAt rm Fc n a pmin k = true) : Except (CPoly F) (BranchCert F) :=
  match brE rm (pAt pmin (Nat.find h)).2.2 (atPt Fc a (pAt pmin (Nat.find h)).1) with
  | .error (some g) => .error g
  | .error none => .error []
  | .ok ys => .ok ⟨(pAt pmin (Nat.find h)).1, ys, (pAt pmin (Nat.find h)).2.1⟩

theorem certAt_ok {rm : RootsM F} {Fc : BPoly F} {n : ℕ} {a : F} {pmin : ℕ → ℕ}
    {h : ∃ k, stopAt rm Fc n a pmin k = true} {c : BranchCert F}
    (hc : certAt rm Fc n a pmin h = .ok c) :
    certCheck Fc n a c = true ∧ pmin c.N < c.prec ∧ 0 < c.N := by
  have hs := Nat.find_spec h
  unfold certAt at hc
  generalize Nat.find h = k at hc hs
  unfold stopAt at hs
  split at hc
  · cases hc
  · cases hc
  · rename_i ys e
    rw [e] at hs
    cases hc
    exact ⟨hs, by simp [pAt], by simp [pAt]⟩

section Stop

variable {rm : RootsM F} (hrm : RMSpec rm)
include hrm

section Inv

variable {K : Type*} [Field K] (ψ : F →+* K)

/-- Under the invariant, `brE` never reports a wrong ramification. -/
theorem brE_err_some : ∀ (d : ℕ) (W : BPoly F) (S : Multiset (PowerSeries K)), Inv ψ W S →
    ∀ e, brE rm d W = .error e → e ≠ none
  | 0, W, S, h, e, he => by simp [brE] at he
  | d + 1, W, S, h, e, he => by
    simp only [brE] at he
    split at he
    · cases he; simp
    rename_i L hL
    have key : ∀ L' : List (F × ℕ), (∀ p ∈ L', p ∈ L) → ∀ e,
        L'.foldr (brStep (brE rm d) W) (.ok []) = .error e → e ≠ none := by
      intro L'
      induction L' with
      | nil => intro _ e he; cases he
      | cons p L' ih =>
        intro hsub e he
        rw [List.foldr_cons] at he
        have hpL := hsub p (List.mem_cons_self ..)
        have hμ := card_thru ψ hrm h hL hpL
        obtain ⟨hd, hinv⟩ := inv_step ψ W S h p.1
        rw [hμ] at hd hinv
        rcases brStep_err he with h1 | h1 | h1
        · rw [hd] at h1; cases h1
        · exact brE_err_some d _ _ hinv e h1
        · exact ih (fun q hq ↦ hsub q (List.mem_cons_of_mem _ hq)) e h1
    exact key L (fun _ h ↦ h) e he

end Inv

end Stop

/-- **The search stops at one index for every field**: for a monic curve `G` over an algebraically
closed `K`, separable over `K(x)`, and a point `z`, one index `k` makes the search stop over every
field `F` embedded in `K` that carries `G` and `z`. -/
theorem stopAt_unif {K : Type*} [Field K] [IsAlgClosed K] [CharZero K] (G : K[X][X]) (n : ℕ)
    (hmon : G.Monic) (hdeg : G.natDegree = n) (R : K[X]) (hR : R ≠ 0) (A B : K[X][X])
    (hAB : Polynomial.C R = A * G + B * derivative G) (z : K) (pmin : ℕ → ℕ) :
    ∃ k, ∀ {F : Type*} [Field F] [DecidableEq F] (ψ : F →+* K) (rm : RootsM F), RMSpec rm →
      ∀ (Fc : BPoly F) (a : F), (toB Fc).map (mapRingHom ψ) = G → ψ a = z →
        stopAt rm Fc n a pmin k = true := by
  classical
  obtain ⟨N, hN, l, hl, hsplit⟩ := exists_roots G hmon n hdeg z
  have hder : ∀ r ∈ l, (derivative (G.map (psSubR N z))).eval r ≠ 0 := by
    intro r hr h0
    have e := congrArg (fun P ↦ (P.map (psSubR N z)).eval r) hAB
    simp only [Polynomial.map_C, eval_C, Polynomial.map_add, Polynomial.map_mul, eval_add,
      eval_mul] at e
    rw [← Polynomial.derivative_map] at e
    have h1 : (G.map (psSubR N z)).eval r = 0 := by
      rw [hsplit]; exact eval_prod_of_mem l r hr
    rw [h1, h0, mul_zero, mul_zero, add_zero] at e
    exact hR (psSubR_injective N hN z (by rw [e, map_zero]))
  obtain ⟨B0, hB0⟩ := bound_K l (fun r ↦ (derivative (G.map (psSubR N z))).eval r) hder
  refine ⟨Nat.pair (N - 1) B0, fun {F} _ _ ψ rm hrm Fc a hG ha ↦ ?_⟩
  have hrep : repEq ψ Fc a N = G.map (psSubR N z) := by rw [repEq, hG, ha]
  have hcert := certCheck_of_B ψ Fc n a N (Nat.pos_of_ne_zero hN) l hl (hrep.trans hsplit)
    (fun r hr ↦ by rw [hrep]; exact hder r hr) B0 (by rw [hrep]; exact hB0)
  have hinv : Inv ψ (atPt Fc a N) (↑l) := ⟨1, good_one, by
    rw [map_atPt, hrep, hsplit, one_mul, Multiset.map_coe, Multiset.prod_coe]⟩
  have hk : pAt pmin (Nat.pair (N - 1) B0) =
      (N, pmin N + B0 + 1, pmin N + 2 * B0 + 1) := by
    simp only [pAt, Nat.unpair_pair, Nat.sub_add_cancel (Nat.pos_of_ne_zero hN)]
  unfold stopAt
  rw [hk]
  cases hb : brE rm (pmin N + 2 * B0 + 1) (atPt Fc a N) with
  | error e =>
    have := brE_err_some hrm ψ _ _ _ hinv e hb
    obtain ⟨g, rfl⟩ := Option.ne_none_iff_exists'.mp this
    rfl
  | ok ys =>
    have eys := brE_ok ψ hrm _ _ _ hinv ys hb
    exact hcert _ _ (by dsimp only; omega) (by dsimp only; omega) ys eys

/-- **The search stops** for a monic curve, separable over `F(x)`. -/
theorem stopAt_exists [CharZero F] {rm : RootsM F} (hrm : RMSpec rm) (Fc : BPoly F) (n : ℕ)
    (a : F) (pmin : ℕ → ℕ)
    (hmon : (toB Fc).Monic) (hdeg : (toB Fc).natDegree = n) (R : F[X]) (hR : R ≠ 0)
    (A B : F[X][X]) (hAB : Polynomial.C R = A * toB Fc + B * derivative (toB Fc)) :
    ∃ k, stopAt rm Fc n a pmin k = true := by
  set ψ : F →+* AlgebraicClosure F := algebraMap F (AlgebraicClosure F)
  obtain ⟨k, hk⟩ := stopAt_unif ((toB Fc).map (mapRingHom ψ)) n (hmon.map _)
    (by rw [hmon.natDegree_map, hdeg]) (R.map ψ) ((Polynomial.map_ne_zero_iff ψ.injective).mpr hR)
    (A.map (mapRingHom ψ)) (B.map (mapRingHom ψ))
    (by
      have := congrArg (Polynomial.map (mapRingHom ψ)) hAB
      simpa [Polynomial.map_add, Polynomial.map_mul, Polynomial.derivative_map] using this)
    (ψ a) pmin
  exact ⟨k, hk ψ rm hrm Fc a rfl rfl⟩


end Puis
