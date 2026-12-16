import RischTragerBronstein.Curves.IntBasisLog

/-!
# Orders along branches, and integrality (milestone 2, bridge)

For an RTB curve `S` (`F(x, y) = 0`) and an algebraically closed `K' ⊇ C`, a *finite branch* is
`x ↦ a + Tᴺ`, `y ↦ r` with `r` a Laurent series root of `F(a + Tᴺ, Y)` (`Br`). The order of `v`
along it is the order of its expansion (`Br.ord`). It is additive on products (`Br.ord_mul`),
ultrametric (`Br.ord_add`), and `0` on non-zero constants. **An element is integral over `C[x]`
exactly when its order is `≥ 0` along every finite branch** (`isIntegral_iff_ord_nonneg`): RTB's
`integral_of_regular` for one direction, roots of monic equations for the other.
-/

open Polynomial HahnSeries IntermediateField

set_option linter.unusedSectionVars false

namespace Curves

open Differential

variable {C L : Type*} [Field C] [Field L] [Algebra C L]
variable (S : CurveData C L) (K' : Type*) [Field K'] [Algebra C K']

/-- A branch above a finite point: `x ↦ a + Tᴺ`, `y ↦ r` with `F(a + Tᴺ, r) = 0`. -/
structure Br where
  a : K'
  N : ℕ
  hN : N ≠ 0
  r : LaurentSeries K'
  hr : (S.F.map (branchSub N a)).eval r = 0

variable {S K'}

lemma nonneg_of_lowerBd {z : LaurentSeries K'} (hz : LowerBd z 0) : 0 ≤ z.order := by
  rcases eq_or_ne z 0 with rfl | h0
  · rw [order_zero]
  · exact not_lt.1 fun hlt ↦ h0 (coeff_order_eq_zero.1 (hz _ hlt))

/-- The expansion along a branch. -/
noncomputable def Br.emb (β : Br S K') : C⟮S.x⟯⟮S.y⟯ →+* LaurentSeries K' :=
  S.embG (branchSub β.N β.a) (branchSub_injective β.N (Nat.pos_of_ne_zero β.hN) β.a) β.r β.hr

/-- **The order of `v` along a branch** (`0` for `v = 0`, by Mathlib's convention). -/
noncomputable def Br.ord (β : Br S K') (v : C⟮S.x⟯⟮S.y⟯) : ℤ := (β.emb v).order

lemma Br.emb_ne_zero (β : Br S K') {v : C⟮S.x⟯⟮S.y⟯} (hv : v ≠ 0) : β.emb v ≠ 0 :=
  (map_ne_zero_iff _ (RingHom.injective _)).2 hv

lemma Br.ord_mul (β : Br S K') {u v : C⟮S.x⟯⟮S.y⟯} (hu : u ≠ 0) (hv : v ≠ 0) :
    β.ord (u * v) = β.ord u + β.ord v := by
  rw [Br.ord, map_mul, order_mul (β.emb_ne_zero hu) (β.emb_ne_zero hv)]; rfl

lemma Br.ord_one (β : Br S K') : β.ord 1 = 0 := by rw [Br.ord, map_one, order_one]

lemma Br.ord_inv (β : Br S K') {v : C⟮S.x⟯⟮S.y⟯} (hv : v ≠ 0) : β.ord v⁻¹ = -β.ord v := by
  have := β.ord_mul (inv_ne_zero hv) hv
  rw [inv_mul_cancel₀ hv, β.ord_one] at this; omega

lemma Br.ord_div (β : Br S K') {u v : C⟮S.x⟯⟮S.y⟯} (hu : u ≠ 0) (hv : v ≠ 0) :
    β.ord (u / v) = β.ord u - β.ord v := by
  rw [div_eq_mul_inv, β.ord_mul hu (inv_ne_zero hv), β.ord_inv hv]; ring

lemma Br.ord_neg (β : Br S K') (v : C⟮S.x⟯⟮S.y⟯) : β.ord (-v) = β.ord v := by
  rw [Br.ord, map_neg, order_neg]; rfl

/-- The ultrametric inequality. -/
lemma Br.ord_add (β : Br S K') {u v : C⟮S.x⟯⟮S.y⟯} (h : u + v ≠ 0) :
    min (β.ord u) (β.ord v) ≤ β.ord (u + v) := by
  rw [Br.ord, Br.ord, Br.ord, map_add]
  exact min_order_le_order_add (by rw [← map_add]; exact β.emb_ne_zero h)

/-- Polynomials in `x` have no pole along finite branches. -/
lemma Br.ord_poly_nonneg (β : Br S K') (p : C[X]) :
    0 ≤ β.ord ⟨aeval S.x p, S.aeval_mem p⟩ := by
  rw [Br.ord, Br.emb, S.embG_polyX]
  exact nonneg_of_lowerBd (CurveData.lowerBd_branchSub_nonneg _ _ _)

variable (K')

/-- No pole along any finite branch. -/
def RegAll (v : C⟮S.x⟯⟮S.y⟯) : Prop := ∀ β : Br S K', 0 ≤ β.ord v

variable [CharZero C] [DecidableEq C] [CharZero L] [CharZero K'] [IsAlgClosed K']

/-- **Integral over `C[x]` ⇔ no pole along any finite branch.** -/
theorem isIntegral_iff_regAll (v : C⟮S.x⟯⟮S.y⟯) :
    (∃ P : C[X][X], P.Monic ∧ (P.map (aeval S.x).toRingHom).eval (v : L) = 0) ↔
      RegAll K' v := by
  constructor
  · rintro ⟨P, hP, hev⟩ β
    have hroot := S.embG_eval_poly (branchSub β.N β.a)
      (branchSub_injective β.N (Nat.pos_of_ne_zero β.hN) β.a) β.r β.hr v P hev
    refine nonneg_of_lowerBd (root_lowerBd _ (hP.map _) 0 le_rfl (fun i _ ↦ ?_) _ hroot)
    rw [coeff_map, zero_mul]; exact CurveData.lowerBd_branchSub_nonneg _ _ _
  · intro h
    exact S.integral_of_regular v fun a N hN l hl r hr ↦ h ⟨a, N, hN, r, S.root_of_mem hl hr⟩

end Curves

namespace VerifiedRisch.R2

/-- **Membership in an invertible fractional ideal is a pole condition**: when `I J = Ō` and
`I` is an `Ō`-module, `x ∈ I` exactly when `x J ⊆ Ō`. (With `Ō` the integral closure and
`isIntegral_iff_regAll`, this says `x ∈ I` iff `x b` has no finite pole for every `b ∈ J`.) -/
theorem mem_iff_mul_mem {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (Ob : Subalgebra R A) (I J : Submodule R A) (hI : I * Subalgebra.toSubmodule Ob ≤ I)
    (hIJ : I * J = Subalgebra.toSubmodule Ob) (x : A) :
    x ∈ I ↔ ∀ b ∈ J, x * b ∈ Ob := by
  constructor
  · intro hx b hb
    have : x * b ∈ I * J := Submodule.mul_mem_mul hx hb
    rwa [hIJ] at this
  · intro h
    have h1 : (1 : A) ∈ I * J := by rw [hIJ]; exact Ob.one_mem
    have key : ∀ z ∈ I * J, x * z ∈ I := by
      intro z hz
      refine Submodule.mul_induction_on hz (fun a ha b hb ↦ ?_) (fun u v hu hv ↦ ?_)
      · rw [mul_left_comm]; exact hI (Submodule.mul_mem_mul ha (h b hb))
      · rw [mul_add]; exact add_mem hu hv
    simpa using key 1 h1

end VerifiedRisch.R2
