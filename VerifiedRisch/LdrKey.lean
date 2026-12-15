import VerifiedRisch.LdrPi
import RischTragerBronstein.Curves.SecondKind

/-!
# A log derivative keeps only the rational part of its log coefficients

On a curve `C⟮x⟯⟮y⟯` over an algebraically closed `C` algebraic over `ℚ`, let `π : C → ℚ` be the
normalized trace. If `h = G′ + Σ eᵢ·Uᵢ′/Uᵢ` and `m·h = V′/V` for some `m ≠ 0`, then
`h = Σ π(eᵢ)·Uᵢ′/Uᵢ` (`logDeriv_rat_part`). Along every branch the residue of
`h₂ = h − Σ π(eᵢ)·Uᵢ′/Uᵢ` is `Σ (eᵢ − π(eᵢ))·ordᵢ` by the first representation and a rational number
by the second (`res_liouvilleG`); `π` kills the first and fixes the second, so it is `0`. A
residue-free form with only a logarithmic part is exact (`curve_second_kind`), and here its
derivative part is `0`.
-/

open Polynomial HahnSeries IntermediateField Differential Curves

namespace VerifiedRisch

section Key

variable {C L : Type*} [Field C] [CharZero C] [IsAlgClosed C] [Algebra.IsAlgebraic ℚ C]
  [Field L] [CharZero L] [Algebra C L] [Differential C] [Differential L] [DifferentialAlgebra C L]
  (S : CurveData C L)

local notation "T" => C⟮S.x⟯⟮S.y⟯

/-- **A log derivative keeps only the rational part of its log coefficients.** If
`h = G′ + Σ eᵢ·Uᵢ′/Uᵢ` on the curve and `m·h = V′/V` (`m ≠ 0`), then `h = Σ π(eᵢ)·Uᵢ′/Uᵢ`. -/
theorem logDeriv_rat_part (hC : ∀ c : C, c′ = 0) (hx : S.x′ = 1)
    (hconst : ∀ z : L, z′ = 0 → z ∈ Set.range (algebraMap C L)) {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (e : ι → C) (U : ι → L) (hU : ∀ i, U i ∈ T) (hU0 : ∀ i, U i ≠ 0)
    (h G : L) (hh : h ∈ T) (hG : G ∈ T)
    (h1 : h = G′ + ∑ i ∈ s, algebraMap C L (e i) * ((U i)′ / U i))
    (m : ℕ) (hm : m ≠ 0) (V : L) (hV : V ∈ T) (hV0 : V ≠ 0) (h2 : (m : L) * h = V′ / V) :
    h = ∑ i ∈ s, ((piQ (e i) : ℚ) : L) * ((U i)′ / U i) := by
  set h₂ := h - ∑ i ∈ s, ((piQ (e i) : ℚ) : L) * ((U i)′ / U i) with hh₂
  have hdc := S.derivClosedXY hC hx
  have hmemU : ∀ i, (U i)′ / U i ∈ T := fun i ↦ div_mem (hdc _ (hU i)) (hU i)
  have hrat : ∀ q : ℚ, (q : L) ∈ T := fun q ↦ by
    rw [← map_ratCast (algebraMap C L)]; exact S.const_mem _
  have hh₂m : h₂ ∈ T := sub_mem hh (sum_mem fun i _ ↦ mul_mem (hrat _) (hmemU i))
  -- representation A, with coefficients `eᵢ − π(eᵢ)`
  have hA : h₂ = G′ + ∑ i ∈ s, algebraMap C L (e i - ((piQ (e i) : ℚ) : C)) * ((U i)′ / U i) := by
    rw [hh₂, h1, add_sub_assoc, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_sub, map_ratCast]; ring
  -- representation B, with rational coefficients and no derivative part
  set u' : Option ι → L := fun o ↦ o.elim V U
  set c' : Option ι → C := fun o ↦ o.elim ((m : C)⁻¹) (fun i ↦ -((piQ (e i) : ℚ) : C))
  have hu' : ∀ o, u' o ∈ T := fun o ↦ by cases o <;> simp [u', hV, hU]
  have hu0' : ∀ o, u' o ≠ 0 := fun o ↦ by cases o <;> simp [u', hV0, hU0]
  have hmL : (m : L) ≠ 0 := Nat.cast_ne_zero.2 hm
  have hB : h₂ = (0 : L)′ + ∑ o ∈ s.insertNone, algebraMap C L (c' o) * ((u' o)′ / u' o) := by
    rw [Finset.sum_insertNone, map_zero, zero_add, hh₂]
    simp only [u', c', Option.elim, map_inv₀, map_natCast, map_neg, map_ratCast, neg_mul,
      Finset.sum_neg_distrib, ← sub_eq_add_neg, ← h2]
    field_simp
  have hres : ∀ (Xh : LaurentSeries C) (hX : LaurentSeries.derivation Xh ≠ 0)
      (g : C[X] →+* LaurentSeries C) (hg : Function.Injective g) (hgX : ∀ P, g P = substHom Xh P)
      (Y : LaurentSeries C) (hY : (S.F.map g).eval Y = 0),
      LaurentSeries.res (S.embG g hg Y hY ⟨h₂, hh₂m⟩ * LaurentSeries.derivation Xh) = 0 := by
    intro Xh hX g hg hgX Y hY
    have rA := S.res_liouvilleG Xh hX g hg hgX hC hx Y hY s _ U hU hU0 G h₂ hG hh₂m hA
    have rB := S.res_liouvilleG Xh hX g hg hgX hC hx Y hY s.insertNone c' u' hu' hu0' 0 h₂
      (zero_mem _) hh₂m hB
    set n : Option ι → ℤ := fun o ↦ (S.embG g hg Y hY ⟨u' o, hu' o⟩).order
    set q : ℚ := (m : ℚ)⁻¹ * n none - ∑ i ∈ s, piQ (e i) * n (some i)
    have hq : LaurentSeries.res (S.embG g hg Y hY ⟨h₂, hh₂m⟩ * LaurentSeries.derivation Xh) =
        (q : C) := by
      rw [rB, Finset.sum_insertNone]
      simp only [c', u', n, q, Option.elim, Algebra.algebraMap_self, RingHom.id_apply]
      push_cast; simp only [neg_mul, Finset.sum_neg_distrib, sub_eq_add_neg]
    have hπ : piQ (LaurentSeries.res (S.embG g hg Y hY ⟨h₂, hh₂m⟩ *
        LaurentSeries.derivation Xh)) = 0 := by
      rw [rA, map_sum]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      simp only [Algebra.algebraMap_self, RingHom.id_apply]
      rw [show (e i - ((piQ (e i) : ℚ) : C)) * (((S.embG g hg Y hY ⟨U i, hU i⟩).order : ℤ) : C)
        = (((S.embG g hg Y hY ⟨U i, hU i⟩).order : ℤ) : ℚ) • (e i - ((piQ (e i) : ℚ) : C)) by
          rw [Rat.smul_def]; push_cast; ring]
      rw [map_smul, map_sub, piQ_apply (((piQ (e i) : ℚ) : C)), ← eq_ratCast (algebraMap ℚ C),
        piQf_algebraMap, sub_self, smul_zero]
    rw [hq] at hπ ⊢
    rw [piQ_apply, ← eq_ratCast (algebraMap ℚ C), piQf_algebraMap] at hπ
    rw [hπ, Rat.cast_zero]
  have := S.curve_second_kind (K := C) hC hx hconst h₂ 0 hh₂m (zero_mem _) s.insertNone
    (fun o ↦ algebraMap C L (c' o)) u' (fun o _ ↦ by rw [deriv_algebraMap, hC, map_zero])
    (fun o _ ↦ ⟨hu0' o, hu' o⟩) hB
    (fun a N hN l hl r hr ↦ hres _ (by
      rw [SuperData.derivation_branchX N (Nat.pos_of_ne_zero hN) a]
      exact HahnSeries.single_ne_zero (by exact_mod_cast hN)) _ _
      (fun P ↦ by rw [SuperData.branchSub_eq_subst]) _ _)
    (fun N hN l hl r hr ↦ hres _ (by
      rw [SuperData.derivation_infX N]
      refine HahnSeries.single_ne_zero ?_
      simp only [ne_eq, neg_eq_zero, Nat.cast_eq_zero]
      exact hN) _ _ (fun P ↦ by rw [SuperData.infSub_eq_subst]) _ _)
  rw [Derivation.map_zero] at this
  exact sub_eq_zero.1 this

end Key

end VerifiedRisch
