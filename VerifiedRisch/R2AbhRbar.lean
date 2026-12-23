import VerifiedRisch.R2AbhUnram

/-!
# Abhyankar, part A6: the residue algebra at infinity is reduced

`TCurve.rbar_isReduced`: if every branch above infinity of `T` has order divisible by its `N`
on the whole function field, then `O_∞ / (1/t) O_∞` is reduced.
`abhyankar_field`: for a field generated over `K(t)` by a root of `G(t^E, Y)` (`G` monic,
`E = lcm(1, …, deg G)`), `RBar` is reduced.
-/

open Polynomial HahnSeries Differential Curves IntermediateField

namespace VerifiedRisch.R2

set_option linter.unusedSectionVars false

variable {K : Type*} [Field K] [Differential K] [CharZero K] {K' : Type*} [Field K'] [Algebra K K']
  [IsAlgClosed K'] [CharZero K']
variable {L : Type*} [Field L] [Algebra K[X] L] [FaithfulSMul K[X] L] [Algebra K L]
  [IsScalarTower K K[X] L] [CharZero L]

/-- **`RBar` is reduced** when every order along every branch above infinity is a multiple of
the branch's `N`. -/
theorem TCurve.rbar_isReduced (T : TCurve K L) (htop : ∀ z : L, z ∈ K⟮T.S.x⟯⟮T.S.y⟯)
    (hU : ∀ (β : IBr T.S K') (v : K⟮T.S.x⟯⟮T.S.y⟯), (β.N : ℤ) ∣ (β.emb v).order) :
    IsReduced (RBar K L) := by
  rw [isReduced_iff]
  rintro x ⟨m, hm⟩
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton']
  have hm' : (Ideal.Quotient.mk (Ideal.span {zO K L}) x) ^ (m + 1) = 0 := by rw [pow_succ, hm, zero_mul]
  rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton'] at hm'
  obtain ⟨w, hw⟩ := hm'
  by_cases hx0 : (x : L) = 0
  · exact ⟨0, by rw [zero_mul]; exact Subtype.ext hx0.symm⟩
  have hz0 : zMap K L X ≠ 0 := by rw [zMap_X, Ring.inverse_eq_inv']; exact inv_ne_zero tE_ne_zero
  set xf : K⟮T.S.x⟯⟮T.S.y⟯ := ⟨x, htop x⟩
  set wf : K⟮T.S.x⟯⟮T.S.y⟯ := ⟨w, htop w⟩
  have hzf : T.zV X ≠ 0 := fun h ↦ hz0 (by simpa using congrArg Subtype.val h)
  have hxf : xf ≠ 0 := fun h ↦ hx0 (by simpa [xf] using congrArg Subtype.val h)
  have hzO : ((zO K L : oInf K L) : L) = zMap K L X := rfl
  have hpow : xf ^ (m + 1) = wf * T.zV X := Subtype.ext (by
    simpa [xf, wf, hzO] using (congrArg Subtype.val hw).symm)
  have hwf : wf ≠ 0 := fun h ↦ pow_ne_zero _ hxf (by rw [hpow, h, zero_mul])
  set u : K⟮T.S.x⟯⟮T.S.y⟯ := xf / T.zV X
  have hu : u * T.zV X = xf := div_mul_cancel₀ _ hzf
  have hreg : ∀ β : IBr T.S K', 0 ≤ (β.emb u).order := fun β ↦ by
    have hN := Nat.pos_of_ne_zero β.hN
    have hzo : (β.emb (T.zV X)).order = β.N := by
      have h1 := congrArg (fun f ↦ f X) (T.emb_zV β)
      simp only [RingHom.comp_apply] at h1
      rw [h1, order_branchSub β.N hN 0 X X_ne_zero,
        Polynomial.map_X, show (X : K'[X]) = X - Polynomial.C 0 by simp,
        rootMultiplicity_X_sub_C_self]
      simp
    have hw0 : 0 ≤ (β.emb wf).order := T.ord_nonneg_of_intInf β wf w.2
    have hbx : β.emb xf ≠ 0 := (map_ne_zero_iff _ β.emb.injective).2 hxf
    have hbw : β.emb wf ≠ 0 := (map_ne_zero_iff _ β.emb.injective).2 hwf
    have hbz : β.emb (T.zV X) ≠ 0 := (map_ne_zero_iff _ β.emb.injective).2 hzf
    have hbu : β.emb u ≠ 0 := fun h ↦ hbx (by rw [← hu, map_mul, h, zero_mul])
    have e1 := congrArg HahnSeries.order (congrArg β.emb hpow)
    rw [map_pow, map_mul, order_pow, order_mul hbw hbz, hzo] at e1
    have e2 := congrArg HahnSeries.order (congrArg β.emb hu)
    rw [map_mul, order_mul hbu hbz, hzo] at e2
    obtain ⟨c, hc⟩ := hU β xf
    have hNz : (0 : ℤ) < β.N := by exact_mod_cast hN
    have hpos : 0 < (β.emb xf).order := by
      by_contra hle
      replace hle := not_lt.1 hle
      have : ((m + 1 : ℕ) : ℤ) * (β.emb xf).order ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) hle
      rw [nsmul_eq_mul] at e1
      push_cast at this e1
      linarith
    have hc1 : 1 ≤ c := by
      by_contra hlt
      replace hlt := not_le.1 hlt
      nlinarith
    nlinarith
  have hint := T.intInf_of_regInf (K' := K') u hreg
  exact ⟨⟨(u : L), hint⟩, Subtype.ext (by simpa [hzO] using congrArg Subtype.val hu)⟩

/-- **Abhyankar for a field.** If `L = K(t)(y)` with `y` a root of `G(t^E, Y)` (`G` monic,
`E = lcm(1, …, deg G)`), the residue algebra at infinity of `L` is reduced. -/
theorem abhyankar_field (G : K[X][X]) (hG : G.Monic) (y : L)
    (hy : aeval y (G.map (expand K (lcmUpTo G.natDegree) : K[X] →+* K[X])) = 0)
    (hgen : ∀ z : L, z ∈ K⟮algebraMap K[X] L X⟯⟮y⟯) : IsReduced (RBar K L) := by
  obtain ⟨T, hTy, hdvd⟩ := TCurve.ofRoot _ (hG.map _) y hy
  have key : ∀ x y' : L, x = algebraMap K[X] L X → y' = y → ∀ z : L, z ∈ K⟮x⟯⟮y'⟯ := by
    rintro x y' rfl rfl; exact hgen
  exact T.rbar_isReduced (K' := AlgebraicClosure K) (key _ _ T.hx hTy)
    fun β v ↦ T.dvd_order_emb G hG hdvd β v

end VerifiedRisch.R2
