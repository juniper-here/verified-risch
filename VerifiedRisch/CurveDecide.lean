import VerifiedRisch.CurveMob

/-!
# The decision of elementary integrability on curves over a number field

For a curve problem `P0` over `K = ℚ[θ]/(f)` and **any** embedding `ιc : K → Kc` into
algebraically closed constants, the exhaustive search `decideEnumK` answers for every large
bound, and its answer says whether the integrand has an elementary antiderivative
(`decideEnumK_decides`). The search halts because certificates exist (`certExistsK_of_curve`):
every embedding of `K` is `θ ↦ z` for a root `z ∈ ℚ̄` of `f`, followed by `ℚ̄ → Kc`
(`exists_root_comp`).
-/

open Polynomial IntermediateField Differential

namespace CurveNF

open CPoly Sup NFC Curves

variable (f : CPoly ℚ) [Fact (Irreducible (toPoly f))]

/-- `θ` is a root of `f`. -/
lemma aeval_gen_self : aeval (gen f) (toPoly f) = 0 := by
  obtain ⟨θ, hθ⟩ := exists_root_fL f
  have hθ' := root_of_mem f hθ
  apply rho_injective f hθ'
  rw [map_zero, show rho f hθ' (aeval (gen f) (toPoly f)) = aeval (rho f hθ' (gen f)) (toPoly f)
    from (Polynomial.aeval_algHom_apply (rho f hθ').toRatAlgHom _ _).symm, rho_gen]
  exact hθ'

/-- **Every embedding of `K`** into algebraically closed constants is `θ ↦ z` for a root
`z ∈ ℚ̄` of `f`, followed by `ℚ̄ → Kc`. -/
lemma exists_root_comp {Kc : Type*} [Field Kc] [CharZero Kc] [IsAlgClosed Kc]
    (ιc : NF f →+* Kc) :
    ∃ (z : QB) (hz : aeval z (toPoly f) = 0), ιc = (liftK (Kc := Kc)).comp (rho f hz) := by
  set w := ιc (gen f) with hw
  have hw0 : aeval w (toPoly f) = 0 := by
    rw [hw, show aeval (ιc (gen f)) (toPoly f) = ιc (aeval (gen f) (toPoly f))
      from Polynomial.aeval_algHom_apply ιc.toRatAlgHom _ _, aeval_gen_self, map_zero]
  set p : QB[X] := (toPoly f).map (algebraMap ℚ QB) with hp
  have hf0 : toPoly f ≠ 0 := (Fact.out : Irreducible (toPoly f)).ne_zero
  have hpK : p.map (liftK (Kc := Kc)) = (toPoly f).map (algebraMap ℚ Kc) := by
    rw [hp, Polynomial.map_map]
    congr 1
    exact RingHom.ext_rat _ _
  have hne : p.map (liftK (Kc := Kc)) ≠ 0 := by
    rw [hpK]; exact (Polynomial.map_ne_zero_iff (algebraMap ℚ Kc).injective).mpr hf0
  have hmem : w ∈ (p.map (liftK (Kc := Kc))).roots := by
    rw [mem_roots hne, IsRoot.def, hpK, eval_map_algebraMap]; exact hw0
  rw [(IsAlgClosed.splits p).roots_map] at hmem
  obtain ⟨z, hzm, hzw⟩ := Multiset.mem_map.mp hmem
  have hz : aeval z (toPoly f) = 0 := by
    have := (mem_roots'.mp hzm).2
    rwa [IsRoot, eval_map_algebraMap] at this
  refine ⟨z, hz, ringHom_ext_gen f _ _ ?_⟩
  rw [RingHom.comp_apply, rho_gen, hzw]

/-- **Certificates exist** for every problem over `K` with valid shape whose curve exists, for
every embedding of `K` into the constants. -/
theorem certExistsK_of_embedding {Kc E : Type*} [Field Kc] [Field E] [Algebra Kc E]
    [CharZero Kc] [IsAlgClosed Kc] (P0 : CurveProb (NF f))
    (hS : P0.shapeOK = true) (S : CurveData Kc E) (ιc : NF f →+* Kc)
    (hSF : S.F = (toB P0.Fc).map (mapRingHom ιc)) :
    CertExistsK f P0 := by
  obtain ⟨z, hz, rfl⟩ := exists_root_comp f ιc
  exact certExistsK_of_curve f P0 hS hz S hSF

section Decide

universe u

variable {Kc E : Type u} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc] [Differential E]
variable [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E] [IsAlgClosed Kc]

/-- **The decision of elementary integrability on curves over `K`**: for every large search
bound the search answers, and its answer says whether `A(x, y)/D(x)` has an elementary
antiderivative. -/
theorem decideEnumK_decides (hC : ∀ c : Kc, c′ = 0) (S : CurveData Kc E) (hx : S.x′ = 1)
    (hgen : ∀ z : E, z ∈ Kc⟮S.x⟯⟮S.y⟯) (P0 : CurveProb (NF f)) (hS : P0.shapeOK = true)
    (ιc : NF f →+* Kc) (hSF : S.F = (toB P0.Fc).map (mapRingHom ιc)) :
    ∃ N₀, ∀ N, N₀ ≤ N → ∃ b, decideEnumK f P0 N = some b ∧
      (HasElementaryIntegral ((S.fE P0 ιc : Kc⟮S.x⟯⟮S.y⟯) : E) ↔ b = true) := by
  obtain ⟨N₀, hN₀⟩ := decideEnumK_complete f P0 (certExistsK_of_embedding f P0 hS S ιc hSF)
  refine ⟨N₀, fun N hN ↦ ?_⟩
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (hN₀ N hN)
  exact ⟨b, hb, decideEnumK_spec f hC S hx hgen P0 ιc hSF N b hb⟩

end Decide

end CurveNF
