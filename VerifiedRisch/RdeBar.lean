import VerifiedRisch.CurveFirst
import VerifiedRisch.RdeBarRhs
import RischTragerBronstein.Torsion.ValidExist

/-!
# Every solution of the Risch equation on the curve lies in the ansatz space, over `K̄`

If `y′ + a y = Σ cⱼ bⱼ` on the curve `L` over `K = ℚ(θ)`, with constants `cⱼ ∈ K`, then over
`K̄` the image of `y` times `Den(x)` (`denCode`) is `W_z(x, y)` with `deg_y W_z < n` and every
coefficient of degree at most `degE` (`ansatz_bar`). This is `rde_ansatz_gen` for `curveBar`,
with `a`'s problem carried to the number field of its branch data (`brBound_spec`).
-/

open Polynomial CPoly Differential IntermediateField Curves Sup

set_option linter.unusedSectionVars false

namespace VerifiedRisch

namespace CurveBar

open Nf

variable {f : CPoly ℚ} [Fact (Irreducible (toPoly f))] {C0 : Curves.CurveProb (NFC.NF f)}

/-- The denominator of the ansatz, as a polynomial. -/
lemma tp_denCode (hS : C0.shapeOK = true) (a : GPoly (GFrac (NFK.NF f)))
    (bs : List (GPoly (GFrac (NFK.NF f)))) :
    CPoly.toPoly (denCode f C0 hS a bs) = CPoly.toPoly (discK f C0) *
      (CPoly.toPoly (qbCode f bs) * CPoly.toPoly (ddK f C0 a) ^ mrOf f C0 hS a) := by
  rw [← toPoly_nfM, denCode, GPoly.toPoly_mul, GPoly.toPoly_mul, toPoly_gpow, toPoly_nfM,
    toPoly_nfM, toPoly_nfM]

variable (hS : C0.shapeOK = true) (habs : AbsIrr f C0)
  [Fact (Irreducible (FbarX f C0))] [Fact (FbarX f C0).Monic]
  [Fact (Irreducible (FX f C0))] [Fact (FX f C0).Monic]

attribute [local instance] ρAlg

lemma tp_ddK_bar (a : GPoly (GFrac (NFK.NF f))) :
    (CPoly.toPoly (ddK f C0 a)).map (algebraMap (NFK.NF f) (Kbar f)) =
      (CPoly.toPoly (probOf f C0 a).D).map (ιb f) * (curveBar hS habs).discR := by
  rw [ddK, toPoly_map_nfc_bar, CPoly.toPoly_mul, Polynomial.map_mul, discR_bar]
  rfl

lemma tp_discK_bar :
    (CPoly.toPoly (discK f C0)).map (algebraMap (NFK.NF f) (Kbar f)) =
      (curveBar hS habs).discR := by
  rw [discK, toPoly_map_nfc_bar, discR_bar]

/-- **Every solution lies in the ansatz space, over `K̄`.** -/
theorem ansatz_bar (a : GPoly (GFrac (NFK.NF f))) (bs : List (GPoly (GFrac (NFK.NF f))))
    (cs : List (NFK.NF f)) (y : LC f C0)
    (hy : y′ + (ML f C0).sem a * y =
      combo (cs.map (algebraMap (NFK.NF f) (LC f C0))) (bs.map (ML f C0).sem)) :
    ∃ Wz : (Kbar f)[X][X], Wz.natDegree < C0.n ∧
      (∀ j, (Wz.coeff j).natDegree ≤ degE f C0 hS a bs) ∧
      ψbar f C0 y * aeval (curveBar hS habs).x
        ((CPoly.toPoly (denCode f C0 hS a bs)).map (algebraMap (NFK.NF f) (Kbar f))) =
        (curveBar hS habs).evXY Wz := by
  set S := curveBar hS habs with hSdef
  set P0 := probOf f C0 a with hP0
  obtain ⟨M, hM, r, hr, pts, inf, hv, hbr⟩ := CurveNF.brBound_spec f P0 (shapeOK_probOf f C0 hS a)
  have : Fact (Irreducible (toPoly M)) := ⟨Kron.irredQ_sound M hM⟩
  obtain ⟨ψ₀, hψ⟩ := CurveNF.exists_lift_comp f M (ιb f) hr
  set P := P0.baseChange (CurveNF.embC f M hr) P0.k pts inf with hP
  have hV := P.valid_spec hv
  have hSF : S.F = (toB P.Fc).map (mapRingHom ψ₀) := by
    rw [hP, CurveProb.baseChange, toB_mapL, Polynomial.map_map, mapRingHom_comp, hψ]; rfl
  have hMr : ∀ r ∈ P.allRes, ∀ q : ℚ, 0 < q → ψ₀ r = q → q ≤ mrOf f C0 hS a := by
    have hb : mrOf f C0 hS a = CurveNF.resBound M P := hbr
    have := CurveNF.resBound_spec M ψ₀ P
    rwa [← hb] at this
  have ha := CurveData.fE_spec S P ψ₀ hV
  have haE : ψbar f C0 ((ML f C0).sem a) = (S.fE P ψ₀ : Ebar f C0) := by
    rw [ψbar_sem hS habs, hP, CurveData.fE_baseChange, hψ]
  have hdd : ddC P ψ₀ = (CPoly.toPoly P0.D).map (ιb f) * S.discR := by
    rw [ddC, CPoly.toPoly_mul, Polynomial.map_mul, ← CurveData.discR_eq S hSF hV, hP,
      CurveProb.baseChange]
    dsimp only
    rw [Sup.toPoly_mapHom, Polynomial.map_map, hψ]
  obtain ⟨W, hW, hWb⟩ := rhs_bar hS habs bs cs
  set Q := (CPoly.toPoly (qbCode f bs)).map (algebraMap (NFK.NF f) (Kbar f)) with hQdef
  have hQ : Q ≠ 0 := by
    rw [hQdef, Ne, Polynomial.map_eq_zero_iff (algebraMap (NFK.NF f) (Kbar f)).injective,
      tp_qbCode]
    refine List.prod_ne_zero fun h ↦ ?_
    obtain ⟨b, -, hb⟩ := List.mem_map.1 h
    exact (comDen_probOf_ne f b).1 hb
  have hQD : Q * ddC P ψ₀ ^ mrOf f C0 hS a ≠ 0 :=
    mul_ne_zero hQ (pow_ne_zero _ (by rw [hdd]; exact mul_ne_zero (toPoly_D_ne a) S.discR_ne_zero))
  let z : (Kbar f)⟮S.x⟯⟮S.y⟯ := ⟨ψbar f C0 y, ebar_gen _⟩
  let w : (Kbar f)⟮S.x⟯⟮S.y⟯ := ⟨ψbar f C0 (combo (cs.map (algebraMap (NFK.NF f) (LC f C0)))
    (bs.map (ML f C0).sem)), ebar_gen _⟩
  have hE : (z : Ebar f C0)′ + ((S.fE P ψ₀ : (Kbar f)⟮S.x⟯⟮S.y⟯) : Ebar f C0) * z = w := by
    change (ψbar f C0 y)′ + (S.fE P ψ₀ : Ebar f C0) * ψbar f C0 y = ψbar f C0 _
    rw [← haE, ← ψbar_deriv f C0, ← map_mul, ← map_add, hy]
  obtain ⟨Wz, hdeg, hcoeff, heq⟩ := rde_ansatz_gen S P ψ₀ hSF hV (S.fE P ψ₀) ha (mrOf f C0 hS a)
    hMr (kbar_deriv f) (xb_deriv f C0) z w hE C0.k (coeff_F_bar hS habs) W Q hQ hQD hW
    (dwOf f C0 bs) hWb
  have h4 : S.F.natDegree = C0.n := natDegree_F_bar hS habs
  refine ⟨Wz, by rwa [h4] at hdeg, fun j ↦ ?_, ?_⟩
  · have h1 : (Q * ddC P ψ₀ ^ mrOf f C0 hS a).natDegree ≤
        Q.natDegree + mrOf f C0 hS a * (ddC P ψ₀).natDegree :=
      natDegree_mul_le.trans (Nat.add_le_add_left natDegree_pow_le _)
    have h2 : Q.natDegree ≤ (qbCode f bs).length :=
      natDegree_map_le.trans ((Curves.natDegree_toPoly_le_length _).trans (Nat.sub_le _ _))
    have h3 : (ddC P ψ₀).natDegree ≤ (ddK f C0 a).length := by
      rw [hdd, ← tp_ddK_bar]
      exact natDegree_map_le.trans ((Curves.natDegree_toPoly_le_length _).trans (Nat.sub_le _ _))
    have h5 : S.degB ≤ C0.degBC := by
      have := CurveData.degB_le S hSF hV
      rw [hP, degBC_baseChange] at this
      exact this
    have h6 := Nat.mul_le_mul_left (mrOf f C0 hS a) h3
    have h7 := Nat.mul_le_mul_left ((C0.n - 1) * (C0.n - 1) + (C0.n - 1)) h5
    have h8 := hcoeff j
    rw [h4] at h8
    unfold degE
    omega
  · rw [tp_denCode, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_pow, tp_discK_bar hS habs,
      tp_ddK_bar hS habs, ← hdd]
    exact heq

end CurveBar

end VerifiedRisch
