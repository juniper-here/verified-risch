import VerifiedRisch.R2Places
import RischTragerBronstein.Torsion.IBExist7
import RischTragerBronstein.Torsion.Exist
import RischTragerBronstein.Torsion.TorsOrdExist1
import RischTragerBronstein.Torsion.PrincCurve

/-!
# An integral basis passes RTB's local checks (milestone 2, T3a)

RTB's certificate checks at a finite point `a` (`basisCheckAt_complete`) accept a basis
`wⱼ = Bⱼ/D` that is regular along the branch system `σ` above `a` (`RegAt`) and whose reductions
modulo `x − a` along `σ` are independent (`IndepAt`). Both hold for a basis of the functions with
no finite pole:

* `regAt_of_regAll`: no pole along any branch over `K'` gives regularity along `σ` (map the
  coefficients of `σ`'s roots into `K'`, `embG_lmap_fnWQ`);
* `indepAt_of_span`: if every function with no finite pole is a `C[x]`-combination of the `wⱼ`,
  and the `wⱼ` are `C[x]`-independent, then `∑ cⱼ wⱼ ≡ 0 mod (x − a)` along `σ` forces `c = 0`:
  `(∑ cⱼ wⱼ)/(x − a)` has no finite pole (above `a` every branch over `K'` is a reparametrized
  root of `σ`, `exists_lift_fin`), so it is `∑ pⱼ wⱼ`, and `cⱼ = (x − a) pⱼ` forces `cⱼ = 0`.
-/

open Polynomial HahnSeries IntermediateField Differential

set_option linter.unusedSectionVars false

namespace Curves

variable {C L : Type*} [Field C] [Field L] [Algebra C L]
variable {S : CurveData C L} (K' : Type*) [Field K'] [Algebra C K']

namespace CurveData

/-- The branch over `K'` of the `k`-th root of a branch system over `C`. -/
noncomputable def LocSys.br (σ : S.LocSys) (k : Fin S.F.natDegree) : Br S K' where
  a := algebraMap C K' σ.a
  N := σ.N
  hN := σ.hN.ne'
  r := lmap (algebraMap C K') (σ.r k)
  hr := S.lmap_root σ.N σ.a (σ.r k) (S.root_of_split _ σ.r σ.hs k)

lemma LocSys.ev_fnWQ (σ : S.LocSys) (k : Fin S.F.natDegree) (W : C[X][X]) (D : C[X]) :
    σ.ev k (S.fnWQ W D) =
      (W.map (branchSub σ.N (algebraMap C C σ.a))).eval (σ.r k) *
        (branchSub σ.N (algebraMap C C σ.a) D)⁻¹ := by
  rw [LocSys.ev, S.embG_fnWQ]

lemma LocSys.br_emb_fnWQ (σ : S.LocSys) (k : Fin S.F.natDegree) (W : C[X][X]) (D : C[X]) :
    (σ.br K' k).emb (S.fnWQ W D) = lmap (algebraMap C K') (σ.ev k (S.fnWQ W D)) := by
  rw [σ.ev_fnWQ]
  exact S.embG_lmap_fnWQ σ.N σ.hN σ.a (σ.r k) (S.root_of_split _ σ.r σ.hs k) W D

/-- **No finite pole over `K'` gives regularity along a branch system over `C`.** -/
theorem regAt_of_regAll (σ : S.LocSys) (B : Fin S.F.natDegree → C[X][X]) (D : C[X])
    (h : ∀ j, RegAll K' (S.fnWQ (B j) D)) : RegAt σ B D := by
  intro j k
  have := h j (σ.br K' k)
  rw [Br.ord, LocSys.br_emb_fnWQ K' σ k] at this
  exact (lowerBd_lmap_iff (algebraMap C K') _ _).1 (lowerBd_of_order_nonneg this)

end CurveData

lemma branchSub_C_eq (N : ℕ) (b : K') (c : C) :
    branchSub N b (Polynomial.C c) = HahnSeries.C (algebraMap C K' c) := by
  rw [branchSub_apply, Polynomial.map_C, C_comp, Polynomial.coe_C, ofPowerSeries_C]

lemma branchSub_X_sub_C (N : ℕ) (b : K') (a : C) :
    branchSub N b (X - Polynomial.C a) =
      HahnSeries.C (b - algebraMap C K' a) + single (N : ℤ) 1 := by
  rw [branchSub_apply, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, sub_comp, X_comp,
    C_comp, show Polynomial.C b + X ^ N - Polynomial.C (algebraMap C K' a) =
      Polynomial.C (b - algebraMap C K' a) + X ^ N by rw [Polynomial.C_sub]; ring,
    Polynomial.coe_add, Polynomial.coe_C, Polynomial.coe_pow, Polynomial.coe_X, map_add,
    ofPowerSeries_C, ← ofPowerSeries_X_pow]

lemma lmap_C (c : C) :
    lmap (algebraMap C K') (HahnSeries.C c) = HahnSeries.C (algebraMap C K' c) := by
  ext n
  rw [lmap_coeff, HahnSeries.C_apply, HahnSeries.C_apply, HahnSeries.coeff_single,
    HahnSeries.coeff_single]
  split_ifs <;> simp

lemma lowerBd_single_inv (N : ℕ) : LowerBd ((single (N : ℤ) (1 : K'))⁻¹) (-(N : ℤ)) := by
  have h : (single (N : ℤ) (1 : K'))⁻¹ = single (-(N : ℤ)) 1 := by
    rw [inv_eq_of_mul_eq_one_right]
    rw [single_mul_single, add_neg_cancel, mul_one]; rfl
  rw [h]
  intro m hm
  rw [HahnSeries.coeff_single_of_ne hm.ne]

namespace CurveData

variable [CharZero C] [CharZero K'] [IsAlgClosed K']

/-- **A basis of the functions with no finite pole is independent modulo `x − a`.** -/
theorem indepAt_of_span (σ : S.LocSys) (B : Fin S.F.natDegree → C[X][X]) (D : C[X])
    (hreg : ∀ j, RegAll K' (S.fnWQ (B j) D))
    (hspan : ∀ v : C⟮S.x⟯⟮S.y⟯, RegAll K' v →
      ∃ p : Fin S.F.natDegree → C[X], v = ∑ j, S.polyF (p j) * S.fnWQ (B j) D)
    (hli : ∀ p : Fin S.F.natDegree → C[X], ∑ j, S.polyF (p j) * S.fnWQ (B j) D = 0 → p = 0) :
    IndepAt σ B D := by
  intro c hc
  set u := ∑ j, S.polyF (Polynomial.C (c j)) * S.fnWQ (B j) D with hu_def
  set q := S.polyF (X - Polynomial.C σ.a) with hq_def
  have hq : q ≠ 0 := S.polyF_ne_zero (X_sub_C_ne_zero _)
  have hembu : ∀ β : Br S K', β.emb u =
      ∑ j, HahnSeries.C (algebraMap C K' (c j)) * β.emb (S.fnWQ (B j) D) := fun β ↦ by
    simp only [hu_def, map_sum, map_mul, Br.emb, S.embG_polyF, branchSub_C_eq]
  have hembq : ∀ β : Br S K', β.emb q =
      HahnSeries.C (β.a - algebraMap C K' σ.a) + single (β.N : ℤ) 1 := fun β ↦ by
    rw [hq_def, Br.emb, S.embG_polyF, branchSub_X_sub_C]
  have hreg_v : RegAll K' (u * q⁻¹) := by
    intro β
    by_cases hu : u = 0
    · rw [hu, zero_mul, Br.ord, map_zero, order_zero]
    by_cases hb : β.a = algebraMap C K' σ.a
    · obtain ⟨a', N', hN', r', hr'⟩ := β
      simp only at hb
      subst hb
      obtain ⟨r, hr, hrel⟩ := S.exists_lift_fin (algebraMap C K' σ.a) σ.N N' σ.hN
        (Nat.pos_of_ne_zero hN') (List.ofFn fun k ↦ lmap (algebraMap C K') (σ.r k))
        (S.split_lmap σ.N σ.a σ.r σ.hs) r' hr'
      obtain ⟨k, rfl⟩ := List.mem_ofFn.1 hr
      have h1 := congrArg HahnSeries.order (hrel (u * q⁻¹))
      rw [order_lsub, order_lsub] at h1
      have h2 : 0 ≤ ((σ.br K' k).emb (u * q⁻¹)).order := by
        refine nonneg_of_lowerBd ?_
        rw [map_mul, map_inv₀, hembu, hembq]
        have hq1 : (σ.br K' k).a = algebraMap C K' σ.a := rfl
        rw [hq1, sub_self, map_zero, zero_add]
        have hz := (lowerBd_lmap_iff (algebraMap C K') _ _).2 (hc k)
        rw [map_sum] at hz
        have := hz.mul (lowerBd_single_inv (K' := K') σ.N)
        rw [add_neg_cancel] at this
        convert this using 3
        · rw [map_mul, lmap_C, LocSys.br_emb_fnWQ K' σ k]
        · rfl
      have h3 : (0 : ℤ) ≤ (σ.N : ℤ) * Br.ord ⟨_, N', hN', r', hr'⟩ (u * q⁻¹) := by
        rw [Br.ord, Br.emb, h1]
        exact mul_nonneg (Int.natCast_nonneg _) h2
      exact nonneg_of_mul_nonneg_right (by rwa [mul_comm] at h3) (by exact_mod_cast σ.hN)
    rw [β.ord_mul hu (inv_ne_zero hq), β.ord_inv hq]
    have hu0 : 0 ≤ β.ord u := by
      refine nonneg_of_lowerBd ?_
      rw [hembu]
      refine lowerBd_sum _ _ fun j _ ↦ ?_
      have := (lowerBd_branchSub_nonneg (C := C) β.N β.a (Polynomial.C (c j))).mul
        (lowerBd_of_order_nonneg (hreg j β))
      rwa [branchSub_C_eq, add_zero] at this
    have : β.ord q = 0 := by
      rw [Br.ord, hembq]
      refine le_antisymm (HahnSeries.order_le_of_coeff_ne_zero ?_) ?_
      · rw [HahnSeries.coeff_add, HahnSeries.C_apply, HahnSeries.coeff_single_same,
          HahnSeries.coeff_single_of_ne (by exact_mod_cast (Nat.pos_of_ne_zero β.hN).ne)]
        simpa [sub_eq_zero] using hb
      · rw [← hembq, ← Br.ord, show q = ⟨aeval S.x (X - Polynomial.C σ.a), S.aeval_mem _⟩
          from Subtype.ext (S.coe_polyF _)]
        exact β.ord_poly_nonneg _
    omega
  obtain ⟨p, hp⟩ := hspan _ hreg_v
  have hpm : ∀ A B : C[X], S.polyF (A * B) = S.polyF A * S.polyF B := fun A B ↦ by
    simp [CurveData.polyF]
  have hps : ∀ A B : C[X], S.polyF (A - B) = S.polyF A - S.polyF B := fun A B ↦ by
    simp [CurveData.polyF]
  have hsum : ∑ j, S.polyF (Polynomial.C (c j) - (X - Polynomial.C σ.a) * p j) *
      S.fnWQ (B j) D = 0 := by
    simp only [hps, hpm, sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum, ← hp]
    rw [← sub_mul, ← hps, ← hq_def, mul_comm u, ← mul_assoc, mul_inv_cancel₀ hq, one_mul,
      ← hu_def, sub_self]
  have hp0 := congrFun (hli _ hsum)
  funext j
  have := congrArg (Polynomial.eval σ.a) (hp0 j)
  simpa [sub_eq_zero] using this

end CurveData

end Curves
