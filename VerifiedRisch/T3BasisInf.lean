import VerifiedRisch.T3BasisLoc
import VerifiedRisch.R2AnsInf
import RischTragerBronstein.Torsion.IBExist5
import RischTragerBronstein.Torsion.MobInf

/-!
# RTB's conditions at infinity for a basis normal at infinity (milestone 2, T3a)

RTB's integral basis certificate asks, above infinity, for pole bounds `wⱼ = O(xᵟʲ)` (`PoleBd`)
and independence of the leading terms (`IndepInf`), along the branches of a split fibre
`τ : InfSys` over the base field. Here: base-field branches map to branches over any `K' ⊇ C`
(`InfSys.ibr`), and `IndepInf` follows from a statement about all branches over `K'`
(`indepInf_of_allBranches`), which a basis normal at infinity satisfies.
-/

open Polynomial HahnSeries IntermediateField Differential

namespace Curves

section Lmap

variable {C L K' : Type*} [Field C] [Field L] [Algebra C L] [Field K'] [Algebra C K']

lemma lmap_infSub' (N : ℕ) (P : C[X]) :
    lmap (algebraMap C K') (infSub (K := C) N P) = infSub (K := K') N P := by
  have h : (lmap (algebraMap C K')).comp (infSub (C := C) (K := C) N) = infSub N := by
    refine Polynomial.ringHom_ext (fun c ↦ ?_) ?_
    · rw [RingHom.comp_apply, infSub, coe_eval₂RingHom, eval₂_C, RingHom.comp_apply,
        Algebra.algebraMap_self, RingHom.id_apply, lmap_C, infSub, coe_eval₂RingHom, eval₂_C,
        RingHom.comp_apply]
    · ext m
      rw [RingHom.comp_apply, infSub, coe_eval₂RingHom, eval₂_X, lmap_coeff, infSub,
        coe_eval₂RingHom, eval₂_X, coeff_single, coeff_single]
      split_ifs <;> simp
  exact congrArg (fun φ : C[X] →+* LaurentSeries K' ↦ φ P) h

namespace CurveData

variable (S : CurveData C L)

lemma infSub_lmap_comp (N : ℕ) :
    infSub (C := C) (K := K') N = (lmap (algebraMap C K')).comp (infSub (K := C) N) :=
  RingHom.ext fun P ↦ (lmap_infSub' N P).symm

lemma lmap_root_inf (N : ℕ) (ρ : LaurentSeries C)
    (hρ : (S.F.map (infSub (K := C) N)).eval ρ = 0) :
    (S.F.map (infSub (K := K') N)).eval (lmap (algebraMap C K') ρ) = 0 := by
  rw [infSub_lmap_comp, ← Polynomial.map_map, eval_map, eval₂_at_apply, hρ, map_zero]

lemma split_lmap_inf (N : ℕ) (r : Fin S.F.natDegree → LaurentSeries C)
    (hs : S.F.map (infSub (C := C) (K := C) N) = ∏ k, (X - Polynomial.C (r k))) :
    S.F.map (infSub (K := K') N) =
      ((List.ofFn fun k ↦ lmap (algebraMap C K') (r k)).map fun s ↦ X - Polynomial.C s).prod := by
  rw [infSub_lmap_comp, ← Polynomial.map_map, hs, Polynomial.map_prod, List.map_ofFn,
    List.prod_ofFn]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  simp

lemma embG_lmap_fnWQ_inf (N : ℕ) (hN : 0 < N) (ρ : LaurentSeries C)
    (hρ : (S.F.map (infSub (K := C) N)).eval ρ = 0) (W : C[X][X]) (D : C[X]) :
    S.embG (infSub N) (infSub_injective N hN) (lmap (algebraMap C K') ρ)
      (S.lmap_root_inf N ρ hρ) (S.fnWQ W D) =
      lmap (algebraMap C K') (S.embG (infSub N) (infSub_injective N hN) ρ hρ (S.fnWQ W D)) := by
  rw [S.embG_fnWQ, S.embG_fnWQ, map_mul, map_inv₀, ← lmap_infSub']
  congr 1
  rw [infSub_lmap_comp, ← Polynomial.map_map, eval_map, eval₂_at_apply]

variable (K') {S}

/-- The `k`-th base-field branch of `τ`, as a branch over `K'`. -/
noncomputable def InfSys.ibr (τ : S.InfSys) (k : Fin S.F.natDegree) : IBr S K' :=
  ⟨τ.N, τ.hN.ne', lmap (algebraMap C K') (τ.r k),
    S.lmap_root_inf τ.N (τ.r k) (S.root_of_split _ τ.r τ.hs k)⟩

lemma InfSys.ibr_emb_fnWQ (τ : S.InfSys) (k : Fin S.F.natDegree) (W : C[X][X]) (D : C[X]) :
    (τ.ibr K' k).emb (S.fnWQ W D) = lmap (algebraMap C K') (τ.ev k (S.fnWQ W D)) :=
  S.embG_lmap_fnWQ_inf τ.N τ.hN (τ.r k) _ W D

end CurveData

lemma lmap_single_one (m : ℤ) :
    lmap (algebraMap C K') (single m (1 : C)) = single m (1 : K') := by
  ext n
  rw [lmap_coeff, coeff_single, coeff_single]
  split_ifs <;> simp

end Lmap

section Indep

variable {C L K' : Type*} [Field C] [Field L] [Algebra C L] [Field K'] [Algebra C K']

namespace CurveData

variable {S : CurveData C L} (K')

/-- **`PoleBd` from all branches.** -/
theorem poleBd_of_allBranches (τ : S.InfSys) (B : Fin S.F.natDegree → C[X][X]) (D : C[X])
    (δ : Fin S.F.natDegree → ℕ)
    (h : ∀ (β : IBr S K') j, LowerBd (β.emb (S.fnWQ (B j) D)) (-((β.N * δ j : ℕ) : ℤ))) :
    PoleBd τ B D δ := fun j k ↦ by
  have := h (τ.ibr K' k) j
  rwa [InfSys.ibr_emb_fnWQ, lowerBd_lmap_iff] at this

variable [CharZero K']

/-- **`IndepInf` from all branches.** If `x Σ cⱼ x^(-δⱼ) wⱼ` has no pole along any branch above
infinity (over `K'`) only for `c = 0`, the leading terms of the `wⱼ` along `τ` are independent. -/
theorem indepInf_of_allBranches (τ : S.InfSys) (B : Fin S.F.natDegree → C[X][X]) (D : C[X])
    (δ : Fin S.F.natDegree → ℕ)
    (h : ∀ c : Fin S.F.natDegree → C, (∀ β : IBr S K', 0 ≤ (β.emb (S.polyF X *
      ∑ j, S.polyF (Polynomial.C (c j)) * (S.polyF X)⁻¹ ^ δ j * S.fnWQ (B j) D)).order) →
      c = 0) :
    IndepInf τ B D δ := by
  intro c hc
  refine h c fun β ↦ ?_
  set v := S.polyF X *
    ∑ j, S.polyF (Polynomial.C (c j)) * (S.polyF X)⁻¹ ^ δ j * S.fnWQ (B j) D
  obtain ⟨N', hN', r', hr'⟩ := β
  obtain ⟨r, hr, hrel⟩ := S.exists_lift_inf τ.N N' τ.hN (Nat.pos_of_ne_zero hN')
    (List.ofFn fun k ↦ lmap (algebraMap C K') (τ.r k)) (S.split_lmap_inf τ.N τ.r τ.hs) r' hr'
  obtain ⟨k, rfl⟩ := List.mem_ofFn.1 hr
  have h1 := congrArg HahnSeries.order (hrel v)
  rw [order_lsub, order_lsub] at h1
  have hemb : ∀ P : C[X], (τ.ibr K' k).emb (S.polyF P) = infSub τ.N P := fun P ↦ by
    rw [IBr.emb, S.embG_polyF]; rfl
  have h2 : 0 ≤ ((τ.ibr K' k).emb v).order := by
    refine nonneg_of_lowerBd ?_
    have hz := (lowerBd_lmap_iff (algebraMap C K') _ _).2 (hc k)
    have := (lowerBd_single (-(τ.N : ℤ)) (1 : K')).mul hz
    rw [neg_add_cancel] at this
    convert this using 1
    rw [map_mul, hemb, infSub, coe_eval₂RingHom, eval₂_X, map_sum, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_mul, map_mul, map_pow, map_inv₀, hemb, hemb, InfSys.ibr_emb_fnWQ, map_mul, map_mul,
      lmap_C, lmap_single_one, infSub, coe_eval₂RingHom, eval₂_C, eval₂_X, single_neg_inv,
      single_pow, one_pow, RingHom.comp_apply]
    rw [mul_assoc, show (δ j • (τ.N : ℤ)) = ((τ.N * δ j : ℕ) : ℤ) by
      push_cast; rw [nsmul_eq_mul]; ring]
  have h3 : (0 : ℤ) ≤ (τ.N : ℤ) * (IBr.emb ⟨N', hN', r', hr'⟩ v).order := by
    rw [IBr.emb, h1]
    exact mul_nonneg (Int.natCast_nonneg _) h2
  exact nonneg_of_mul_nonneg_right (by rwa [mul_comm] at h3) (by exact_mod_cast τ.hN)

end CurveData

end Indep

end Curves
