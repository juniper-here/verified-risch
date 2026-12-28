import VerifiedRisch.TragerLemmas
import VerifiedRisch.FactorSqfree

/-!
# Factors over `K[y]/(F)`: the field-theoretic core

Trager's argument over a finite extension `L` of `K` (characteristic zero), phrased on polynomials:
if `Qs ∈ L[X]` is squarefree with separable conjugate product, then for an irreducible `g ∈ K[X]` every
common divisor of `Qs` and `g` over `L` is irreducible or a unit (`irr_or_unit_of_dvd`).
-/

open Polynomial

namespace VerifiedRisch

section Shift

variable {L : Type*} [Field L]

/-- Shifting the variable preserves irreducibility. -/
lemma irreducible_comp_X_add_C {e : L[X]} (he : Irreducible e) (c : L) :
    Irreducible (e.comp (X + C c)) := by
  let f : L[X] ≃ₐ[L] L[X] := Polynomial.algEquivOfCompEqX (X + C c) (X - C c) (by simp) (by simp)
  have : e.comp (X + C c) = f e := by
    simp [f, Polynomial.algEquivOfCompEqX, comp_eq_aeval]
  rw [this]
  exact (MulEquiv.irreducible_iff (f.toRingEquiv.toMulEquiv)).2 he

end Shift

variable {K L E : Type*} [Field K] [CharZero K] [Field L] [Algebra K L] [FiniteDimensional K L]
  [Field E] [IsAlgClosed E] [Algebra K E] [Fintype (L →ₐ[K] E)]

/-- Common divisors of a squarefree `Qs` (with separable conjugate product) and an irreducible `g ∈ K[X]`
are irreducible or units. -/
lemma irr_or_unit_of_dvd (Qs : L[X]) (hQs : Squarefree Qs) (hsep : (conjProd K E Qs).Separable)
    {g : K[X]} (hg : Irreducible g) {d : L[X]} (h1 : d ∣ Qs) (h2 : d ∣ g.map (algebraMap K L)) :
    Irreducible d ∨ IsUnit d := by
  by_cases hd : IsUnit d
  · exact Or.inr hd
  left
  have hd0 : d ≠ 0 := fun h ↦ hQs.ne_zero (zero_dvd_iff.1 (h ▸ h1))
  obtain ⟨u, hu, v, rfl⟩ := WfDvdMonoid.exists_irreducible_factor hd hd0
  have hcop : IsCoprime u v := by
    have := (squarefree_mul_iff.1 (hQs.squarefree_of_dvd h1)).1
    exact isRelPrime_iff_isCoprime.1 this
  have hv0 : v ≠ 0 := fun h ↦ hd0 (by simp [h])
  by_cases hv : IsUnit v
  · exact (irreducible_mul_isUnit hv).2 hu
  exfalso
  have hvpos : 0 < v.natDegree := by
    rw [Nat.pos_iff_ne_zero]
    intro h
    exact hv (Polynomial.isUnit_iff_degree_eq_zero.2 (by rw [degree_eq_natDegree hv0, h]; rfl))
  exact not_coprime_pair (E := E) Qs hsep hg hcop hu.natDegree_pos hvpos h1 h2


omit [CharZero K] [FiniteDimensional K L] in
/-- A conjugate of `Qs` divides the norm polynomial over `E`. -/
lemma map_dvd_conjProd (Qs : L[X]) (φ : L →ₐ[K] E) :
    Qs.map (φ : L →+* E) ∣ conjProd K E Qs :=
  Finset.dvd_prod_of_mem (fun ψ : L →ₐ[K] E ↦ Qs.map (ψ : L →+* E)) (Finset.mem_univ φ)

omit [CharZero K] [FiniteDimensional K L] in
/-- `Qs` divides the norm polynomial over `L`. -/
lemma dvd_map_of_conjProd (Qs : L[X]) (N : K[X])
    (hN : N.map (algebraMap K E) = conjProd K E Qs) (φ : L →ₐ[K] E) :
    Qs ∣ N.map (algebraMap K L) := by
  have h := map_dvd_conjProd (E := E) Qs φ
  rw [← hN, ← φ.comp_algebraMap, ← Polynomial.map_map] at h
  exact (Polynomial.map_dvd_map' (φ : L →+* E)).1 h

/-- The monic associate. -/
noncomputable def monicOf (e : L[X]) : L[X] := C e.leadingCoeff⁻¹ * e

lemma monicOf_monic {e : L[X]} (he : e ≠ 0) : (monicOf e).Monic := by
  simp [monicOf, Monic, leadingCoeff_mul, he]

lemma monicOf_eq_self {q : L[X]} (hq : q.Monic) : monicOf q = q := by
  simp [monicOf, hq.leadingCoeff]

lemma monicOf_of_associated {a b : L[X]} (hab : Associated a b) : monicOf a = monicOf b := by
  obtain ⟨u, rfl⟩ := hab
  obtain ⟨c, hc, hu⟩ := Polynomial.isUnit_iff.1 u.isUnit
  by_cases ha : a = 0
  · simp [ha, monicOf]
  have hc0 : c ≠ 0 := fun h ↦ by simp [← hu, h] at hc
  rw [monicOf, monicOf, ← hu, leadingCoeff_mul, leadingCoeff_C, mul_inv, C_mul]
  have h1 : C c⁻¹ * C c = 1 := by rw [← C_mul, inv_mul_cancel₀ hc0, C_1]
  linear_combination (-(C a.leadingCoeff⁻¹ * a)) * h1

omit [CharZero K] [IsAlgClosed E] [Fintype (L →ₐ[K] E)] in
/-- A prime factor over `L` of a divisor of `N` lies under an irreducible factor of `N` over `K`. -/
lemma exists_irreducible_under (qs : L[X]) (hqs : Irreducible qs) (N : K[X])
    (hdiv : qs ∣ N.map (algebraMap K L)) :
    ∃ g : K[X], g.Monic ∧ Irreducible g ∧ g ∣ N ∧ qs ∣ g.map (algebraMap K L) := by
  haveI : Fact (Irreducible qs) := ⟨hqs⟩
  let r : AdjoinRoot qs := AdjoinRoot.root qs
  haveI : Module.Finite L (AdjoinRoot qs) := (AdjoinRoot.powerBasis hqs.ne_zero).finite
  haveI : Module.Finite K (AdjoinRoot qs) := Module.Finite.trans L (AdjoinRoot qs)
  have hint : IsIntegral K r := Algebra.IsIntegral.isIntegral r
  have hN : aeval r N = 0 := by
    rw [← aeval_map_algebraMap L r N, AdjoinRoot.aeval_eq]
    exact (AdjoinRoot.mk_eq_zero).2 hdiv
  refine ⟨minpoly K r, minpoly.monic hint, minpoly.irreducible hint, minpoly.dvd K r hN, ?_⟩
  have := minpoly.aeval K r
  rw [← aeval_map_algebraMap L r, AdjoinRoot.aeval_eq] at this
  exact (AdjoinRoot.mk_eq_zero).1 this

omit [CharZero K] [Fintype (L →ₐ[K] E)] in
lemma exists_embedding : Nonempty (L →ₐ[K] E) := ⟨IsAlgClosed.lift⟩

/-- `Qs` is squarefree. -/
lemma squarefree_of_sep (Qs : L[X]) (hsep : (conjProd K E Qs).Separable) : Squarefree Qs := by
  obtain ⟨φ⟩ := exists_embedding (K := K) (L := L) (E := E)
  have h1 : (Qs.map (φ : L →+* E)).Separable := hsep.of_dvd (map_dvd_conjProd Qs φ)
  exact ((Polynomial.separable_map (φ : L →+* E)).1 h1).squarefree

lemma comp_sub_add (Q : L[X]) (c : L) : (Q.comp (X - C c)).comp (X + C c) = Q := by
  rw [comp_assoc]; simp

lemma dvd_comp_shift {a b : L[X]} (h : a ∣ b) (t : L[X]) : a.comp t ∣ b.comp t := by
  obtain ⟨r, rfl⟩ := h
  exact ⟨r.comp t, mul_comp _ _ _⟩

/-- **Soundness.** -/
theorem trager_sound (Q p : L[X]) (c : L) (hsep : (conjProd K E (Q.comp (X - C c))).Separable)
    (hQp : Q ∣ p) {g : K[X]} (hg : Irreducible g) {d : L[X]} (h1 : d ∣ Q.comp (X - C c))
    (h2 : d ∣ g.map (algebraMap K L)) (hpos : 0 < d.natDegree) :
    (monicOf (d.comp (X + C c))).Monic ∧ Irreducible (monicOf (d.comp (X + C c))) ∧
      monicOf (d.comp (X + C c)) ∣ p := by
  have hirr : Irreducible d := by
    rcases irr_or_unit_of_dvd (E := E) _ (squarefree_of_sep _ hsep) hsep hg h1 h2 with h | h
    · exact h
    · exact absurd (natDegree_eq_zero_of_isUnit h) hpos.ne'
  have he : Irreducible (d.comp (X + C c)) := irreducible_comp_X_add_C hirr c
  have hass : Associated (monicOf (d.comp (X + C c))) (d.comp (X + C c)) := by
    refine associated_unit_mul_left _ _ ?_
    exact isUnit_C.2 (inv_ne_zero (leadingCoeff_ne_zero.2 he.ne_zero)).isUnit
  refine ⟨monicOf_monic he.ne_zero, hass.irreducible_iff.2 he, ?_⟩
  refine hass.dvd.trans ?_
  have := dvd_comp_shift h1 (X + C c)
  rw [comp_sub_add] at this
  exact this.trans hQp

/-- **Completeness.** -/
theorem trager_complete (Q p : L[X]) (c : L) (N : K[X])
    (hN : N.map (algebraMap K E) = conjProd K E (Q.comp (X - C c)))
    (hsep : (conjProd K E (Q.comp (X - C c))).Separable)
    {q : L[X]} (hq : q.Monic) (hqi : Irreducible q) (hqQ : q ∣ Q)
    (D : K[X] → L[X])
    (hD1 : ∀ g, D g ∣ Q.comp (X - C c)) (hD2 : ∀ g, D g ∣ g.map (algebraMap K L))
    (hD3 : ∀ g r, r ∣ Q.comp (X - C c) → r ∣ g.map (algebraMap K L) → r ∣ D g) :
    ∃ g : K[X], g.Monic ∧ Irreducible g ∧ g ∣ N ∧ 0 < (D g).natDegree ∧
      monicOf ((D g).comp (X + C c)) = q := by
  obtain ⟨φ⟩ := exists_embedding (K := K) (L := L) (E := E)
  have hqs : Irreducible (q.comp (X - C c)) := by
    have := irreducible_comp_X_add_C hqi (-c)
    simpa [sub_eq_add_neg] using this
  have hqsQ : q.comp (X - C c) ∣ Q.comp (X - C c) := dvd_comp_shift hqQ _
  obtain ⟨g, hgm, hgi, hgN, hqg⟩ := exists_irreducible_under (K := K) (q.comp (X - C c)) hqs N
    (hqsQ.trans (dvd_map_of_conjProd _ N hN φ))
  have hqD : q.comp (X - C c) ∣ D g := hD3 g _ hqsQ hqg
  have hDirr : Irreducible (D g) := by
    rcases irr_or_unit_of_dvd (E := E) _ (squarefree_of_sep _ hsep) hsep hgi (hD1 g) (hD2 g) with h | h
    · exact h
    · exact absurd (isUnit_of_dvd_unit hqD h) hqs.not_isUnit
  refine ⟨g, hgm, hgi, hgN, hDirr.natDegree_pos, ?_⟩
  obtain ⟨w, hw⟩ := hqD
  have hwu : IsUnit w := (hDirr.isUnit_or_isUnit hw).resolve_left hqs.not_isUnit
  obtain ⟨a, ha, hwa⟩ := Polynomial.isUnit_iff.1 hwu
  have : (D g).comp (X + C c) = C a * q := by
    rw [hw, mul_comp, comp_sub_add, ← hwa]
    simp [mul_comm]
  rw [this, monicOf_of_associated (associated_unit_mul_left q (C a) (isUnit_C.2 ha)), monicOf_eq_self hq]

end VerifiedRisch
