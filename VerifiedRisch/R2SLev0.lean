import VerifiedRisch.R2SLevel0
import VerifiedRisch.R2InfOne
import VerifiedRisch.R2SDerivM

/-!
# The level-`0` coordinates of `levels` (milestone S4b)

`levels0_spec`: for an element `a` with `esem a = x` integral at infinity, the entry `l` of
`levels … a` (level `0`, basis element `l`) is the `l`-th coordinate of the class of `x` in `R̄`.
(`resOne_spec` is the case `a = 1`.) `esem_wTilde`: `wTilde` denotes `w̃ᵢ`.
-/

open Polynomial Differential

set_option linter.unusedSectionVars false

namespace VerifiedRisch.R2

open GPoly Ech

variable {α K : Type*} [Field K] [Differential K] {O : COps α} {M : CField α K O}
variable {F : Type*} [Field F] [Algebra K[X] F] [FaithfulSMul K[X] F]
  {L : Type*} [CommRing L] [Algebra K[X] L] [FaithfulSMul K[X] L] [NzUnit K L]
  [Algebra F L] [IsScalarTower K[X] F L] [Algebra K L] [IsScalarTower K K[X] L]
  {θ : L} {k : ℕ}

local notation "tp" => GPoly.toPoly M

/-- Integrality at infinity bounds the degree of the numerator. -/
lemma pole_of_mem (p q : GPoly α) (a : ℤ) (hq : tp q ≠ 0)
    (hmem : algebraMap K[X] F (tp p) * tE K F ^ a / algebraMap K[X] F (tp q) ∈ infRing K F) :
    tp p = 0 ∨ ((tp p).natDegree : ℤ) + a ≤ (tp q).natDegree := by
  by_cases hp : tp p = 0
  · exact Or.inl hp
  right
  have htE : tE K F ≠ 0 := tE_ne_zero
  have hqE : algebraMap K[X] F (tp q) ≠ 0 :=
    (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective _ _)).2 hq
  set D := (tp q).natDegree with hD
  have hden : algebraMap K[X] F (tp q) * tE K F ^ (-(D : ℤ)) ∈ infRing K F :=
    (poly_mul_mem_infRing_iff (tp q) D).2 (Or.inr le_rfl)
  have hnum : algebraMap K[X] F (tp p) * tE K F ^ (-(((D : ℤ) - a))) =
      algebraMap K[X] F (tp p) * tE K F ^ a / algebraMap K[X] F (tp q) *
        (algebraMap K[X] F (tp q) * tE K F ^ (-(D : ℤ))) := by
    rw [show -((D : ℤ) - a) = a + -(D : ℤ) by ring, zpow_add₀ htE]
    field_simp
  have hnum' : algebraMap K[X] F (tp p) * tE K F ^ (-(((D : ℤ) - a))) ∈ infRing K F := by
    rw [hnum]; exact mul_mem hmem hden
  have hdeg := ((poly_mul_mem_infRing_iff (E := F) (tp p) ((D : ℤ) - a)).1 hnum').resolve_left hp
  omega

/-- **Level `0` of `levels`** is the class in `R̄`. -/
theorem levels0_spec {o : Ord α} (es : List ℤ) (E : ℕ) (hE : 0 < E)
    (hl : o.2.length = k + 1) (hs : ∀ r ∈ o.2, rsem M r ∈ supp (k + 1)) (hd : tp o.1 ≠ 0)
    (hdet : (matOf M (k + 1) o.2).det ≠ 0)
    (N : ND K F L (k + 1)) (hb : ∀ i : Fin (k + 1), N.b i = wv M θ k o i)
    (he : ∀ i : Fin (k + 1), N.e i = es.getD i 0) (a : El α) (ha : ElOk M k a)
    (hx : esem M θ k a ∈ oInf K L) (l : Fin (k + 1)) :
    M.sem ((levels O (k + 1) o es E a).getD l O.zero) =
      N.rbarBasis.repr (Ideal.Quotient.mk (Ideal.span {zO K L}) ⟨esem M θ k a, hx⟩) l := by
  have hwt : ∀ m : Fin (k + 1),
      N.wt m = algebraMap F L (tE K F ^ es.getD m 0) * wv M θ k o m := fun m ↦ by
    rw [ND.wt, hb, he]
  obtain ⟨hh, hq⟩ := toW_spec' M (θ := θ) hl hs hd hdet a ha
  set q := toW O (k + 1) o a with hqdef
  rw [Finset.sum_range] at hq
  have hmap : ∀ p, algebraMap F L (algebraMap K[X] F p) = algebraMap K[X] L p := fun p ↦
    (IsScalarTower.algebraMap_apply K[X] F L p).symm
  set aF := algebraMap K[X] F with haF
  set cT : Fin (k + 1) → F := fun m ↦
    aF (rsem M q.2 m) * tE K F ^ (-es.getD m 0) / aF (tp q.1) with hcT
  have haF0 : aF (tp q.1) ≠ 0 :=
    (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective _ _)).2 hh
  have hu : algebraMap F L (aF (tp q.1))⁻¹ * algebraMap K[X] L (tp q.1) = 1 := by
    rw [← hmap, ← map_mul, inv_mul_cancel₀ haF0, map_one]
  have hsum : esem M θ k a = ∑ m, algebraMap F L (cT m) * N.wt m := by
    have hT : ∀ m : Fin (k + 1), algebraMap F L (tE K F ^ (-es.getD m 0)) *
        algebraMap F L (tE K F ^ es.getD m 0) = 1 := fun m ↦ by
      rw [← map_mul, ← zpow_add₀ tE_ne_zero]; simp
    calc esem M θ k a = algebraMap F L (aF (tp q.1))⁻¹ *
          (esem M θ k a * algebraMap K[X] L (tp q.1)) := by
          linear_combination (-(esem M θ k a)) * hu
      _ = algebraMap F L (aF (tp q.1))⁻¹ *
          ∑ m : Fin (k + 1), algebraMap K[X] L (rsem M q.2 m) * wv M θ k o m := by
        rw [hq]
      _ = _ := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        simp only [hcT, hwt, div_eq_mul_inv, map_mul, hmap]
        linear_combination (algebraMap F L (aF (tp q.1))⁻¹ * algebraMap K[X] L (rsem M q.2 m) *
          wv M θ k o m) * (-(hT m))
  obtain ⟨c, hc, hyc⟩ := N.coords hx
  have hcc : c = cT := N.coords_unique (hyc.symm.trans hsum)
  subst hcc
  have hrepr := N.repr_mk (y := ⟨esem M θ k a, hx⟩) hc hsum l
  rw [hrepr]
  have hmem : aF (tp (ent l q.2)) * tE K F ^ (-es.getD l 0) / aF (tp q.1) ∈ infRing K F := hc l
  have hl' : (levels O (k + 1) o es E a).getD l O.zero =
      (expandInf O q.1 (ent l q.2) (-es.getD l 0) E).getD 0 O.zero := by
    simp only [levels]
    rw [getD_map_range _ _ _ (by have := l.2; nlinarith), Nat.mod_eq_of_lt l.2,
      Nat.div_eq_of_lt l.2, getD_map_range _ _ _ l.2]
  rw [hl', sem_expandInf_zero M q.1 (ent l q.2) _ E hE hh
    (pole_of_mem (F := F) (ent l q.2) q.1 _ hh hmem)]
  exact sem_valInf_div (E := F) M (ent l q.2) q.1 _ hh hmem

end VerifiedRisch.R2
