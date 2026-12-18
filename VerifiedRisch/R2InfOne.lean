import VerifiedRisch.R2ResAlg

/-!
# The unit of `R̄` (W7, part 1)

`resOne_spec`: `resOne` computes the coordinates of `1` in the basis of `R̄`.
-/

open Polynomial Differential

set_option linter.unusedSectionVars false

namespace VerifiedRisch.R2

open GPoly Ech Round2

variable {α K : Type*} [Field K] [Differential K] [CharZero K] {O : COps α} {M : CField α K O}

variable {F : Type*} [Field F] [Algebra K[X] F] [FaithfulSMul K[X] F]
  {L : Type*} [CommRing L] [Algebra K[X] L] [FaithfulSMul K[X] L] [NzUnit K L]
  [Algebra F L] [IsScalarTower K[X] F L] [Algebra K L] [IsScalarTower K K[X] L]
  {θ : L} {k : ℕ} {fs : Row α}

local notation "tp" => GPoly.toPoly M

/-- **`resOne` is the unit of `R̄`** in the coordinates of its basis. -/
theorem resOne_spec {o : Ord α} (es : List ℤ)
    (hl : o.2.length = k + 1) (hs : ∀ r ∈ o.2, rsem M r ∈ supp (k + 1)) (hd : tp o.1 ≠ 0)
    (hdet : (matOf M (k + 1) o.2).det ≠ 0)
    (N : ND K F L (k + 1)) (hb : ∀ i : Fin (k + 1), N.b i = wv M θ k o i)
    (he : ∀ i : Fin (k + 1), N.e i = es.getD i 0) (l : Fin (k + 1)) :
    M.sem ((resOne O (k + 1) o es).getD l O.zero) = N.rbarBasis.repr 1 l := by
  have hwt : ∀ m : Fin (k + 1),
      N.wt m = algebraMap F L (tE K F ^ es.getD m 0) * wv M θ k o m := fun m ↦ by
    rw [ND.wt, hb, he]
  obtain ⟨hok, hesem⟩ := elPoly_spec M θ k (O := O) [O.one]
  obtain ⟨hh, hq⟩ := toW_spec' M (θ := θ) hl hs hd hdet _ hok
  set q := toW O (k + 1) o (elPoly O (k + 1) [O.one]) with hqdef
  have h1 : tp [O.one] = 1 := by simp [GPoly.toPoly, M.sem_one]
  rw [hesem, h1, map_one, one_mul, Finset.sum_range] at hq
  have hh' := alg_ne_zero (L := L) hh
  have hmap : ∀ p, algebraMap F L (algebraMap K[X] F p) = algebraMap K[X] L p := fun p ↦
    (IsScalarTower.algebraMap_apply K[X] F L p).symm
  set aF := algebraMap K[X] F with haF
  set cT : Fin (k + 1) → F := fun m ↦
    aF (rsem M q.2 m) * tE K F ^ (-es.getD m 0) / aF (tp q.1) with hcT
  have haF0 : aF (tp q.1) ≠ 0 :=
    (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective _ _)).2 hh
  have hu : algebraMap F L (aF (tp q.1))⁻¹ * algebraMap K[X] L (tp q.1) = 1 := by
    rw [← hmap, ← map_mul, inv_mul_cancel₀ haF0, map_one]
  have hsum : (((1 : oInf K L)) : L) = ∑ m, algebraMap F L (cT m) * N.wt m := by
    rw [Subalgebra.coe_one]
    have hT : ∀ m : Fin (k + 1), algebraMap F L (tE K F ^ (-es.getD m 0)) *
        algebraMap F L (tE K F ^ es.getD m 0) = 1 := fun m ↦ by
      rw [← map_mul, ← zpow_add₀ tE_ne_zero]; simp
    calc (1 : L) = algebraMap F L (aF (tp q.1))⁻¹ * algebraMap K[X] L (tp q.1) := hu.symm
      _ = algebraMap F L (aF (tp q.1))⁻¹ *
          ∑ m : Fin (k + 1), algebraMap K[X] L (rsem M q.2 m) * wv M θ k o m := by
        rw [hq]
      _ = _ := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        simp only [hcT, hwt, div_eq_mul_inv, map_mul, hmap]
        linear_combination (algebraMap F L (aF (tp q.1))⁻¹ * algebraMap K[X] L (rsem M q.2 m) *
          wv M θ k o m) * (-(hT m))
  obtain ⟨c, hc, hyc⟩ := N.coords (1 : oInf K L).2
  have hcc : c = cT := N.coords_unique (hyc.symm.trans hsum)
  subst hcc
  have hrepr := N.repr_mk hc hsum l
  have h1' : (Ideal.Quotient.mk (Ideal.span {zO K L}) (1 : oInf K L)) = 1 := map_one _
  rw [h1'] at hrepr
  rw [hrepr]
  have hl' : ((resOne O (k + 1) o es).getD l O.zero) =
      valInf O (ent l q.2) q.1 (-es.getD l 0) := by
    simp only [resOne, resOf]
    rw [getD_map_range _ _ _ l.2]
  rw [hl']
  exact sem_valInf_div (E := F) M (ent l q.2) q.1 _ hh (hc l)

section Res

variable {L : Type*} [CommRing L] [IsReduced L] [IsArtinianRing L] [Differential L]
  [Algebra K[X] L] [FaithfulSMul K[X] L] [NzUnit K L] [Algebra K L] [IsScalarTower K K[X] L]
  {θ : L} {k : ℕ} {fs : Row α}
  {F : Type*} [Field F] [Algebra K[X] F] [IsFractionRing K[X] F] [Algebra F L]
  [IsScalarTower K[X] F L] [Algebra.IsSeparable F L] [FiniteDimensional F L]

/-- **The geometric `R̄` with its unit**: `resAlg_spec`, and `resOne` is the coordinates of `1`. -/
theorem resAlg_one_spec (S : Setup M θ k fs)
    (hsp : ⊤ ≤ Submodule.span F (Set.range fun i : Fin (k + 1) ↦ θ ^ (i : ℕ)))
    (hinv : invOk O (k + 1) fs ([O.one], fYRow O (k + 1) fs) = true) (wc : GPoly α)
    (hD : ∀ p : K[X], (algebraMap K[X] L p)′ = algebraMap K[X] L (implicitDeriv (tp wc) p))
    (hw : (tp wc).natDegree ≤ 1) :
    ∃ o es, normBasis O (k + 1) fs = some (o, es) ∧ ∃ N : ND K F L (k + 1),
      IsResAlg M (k + 1) N.rbarBasis (rbarDeriv F (tp wc) hD hw)
        (resTableG O (k + 1) fs o es) (resDeriv O (k + 1) fs wc o es) ∧
      ∀ l : Fin (k + 1), M.sem ((resOne O (k + 1) o es).getD l O.zero) = N.rbarBasis.repr 1 l := by
  obtain ⟨o, es, hN, N, hb, he, hR⟩ := resAlg_spec S hsp hinv wc hD hw
  obtain ⟨o', es', hN', hd, -, ⟨hl, hs⟩, -, hli, -⟩ := normBasis_spec F S hsp
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (hN.symm.trans hN'))
  exact ⟨o, es, hN, N, hR, resOne_spec es hl hs hd (det_ne_zero_of_li M hl hs hd hli) N hb he⟩

end Res

end VerifiedRisch.R2
