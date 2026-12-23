import VerifiedRisch.R2SFacts
import VerifiedRisch.R2SResB

/-!
# `R̄ₛ` with the level-`0` matrix of `D₀` (milestone S4b)

`ramResAlg_core`: the abstract residue algebra of `ramData`: `R̄ₛ` with the matrix `levelZero C`
of the true `D₀` (whose level `0` agrees with that of `D₁` since `D₀ − D₁ ∈ ε O_∞`).
-/

open Polynomial Differential

set_option linter.unusedSectionVars false

namespace VerifiedRisch.R2

open GPoly Ech

universe u v

variable {α : Type*} {K : Type u} [Field K] [Differential K] [CharZero K] {O : COps α}
  {M : CField α K O}
variable {F : Type*} [Field F] [Algebra K[X] F] [IsFractionRing K[X] F]
  {L : Type v} [CommRing L] [IsReduced L] [IsArtinianRing L] [Differential L] [Algebra K[X] L] [FaithfulSMul K[X] L]
  [Algebra K L] [IsScalarTower K K[X] L] [Algebra F L] [IsScalarTower K[X] F L]
  [Algebra.IsSeparable F L] [FiniteDimensional F L]
  {θ : L} {k : ℕ} {fs : Row α}

local notation "tp" => GPoly.toPoly M

variable (O) in
/-- The level-`0` matrix of the level table (as `levelZero` of `R2InfXSpec`). -/
def lz0 (n : ℕ) (C : List (List (List α))) : List (List α) :=
  (List.range n).map fun j ↦ (List.range n).map fun l ↦ ((C.getD j []).getD l []).getD 0 O.zero

theorem ramResAlg_core {E : ℕ} (hE : 0 < E) (S : Setup M θ k fs)
    (hsp : ⊤ ≤ Submodule.span F (Set.range fun i : Fin (k + 1) ↦ θ ^ (i : ℕ)))
    (hinv : invOk O (k + 1) fs ([O.one], fYRow O (k + 1) fs) = true)
    {o : Ord α} {e : List ℤ} (hnb : normBasis O (k + 1) fs = some (o, e)) (exp : Bool) (η : α)
    (hD : ∀ p : K[X], (algebraMap K[X] L p)′ =
      algebraMap K[X] L (implicitDeriv (tp (ktW O exp η)) p))
    (hw : (tp (ktW O exp η)).natDegree ≤ 1)
    (g : RatFunc K) (hsep : (sPoly K k E (rsem M fs)).Separable)
    (hg1 : algebraMap K[X] (RatFunc K) (tp (ramM O exp E)) * g =
      algebraMap K[X] (RatFunc K) (tp (ramW O exp η E)))
    (hg2 : algebraMap K[X] (RatFunc K) (C (E : K) * X ^ (E - 1)) * g =
      algebraMap K[X] (RatFunc K) ((tp (ktW O exp η)).comp (X ^ E)))
    (hw' : (tp (ramW O exp η E)).natDegree ≤ 1)
    (hcmp : IntInf K (SB K k E (rsem M fs)) (algebraMap (RatFunc K) (SB K k E (rsem M fs))
      (g - algebraMap K[X] (RatFunc K) (tp (ramW O exp η E)))))
    {oS : Ord α} {eS : List ℤ}
    (hnbS : normBasis O (k + 1) (fs.map (spread O E)) = some (oS, eS)) :
    ∃ (A : Type u) (_ : CommRing A) (_ : Algebra K A) (b : Module.Basis (Fin (k + 1)) K A)
      (δ : A → A), IsResAlg M (k + 1) b δ (resTableG O (k + 1) (fs.map (spread O E)) oS eS)
        (lz0 O (k + 1) (derivLevels O (k + 1) (fs.map (spread O E)) oS eS E
          (ramM O exp E) (dPs O (ramM O exp E) (ramW O exp η E))
          (ramThp O exp η E (k + 1) fs))) ∧
      ∀ l : Fin (k + 1), M.sem ((resOne O (k + 1) oS eS).getD l O.zero) = b.repr 1 l := by
  have := nzUnit_of_tower (K := K) (L := L) F
  obtain ⟨oS', eS', hnbS', hlS, hsS, hdS, hdetS, -⟩ := sNormData M hE fs S.hfs hsep
  obtain ⟨ho, hes⟩ := Prod.mk.inj (Option.some.inj (hnbS.symm.trans hnbS'))
  subst ho hes
  obtain ⟨o'', es'', hN'', hd, -, ⟨hl, hs⟩, -⟩ := normBasis_spec F S hsp
  obtain ⟨ho1, he1⟩ := Prod.mk.inj (Option.some.inj (hnb.symm.trans hN''))
  subst ho1 he1
  obtain ⟨o', es, hN', N, hb, he, -⟩ := resDeriv_sem S hsp hinv (ktW O exp η) hD hw
  obtain ⟨ho2, he2⟩ := Prod.mk.inj (Option.some.inj (hnb.symm.trans hN'))
  subst ho2 he2
  have hspan := span_theta hd N hb
  obtain ⟨ι, hinj, hι, hιθ⟩ := exists_emb (K := K) (F := F) E hE S.hθ N.b hspan
  obtain ⟨Ns, hbS, heS, hres⟩ := sRes1 M hE fs S.hfs hsep (ramW O exp η E) hw' hnbS
  refine hres _ (fun i j ↦ ?_)
  let _ : Differential (SB K k E (rsem M fs)) := SB.diff g hsep
  have hιD : ∀ x : L, (ι x)′ = ι x′ :=
    emb_deriv hE g hsep (tp (ktW O exp η)) hg2 hD S.hθ hspan ι hι hιθ
  obtain ⟨hok, hthp⟩ := ramThp_spec (M := M) hE exp η S.hfs S.hθ hD hinv hι hιθ hιD
  have hdP : ∀ c : GPoly α, algebraMap K[X] (SB K k E (rsem M fs)) (tp (dPs O (ramM O exp E)
      (ramW O exp η E) c)) = algebraMap K[X] (SB K k E (rsem M fs)) (tp (ramM O exp E)) *
      (algebraMap K[X] (SB K k E (rsem M fs)) (tp c))′ :=
    fun c ↦ hdP_dPs M (ramM O exp E) (ramW O exp η E) g hsep hg1 c
  have hmne : tp (ramM O exp E) ≠ 0 := by
    rw [tp_ramM]; split_ifs <;> simp [X_ne_zero]
  have S' := sSetup M hE fs S.hfs
  have hC := derivLevelsK_spec (M := M) (O := O) (θ := (SB.Y : SB K k E (rsem M fs))) eS E hlS hsS
    hdS hdetS Ns hbS heS expF expF_algebraMap _ S'.hfs S'.hθ _ hmne _ hdP _ hok hthp i j 0 hE
  simp only [lz0]
  rw [getD_map_range _ _ _ i.2, getD_map_range _ _ _ j.2, hC]
  simpa using lvl0_cmp Ns g _ hsep hcmp (Ns.wt_mem i) j

end VerifiedRisch.R2
