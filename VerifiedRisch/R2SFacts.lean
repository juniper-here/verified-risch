import VerifiedRisch.R2SNorm
import VerifiedRisch.R2SPolys
import VerifiedRisch.R2SIoS
import VerifiedRisch.R2SThp
import VerifiedRisch.R2SRep
import VerifiedRisch.R2SInter
import VerifiedRisch.R2SLevAll
import VerifiedRisch.R2SEmbD
import VerifiedRisch.R2SRankSpec
import VerifiedRisch.R2SSpan
import VerifiedRisch.R2SD0
import VerifiedRisch.R2RbarRes

/-!
# `RamFacts` of `ramData` (milestone S5)

`ramFacts_core`: `len`, `rank`, `inter` of `RamFacts`, for the data `iotaM`, `derivLevels` of the
`s`-curve, given a derivation `D₀ = SB.diff g` with `m g = w`, `E sᴱ⁻¹ g = W(sᴱ)`,
and `DerivData` for `w₁ = sem w1E`.
-/

open Polynomial Differential

set_option linter.unusedSectionVars false

namespace VerifiedRisch.R2

open GPoly Ech

variable {α K : Type*} [Field K] [Differential K] [CharZero K] {O : COps α} {M : CField α K O}
variable {F : Type*} [Field F] [Algebra K[X] F] [IsFractionRing K[X] F]
  {L : Type*} [CommRing L] [IsReduced L] [IsArtinianRing L] [Differential L] [Algebra K[X] L] [FaithfulSMul K[X] L]
  [Algebra K L] [IsScalarTower K K[X] L] [Algebra F L] [IsScalarTower K[X] F L]
  [Algebra.IsSeparable F L] [FiniteDimensional F L]
  {θ : L} {k : ℕ} {fs : Row α}

local notation "tp" => GPoly.toPoly M

theorem ramFacts_core {E : ℕ} (hE : 0 < E) (S : Setup M θ k fs)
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
    {w1 : α}
    (hDD : letI := SB.diff g hsep
      DerivData (K := K) (B := SB K k E (rsem M fs)) E (M.sem w1))
    {oS : Ord α} {eS : List ℤ}
    (hnbS : normBasis O (k + 1) (fs.map (spread O E)) = some (oS, eS)) :
    RamFacts M (k + 1) E
      (fun i l ↦ M.sem (((resDeriv O (k + 1) fs (ktW O exp η) o e).getD i []).getD l O.zero))
      (iotaM O (k + 1) o e oS eS E)
      (derivLevels O (k + 1) (fs.map (spread O E)) oS eS E (ramM O exp E)
        (dPs O (ramM O exp E) (ramW O exp η E)) (ramThp O exp η E (k + 1) fs)) w1 := by
  have := nzUnit_of_tower (K := K) (L := L) F
  have hsepS := sPoly_separable M hE F S
  obtain ⟨oS', eS', hnbS', hlS, hsS, hdS, hdetS, Ns, hbS, heS⟩ :=
    sNormData M hE fs S.hfs hsepS
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (hnbS.symm.trans hnbS'))
  obtain ⟨o'', es'', hN'', hd, -, ⟨hl, hs⟩, -⟩ := normBasis_spec F S hsp
  obtain ⟨ho1, he1⟩ := Prod.mk.inj (Option.some.inj (hnb.symm.trans hN''))
  subst ho1 he1
  obtain ⟨o', es, hN', N, hb, he, hdN⟩ := resDeriv_sem S hsp hinv (ktW O exp η) hD hw
  obtain ⟨ho2, he2⟩ := Prod.mk.inj (Option.some.inj (hnb.symm.trans hN'))
  subst ho2 he2
  have hspan := span_theta hd N hb
  obtain ⟨ι, hinj, hι, hιθ⟩ := exists_emb (K := K) (F := F) E hE S.hθ N.b hspan
  refine ⟨by simp [iotaM], fun V hV i hi ↦ ?_, ?_⟩
  · exact rank_ram hE S e hl hs hd N hb he eS hlS hsS hdS hdetS Ns hbS heS V hV i hi
  · intro m hm k₀ hk l hlt
    let _ : Differential (SB K k E (rsem M fs)) := SB.diff g hsep
    have hιD : ∀ x : L, (ι x)′ = ι x′ :=
      emb_deriv hE g hsep (tp (ktW O exp η)) hg2 hD S.hθ hspan ι hι hιθ
    have hDD' : DerivData (K := K) (B := SB K k E (rsem M fs)) E (M.sem w1) := hDD
    obtain ⟨hok, hthp⟩ := ramThp_spec (M := M) hE exp η S.hfs S.hθ hD hinv hι hιθ hιD
    have hdP : ∀ c : GPoly α, algebraMap K[X] (SB K k E (rsem M fs)) (tp (dPs O (ramM O exp E)
        (ramW O exp η E) c)) = algebraMap K[X] (SB K k E (rsem M fs)) (tp (ramM O exp E)) *
        (algebraMap K[X] (SB K k E (rsem M fs)) (tp c))′ :=
      fun c ↦ hdP_dPs M (ramM O exp E) (ramW O exp η E) g hsep hg1 c
    have hmne : tp (ramM O exp E) ≠ 0 := by
      rw [tp_ramM]; split_ifs <;> simp [X_ne_zero]
    have S' := sSetup M hE fs S.hfs
    have hC : ∀ (j l : Fin (k + 1)) (a : ℕ), a < E →
        M.sem ((((derivLevels O (k + 1) (fs.map (spread O E)) oS eS E (ramM O exp E)
          (dPs O (ramM O exp E) (ramW O exp η E)) (ramThp O exp η E (k + 1) fs)).getD j []).getD
            l []).getD a O.zero) = lvl Ns (Ns.wt j)′ a l := fun j l a ha ↦
      derivLevelsK_spec (M := M) (O := O) (θ := (SB.Y : SB K k E (rsem M fs))) eS E hlS hsS hdS
        hdetS Ns hbS heS expF expF_algebraMap _ S'.hfs S'.hθ _ hmne _ hdP _ hok hthp j l a ha
    have hio : ∀ (j l : Fin (k + 1)) (a : ℕ), a < E →
        ioS M (iotaM O (k + 1) o e oS eS E) j (a * (k + 1) + l) =
          lvl Ns (ι (N.wt j)) a l := fun j l a ha ↦
      ioS_eq_lvl hE _ hl hs hd N hb he eS hlS hsS hdS hdetS Ns hbS heS hι hιθ j l a ha
    obtain ⟨y, hyo, hy⟩ := deriv_wt_rep (F := F) (tp (ktW O exp η)) hD hw N
      (fun i j ↦ M.sem (((resDeriv O (k + 1) fs (ktW O exp η) o e).getD i []).getD j O.zero))
      hdN ⟨m, hm⟩
    have key := inter_core (Ns := Ns) N hDD' hE hι tE_isUnit hιD ⟨m, hm⟩
      (fun i ↦ M.sem (((resDeriv O (k + 1) fs (ktW O exp η) o e).getD m []).getD i O.zero))
      ⟨y, hyo, hy⟩ ⟨l, hlt⟩ k₀ hk
    have hsum : ∀ i : Fin (k + 1), M.sem (((resDeriv O (k + 1) fs (ktW O exp η) o e).getD m
        []).getD i O.zero) * ioS M (iotaM O (k + 1) o e oS eS E) i (k₀ * (k + 1) + l) =
        M.sem (((resDeriv O (k + 1) fs (ktW O exp η) o e).getD m []).getD i O.zero) *
          lvl Ns (ι (N.wt i)) k₀ ⟨l, hlt⟩ := fun i ↦ by
      rw [hio i ⟨l, hlt⟩ k₀ hk]
    rw [Finset.sum_range (fun i ↦ M.sem (((resDeriv O (k + 1) fs (ktW O exp η) o e).getD m
      []).getD i O.zero) * ioS M (iotaM O (k + 1) o e oS eS E) i (k₀ * (k + 1) + l))]
    simp only [hsum]
    rw [key, lev, ← hio ⟨m, hm⟩ ⟨l, hlt⟩ k₀ hk]
    congr 1
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    have ha' : a < E := by have := Finset.mem_range.1 ha; omega
    rw [Finset.sum_range]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← hio ⟨m, hm⟩ j a ha']
    simp only [cc]
    rw [hC j ⟨l, hlt⟩ (k₀ - a) (by omega)]

end VerifiedRisch.R2
