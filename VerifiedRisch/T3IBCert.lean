import VerifiedRisch.T3LeftInv
import RischTragerBronstein.Torsion.IBExist8
import VerifiedRisch.T3NormGen

/-!
# The integral-basis certificate of a given basis (milestone 2, T3a)

`ibCertOf n k Bc Dc δL pts infc` is RTB's `IntBasisCert` for the basis `Bⱼ/D` (as lists) with the
branch certificates `pts` at the special points and `infc` above infinity; the left inverses are
computed by `leftInvL`, not searched.

`ibCertOf_check`: for a basis in RTB's normal shape (`B₀ = D` monic, `δ₀ = 0`, `δⱼ ≥ 1`) that
meets RTB's local conditions along the certified branches, at precisions above RTB's bounds, the
certificate passes `ibCheck` (given its cover check), `normCheck`, and `D` is monic.
-/

open Polynomial

namespace Curves

open CPoly Sup

section Defs

variable {F : Type*} [Field F] [DecidableEq F]

/-- The left inverse at a special point, by `leftInvL`. -/
def lmAt (n : ℕ) (Bc : List (BPoly F)) (Dc : CPoly F) (a : F) (c : BranchCert F) :
    List (List F) :=
  (leftInvL (matRows (matEntry Bc Dc a c) (n * c.N) n) n).getD []

/-- The left inverse above infinity, by `leftInvL`. -/
def lmInf (n k : ℕ) (Bc : List (BPoly F)) (Dc : CPoly F) (δL : List ℕ) (c : BranchCert F) :
    List (List F) :=
  (leftInvL (matRows (matInfS Bc Dc k δL c) (n * c.N) n) n).getD []

/-- **The integral-basis certificate** of `Bⱼ/D` with the given branch certificates. -/
def ibCertOf (n k : ℕ) (Bc : List (BPoly F)) (Dc : CPoly F) (δL : List ℕ)
    (pts : List (F × BranchCert F)) (infc : BranchCert F) : IntBasisCert F :=
  ⟨Bc, Dc, δL, pts.map fun p ↦ (p.1, p.2, lmAt n Bc Dc p.1 p.2), infc,
    lmInf n k Bc Dc δL infc⟩

lemma getD_leftInvL {R n : ℕ} {M : ℕ → ℕ → F} {Lm : List (List F)}
    (h : leftInvCheck Lm M R n = true) :
    leftInvCheck ((leftInvL (matRows M R n) n).getD []) M R n = true := by
  obtain ⟨L, hL⟩ := Option.isSome_iff_exists.1 (leftInvL_complete M R n h)
  rw [hL, Option.getD_some]
  exact leftInvL_sound M R n hL

lemma basisCheckAt_lmAt {n : ℕ} {Bc : List (BPoly F)} {Dc : CPoly F} {a : F}
    {c : BranchCert F} {Lm : List (List F)} (h : basisCheckAt n Bc Dc a c Lm = true) :
    basisCheckAt n Bc Dc a c (lmAt n Bc Dc a c) = true := by
  simp only [basisCheckAt, Bool.and_eq_true] at h ⊢
  exact ⟨h.1, getD_leftInvL h.2⟩

lemma basisCheckInfS_lmInf {n k : ℕ} {Bc : List (BPoly F)} {Dc : CPoly F} {δL : List ℕ}
    {c : BranchCert F} {Lm : List (List F)} (h : basisCheckInfS n k Bc Dc δL c Lm = true) :
    basisCheckInfS n k Bc Dc δL c (lmInf n k Bc Dc δL c) = true := by
  simp only [basisCheckInfS, Bool.and_eq_true] at h ⊢
  exact ⟨h.1, getD_leftInvL h.2⟩

end Defs

section Check

variable {F E : Type*} [Field F] [CharZero F] [DecidableEq F] [Field E] [Algebra F E]

namespace CurveData

variable {S : CurveData F E}

/-- **The certificate of a basis in normal shape passes RTB's checks.** -/
theorem ibCertOf_check (Fc : BPoly F) (hSF : S.F = toB Fc) (k : ℕ)
    (hsh : shapeCheck Fc S.F.natDegree k = true)
    (B : Fin S.F.natDegree → F[X][X]) (D : F[X]) (δ : Fin S.F.natDegree → ℕ)
    (hdeg : ∀ j, (B j).natDegree < S.F.natDegree) (hmonD : D.Monic)
    (hone : B S.idx0 = Polynomial.C D) (hδ0 : δ S.idx0 = 0)
    (hpos : ∀ j, j ≠ S.idx0 → 1 ≤ δ j)
    (hreg : ∀ σ : S.LocSys, RegAt σ B D ∧ IndepAt σ B D)
    (hinfC : ∀ τ : S.InfSys, PoleBd τ B D δ ∧ IndepInf τ B D δ)
    (pts : List (F × BranchCert F)) (hpts : ∀ p ∈ pts, certCheck Fc S.F.natDegree p.1 p.2 = true)
    (hprec : ∀ p ∈ pts, muD (dcOf D) p.1 p.2.N + p.2.N ≤ p.2.prec)
    (infc : BranchCert F)
    (hinf : certCheck (invB Fc k (k * S.F.natDegree)) S.F.natDegree 0 infc = true)
    (hprecI : ∀ j, infc.N * synDelta k (dcOf D) (ofB (B j)) + infc.N ≤ infc.prec)
    (G : CPoly F) (hcov : coverCheck G (pts.map Prod.fst) = true) :
    let I := ibCertOf S.F.natDegree k (bcOf B) (dcOf D) (List.ofFn δ) pts infc
    ibCheck Fc S.F.natDegree k I G = true ∧ normCheck S.F.natDegree I = true ∧
      I.Dc.getLast? = some 1 := by
  intro I
  obtain ⟨hn0, hmon, hdegF, hok, hmon', hn'⟩ := shapeCheck_spec hsh
  have hD : D ≠ 0 := hmonD.ne_zero
  refine ⟨?_, ?_, dcOf_getLast D hmonD⟩
  · simp only [ibCheck, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
      Bool.not_eq_true']
    refine ⟨⟨⟨⟨⟨⟨hsh, ?_⟩, fun j hj ↦ ?_⟩, fun q hq ↦ ?_⟩, ?_⟩, hinf⟩, ?_⟩
    · rw [Bool.eq_false_iff]
      intro h0
      exact hD (by rw [← toPoly_dcOf D]; exact (isZero_iff _).mp h0)
    · show ((bcOf B).getD j []).length ≤ _
      rw [show (bcOf B).getD j [] = ofB (B ⟨j, hj⟩) from bcOf_getD B ⟨j, hj⟩, length_ofB]
      have := hdeg ⟨j, hj⟩
      omega
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hq
      obtain ⟨Lm, hLm⟩ := basisCheckAt_complete Fc hSF hmon hdegF p.1 p.2 (hpts p hp) B D hD
        (hreg _).1 (hreg _).2 (hprec p hp)
      exact ⟨hpts p hp, basisCheckAt_lmAt hLm⟩
    · show coverCheck G ((pts.map fun p ↦ (p.1, p.2, lmAt S.F.natDegree (bcOf B) (dcOf D) p.1
        p.2)).map Prod.fst) = true
      rw [List.map_map]
      exact hcov
    · obtain ⟨Linf, hL⟩ := basisCheckInfS_complete Fc hSF hmon hdegF k hok hmon' hn' infc hinf B D
        hD δ (hinfC _).1 (hinfC _).2 hprecI
      exact basisCheckInfS_lmInf hL
  · simp only [normCheck, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range]
    refine ⟨⟨?_, ?_⟩, fun j hj ↦ ?_⟩
    · show (bcOf B).getD 0 [] = [dcOf D]
      rw [show (bcOf B).getD 0 [] = ofB (B S.idx0) from bcOf_getD B S.idx0, hone, ofB_C]
    · show (List.ofFn δ).getD 0 0 = 0
      rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_ofFn]
      exact hδ0
    · by_cases hj0 : j = 0
      · exact Or.inl hj0
      · right
        show 1 ≤ (List.ofFn δ).getD j 0
        rw [List.getD_eq_getElem _ _ (by simpa using hj), List.getElem_ofFn]
        exact hpos _ fun e ↦ hj0 (congrArg Fin.val e)

end CurveData

end Check

end Curves
