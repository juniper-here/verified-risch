import VerifiedRisch.R2SResA
import VerifiedRisch.R2SNorm
import VerifiedRisch.R2InfOne

/-!
# `R̄ₛ` for `D₁` with its normal basis (milestone S4b)

`sRes1`: like `sResAlg`, but the normal basis `N` is the one of `normBasis`, and the matrix entries
are the level-`0` coordinates of `(w̃ᵢ)′`.
-/

open Polynomial Differential

set_option linter.unusedSectionVars false

namespace VerifiedRisch.R2

open GPoly Ech

universe u

variable {α : Type*} {K : Type u} [Field K] [Differential K] [CharZero K] {O : COps α}
  (M : CField α K O)

local notation "tp" => GPoly.toPoly M

theorem sRes1 {k E : ℕ} (hE : 0 < E) (fs : Row α) (hfs : rsem M fs ∈ supp (k + 1))
    (hsep : (sPoly K k E (rsem M fs)).Separable) (wc : GPoly α)
    (hw : (tp wc).natDegree ≤ 1) {oS : Ord α} {eS : List ℤ}
    (hnbS : normBasis O (k + 1) (fs.map (spread O E)) = some (oS, eS)) :
    letI := SB.diff (algebraMap K[X] (RatFunc K) (tp wc)) hsep
    haveI : IsReduced (SB K k E (rsem M fs)) := SB.isReduced_of_squarefree _ hsep.squarefree
    ∃ N : ND K (RatFunc K) (SB K k E (rsem M fs)) (k + 1),
      (∀ i : Fin (k + 1), N.b i = wv M (SB.Y : SB K k E (rsem M fs)) k oS i) ∧
      (∀ i : Fin (k + 1), N.e i = eS.getD i 0) ∧
      ∀ R : List (List α), (∀ i j : Fin (k + 1), M.sem ((R.getD i []).getD j O.zero) =
          (expF (N.crd ((SB.diff (algebraMap K[X] (RatFunc K) (tp wc)) hsep).deriv (N.wt i))
            j)).coeff 0) →
        ∃ (A : Type u) (_ : CommRing A) (_ : Algebra K A) (b : Module.Basis (Fin (k + 1)) K A)
          (δ : A → A), IsResAlg M (k + 1) b δ (resTableG O (k + 1) (fs.map (spread O E)) oS eS) R ∧
          ∀ l : Fin (k + 1), M.sem ((resOne O (k + 1) oS eS).getD l O.zero) = b.repr 1 l := by
  let _ := SB.diff (algebraMap K[X] (RatFunc K) (tp wc)) hsep
  have : IsReduced (SB K k E (rsem M fs)) := SB.isReduced_of_squarefree _ hsep.squarefree
  have S' := sSetup M hE fs hfs
  obtain ⟨o, es, hN, N, hb, he, hR⟩ := resAlg_spec S' SB.powBasis_span (sInvOk M hE fs hfs hsep)
    wc (SB.diff_hD _ hsep) hw
  obtain ⟨ho, hes⟩ := Prod.mk.inj (Option.some.inj (hnbS.symm.trans hN))
  subst ho hes
  obtain ⟨o', es', hN', hd, -, ⟨hl, hs⟩, -, hli, -⟩ := normBasis_spec (RatFunc K) S'
    SB.powBasis_span
  obtain ⟨ho, hes⟩ := Prod.mk.inj (Option.some.inj (hnbS.symm.trans hN'))
  subst ho hes
  refine ⟨N, hb, he, fun R hRm ↦ ⟨RBar K (SB K k E (rsem M fs)), inferInstance, inferInstance,
    N.rbarBasis, rbarDeriv (RatFunc K) (tp wc) (SB.diff_hD _ hsep) hw,
    ⟨hR.table, hR.add, hR.leibniz, hR.smul, fun i j ↦ ?_⟩,
    resOne_spec eS hl hs hd (det_ne_zero_of_li M hl hs hd hli) N hb he⟩⟩
  rw [hRm i j]
  rw [ND.rbarBasis_apply, rbarDeriv_mk, repr_mk_crd]
  rfl

end VerifiedRisch.R2
