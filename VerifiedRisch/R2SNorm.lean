import VerifiedRisch.R2SRes
import VerifiedRisch.R2SD0Inst

/-!
# The normal basis of the `s`-curve (milestone S5)

`sNormData`: `normBasis` of the spread equation returns `(oS, eS)`, with the facts and the `ND`
structure that the level computations use.
-/

open Polynomial Differential

set_option linter.unusedSectionVars false

namespace VerifiedRisch.R2

open GPoly Ech

variable {α K : Type*} [Field K] [Differential K] [CharZero K] {O : COps α} (M : CField α K O)

local notation "tp" => GPoly.toPoly M

theorem sNormData {k E : ℕ} (hE : 0 < E) (fs : Row α) (S : rsem M fs ∈ supp (k + 1))
    (hsep : (sPoly K k E (rsem M fs)).Separable) :
    haveI : IsReduced (SB K k E (rsem M fs)) := SB.isReduced_of_squarefree _ hsep.squarefree
    ∃ oS eS, normBasis O (k + 1) (fs.map (spread O E)) = some (oS, eS) ∧ oS.2.length = k + 1 ∧
      (∀ r ∈ oS.2, rsem M r ∈ supp (k + 1)) ∧ tp oS.1 ≠ 0 ∧
      (matOf M (k + 1) oS.2).det ≠ 0 ∧
      ∃ Ns : ND K (RatFunc K) (SB K k E (rsem M fs)) (k + 1),
        (∀ i : Fin (k + 1), Ns.b i = wv M (SB.Y : SB K k E (rsem M fs)) k oS i) ∧
        ∀ i : Fin (k + 1), Ns.e i = eS.getD i 0 := by
  have : IsReduced (SB K k E (rsem M fs)) := SB.isReduced_of_squarefree _ hsep.squarefree
  let _ := SB.diff (0 : RatFunc K) hsep
  have S' := sSetup M hE fs S
  obtain ⟨o, es, hN, hd, hlen, ⟨hl, hs⟩, hint, hli, hnorm⟩ :=
    normBasis_spec (RatFunc K) S' SB.powBasis_span
  obtain ⟨N, hb, he⟩ := exists_ND (F := RatFunc K) SB.powBasis_span hli hnorm
  exact ⟨o, es, hN, hl, hs, hd, det_ne_zero_of_li M hl hs hd hli, N, hb, he⟩

end VerifiedRisch.R2
