import VerifiedRisch.R2SRank
import VerifiedRisch.R2SSpread
import VerifiedRisch.R2SSpan
import VerifiedRisch.R2RamCramer

/-!
# `RamFacts.rank` (milestone S5)

`rank_ram`: the rows of `iotaM` are linearly independent over `K` on the first `n E`
coordinates.
-/

open Polynomial

set_option linter.unusedSectionVars false

namespace VerifiedRisch.R2

open GPoly Ech

variable {α K : Type*} [Field K] [Differential K] {O : COps α} {M : CField α K O}
variable {F : Type*} [Field F] [Algebra K[X] F] [FaithfulSMul K[X] F] [IsFractionRing K[X] F]
  {L : Type*} [CommRing L] [Algebra K[X] L] [FaithfulSMul K[X] L] [NzUnit K L]
  [Algebra F L] [IsScalarTower K[X] F L] [Algebra K L] [IsScalarTower K K[X] L]
  {θ : L} {k : ℕ} {fs : Row α}

local notation "tp" => GPoly.toPoly M

theorem rank_ram {E : ℕ} (hE : 0 < E) (S : Setup M θ k fs) {o : Ord α} (e : List ℤ)
    (hl : o.2.length = k + 1) (hs : ∀ r ∈ o.2, rsem M r ∈ supp (k + 1)) (hd : tp o.1 ≠ 0)
    (N : ND K F L (k + 1)) (hb : ∀ i : Fin (k + 1), N.b i = wv M θ k o i)
    (he : ∀ i : Fin (k + 1), N.e i = e.getD i 0)
    {oS : Ord α} (eS : List ℤ) (hlS : oS.2.length = k + 1)
    (hsS : ∀ r ∈ oS.2, rsem M r ∈ supp (k + 1)) (hdS : tp oS.1 ≠ 0)
    (hdetS : (matOf M (k + 1) oS.2).det ≠ 0)
    (Ns : ND K (RatFunc K) (SB K k E (rsem M fs)) (k + 1))
    (hbS : ∀ i : Fin (k + 1), Ns.b i = wv M (SB.Y : SB K k E (rsem M fs)) k oS i)
    (heS : ∀ i : Fin (k + 1), Ns.e i = eS.getD i 0)
    (V : ℕ → K)
    (hV : ∀ a < (k + 1) * E, ∑ i ∈ Finset.range (k + 1),
      V i * ioS M (iotaM O (k + 1) o e oS eS E) i a = 0) :
    ∀ i < k + 1, V i = 0 := by
  obtain ⟨ι, hinj, hι, hθ⟩ := exists_emb (K := K) (F := F) E hE S.hθ N.b (span_theta hd N hb)
  intro i hi
  have hterm : ∀ (j l : Fin (k + 1)) (k₀ : ℕ), k₀ < E →
      ioS M (iotaM O (k + 1) o e oS eS E) j (k₀ * (k + 1) + l) =
        (expF (Ns.crd (ι (N.wt j)) l)).coeff (k₀ : ℤ) := by
    intro j l k₀ hk
    obtain ⟨hw1, hw2⟩ := esem_wTilde (M := M) (O := O) (θ := θ) e hs hd N hb he hl j
    have hw3 := esem_spreadEl (O := O) M hE hι hθ hw1
    rw [hw2] at hw3
    have := levelsK_spec (M := M) (O := O) (θ := (SB.Y : SB K k E (rsem M fs))) (o := oS) eS E
      hlS hsS hdS hdetS Ns hbS heS expF expF_algebraMap
      (spreadEl O E (wTilde O o e j)) (elOk_spreadEl M hE hw1) l k₀ hk
    rw [hw3] at this
    rw [← this]
    simp only [ioS, iotaM]
    rw [getD_map_range _ _ _ j.2]
  have := rank_core N Ns hE hinj hι (fun j : Fin (k + 1) ↦ V j) (fun l k₀ hk ↦ by
    have h0 := hV (k₀ * (k + 1) + l) (by nlinarith [l.2])
    rw [Finset.sum_range] at h0
    rw [← h0]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [hterm j l k₀ hk]) ⟨i, hi⟩
  exact this

end VerifiedRisch.R2
