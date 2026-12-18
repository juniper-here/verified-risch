import VerifiedRisch.R2SRankSpec
import VerifiedRisch.R2SLv

/-!
# The coordinates of `iotaM` are the levels (milestone S5)

`ioS_eq_lvl`: entry `(j, k₀ n + l)` of `iotaM` is `lvl (ι w̃ⱼ) k₀ l`.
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

theorem ioS_eq_lvl {E : ℕ} (hE : 0 < E) {o : Ord α} (e : List ℤ)
    (hl : o.2.length = k + 1) (hs : ∀ r ∈ o.2, rsem M r ∈ supp (k + 1)) (hd : tp o.1 ≠ 0)
    (N : ND K F L (k + 1)) (hb : ∀ i : Fin (k + 1), N.b i = wv M θ k o i)
    (he : ∀ i : Fin (k + 1), N.e i = e.getD i 0)
    {oS : Ord α} (eS : List ℤ) (hlS : oS.2.length = k + 1)
    (hsS : ∀ r ∈ oS.2, rsem M r ∈ supp (k + 1)) (hdS : tp oS.1 ≠ 0)
    (hdetS : (matOf M (k + 1) oS.2).det ≠ 0)
    (Ns : ND K (RatFunc K) (SB K k E (rsem M fs)) (k + 1))
    (hbS : ∀ i : Fin (k + 1), Ns.b i = wv M (SB.Y : SB K k E (rsem M fs)) k oS i)
    (heS : ∀ i : Fin (k + 1), Ns.e i = eS.getD i 0)
    {ι : L →+* SB K k E (rsem M fs)}
    (hι : ∀ q : K[X], ι (algebraMap K[X] L q) = algebraMap K[X] (SB K k E (rsem M fs))
      (q.comp (X ^ E)))
    (hθ : ι θ = SB.Y) (j l : Fin (k + 1)) (k₀ : ℕ) (hk : k₀ < E) :
    ioS M (iotaM O (k + 1) o e oS eS E) j (k₀ * (k + 1) + l) =
      lvl Ns (ι (N.wt j)) k₀ l := by
  obtain ⟨hw1, hw2⟩ := esem_wTilde (M := M) (O := O) (θ := θ) e hs hd N hb he hl j
  have hw3 := esem_spreadEl (O := O) M hE hι hθ hw1
  rw [hw2] at hw3
  have := levelsK_spec (M := M) (O := O) (θ := (SB.Y : SB K k E (rsem M fs))) (o := oS) eS E
    hlS hsS hdS hdetS Ns hbS heS expF expF_algebraMap
    (spreadEl O E (wTilde O o e j)) (elOk_spreadEl M hE hw1) l k₀ hk
  rw [hw3] at this
  rw [lvl, ← this]
  simp only [ioS, iotaM]
  rw [getD_map_range _ _ _ j.2]

end VerifiedRisch.R2
