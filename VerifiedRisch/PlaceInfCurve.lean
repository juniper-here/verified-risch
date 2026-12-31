import VerifiedRisch.PlaceInfCode
import VerifiedRisch.R2SLev0
import VerifiedRisch.R2AnsCode
import VerifiedRisch.R2BoundInfG
import VerifiedRisch.R2NormFinal

/-!
# The residue algebra at infinity of a curve, as `ResCode`

`infRes` reads the residue algebra from the basis `(o, es)` that is normal at infinity (`normBasis`), for elements of `L` that can be written
as `El` and back (`ElCode`). `infRes_model`: it meets `ResModel` for the basis `N.rbarBasis`.
-/

open Polynomial Differential

set_option linter.unusedSectionVars false

namespace VerifiedRisch.R2

open GPoly Ech

variable {α β : Type*}

/-- Codes of `L` as elements of a curve, and back. -/
structure ElCode (α β : Type*) where
  toEl : β → El α
  ofEl : El α → β

/-- The residue algebra at infinity, from the basis `(o, es)`. -/
def infRes (O : COps α) (n : ℕ) (o : Ord α) (es : List ℤ) (T : ElCode α β) : ResCode α β where
  z := T.ofEl ([O.zero, O.one], [[O.one]])
  wt := (List.range n).map fun i ↦ T.ofEl (wTilde O o es i)
  bnd y := (wdegEl O n es (toW O n o (T.toEl y))).toNat
  lev y := levels O n o es 1 (T.toEl y)

variable {K : Type*} [Field K] [Differential K] {O : COps α} (M : CField α K O)
  {L : Type*} [Field L] [Differential L] [Algebra K[X] L] [FaithfulSMul K[X] L] [NzUnit K L] [Algebra K L] [IsScalarTower K K[X] L]
  {F : Type*} [Field F] [Algebra K[X] F] [FaithfulSMul K[X] F] [Algebra F L] [IsScalarTower K[X] F L]
  {Q : COps β} (N : CField β L Q) (θ : L) (k : ℕ)

/-- What `ElCode` means. -/
structure ElModel (T : ElCode α β) : Prop where
  to_ok : ∀ y, ElOk M k (T.toEl y)
  to_sem : ∀ y, esem M θ k (T.toEl y) = N.sem y
  of_sem : ∀ a, ElOk M k a → N.sem (T.ofEl a) = esem M θ k a

variable {M N θ k} {T : ElCode α β} (hT : ElModel M N θ k T) {o : Ord α} {es : List ℤ} (hl : o.2.length = k + 1)
  (hs : ∀ r ∈ o.2, rsem M r ∈ supp (k + 1)) (hd : toPoly M o.1 ≠ 0) (hdet : (matOf M (k + 1) o.2).det ≠ 0) (B : ND K F L (k + 1))
  (hb : ∀ i : Fin (k + 1), B.b i = wv M θ k o i) (he : ∀ i : Fin (k + 1), B.e i = es.getD i 0)

local notation "tp" => GPoly.toPoly M

include hl hs hd hdet hb he in
/-- `wdegEl` bounds the poles over infinity. -/
lemma pow_wdegEl_mul_mem (a : El α) (ha : ElOk M k a) :
    (zO K L : L) ^ (wdegEl O (k + 1) es (toW O (k + 1) o a)).toNat * esem M θ k a ∈ oInf K L := by
  obtain ⟨hh, hx⟩ := toW_spec' M (θ := θ) hl hs hd hdet a ha
  have h := intInf_esem M o es (fun i hi ↦ ?_) _ hh _ hx _ fun i hi hp ↦ (le_wdegEl M (k + 1) es _ hh i hi hp).trans (Int.self_le_toNat _)
  · exact h
  · have h1 := B.wt_mem ⟨i, hi⟩
    rwa [ND.wt, hb, he, map_zpow₀, tE_tower] at h1

include hT hl hs hd hdet hb he in
/-- **The residue algebra of the curve.** -/
theorem infRes_model : ResModel M (infRes O (k + 1) o es T) N B.rbarBasis := by
  refine ⟨?_, by simp [infRes], fun i ↦ ?_, fun y ↦ ?_, fun y h i ↦ ?_⟩
  · have hX : tp [O.zero, O.one] = X := by simp [M.sem_one, M.sem_zero]
    have h1 : rsem M [[O.one]] = fun i ↦ if i = 0 then 1 else 0 := by
      funext i; cases i <;> simp [rsem, ent, M.sem_one]
    have hok : ElOk M k (([O.zero, O.one], [[O.one]]) : El α) := by
      refine ⟨by rw [hX]; exact X_ne_zero, fun i hi ↦ ?_⟩
      rw [h1]; simp; omega
    change N.sem (T.ofEl _) = _
    rw [hT.of_sem _ hok, esem_eq_div, hX, ev, Finset.sum_eq_single 0 (fun i _ hi ↦ by rw [h1]; simp [hi]) (by simp), h1]
    simp only [↓reduceIte, map_one, pow_zero, mul_one, one_div]
    rw [← Ring.inverse_eq_inv']
    exact zMap_X.symm
  · obtain ⟨h1, h2⟩ := esem_wTilde (θ := θ) es hs hd B hb he hl i
    have e : N.sem ((infRes O (k + 1) o es T).wt.getD i Q.zero) = B.wt i := by
      rw [infRes, getD_map_range _ _ _ i.2, hT.of_sem _ h1, h2]
    refine ⟨by rw [e]; exact B.wt_mem i, ?_⟩
    rw [ND.rbarBasis_apply]
    congr 1
    exact Subtype.ext e
  · rw [← hT.to_sem y]
    exact pow_wdegEl_mul_mem hl hs hd hdet B hb he _ (hT.to_ok y)
  · have h' : esem M θ k (T.toEl y) ∈ oInf K L := by rw [hT.to_sem]; exact h
    change M.sem ((levels O (k + 1) o es 1 (T.toEl y)).getD i O.zero) = _
    rw [levels0_spec es 1 one_pos hl hs hd hdet B hb he _ (hT.to_ok y) h' i]
    simp only [hT.to_sem]

end VerifiedRisch.R2
