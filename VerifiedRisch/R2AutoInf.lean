import VerifiedRisch.R2BoundAuto
import VerifiedRisch.R2BoundInfExp
import VerifiedRisch.R2BoundInfG

/-!
# `rdeAuto`'s bound at infinity, exponential levels

`rdeAuto_intInf_exp`: at an exponential level, a solution `Z` of `Z′ + f Z = Σ cₘ gₘ` has
`t^{-N} Z` integral at infinity for the `N` that `rdeBounds` computes: `intInf_rhs` bounds the
right-hand side by its weighted degree `wg`, and `intInf_exp` the solution, with the value of `f` at
infinity read off `fracF` (`sem_fInf`).
-/

open Polynomial Differential

set_option linter.unusedSectionVars false

namespace VerifiedRisch.R2

open GPoly Ech

section Poly

variable {α K : Type*} [Field K] [Differential K] {O : COps α} (M : CField α K O)

local notation "tp" => GPoly.toPoly M

/-- The value at infinity of `fa / fq` (`fq` monic, no pole there), as `rdeBounds` computes it. -/
lemma sem_fInf (fa fq : GPoly α) (hq : (tp fq).Monic)
    (hle : (tp fa).natDegree ≤ (tp fq).natDegree) :
    M.sem (if degZ O fa = degZ O fq then lcP O fa else O.zero) =
      (tp fa).coeff (tp fq).natDegree / (tp fq).leadingCoeff := by
  rw [hq.leadingCoeff, div_one, degZ_of_ne M fq hq.ne_zero]
  by_cases ha : tp fa = 0
  · rw [degZ_of_eq M fa ha, ha, coeff_zero]
    have : (-1 : ℤ) ≠ ((tp fq).natDegree : ℤ) := by omega
    simp [this, M.sem_zero]
  rw [degZ_of_ne M fa ha]
  rcases hle.lt_or_eq with hlt | heq
  · have : ((tp fa).natDegree : ℤ) ≠ (tp fq).natDegree := by omega
    simp [this, M.sem_zero, coeff_eq_zero_of_natDegree_lt hlt]
  · simp only [heq, ↓reduceIte]
    rw [sem_lcP, ← heq]; rfl

end Poly

variable {α K : Type*} [Field K] [Differential K] [CharZero K] {P : RischOps α}
  (R : RischField K P) {L : Type*} [Field L] [Algebra K[X] L] [Differential L]
  [FaithfulSMul K[X] L] {θ : L} {k : ℕ}

local notation "alg" => algebraMap K[X] L
local notation "tp" => GPoly.toPoly R.M

variable [IsDedekindDomain (integralClosure K[X] (AtInf L))]
  [IsFractionRing (integralClosure K[X] (AtInf L)) (AtInf L)]
  [Module.Finite K[X] (integralClosure K[X] (AtInf L))]

/-- **`rdeAuto`'s bound at infinity at an exponential level.** -/
theorem rdeAuto_intInf_exp (η : α) (o : Ord α) (e : List ℤ) (fr : GPoly α × GPoly α)
    (gs : List (El α)) (hηok : R.ldrOk (R.M.sem η))
    (hD : ∀ p : K[X], (alg p)′ = alg (implicitDeriv (C (R.M.sem η) * X) p))
    (hW : NoNewConst (C (R.M.sem η) * X))
    (hw : ∀ i < k + 1, IntInf K L (tE K L ^ e.getD i 0 * wv R.M θ k o i))
    (hl : o.2.length = k + 1) (hs : ∀ r ∈ o.2, rsem R.M r ∈ supp (k + 1)) (hd : tp o.1 ≠ 0)
    (hdet : (matOf R.M (k + 1) o.2).det ≠ 0) (hgs : ∀ g ∈ gs, ElOk R.M k g) (c : ℕ → K)
    {Z : L} (hZ : Z′ + alg (tp (fracF P.O true fr).1) / alg (tp (fracF P.O true fr).2.1) * Z =
      ∑ m ∈ Finset.range gs.length, alg (C (c m)) * esem R.M θ k (gs.getD m ([], []))) :
    IntInf K L (zMap K L X ^ (rdeBounds (k + 1) P true η o e fr gs).1.toNat * Z) := by
  have hn := normFrac_spec R.M fr
  have hq : (tp (fracF P.O true fr).2.1).Monic := hn.2.1
  set wg := (gs.map (toW P.O (k + 1) o)).foldl (fun m q ↦ max m (wdegEl P.O (k + 1) e q)) 0
    with hwg
  have hwg0 : 0 ≤ wg := (le_foldl_max _ _ 0).1
  set fInf := if degZ P.O (fracF P.O true fr).1 = degZ P.O (fracF P.O true fr).2.1 then
    lcP P.O (fracF P.O true fr).1 else P.O.zero with hfI
  have hN : (rdeBounds (k + 1) P true η o e fr gs).1 =
      max wg (if 0 < (expS P fInf η).getD 0 then ⌈(expS P fInf η).getD 0⌉ + 1 else 0) := rfl
  have hη : ∀ (j : ℤ) (y : K), j ≠ 0 → y ≠ 0 → logDeriv y ≠ j * R.M.sem η :=
    fun j y hj hy hl ↦ (noNewConst_exp_iff _).1 hW j y hj hy hl
  refine intInf_exp (R.M.sem η) hD hη hq.ne_zero
    ((P.logDerivRel (P.O.neg fInf) [η]).map fun r ↦ (r.1, r.2.1, R.M.sem r.2.2))
    (fun hle ↦ ?_) wg.toNat _ ?_ (fun x hx hpos ↦ ?_) hZ
    (intInf_rhs R.M o e hw hl hs hd hdet gs hgs c wg.toNat (Int.self_le_toNat _))
  · have hs := R.logDerivRel_spec (P.O.neg fInf) [η] (by simpa using hηok)
    simp only [List.map_cons, List.map_nil, R.M.sem_neg] at hs
    rwa [← sem_fInf R.M _ _ hq hle]
  · rw [hN]; omega
  · have hE : expS P fInf η = some (x.2.1.headD 0 / (x.1 : ℚ)) := by
      obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.1 hx
      simp [expS, hr]
    rw [hN, hE, Option.getD_some]
    simp only [hpos, ↓reduceIte]
    set s := x.2.1.headD 0 / (x.1 : ℚ)
    have h1 : ((⌈s⌉ + 1 : ℤ) : ℚ) ≤ (((max wg (⌈s⌉ + 1)).toNat : ℕ) : ℚ) := by
      have : ⌈s⌉ + 1 ≤ ((max wg (⌈s⌉ + 1)).toNat : ℤ) :=
        (le_max_right _ _).trans (Int.self_le_toNat _)
      exact_mod_cast this
    have h2 := Int.le_ceil s
    push_cast at h1
    linarith

end VerifiedRisch.R2
