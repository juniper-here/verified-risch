import VerifiedRisch.R2AutoInf
import VerifiedRisch.R2BoundCoord
import VerifiedRisch.R2AnsExists

/-!
# `rdeAuto` is complete at exponential levels

`rdeAuto_complete_exp`: at an exponential level `t′ = η t`, every solution `Z` of
`Z′ + f Z = Σ cₘ gₘ` (constant `cₘ`) is found by `rdeAuto`: `Q Z` has coordinates `yᵢ` in the
integral basis that are `rdeAuto`'s answer polynomials at some constants `π` extending `c`, which
satisfy its linear system. The bounds are proved, not assumed: `rdeAuto_QZ_integral` at the finite
places and `rdeAuto_intInf_exp` at infinity give the coordinates' degrees, and `rdeT_complete`
does the rest.
-/

open Polynomial Differential IsDedekindDomain

set_option linter.unusedSectionVars false

namespace VerifiedRisch.R2

open GPoly Ech

section Poly

variable {α K : Type*} [Field K] [Differential K] {O : COps α} (M : CField α K O)

local notation "tp" => GPoly.toPoly M
local notation "φ" => algebraMap K[X] (RatFunc K)

/-- `normFrac` keeps the fraction, in any field over `K[X]`. -/
lemma normFrac_div {L : Type*} [Field L] [Algebra K[X] L] [FaithfulSMul K[X] L]
    (fr : GPoly α × GPoly α) (h : tp fr.2 ≠ 0) :
    algebraMap K[X] L (tp (normFrac O fr).1) / algebraMap K[X] L (tp (normFrac O fr).2) =
      algebraMap K[X] L (tp fr.1) / algebraMap K[X] L (tp fr.2) := by
  obtain ⟨h1, h2, -⟩ := normFrac_spec M fr
  have inj : Function.Injective φ := IsFractionRing.injective K[X] (RatFunc K)
  have injL := FaithfulSMul.algebraMap_injective K[X] L
  have hb : tp (normFrac O fr).2 ≠ 0 := h2.ne_zero
  have e : tp (normFrac O fr).1 * tp fr.2 = tp fr.1 * tp (normFrac O fr).2 := by
    rw [div_eq_div_iff ((map_ne_zero_iff _ inj).2 hb) ((map_ne_zero_iff _ inj).2 h)] at h1
    exact inj (by simpa only [map_mul] using h1)
  rw [div_eq_div_iff ((map_ne_zero_iff _ injL).2 hb) ((map_ne_zero_iff _ injL).2 h), ← map_mul,
    ← map_mul, e]

lemma denH_ne_zero (n : ℕ) (o : Ord α) (gs : List (El α))
    (hq : ∀ q ∈ gs.map (toW O n o), tp q.1 ≠ 0) : tp (denH O n o gs) ≠ 0 :=
  (foldl_lcmP M _ [O.one] (by simp [M.sem_one]) hq).1

end Poly

variable {α K : Type*} [Field K] [Differential K] [CharZero K] {P : RischOps α}
  (R : RischField K P) {L : Type*} [Field L] [Algebra K[X] L] [Differential L]
  [FaithfulSMul K[X] L] [NoZeroSMulDivisors K[X] L] [Algebra K L] [IsScalarTower K K[X] L]
  [CharZero L] [DifferentialAlgebra K L] {θ : L} {k : ℕ}

local notation "alg" => algebraMap K[X] L
local notation "tp" => GPoly.toPoly R.M

variable [IsDedekindDomain (integralClosure K[X] L)] [Module.Finite K[X] (integralClosure K[X] L)]
  [IsFractionRing (integralClosure K[X] L) L]
  [IsDedekindDomain (integralClosure K[X] (AtInf L))]
  [IsFractionRing (integralClosure K[X] (AtInf L)) (AtInf L)]
  [Module.Finite K[X] (integralClosure K[X] (AtInf L))]

lemma rdeAuto_fst_ne_zero (n : ℕ) (fs : Row α)
    (prdeR : α → List (List α) → List (List α) × List (List α)) (exp : Bool) (η : α)
    (o : Ord α) (e : List ℤ) (fr : GPoly α × GPoly α) (gs : List (El α))
    (hH : tp (denH P.O n o gs) ≠ 0) : tp (rdeAuto n fs P prdeR exp η o e fr gs).1 ≠ 0 := by
  have hn := normFrac_spec R.M fr
  have hF0 : tp (fracF P.O exp fr).2.2 ≠ 0 := by
    cases exp
    · exact hn.2.1.ne_zero
    · exact (monic_splitX R.M _ hn.2.1).ne_zero
  change tp (rdeT P.O n fs prdeR exp η o e fr gs _ _ _).1 ≠ 0
  rw [rdeT_fst]
  have h0 := denD_ne_zero R.M exp _ hH
  cases exp <;> simp [GPoly.toPoly_mul, toPoly_gpow, R.M.sem_one, h0, hF0]

variable (F : Type*) [Field F] [Algebra K[X] F] [IsFractionRing K[X] F] [Algebra F L]
  [IsScalarTower K[X] F L]

/-- `rdeAuto` finds `Z`: the coordinates `yᵢ` of `Q Z` in the integral basis are its answer
polynomials at constants `π` extending `c`, which satisfy its linear system. -/
def AutoFinds (fs : Row α) (prdeR : α → List (List α) → List (List α) × List (List α))
    (exp : Bool) (η : α) (o : Ord α) (e : List ℤ) (fr : GPoly α × GPoly α) (gs : List (El α))
    (Z : L) (c : ℕ → K) : Prop :=
  ∃ y : ℕ → K[X], alg (tp (rdeAuto (k + 1) fs P prdeR exp η o e fr gs).1) * Z =
      ∑ i ∈ Finset.range (k + 1), alg (y i) * wv R.M θ k o i ∧
    ∃ π : ℕ → K, (∀ p, (π p)′ = 0) ∧ (∀ m < gs.length, π m = c m) ∧
      (∀ i < k + 1, y i =
        polyOf R.M ((rdeAuto (k + 1) fs P prdeR exp η o e fr gs).2.ys.getD i []) π) ∧
      ∀ ρ ∈ (rdeAuto (k + 1) fs P prdeR exp η o e fr gs).2.rows, VerifiedRisch.ev R.M ρ π = 0

/-- **`rdeAuto` is complete**, given the bound at infinity. -/
theorem rdeAuto_complete_of (fs : Row α)
    (prdeR : α → List (List α) → List (List α) × List (List α)) (exp : Bool) (η : α)
    (o : Ord α) (e : List ℤ)
    (fr : GPoly α × GPoly α) (gs : List (El α)) (hfs : rsem R.M fs ∈ supp (k + 1))
    (hθ : θ ^ (k + 1) = -∑ j ∈ Finset.range (k + 1), alg (rsem R.M fs j) * θ ^ j)
    (hD : ∀ p : K[X], (alg p)′ = alg (implicitDeriv (tp (ktW P.O exp η)) p))
    (hW : NoNewConst (tp (ktW P.O exp η))) (hηok : exp = true → R.ldrOk (R.M.sem η))
    (hinv : invOk P.O (k + 1) fs ([P.O.one], fYRow P.O (k + 1) fs) = true)
    (hl : o.2.length = k + 1) (hs : ∀ r ∈ o.2, rsem R.M r ∈ supp (k + 1)) (hd : tp o.1 ≠ 0)
    (hli : LinearIndependent K[X] fun i : Fin (k + 1) ↦ wv R.M θ k o i)
    (hint : ∀ x, x ∈ ordOf R.M θ k o ↔ IsIntegral K[X] x)
    (hnorm : ∀ y : Fin (k + 1) → F, IntInf K L (∑ i, algebraMap F L (y i) * wv R.M θ k o i) ↔
      ∀ i : Fin (k + 1), y i * tE K F ^ (-e.getD i 0) ∈ infRing K F)
    (hgs : ∀ g ∈ gs, ElOk R.M k g) (hfr : tp fr.2 ≠ 0)
    (hM : ∀ i < k + 1, ∀ j < k + 1,
      DegLe (tp (mat (derivMat P.O (k + 1) fs (ktW P.O exp η) o).2 i j))
        ((tp (derivMat P.O (k + 1) fs (ktW P.O exp η) o).1).natDegree + e.getD j 0 - e.getD i 0))
    (hO : OSpec R.M (k + 1) prdeR (dTop (R.M.sem (ktW1 P.O exp η))
      (tp (derivMat P.O (k + 1) fs (ktW P.O exp η) o).1)
      (fun i j ↦ tp (mat (derivMat P.O (k + 1) fs (ktW P.O exp η) o).2 i j)) e))
    (he : e.length = k + 1) (Z : L) (c : ℕ → K) (hc' : ∀ m < gs.length, (c m)′ = 0)
    (hZ : Z′ + alg (tp fr.1) / alg (tp fr.2) * Z =
      ∑ m ∈ Finset.range gs.length, alg (C (c m)) * esem R.M θ k (gs.getD m ([], [])))
    (hinf : IntInf K L (zMap K L X ^ (rdeBounds (k + 1) P exp η o e fr gs).1.toNat * Z)) :
    AutoFinds R (θ := θ) (k := k) fs prdeR exp η o e fr gs Z c := by
  have hdet := det_ne_zero_of_li R.M hl hs hd hli
  have hq : ∀ q ∈ gs.map (toW P.O (k + 1) o), tp q.1 ≠ 0 := by
    intro q hq'
    obtain ⟨g', hg', rfl⟩ := List.mem_map.1 hq'
    exact (toW_spec' (θ := θ) R.M hl hs hd hdet g' (hgs g' hg')).1
  have hH := denH_ne_zero R.M (k + 1) o gs hq
  set G := ∑ m ∈ Finset.range gs.length, alg (C (c m)) * esem R.M θ k (gs.getD m ([], []))
  have hZ' : Z′ + alg (tp (fracF P.O exp fr).1) / alg (tp (fracF P.O exp fr).2.1) * Z = G := by
    rw [← hZ, show (fracF P.O exp fr).1 = (normFrac P.O fr).1 from rfl,
      show (fracF P.O exp fr).2.1 = (normFrac P.O fr).2 from rfl, normFrac_div R.M fr hfr]
  have hHG : ∀ v : HeightOneSpectrum (integralClosure K[X] L),
      v.valuation L (alg (tp (denH P.O (k + 1) o gs)) * G) ≤ 1 := fun v ↦
    v.valuation_le_one ⟨_, denH_mul_sum_mem R.M hint hl hs hd hdet gs hgs c⟩
  obtain ⟨⟨x, hx⟩, hxe⟩ :=
    rdeAuto_QZ_integral R (k + 1) fs prdeR exp η o e fr gs hηok hD hW hH hZ' hHG
  obtain ⟨y, hy⟩ := exists_coords R.M hint (x := alg (tp (rdeAuto (k + 1) fs P prdeR exp η o e
    fr gs).1) * Z) (hxe ▸ hx)
  set Q := (rdeAuto (k + 1) fs P prdeR exp η o e fr gs).1 with hQdef
  have hQ0 : tp Q ≠ 0 := rdeAuto_fst_ne_zero R (k + 1) fs prdeR exp η o e fr gs hH
  set N := (rdeBounds (k + 1) P exp η o e fr gs).1 with hN
  have hwg := (le_foldl_max ((gs.map (toW P.O (k + 1) o))) (wdegEl P.O (k + 1) e) 0).1
  have hN0 : 0 ≤ N := by
    cases exp
    · exact le_max_of_le_left (by omega)
    · exact le_max_of_le_left hwg
  have hI : IntInf K L (zMap K L X ^ ((tp Q).natDegree + N.toNat) *
      ∑ i ∈ Finset.range (k + 1), alg (y i) * wv R.M θ k o i) := by
    rw [← hy, pow_add, mul_mul_mul_comm]
    exact intInf_mul (zpow_mul_mem_infRing _) hinf
  have hdeg := degLe_of_intInf R.M F o e hnorm y _ hI
  refine ⟨y, hy, rdeT_complete R.M θ k fs prdeR exp η o e fr gs N _ _ hfs hθ hD hinv hl hs hd hli
    hgs hfr hM hO he Z c hc' hZ y hy fun i hi ↦ ?_⟩
  have := hdeg i hi
  rwa [show ((((tp Q).natDegree + N.toNat : ℕ)) : ℤ) = N + degZ P.O Q by
    rw [degZ_of_ne R.M Q hQ0]; push_cast; rw [Int.toNat_of_nonneg hN0]; ring] at this

end VerifiedRisch.R2
