import VerifiedRisch.R2RedInf
import VerifiedRisch.R2RedMBound
import VerifiedRisch.R2AutoCompleteNB

/-!
# `rdeAuto` is complete for a reduced curve algebra (milestone H5)

The reduced versions of `rdeAuto_complete_of` and its callers: `L` is a reduced finite `F`-algebra
and `Z′ + (a / b) Z` is written with `Ring.inverse`. The denominator bound is
`rdeAuto_QZ_integral_red`, the bound at infinity `rdeAuto_intInf_exp_red`/`_prim_red`; the
completeness of `rdeT` is `rdeT_complete_red`.
-/

open Polynomial Differential IsDedekindDomain

set_option linter.unusedSectionVars false

namespace VerifiedRisch.R2

open GPoly Ech

section Infty

variable {K : Type*} [Field K] [Differential K] {L : Type*} [CommRing L] [Algebra K[X] L]
  [FaithfulSMul K[X] L]
  [NzUnit K L]

/-- `t^{-d} Q` has no pole at infinity for `deg Q ≤ d`. -/
lemma zpow_mul_mem_infRing_red (Q : K[X]) :
    zMap K L X ^ Q.natDegree * algebraMap K[X] L Q ∈ infRing K L := by
  have hu := tE_isUnit (K := K) (E := L)
  rw [← zMap_reflect Q.natDegree Q le_rfl, zMap_X, mul_comm, mul_assoc, ← mul_pow,
    Ring.mul_inverse_cancel _ hu, one_pow, mul_one]
  exact zMap_mem_infRing _

variable {α : Type*} {O : COps α} (M : CField α K O) {θ : L} {k : ℕ}

/-- **Degrees from integrality at infinity**, for a commutative ring `L`. -/
lemma degLe_of_intInf_red (F : Type*) [Field F] [Algebra K[X] F] [Algebra F L]
    [IsScalarTower K[X] F L] [FaithfulSMul K[X] F] (o : Ord α) (es : List ℤ)
    (hnorm : ∀ y : Fin (k + 1) → F, IntInf K L (∑ i, algebraMap F L (y i) * wv M θ k o i) ↔
      ∀ i : Fin (k + 1), y i * tE K F ^ (-es.getD i 0) ∈ infRing K F)
    (y : ℕ → K[X]) (D : ℕ)
    (h : IntInf K L (zMap K L X ^ D * ∑ i ∈ Finset.range (k + 1),
      algebraMap K[X] L (y i) * wv M θ k o i)) :
    ∀ i < k + 1, DegLe (y i) (D + es.getD i 0) := by
  have h0 : tE K F ≠ 0 := tE_ne_zero
  have hs := (hnorm fun i ↦ algebraMap K[X] F (y i) * tE K F ^ (-(D : ℤ))).1 (by
    convert h using 1
    rw [Finset.mul_sum, ← Fin.sum_univ_eq_sum_range (fun i ↦ zMap K L X ^ D *
      (algebraMap K[X] L (y i) * wv M θ k o i))]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_mul, ← IsScalarTower.algebraMap_apply, zpow_neg, zpow_natCast, ← inv_pow, map_pow,
      tE_inv_tower, ← zMap_X]
    ring)
  intro i hi
  have := hs ⟨i, hi⟩
  rw [mul_assoc, ← zpow_add₀ h0, ← neg_add, poly_mul_mem_infRing_iff] at this
  intro l hl
  rcases this with h1 | h1
  · rw [h1, coeff_zero]
  · have h1' : ((y i).natDegree : ℤ) ≤ D + es.getD i 0 := h1
    exact coeff_eq_zero_of_natDegree_lt (by omega)

end Infty

section Complete

variable {α K : Type*} [Field K] [Differential K] [CharZero K] {P : RischOps α}
  (R : RischField K P) {L : Type*} [CommRing L] [IsReduced L] [Algebra K[X] L] [Differential L]
  [IsArtinianRing L] [FaithfulSMul K[X] L] [NzUnit K L] {θ : L} {k : ℕ}
  (F : Type*) [Field F] [Algebra K[X] F] [FaithfulSMul K[X] F] [IsFractionRing K[X] F]
  [Algebra F L] [IsScalarTower K[X] F L] [FiniteDimensional F L] [Algebra.IsSeparable F L]

local notation "alg" => algebraMap K[X] L
local notation "tp" => GPoly.toPoly R.M

omit [Differential L] [IsArtinianRing L] [FiniteDimensional F L] [Algebra.IsSeparable F L] in
include F in
/-- `normFrac` keeps the fraction, in any `L` where the denominators are units. -/
lemma normFrac_inverse (fr : GPoly α × GPoly α) (h : tp fr.2 ≠ 0) :
    alg (tp (normFrac P.O fr).1) * Ring.inverse (alg (tp (normFrac P.O fr).2)) =
      alg (tp fr.1) * Ring.inverse (alg (tp fr.2)) := by
  obtain ⟨h1, h2, -⟩ := normFrac_spec R.M fr
  have inj : Function.Injective (algebraMap K[X] (RatFunc K)) :=
    IsFractionRing.injective K[X] (RatFunc K)
  have hb : tp (normFrac P.O fr).2 ≠ 0 := h2.ne_zero
  have e : tp (normFrac P.O fr).1 * tp fr.2 = tp fr.1 * tp (normFrac P.O fr).2 := by
    rw [div_eq_div_iff ((map_ne_zero_iff _ inj).2 hb) ((map_ne_zero_iff _ inj).2 h)] at h1
    exact inj (by simpa only [map_mul] using h1)
  rw [mul_inverse_eq_iff (NzUnit.isUnit_algebraMap hb) (NzUnit.isUnit_algebraMap h), ← map_mul,
    ← map_mul, e]

/-- `rdeAuto` finds `Z` (`AutoFinds`, for a commutative ring `L`). -/
def AutoFindsR (fs : Row α) (prdeR : α → List (List α) → List (List α) × List (List α))
    (exp : Bool) (η : α) (o : Ord α) (e : List ℤ) (fr : GPoly α × GPoly α) (gs : List (El α))
    (Z : L) (c : ℕ → K) : Prop :=
  ∃ y : ℕ → K[X], alg (tp (rdeAuto (k + 1) fs P prdeR exp η o e fr gs).1) * Z =
      ∑ i ∈ Finset.range (k + 1), alg (y i) * wv R.M θ k o i ∧
    ∃ π : ℕ → K, (∀ p, (π p)′ = 0) ∧ (∀ m < gs.length, π m = c m) ∧
      (∀ i < k + 1, y i =
        polyOf R.M ((rdeAuto (k + 1) fs P prdeR exp η o e fr gs).2.ys.getD i []) π) ∧
      ∀ ρ ∈ (rdeAuto (k + 1) fs P prdeR exp η o e fr gs).2.rows, VerifiedRisch.ev R.M ρ π = 0

include F in
/-- **`rdeAuto` is complete for a reduced `L`**, given the bound at infinity. -/
theorem rdeAuto_complete_of_red (fs : Row α)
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
    (hZ : Z′ + alg (tp fr.1) * Ring.inverse (alg (tp fr.2)) * Z =
      ∑ m ∈ Finset.range gs.length, alg (C (c m)) * esem R.M θ k (gs.getD m ([], [])))
    (hinf : IntInf K L (zMap K L X ^ (rdeBounds (k + 1) P exp η o e fr gs).1.toNat * Z)) :
    AutoFindsR R (θ := θ) (k := k) fs prdeR exp η o e fr gs Z c := by
  have hdet := det_ne_zero_of_li R.M hl hs hd hli
  have hq : ∀ q ∈ gs.map (toW P.O (k + 1) o), tp q.1 ≠ 0 := by
    intro q hq'
    obtain ⟨g', hg', rfl⟩ := List.mem_map.1 hq'
    exact (toW_spec' (θ := θ) R.M hl hs hd hdet g' (hgs g' hg')).1
  have hH := denH_ne_zero R.M (k + 1) o gs hq
  set G := ∑ m ∈ Finset.range gs.length, alg (C (c m)) * esem R.M θ k (gs.getD m ([], []))
  have hZ' : Z′ + alg (tp (fracF P.O exp fr).1) * Ring.inverse (alg (tp (fracF P.O exp fr).2.1))
      * Z = G := by
    rw [← hZ, show (fracF P.O exp fr).1 = (normFrac P.O fr).1 from rfl,
      show (fracF P.O exp fr).2.1 = (normFrac P.O fr).2 from rfl, normFrac_inverse R F fr hfr]
  have hHG : IsIntegral K[X] (alg (tp (denH P.O (k + 1) o gs)) * G) :=
    denH_mul_sum_mem R.M hint hl hs hd hdet gs hgs c
  have hQ := rdeAuto_QZ_integral_red F R (k + 1) fs prdeR exp η o e fr gs hηok hD hW hH hZ' hHG
  obtain ⟨y, hy⟩ := exists_coords R.M hint hQ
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
    exact intInf_mul (zpow_mul_mem_infRing_red _) hinf
  have hdeg := degLe_of_intInf_red R.M F o e hnorm y _ hI
  refine ⟨y, hy, rdeT_complete_red R.M θ k fs prdeR exp η o e fr gs N _ _ hfs hθ hD hinv hl hs hd
    hli hgs hfr hM hO he Z c hc' hZ y hy fun i hi ↦ ?_⟩
  have := hdeg i hi
  rwa [show ((((tp Q).natDegree + N.toNat : ℕ)) : ℤ) = N + degZ P.O Q by
    rw [degZ_of_ne R.M Q hQ0]; push_cast; rw [Int.toNat_of_nonneg hN0]; ring] at this

include F in
/-- **`rdeAuto` is complete for a reduced `L`, for the basis `normBasis` computes.** -/
theorem rdeAuto_complete_nb_red {fs : Row α} (S : Setup R.M θ k fs)
    (hsp : ⊤ ≤ Submodule.span F (Set.range fun i : Fin (k + 1) ↦ θ ^ (i : ℕ)))
    (prdeR : α → List (List α) → List (List α) × List (List α)) (exp : Bool) (η : α)
    (o : Ord α) (e : List ℤ) (hnb : normBasis P.O (k + 1) fs = some (o, e))
    (fr : GPoly α × GPoly α) (gs : List (El α))
    (hD : ∀ p : K[X], (alg p)′ = alg (implicitDeriv (tp (ktW P.O exp η)) p))
    (hW : NoNewConst (tp (ktW P.O exp η))) (hηok : exp = true → R.ldrOk (R.M.sem η))
    (hinv : invOk P.O (k + 1) fs ([P.O.one], fYRow P.O (k + 1) fs) = true)
    (hgs : ∀ g ∈ gs, ElOk R.M k g) (hfr : tp fr.2 ≠ 0)
    (hO : (∀ i < k + 1, ∀ j < k + 1,
      DegLe (tp (mat (derivMat P.O (k + 1) fs (ktW P.O exp η) o).2 i j))
        ((tp (derivMat P.O (k + 1) fs (ktW P.O exp η) o).1).natDegree + e.getD j 0 - e.getD i 0)) →
      OSpec R.M (k + 1) prdeR (dTop (R.M.sem (ktW1 P.O exp η))
      (tp (derivMat P.O (k + 1) fs (ktW P.O exp η) o).1)
      (fun i j ↦ tp (mat (derivMat P.O (k + 1) fs (ktW P.O exp η) o).2 i j)) e))
    (Z : L) (c : ℕ → K) (hc' : ∀ m < gs.length, (c m)′ = 0)
    (hZ : Z′ + alg (tp fr.1) * Ring.inverse (alg (tp fr.2)) * Z =
      ∑ m ∈ Finset.range gs.length, alg (C (c m)) * esem R.M θ k (gs.getD m ([], []))) :
    AutoFindsR R (θ := θ) (k := k) fs prdeR exp η o e fr gs Z c := by
  obtain ⟨o', e', hnb', hd, he, ⟨hl, hs⟩, hint, hli, hnorm⟩ := normBasis_spec F S hsp
  obtain ⟨o'', e'', hnb'', hM⟩ := derivMat_degBound_red F S hsp hinv (ktW P.O exp η) hD (by
    rw [tp_ktW]
    cases exp
    · simp
    · exact (natDegree_C_mul_le _ _).trans natDegree_X_le)
  rw [hnb] at hnb' hnb''
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hnb')
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hnb'')
  have hdet := det_ne_zero_of_li R.M hl hs hd hli
  have hZ' : Z′ + alg (tp (fracF P.O exp fr).1) * Ring.inverse (alg (tp (fracF P.O exp fr).2.1))
      * Z = ∑ m ∈ Finset.range gs.length, alg (C (c m)) *
        esem R.M θ k (gs.getD m ([], [])) := by
    rw [← hZ, show (fracF P.O exp fr).1 = (normFrac P.O fr).1 from rfl,
      show (fracF P.O exp fr).2.1 = (normFrac P.O fr).2 from rfl, normFrac_inverse R F fr hfr]
  have hD' := hD
  have hW' := hW
  rw [tp_ktW] at hD' hW'
  cases exp
  · simp only [Bool.false_eq_true, ↓reduceIte] at hD' hW'
    exact rdeAuto_complete_of_red R F fs prdeR false η o e fr gs S.hfs S.hθ hD hW
      (fun h ↦ absurd h (by simp)) hinv hl hs hd hli hint hnorm hgs hfr hM (hO hM) he Z c hc' hZ
      (rdeAuto_intInf_prim_red F R η o e fr gs hD' hW' hnorm hl hs hd hdet hgs c hZ')
  · simp only [↓reduceIte] at hD' hW'
    exact rdeAuto_complete_of_red R F fs prdeR true η o e fr gs S.hfs S.hθ hD hW
      (fun _ ↦ hηok rfl) hinv hl hs hd hli hint hnorm hgs hfr hM (hO hM) he Z c hc' hZ
      (rdeAuto_intInf_exp_red F R η o e fr gs (hηok rfl) hD' hW' hnorm hl hs hd hdet hgs c hZ')

end Complete

end VerifiedRisch.R2
