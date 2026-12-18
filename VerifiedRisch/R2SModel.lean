import VerifiedRisch.R2Sem
import Mathlib.RingTheory.AdjoinRoot

/-!
# The `s`-curve ring (milestone S1)

For the curve `f(t, θ) = 0` over `K[t]` with coefficients `pⱼ ∈ K[X]` (`rsem fs`), the `s`-curve
`t = sᴱ` is the ring `B = K(s)[Y] / (Yᵏ⁺¹ + Σ pⱼ(sᴱ) Yʲ)` (`SB`), with `K[X] → B` by `X ↦ s`.
When `sPoly` is separable `B` is reduced (`isReduced_of_squarefree`), finite over `K(s)` with
basis `Yⁱ` (`powBasis`), and `K[X]` acts faithfully with all nonzero elements units (`NzUnit`).
-/

open Polynomial

set_option linter.unusedSectionVars false

namespace VerifiedRisch.R2

variable (K : Type*) [Field K] (k E : ℕ) (p : ℕ → K[X])

/-- The monic equation of the `s`-curve: `Yᵏ⁺¹ + Σ pⱼ(Xᴱ) Yʲ` over `K(X)`. -/
noncomputable def sPoly : (RatFunc K)[X] :=
  X ^ (k + 1) + ∑ j ∈ Finset.range (k + 1),
    C (algebraMap K[X] (RatFunc K) (expand K E (p j))) * X ^ j

lemma sPoly_tail_lt : (∑ j ∈ Finset.range (k + 1),
    C (algebraMap K[X] (RatFunc K) (expand K E (p j))) * X ^ j).degree <
      ((k + 1 : ℕ) : WithBot ℕ) := by
  refine lt_of_le_of_lt (Polynomial.degree_sum_le _ _) ?_
  rw [Finset.sup_lt_iff (WithBot.bot_lt_coe _)]
  intro j hj
  refine lt_of_le_of_lt (Polynomial.degree_C_mul_X_pow_le _ _) ?_
  exact_mod_cast Finset.mem_range.1 hj

lemma sPoly_monic : (sPoly K k E p).Monic :=
  Polynomial.monic_X_pow_add (by simpa using sPoly_tail_lt K k E p)

lemma sPoly_natDegree : (sPoly K k E p).natDegree = k + 1 := by
  unfold sPoly
  rw [Polynomial.natDegree_add_eq_left_of_degree_lt (by
    rw [Polynomial.degree_X_pow]; exact sPoly_tail_lt K k E p), Polynomial.natDegree_X_pow]

/-- The `s`-curve ring `K(s)[Y]/(f(sᴱ, Y))`. -/
abbrev SB := AdjoinRoot (sPoly K k E p)

namespace SB

variable {K k E p}

/-- `Y`. -/
noncomputable def Y : SB K k E p := AdjoinRoot.root _

/-- A squarefree equation gives a reduced ring. -/
lemma isReduced_of_squarefree {F : Type*} [Field F] (P : F[X]) (hP : Squarefree P) :
    IsReduced (AdjoinRoot P) := by
  refine ⟨fun x ⟨m, hm⟩ ↦ ?_⟩
  rcases Nat.eq_zero_or_pos m with rfl | hm0
  · rw [pow_zero] at hm
    exact (subsingleton_of_zero_eq_one hm.symm).elim _ _
  obtain ⟨q, rfl⟩ := AdjoinRoot.mk_surjective x
  rw [← map_pow, AdjoinRoot.mk_eq_zero] at hm
  rw [AdjoinRoot.mk_eq_zero]
  exact (hP.dvd_pow_iff_dvd hm0.ne').1 hm


lemma algebraMap_injective : Function.Injective (algebraMap (RatFunc K) (SB K k E p)) := by
  refine AdjoinRoot.of.injective_of_degree_ne_zero ?_
  have h0 : sPoly K k E p ≠ 0 := (sPoly_monic K k E p).ne_zero
  rw [Polynomial.degree_eq_natDegree h0, sPoly_natDegree]
  exact_mod_cast Nat.succ_ne_zero k

noncomputable instance : FaithfulSMul K[X] (SB K k E p) := by
  rw [faithfulSMul_iff_algebraMap_injective, IsScalarTower.algebraMap_eq K[X] (RatFunc K)]
  exact (algebraMap_injective (K := K) (k := k) (E := E) (p := p)).comp
    (IsFractionRing.injective K[X] (RatFunc K))


instance : NzUnit K (SB K k E p) :=
  ⟨fun q hq ↦ by
    rw [IsScalarTower.algebraMap_apply K[X] (RatFunc K) (SB K k E p)]
    refine IsUnit.map _ (isUnit_iff_ne_zero.2 ?_)
    exact (map_ne_zero_iff _ (IsFractionRing.injective K[X] (RatFunc K))).2 hq⟩

noncomputable instance : Module.Finite (RatFunc K) (SB K k E p) :=
  (AdjoinRoot.powerBasis (sPoly_monic K k E p).ne_zero).finite

instance : IsArtinianRing (SB K k E p) := IsArtinianRing.of_finite (RatFunc K) _

/-- The powers of `Y` are a basis over `K(s)`. -/
noncomputable def powBasis : Module.Basis (Fin (k + 1)) (RatFunc K) (SB K k E p) :=
  (AdjoinRoot.powerBasis (sPoly_monic K k E p).ne_zero).basis.reindex
    (finCongr (by simp [sPoly_natDegree]))

lemma powBasis_apply (i : Fin (k + 1)) :
    powBasis (K := K) (k := k) (E := E) (p := p) i = Y ^ (i : ℕ) := by
  simp [powBasis, Y, Module.Basis.reindex_apply, (AdjoinRoot.powerBasis _).basis_eq_pow]

lemma Y_pow : (Y : SB K k E p) ^ (k + 1) = -∑ j ∈ Finset.range (k + 1),
    algebraMap K[X] (SB K k E p) (expand K E (p j)) * Y ^ j := by
  have h0 := AdjoinRoot.eval₂_root (sPoly K k E p)
  unfold sPoly at h0
  simp only [eval₂_add, eval₂_finsetSum, eval₂_mul, eval₂_C, eval₂_X_pow] at h0
  have hs : ∑ j ∈ Finset.range (k + 1), algebraMap K[X] (SB K k E p) (expand K E (p j)) *
      (Y : SB K k E p) ^ j = ∑ j ∈ Finset.range (k + 1),
      algebraMap (RatFunc K) (SB K k E p) (algebraMap K[X] (RatFunc K) (expand K E (p j))) *
        (Y : SB K k E p) ^ j :=
    Finset.sum_congr rfl fun j _ ↦ by
      rw [IsScalarTower.algebraMap_apply K[X] (RatFunc K) (SB K k E p)]
  rw [hs]
  change Y ^ (k + 1) + _ = 0 at h0
  exact eq_neg_of_add_eq_zero_left h0

lemma powBasis_span : ⊤ ≤ Submodule.span (RatFunc K)
    (Set.range fun i : Fin (k + 1) ↦ (Y : SB K k E p) ^ (i : ℕ)) := by
  have : (fun i : Fin (k + 1) ↦ (Y : SB K k E p) ^ (i : ℕ)) = powBasis := by
    funext i; rw [powBasis_apply]
  rw [this, powBasis.span_eq]

lemma powBasis_li : LinearIndependent K[X] fun i : Fin (k + 1) ↦ (Y : SB K k E p) ^ (i : ℕ) := by
  have : (fun i : Fin (k + 1) ↦ (Y : SB K k E p) ^ (i : ℕ)) = powBasis := by
    funext i; rw [powBasis_apply]
  rw [this]
  exact powBasis.linearIndependent.restrict_scalars' K[X]

end SB

section Sep

variable {F B : Type*} [Field F] [CharZero F] [CommRing B] [Algebra F B] [IsReduced B]

/-- A reduced finite algebra in characteristic zero is separable. -/
instance (priority := 50) isSeparable_of_isReduced [Module.Finite F B] : Algebra.IsSeparable F B :=
  ⟨fun y ↦ by
    have hint : IsIntegral F y := Algebra.IsIntegral.isIntegral y
    unfold IsSeparable
    rw [PerfectField.separable_iff_squarefree]
    have hm := minpoly.ne_zero hint
    intro x hx
    obtain ⟨h, hh⟩ := hx
    have hxh : (x * h) ≠ 0 := by
      intro h0; exact hm (by rw [hh, mul_assoc, h0, mul_zero])
    have h1 : IsNilpotent (aeval y (x * h)) := ⟨2, by
      rw [pow_two, ← map_mul, show x * h * (x * h) = minpoly F y * h by rw [hh]; ring,
        map_mul, minpoly.aeval, zero_mul]⟩
    have h2 : aeval y (x * h) = 0 := h1.eq_zero
    obtain ⟨c, hc⟩ := minpoly.dvd F y h2
    refine isUnit_iff_exists_inv.2 ⟨c, ?_⟩
    apply mul_left_cancel₀ hxh
    calc x * h * (x * c) = (x * x * h) * c := by ring
      _ = x * h := by rw [← hh, ← hc]
      _ = x * h * 1 := (mul_one _).symm⟩

end Sep

end VerifiedRisch.R2
