import VerifiedRisch.ResFields
import VerifiedRisch.FactorAlgNorm

/-!
# The quotient `B / (t − a) B`

`B` is a ring with a basis `w` over `K[X]`. `QX B a = B / (X − a) B` is a `K`-algebra on which a
polynomial acts by its value at `a` (`smul_qx_eq_eval`), with the basis `w̄ᵢ` (`qxBasis`). The
primes over any irreducible `p`, from the residue fields of `B / p B`, are in `R2CoverQuotP`
(`primesP_of_resFields`).
-/

open Polynomial

set_option linter.unusedSectionVars false

namespace VerifiedRisch.R2

section Quot

variable {K : Type*} [Field K] (B : Type*) [CommRing B] [Algebra K[X] B]

/-- The ideal `(X − a) B`. -/
abbrev idX (a : K) : Ideal B := Ideal.span {algebraMap K[X] B (X - C a)}

/-- `B / (X − a) B`. -/
def QX (a : K) : Type _ := B ⧸ idX B a

variable (a : K)

instance : CommRing (QX B a) := inferInstanceAs (CommRing (B ⧸ idX B a))

noncomputable instance : Algebra K[X] (QX B a) := inferInstanceAs (Algebra K[X] (B ⧸ idX B a))

noncomputable instance : Algebra K (QX B a) := Algebra.compHom _ (C : K →+* K[X])

instance : IsScalarTower K K[X] (QX B a) :=
  ⟨fun c p x ↦ by
    change (c • p) • x = (C c) • (p • x)
    rw [smul_eq_C_mul, mul_smul]⟩

/-- The quotient map. -/
noncomputable def qx : B →+* QX B a := Ideal.Quotient.mk (idX B a)

variable {B a}

lemma qx_surj : Function.Surjective (qx B a) := Ideal.Quotient.mk_surjective

lemma qx_eq_zero_iff {x : B} : qx B a x = 0 ↔ x ∈ idX B a := Ideal.Quotient.eq_zero_iff_mem

lemma qx_algebraMap (p : K[X]) : qx B a (algebraMap K[X] B p) = algebraMap K[X] (QX B a) p := rfl

lemma qx_smul (p : K[X]) (x : B) : qx B a (p • x) = p • qx B a x := by
  rw [Algebra.smul_def, map_mul, qx_algebraMap, ← Algebra.smul_def]

lemma smul_K_qx (c : K) (y : QX B a) : c • y = (C c : K[X]) • y := rfl

lemma qx_X_sub_C : algebraMap K[X] (QX B a) (X - C a) = 0 :=
  qx_eq_zero_iff.2 (Ideal.subset_span rfl)

/-- **In `QX B a`, a polynomial acts by its value at `a`.** -/
lemma smul_qx_eq_eval (p : K[X]) (y : QX B a) : p • y = p.eval a • y := by
  rw [smul_K_qx, ← sub_eq_zero, ← sub_smul]
  obtain ⟨q, hq⟩ := X_sub_C_dvd_sub_C_eval (a := a) (p := p)
  rw [hq, Algebra.smul_def, map_mul, qx_X_sub_C]; simp

variable {n : ℕ} (bw : Module.Basis (Fin n) K[X] B)

lemma qx_eq_sum (x : B) : qx B a x = ∑ i, (bw.repr x i).eval a • qx B a (bw i) := by
  conv_lhs => rw [← bw.sum_repr x]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [qx_smul, smul_qx_eq_eval]

lemma qxBasis_li : LinearIndependent K fun i ↦ qx B a (bw i) := by
  refine Fintype.linearIndependent_iff.2 fun g hg i ↦ ?_
  have h0 : qx B a (∑ i, (C (g i) : K[X]) • bw i) = 0 := by
    rw [map_sum, ← hg]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [qx_smul]; rfl
  obtain ⟨y, hy⟩ := Ideal.mem_span_singleton'.1 (qx_eq_zero_iff.1 h0)
  rw [mul_comm, ← Algebra.smul_def] at hy
  have h1 := congrArg (fun z ↦ bw.repr z i) hy
  simp only [map_smul, map_sum, Finsupp.smul_apply, smul_eq_mul,
    Finsupp.coe_finsetSum, Finset.sum_apply, Module.Basis.repr_self] at h1
  rw [Finset.sum_eq_single i (fun j _ hj ↦ by simp [hj]) (by simp)] at h1
  have h2 := congrArg (eval a) h1
  simp only [eval_mul, eval_sub, eval_X, eval_C, sub_self, zero_mul, Finsupp.single_eq_same,
    mul_one] at h2
  exact h2.symm

lemma qxBasis_sp : ⊤ ≤ Submodule.span K (Set.range fun i ↦ qx B a (bw i)) := by
  rintro y -
  obtain ⟨x, rfl⟩ := qx_surj y
  rw [qx_eq_sum bw x]
  exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

/-- **The basis `w̄` of `QX B a` over `K`.** -/
noncomputable def qxBasis : Module.Basis (Fin n) K (QX B a) := Module.Basis.mk (qxBasis_li bw) (qxBasis_sp bw)

end Quot

end VerifiedRisch.R2
