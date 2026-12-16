import Mathlib.RingTheory.Etale.Field
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.Perfect
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.LinearAlgebra.Charpoly.Basic
import Mathlib.RingTheory.Artinian.Module

/-!
# A primitive element of a reduced finite algebra on the moment curve

For a reduced finite-dimensional commutative algebra `A` over a field `K` of characteristic zero
with basis `b₀, …, b_{n−1}`, some `v_s = Σᵢ sⁱ bᵢ` with `s ∈ {0, …, n³}` has a squarefree
characteristic polynomial (`exists_squarefree_charpoly`). This is the completeness of the search
in `primElt` (milestone 2, step 7).

`A` is étale (a product of separable field extensions), so `K̄ ⊗ A ≅ K̄ⁿ`, giving `n` distinct
`K`-algebra maps `χ : A → K̄` (`chars`). When the `χ(v)` are distinct, the minimal polynomial of
`v` has `n` roots, so it is the characteristic polynomial, and it is squarefree because `A` is
reduced. The values `χ(v_s)` are polynomials in `s` of degree `< n`, so each pair of maps agrees
for at most `n − 1` values of `s`.
-/

namespace VerifiedRisch.R2

open Algebra

variable (K A : Type*) [Field K] [CharZero K] [CommRing A] [Algebra K A] [FiniteDimensional K A]
  [IsReduced A]

attribute [local instance] IsArtinianRing.fieldOfSubtypeIsMaximal in
theorem formallyEtale_of_isReduced : FormallyEtale K A := by
  have : IsArtinianRing A := isArtinian_of_tower K inferInstance
  have : EssFiniteType K A := inferInstance
  refine (FormallyEtale.iff_exists_algEquiv_prod K A).2 ⟨_, inferInstance, _, _, _,
    (IsArtinianRing.equivPi A).restrictScalars K, fun I ↦ ?_⟩
  have : FiniteDimensional K (A ⧸ I.asIdeal) := inferInstance
  infer_instance

open TensorProduct

/-- The `K`-algebra maps of `A` to `K̄`, indexed by the points of `K̄ ⊗ A`. -/
noncomputable def chars :
    PrimeSpectrum (AlgebraicClosure K ⊗[K] A) → (A →ₐ[K] AlgebraicClosure K) :=
  haveI := formallyEtale_of_isReduced K A
  fun p ↦ ((Pi.evalAlgHom _ _ p).comp
    (FormallyEtale.equivPiOfIsSepClosed (AlgebraicClosure K)
      (AlgebraicClosure K ⊗[K] A)).toAlgHom).restrictScalars K |>.comp
    Algebra.TensorProduct.includeRight

theorem chars_injective : Function.Injective (chars K A) := by
  classical
  have := formallyEtale_of_isReduced K A
  intro p q h
  set e := FormallyEtale.equivPiOfIsSepClosed (AlgebraicClosure K) (AlgebraicClosure K ⊗[K] A)
  have hall : ∀ x : AlgebraicClosure K ⊗[K] A, e x p = e x q := by
    intro x
    induction x with
    | tmul c a =>
      have := congrArg (fun χ ↦ χ a) h
      simp only [chars, AlgHom.comp_apply, AlgHom.restrictScalars_apply,
        Algebra.TensorProduct.includeRight_apply, Pi.evalAlgHom_apply] at this
      rw [show c ⊗ₜ[K] a = c • ((1 : AlgebraicClosure K) ⊗ₜ[K] a) by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one], map_smul, Pi.smul_apply,
        Pi.smul_apply]
      exact congrArg (c • ·) this
    | add x y hx hy => simp [hx, hy]
  by_contra hpq
  have := hall (e.symm (Pi.single p 1))
  simp [Ne.symm hpq] at this

instance finite_primeSpectrum : Finite (PrimeSpectrum (AlgebraicClosure K ⊗[K] A)) := by
  have : IsArtinianRing (AlgebraicClosure K ⊗[K] A) :=
    isArtinian_of_tower (AlgebraicClosure K) inferInstance
  infer_instance

theorem card_primeSpectrum :
    Nat.card (PrimeSpectrum (AlgebraicClosure K ⊗[K] A)) = Module.finrank K A := by
  have := formallyEtale_of_isReduced K A
  set e := FormallyEtale.equivPiOfIsSepClosed (AlgebraicClosure K) (AlgebraicClosure K ⊗[K] A)
  have := Fintype.ofFinite (PrimeSpectrum (AlgebraicClosure K ⊗[K] A))
  rw [← Module.finrank_baseChange (R := AlgebraicClosure K), e.toLinearEquiv.finrank_eq,
    Module.finrank_fintype_fun_eq_card, Nat.card_eq_fintype_card]

/-- If the values of `v` under the `K`-algebra maps to `K̄` are distinct, the characteristic
polynomial of multiplication by `v` is squarefree. -/
theorem squarefree_charpoly_of_injective (v : A)
    (hv : Function.Injective fun p ↦ chars K A p v) :
    Squarefree (Algebra.lmul K A v).charpoly := by
  classical
  have := Fintype.ofFinite (PrimeSpectrum (AlgebraicClosure K ⊗[K] A))
  have hint : IsIntegral K v := Algebra.IsIntegral.isIntegral v
  have hmin : minpoly K (Algebra.lmul K A v) = minpoly K v :=
    minpoly.algHom_eq _ (Algebra.lmul_injective (R := K)) v
  have hdvd : minpoly K v ∣ (Algebra.lmul K A v).charpoly :=
    hmin ▸ LinearMap.minpoly_dvd_charpoly _
  have hdeg : (Algebra.lmul K A v).charpoly.natDegree ≤ (minpoly K v).natDegree := by
    rw [LinearMap.charpoly_natDegree, ← card_primeSpectrum K A, Nat.card_eq_fintype_card,
      ← Finset.card_univ, ← Finset.card_image_of_injective _ hv]
    refine (Finset.card_le_card fun x hx ↦ ?_).trans
      (((minpoly K v).map (algebraMap K (AlgebraicClosure K))).roots.toFinset_card_le.trans
        ((Polynomial.card_roots' _).trans (Polynomial.natDegree_map_le)))
    obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 hx
    rw [Multiset.mem_toFinset, Polynomial.mem_roots ((minpoly.monic hint).map _).ne_zero,
      Polynomial.IsRoot, Polynomial.eval_map_algebraMap, Polynomial.aeval_algHom_apply,
      minpoly.aeval, map_zero]
  have heq := Polynomial.eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hint)
    (LinearMap.charpoly_monic _) hdvd hdeg
  rw [heq]
  exact (minpoly.isRadical K v).squarefree (minpoly.ne_zero hint)

open Polynomial in
/-- **Some `v_s = Σᵢ sⁱ bᵢ` with `s ≤ n³` separates the points**: over `K̄` its values
`χ(v_s)` are polynomials in `s` of degree `< n`, so two of them agree for at most `n − 1`
values of `s`. -/
theorem exists_injective_chars {n : ℕ} (b : Module.Basis (Fin n) K A) :
    ∃ s ≤ n ^ 3,
      Function.Injective fun p ↦ chars K A p (∑ i : Fin n, ((s : K) ^ (i : ℕ)) • b i) := by
  classical
  have := Fintype.ofFinite (PrimeSpectrum (AlgebraicClosure K ⊗[K] A))
  set Kb := AlgebraicClosure K
  set P := PrimeSpectrum (Kb ⊗[K] A)
  have hcard : Fintype.card P = n := by
    rw [← Nat.card_eq_fintype_card, card_primeSpectrum, Module.finrank_eq_card_basis b,
      Fintype.card_fin]
  let Q : P → P → Kb[X] := fun p q ↦ ∑ i : Fin n, C (chars K A p (b i) - chars K A q (b i)) *
    X ^ (i : ℕ)
  have hev : ∀ p q (s : ℕ), (Q p q).eval (s : Kb) =
      chars K A p (∑ i : Fin n, ((s : K) ^ (i : ℕ)) • b i) -
        chars K A q (∑ i : Fin n, ((s : K) ^ (i : ℕ)) • b i) := by
    intro p q s
    simp only [map_sum, map_smul]
    simp only [Q, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X,
      ← Finset.sum_sub_distrib, Algebra.smul_def, map_pow, map_natCast]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hQ0 : ∀ p q, p ≠ q → Q p q ≠ 0 := by
    intro p q hpq h0
    apply hpq (chars_injective K A _)
    refine AlgHom.toLinearMap_injective (b.ext fun i ↦ ?_)
    have := congrArg (fun f ↦ f.coeff i) h0
    simp only [Q, finsetSum_coeff, coeff_C_mul_X_pow, coeff_zero] at this
    rw [Finset.sum_eq_single i (fun j _ hj ↦ by
      simp only [ite_eq_right_iff]; exact fun e ↦ absurd (Fin.ext e.symm) hj) (by simp)] at this
    simpa [sub_eq_zero] using this
  have hroots : ∀ p q, p ≠ q →
      ((Finset.range (n ^ 3 + 1)).filter fun s : ℕ ↦ (Q p q).eval (s : Kb) = 0).card ≤
        n - 1 := by
    intro p q hpq
    refine (Finset.card_le_card_of_injOn (fun s : ℕ ↦ (s : Kb)) (t := (Q p q).roots.toFinset)
      (fun s hs ↦ ?_) (fun x _ y _ h ↦ Nat.cast_injective h)).trans
      ((Multiset.toFinset_card_le _).trans ((card_roots' _).trans ?_))
    · have hs := (Finset.mem_filter.1 (Finset.mem_coe.1 hs)).2
      simpa [Multiset.mem_toFinset, mem_roots (hQ0 p q hpq)] using hs
    · refine natDegree_sum_le_of_forall_le _ _ fun i _ ↦ ?_
      exact (natDegree_C_mul_X_pow_le _ _).trans (by omega)
  by_contra hno
  push Not at hno
  have hsub : Finset.range (n ^ 3 + 1) ⊆ (Finset.univ : Finset P).offDiag.biUnion fun pq ↦
      (Finset.range (n ^ 3 + 1)).filter fun s : ℕ ↦ (Q pq.1 pq.2).eval (s : Kb) = 0 := by
    intro s hs
    obtain ⟨p, q, he, hpq⟩ := Function.not_injective_iff.1 (hno s
      (Nat.lt_succ_iff.1 (Finset.mem_range.1 hs)))
    exact Finset.mem_biUnion.2 ⟨(p, q), by simpa using hpq,
      Finset.mem_filter.2 ⟨hs, by rw [hev, he, sub_self]⟩⟩
  have := (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans
    (Finset.sum_le_card_nsmul _ _ (n - 1) fun pq hpq ↦ hroots _ _ (Finset.mem_offDiag.1 hpq).2.2))
  rw [Finset.card_range, Finset.offDiag_card, Finset.card_univ, hcard, smul_eq_mul] at this
  have h1 : (n * n - n) * (n - 1) ≤ n ^ 3 :=
    (Nat.mul_le_mul (Nat.sub_le _ _) (Nat.sub_le _ _)).trans (le_of_eq (by ring))
  omega

/-- **Completeness of the primitive element search**: for a reduced finite `K`-algebra with basis
`b` (`n` elements), some `v_s = Σᵢ sⁱ bᵢ` with `s ≤ n³` has a squarefree characteristic
polynomial. -/
theorem exists_squarefree_charpoly {n : ℕ} (b : Module.Basis (Fin n) K A) :
    ∃ s ≤ n ^ 3, Squarefree (Algebra.lmul K A (∑ i : Fin n, ((s : K) ^ (i : ℕ)) • b i)).charpoly :=
  let ⟨s, hs, h⟩ := exists_injective_chars K A b
  ⟨s, hs, squarefree_charpoly_of_injective K A _ h⟩

end VerifiedRisch.R2
