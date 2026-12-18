import VerifiedRisch.R2RbarRes
import VerifiedRisch.R2RbarTableG
import VerifiedRisch.R2InfOracleSpec

/-!
# The abstract residue algebra and the oracle spec (W5)

`IsResAlg M n b δ c R`: `b` is a `K`-basis of a commutative `K`-algebra `A`, `δ` a derivation of
`A` over `K`'s (`δ(a x) = a′ x + a δ x`), `c` its multiplication table and `R` the matrix of `δ`.
`OSpec` is about such an algebra only through `ospec_iff`: the coordinate equation of `OSpec` is
`δ v + f v = Σ πₚ hₚ` in `A`. `resAlg_spec`: the geometric `R̄` is one.
-/

open Polynomial Differential

set_option linter.unusedSectionVars false

namespace VerifiedRisch.R2

open GPoly Ech Round2

variable {α K : Type*} [Field K] [Differential K] {O : COps α} (M : CField α K O) (n : ℕ)
variable {A : Type*} [CommRing A] [Algebra K A]

/-- **An abstract residue algebra** with its table `c` and the matrix `R` of `δ`. -/
structure IsResAlg (b : Module.Basis (Fin n) K A) (δ : A → A) (c : List (List (List α)))
    (R : List (List α)) : Prop where
  table : IsTable M n b c
  add : ∀ x y, δ (x + y) = δ x + δ y
  leibniz : ∀ x y, δ (x * y) = δ x * y + x * δ y
  smul : ∀ (a : K) x, δ (a • x) = a′ • x + a • δ x
  mat : ∀ i j : Fin n, M.sem ((R.getD i []).getD j O.zero) = b.repr (δ (b i)) j

variable {M n} {b : Module.Basis (Fin n) K A} {δ : A → A} {c : List (List (List α))}
  {R : List (List α)}

/-- The element of `A` with coordinates `V`. -/
noncomputable def coordElt (b : Module.Basis (Fin n) K A) (V : ℕ → K) : A :=
  ∑ i : Fin n, V i • b i

omit [Differential K] in
lemma repr_coordElt (V : ℕ → K) (k : Fin n) : b.repr (coordElt b V) k = V k := by
  simp [coordElt, map_sum, Finsupp.single_apply]

/-- **The coordinate equation of `OSpec` is `δ v + f v = Σ πₚ hₚ` in `A`.** -/
theorem IsResAlg.coord_eq (h : IsResAlg M n b δ c R) (V : ℕ → K) (f : K) (k : Fin n) :
    b.repr (δ (coordElt b V) + f • coordElt b V) k =
      (V k)′ + ∑ i : Fin n, M.sem ((R.getD i []).getD k O.zero) * V i + f * V k := by
  classical
  have hδ0 : δ 0 = 0 := by
    have := h.add 0 0
    rw [add_zero] at this
    linear_combination -this
  have hsum : ∀ (s : Finset (Fin n)) (g : Fin n → A), δ (∑ i ∈ s, g i) = ∑ i ∈ s, δ (g i) := by
    intro s g
    induction s using Finset.induction_on with
    | empty => simp [hδ0]
    | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, h.add, ih]
  have hd : δ (coordElt b V) = ∑ i : Fin n, ((V i)′ • b i + V i • δ (b i)) := by
    rw [coordElt, hsum]
    exact Finset.sum_congr rfl fun i _ ↦ h.smul _ _
  rw [hd]
  simp only [coordElt, map_add, map_sum, map_smul, Finsupp.add_apply, Finsupp.finsetSum_apply,
    Finsupp.smul_apply, b.repr_self, Finsupp.single_apply, smul_eq_mul]
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte, Finset.sum_add_distrib, ← h.mat]
  rw [Finset.sum_congr rfl fun i : Fin n ↦ fun _ ↦ mul_comm (V i) _]

section Geometric

variable {L : Type*} [CommRing L] [IsReduced L] [IsArtinianRing L] [Differential L]
  [Algebra K[X] L] [FaithfulSMul K[X] L] [NzUnit K L] [Algebra K L] [IsScalarTower K K[X] L]
  [CharZero K]
  {θ : L} {k : ℕ} {fs : Row α}
  {F : Type*} [Field F] [Algebra K[X] F] [IsFractionRing K[X] F] [Algebra F L]
  [IsScalarTower K[X] F L] [Algebra.IsSeparable F L] [FiniteDimensional F L]

local notation "tp" => GPoly.toPoly M

/-- **The geometric `R̄` is a residue algebra** with table `resTableG` and matrix `resDeriv`,
for the basis `normBasis` computes and `t′ = w`, `deg w ≤ 1`. -/
theorem resAlg_spec (S : Setup M θ k fs)
    (hsp : ⊤ ≤ Submodule.span F (Set.range fun i : Fin (k + 1) ↦ θ ^ (i : ℕ)))
    (hinv : invOk O (k + 1) fs ([O.one], fYRow O (k + 1) fs) = true) (wc : GPoly α)
    (hD : ∀ p : K[X], (algebraMap K[X] L p)′ = algebraMap K[X] L (implicitDeriv (tp wc) p))
    (hw : (tp wc).natDegree ≤ 1) :
    ∃ o es, normBasis O (k + 1) fs = some (o, es) ∧ ∃ N : ND K F L (k + 1),
      (∀ i, N.b i = wv M θ k o i) ∧ (∀ i, N.e i = es.getD i 0) ∧
      IsResAlg M (k + 1) N.rbarBasis (rbarDeriv F (tp wc) hD hw)
        (resTableG O (k + 1) fs o es) (resDeriv O (k + 1) fs wc o es) := by
  obtain ⟨o, es, hN, N, hb, he, hmat⟩ := resDeriv_sem S hsp hinv wc hD hw
  obtain ⟨o', es', hN', hd, -, ⟨hl, hs⟩, -, hli, -⟩ := normBasis_spec F S hsp
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (hN.symm.trans hN'))
  exact ⟨o, es, hN, N, hb, he, ⟨resTableG_isTable S es hl hs hd
    (det_ne_zero_of_li M hl hs hd hli) N hb he, rbarDeriv_add F _ hD hw,
    rbarDeriv_mul F _ hD hw, rbarDeriv_smul F _ hD hw, hmat⟩⟩

end Geometric

end VerifiedRisch.R2
