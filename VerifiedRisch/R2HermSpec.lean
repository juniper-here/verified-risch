import VerifiedRisch.R2HermStep

/-!
# Hermite reduction on a curve is complete (milestone 2, step 5)

`hermite_spec`: for `f = Σ Aⱼ wⱼ / D` on `L = K(t)(θ)` (`w` an integral basis of the integral
closure of `K[t]`, `t′ = w`), when every irreducible factor of `D` is normal (`p ∤ p′`),
`hermite` returns parts `(Vᵢ^mᵢ, Bᵢ)` and a remainder `(A′, D′)` with

  `f = Σᵢ (Σ Bᵢⱼ wⱼ / Vᵢ^mᵢ)′ + Σ A′ⱼ wⱼ / D′`,

`D′ ≠ 0` squarefree and every irreducible factor of `D′` normal. The identity is exact, so `f`
is elementary exactly when the remainder is, and the remainder has only simple finite poles:
Hermite reduction loses nothing (Bronstein 1990, Prop. 2.2 and the reduction after it).

Each step lowers the highest multiplicity of `D` (`hermStep_some`), so the fuel `deg D + 1`
of `hermite` is enough (`go_spec`). `hermite_spec_const`: in the curve case (`t′ = 1` over a field
of constants) every irreducible is normal, so there is no hypothesis on `D`.

Special factors (`p ∣ p′`, as `t` at an exponential level) must be split off before `hermite` is
called; `hermite` itself does not do that.
-/

open Polynomial Differential IsDedekindDomain

set_option linter.unusedSectionVars false

namespace VerifiedRisch.R2

open GPoly Ech

variable {α K : Type*} [Field K] [Differential K] [CharZero K] {O : COps α} (M : CField α K O)
  {L : Type*} [Field L] [Algebra K[X] L] [FaithfulSMul K[X] L] [Differential L] (θ : L)
  (k : ℕ) (w : GPoly α) (fs : Row α) (hfs : rsem M fs ∈ supp (k + 1))
  (hθ : θ ^ (k + 1) = -∑ j ∈ Finset.range (k + 1), algebraMap K[X] L (rsem M fs j) * θ ^ j)
  (hD : ∀ p : K[X], (algebraMap K[X] L p)′ =
    algebraMap K[X] L (Differential.implicitDeriv (toPoly M w) p))

attribute [local instance] algKL towerKL

local notation "tp" => GPoly.toPoly M
local notation "alg" => algebraMap K[X] L

/-- The element `Σ Aⱼ wⱼ / D` of `L`. -/
noncomputable def hsem (o : Ord α) (q : Row α × GPoly α) : L :=
  (∑ j ∈ Finset.range (k + 1), alg (rsem M q.1 j) * wv M θ k o j) / alg (tp q.2)

/-- The derivative `(Σ Bⱼ wⱼ / G)′` of a rational part `(G, B)`. -/
noncomputable def gsem (o : Ord α) (g : GPoly α × Row α) : L :=
  ((∑ j ∈ Finset.range (k + 1), alg (rsem M g.2 j) * wv M θ k o j) / alg (tp g.1))′

/-- A non-zero polynomial with no irreducible factor is squarefree. -/
lemma squarefree_of_multLe_zero {f : K[X]} (hf : f ≠ 0) (h : MultLe f 0) : Squarefree f :=
  squarefree_of_multLe_one hf (multLe_mono (by omega) h)

variable [IsDedekindDomain (integralClosure K[X] L)] [Module.Finite K[X] (integralClosure K[X] L)]
  [IsFractionRing (integralClosure K[X] L) L]
include hfs hθ hD

/-- **The loop of `hermite`**, by induction on the fuel. -/
theorem go_spec (hinv : invOk O (k + 1) fs ([O.one], fYRow O (k + 1) fs) = true)
    {o : Ord α} (hl : o.2.length = k + 1) (hs : ∀ r ∈ o.2, rsem M r ∈ supp (k + 1))
    (hd : tp o.1 ≠ 0) (hli : LinearIndependent K[X] fun i : Fin (k + 1) ↦ wv M θ k o i)
    (hint : ∀ x, x ∈ ordOf M θ k o ↔ IsIntegral K[X] x) (fuel : ℕ) :
    ∀ (A : Row α) (D : GPoly α) (acc : List (GPoly α × Row α)) (N : ℕ), tp D ≠ 0 →
      (∀ p : K[X], Irreducible p → p ∣ tp D → ¬ p ∣ implicitDeriv (tp w) p) →
      MultLe (tp D) N → N ≤ fuel →
      let r := hermite.go O (k + 1) w (derivMat O (k + 1) fs w o) fuel A D acc
      ((r.1.map (gsem M θ k o)).sum + hsem M θ k o r.2 =
          (acc.map (gsem M θ k o)).sum + hsem M θ k o (A, D)) ∧
        tp r.2.2 ≠ 0 ∧ Squarefree (tp r.2.2) ∧
        ∀ p : K[X], Irreducible p → p ∣ tp r.2.2 → ¬ p ∣ implicitDeriv (tp w) p := by
  induction fuel with
  | zero =>
    intro A D acc N hD0 hDn hML hN
    have hML0 : MultLe (tp D) 0 := by rwa [Nat.le_zero.1 hN] at hML
    simp only [hermite.go]
    exact ⟨trivial, hD0, squarefree_of_multLe_zero hD0 hML0, hDn⟩
  | succ fuel ih =>
    intro A D acc N hD0 hDn hML hN
    simp only [hermite.go]
    rcases hstep : hermStep O (k + 1) w (derivMat O (k + 1) fs w o) A D with _ | ⟨⟨Vm, B⟩, C, D'⟩
    · exact ⟨rfl, hD0, hermStep_none M (k + 1) w _ A D hD0 hstep, hDn⟩
    · obtain ⟨-, hD'0, hid, hD'n, m, -, hML', hnML⟩ :=
        hermStep_some M θ k w fs hfs hθ hD hinv hl hs hd hli hint A D hD0 hDn hstep
      have hmN : m < N := by
        by_contra hle
        exact hnML (multLe_mono (by omega) hML)
      obtain ⟨h1, h2, h3, h4⟩ := ih C D' (acc ++ [(Vm, B)]) m hD'0 hD'n hML' (by omega)
      refine ⟨?_, h2, h3, h4⟩
      rw [h1, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
        add_assoc]
      congr 1
      simp only [hsem, gsem]
      rw [hid]

/-- **Hermite reduction on a curve is complete**: the identity is exact and the remainder has a
squarefree denominator with normal factors. -/
theorem hermite_spec (hinv : invOk O (k + 1) fs ([O.one], fYRow O (k + 1) fs) = true)
    {o : Ord α} (hl : o.2.length = k + 1) (hs : ∀ r ∈ o.2, rsem M r ∈ supp (k + 1))
    (hd : tp o.1 ≠ 0) (hli : LinearIndependent K[X] fun i : Fin (k + 1) ↦ wv M θ k o i)
    (hint : ∀ x, x ∈ ordOf M θ k o ↔ IsIntegral K[X] x) (A : Row α) (D : GPoly α)
    (hD0 : tp D ≠ 0)
    (hDn : ∀ p : K[X], Irreducible p → p ∣ tp D → ¬ p ∣ implicitDeriv (tp w) p) :
    let r := hermite O (k + 1) fs w o A D
    hsem M θ k o (A, D) = (r.1.map (gsem M θ k o)).sum + hsem M θ k o r.2 ∧
      tp r.2.2 ≠ 0 ∧ Squarefree (tp r.2.2) ∧
      ∀ p : K[X], Irreducible p → p ∣ tp r.2.2 → ¬ p ∣ implicitDeriv (tp w) p := by
  have hN : (tp D).natDegree ≤ D.length := by
    have := degree_toPoly_lt M D
    rw [degree_eq_natDegree hD0] at this
    exact_mod_cast this.le
  obtain ⟨h1, h2, h3, h4⟩ := go_spec M θ k w fs hfs hθ hD hinv hl hs hd hli hint D.length A D []
    _ hD0 hDn (multLe_natDegree hD0) hN
  refine ⟨?_, h2, h3, h4⟩
  simp only [List.map_nil, List.sum_nil, zero_add] at h1
  exact h1.symm

omit hD in
/-- **The curve case**: for `t′ = 1` over constants, every irreducible is normal, so Hermite
reduction needs no hypothesis on `D`. -/
theorem hermite_spec_const (hK : ∀ c : K, c′ = 0) (hw : tp w = 1)
    (hD : ∀ p : K[X], (algebraMap K[X] L p)′ = algebraMap K[X] L (derivative p))
    (hinv : invOk O (k + 1) fs ([O.one], fYRow O (k + 1) fs) = true)
    {o : Ord α} (hl : o.2.length = k + 1) (hs : ∀ r ∈ o.2, rsem M r ∈ supp (k + 1))
    (hd : tp o.1 ≠ 0) (hli : LinearIndependent K[X] fun i : Fin (k + 1) ↦ wv M θ k o i)
    (hint : ∀ x, x ∈ ordOf M θ k o ↔ IsIntegral K[X] x) (A : Row α) (D : GPoly α)
    (hD0 : tp D ≠ 0) :
    let r := hermite O (k + 1) fs w o A D
    hsem M θ k o (A, D) = (r.1.map (gsem M θ k o)).sum + hsem M θ k o r.2 ∧
      tp r.2.2 ≠ 0 ∧ Squarefree (tp r.2.2) := by
  have himp : ∀ p : K[X], implicitDeriv (tp w) p = derivative p := fun p ↦ by
    rw [hw]
    induction p using Polynomial.induction_on' with
    | add p q hp hq => simp [hp, hq]
    | monomial n c =>
      rw [← C_mul_X_pow_eq_monomial, Derivation.leibniz, Derivation.leibniz_pow]
      simp [hK c, derivative_X_pow]
  have hD' : ∀ p : K[X], (algebraMap K[X] L p)′ =
      algebraMap K[X] L (Differential.implicitDeriv (toPoly M w) p) := fun p ↦ by
    rw [hD, himp]
  obtain ⟨h1, h2, h3, -⟩ := hermite_spec M θ k w fs hfs hθ hD' hinv hl hs hd hli hint A D hD0
    fun p hp _ hdv ↦ by
      rw [himp] at hdv
      have hsep : IsCoprime p (derivative p) := hp.separable
      exact hp.not_isUnit (hsep.isUnit_of_dvd' dvd_rfl hdv)
  exact ⟨h1, h2, h3⟩

end VerifiedRisch.R2
