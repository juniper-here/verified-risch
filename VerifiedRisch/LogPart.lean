import VerifiedRisch.Spec
import RischTragerBronstein.Liouville.RootSumExplicit
import RischTragerBronstein.Differential.Monomial

/-!
# The log part in residue form (milestone 1, step 1.5)

Let `K(t)` be a monomial extension with `t′ = η + e t` (`e = 0`: a logarithm, `η = 0`: an
exponential), let `b / s` be a proper fraction with `s ∈ K[t]` separable, and let `r` be its
residue polynomial (`r · Ds ≡ b mod s`). If the residue test passes (`s ∣ r^κ ∂s − ∂r s^κ`),
then

  `b / s = Σ_{s(β) = 0} r(β) · (t − β)′ / (t − β) − Σ_{s(β) = 0} r(β) · θ′ / θ`

for any `θ` with `θ′ / θ = e` (`θ = 1` below a logarithm, `θ = t` below an exponential), and every
`r(β)` is a constant. In the terms of `VerifiedRisch.Spec` this is `Holds (b / s) 0` for the two
log terms `(s, r, t − z)` and `(s, −r, θ)` (`holds_residueLogs`).

No resultant, factorization or arithmetic with algebraic numbers is involved: the roots `β` stay
implicit. The identity and the constancy are RTB's `rootSum_explicit`; this file restates them in
our specification.
-/

universe u

open Polynomial Differential

namespace VerifiedRisch

variable {K : Type u} [Field K] [Differential K]

/-- The log terms of the residue form, over `K(t)`: `(s, r, t − z)` and `(s, −r, θ)`. -/
noncomputable def residueLogs (s r : K[X]) (θ : RatFunc K) : List (LogPoly (RatFunc K)) :=
  [⟨s.map (algebraMap K (RatFunc K)), r.map (algebraMap K (RatFunc K)), C RatFunc.X - X⟩,
   ⟨s.map (algebraMap K (RatFunc K)), -r.map (algebraMap K (RatFunc K)), C θ⟩]

omit [Differential K] in
lemma aeval_ratFuncX (p : K[X]) :
    aeval (RatFunc.X : RatFunc K) p = algebraMap K[X] (RatFunc K) p := by
  rw [← RatFunc.algebraMap_X, aeval_algebraMap_apply, aeval_X_left_apply]

/-- **The residue form of the log part is correct.** -/
theorem holds_residueLogs [CharZero K] (η e : K) (θ : RatFunc K)
    (hθ : letI := ratFuncOfDeriv (C η + C e * X); logDeriv θ = algebraMap K (RatFunc K) e)
    (s b r : K[X]) (hsep : s.Separable) (hdeg : b.degree < s.degree)
    (hr : s ∣ r * (mapCoeffs s + (C η + C e * X) * derivative s) - b)
    (hT : s ∣ residueTest r s) :
    letI := ratFuncOfDeriv (C η + C e * X)
    Holds (algebraMap K[X] (RatFunc K) b / algebraMap K[X] (RatFunc K) s) 0
      (residueLogs s r θ) := by
  let := ratFuncOfDeriv (C η + C e * X)
  have hDA : DifferentialAlgebra K (RatFunc K) := differentialAlgebra_ratFuncOfDeriv _
  intro E _ _ _ _ hcard
  let : Algebra K E := ((algebraMap (RatFunc K) E).comp (algebraMap K (RatFunc K))).toAlgebra
  have : IsScalarTower K (RatFunc K) E := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : DifferentialAlgebra K E := ⟨fun a ↦ by
    change (algebraMap (RatFunc K) E (algebraMap K (RatFunc K) a))′ =
      algebraMap (RatFunc K) E (algebraMap K (RatFunc K) a′)
    rw [deriv_algebraMap, deriv_algebraMap]⟩
  -- the polynomials of the log terms, mapped to `E`
  have hmap : ∀ p : K[X], (p.map (algebraMap K (RatFunc K))).map (algebraMap (RatFunc K) E) =
      p.map (algebraMap K E) := fun p ↦ by rw [Polynomial.map_map]; rfl
  have hroots : ∀ l ∈ residueLogs s r θ, l.roots E = (s.map (algebraMap K E)).roots := by
    intro l hl
    simp only [residueLogs, List.mem_cons, List.mem_nil_iff, or_false] at hl
    rcases hl with rfl | rfl <;> exact congrArg Polynomial.roots (hmap s)
  have hsplit : (s.map (algebraMap K E)).Splits := by
    have h := hcard _ (List.mem_cons_self ..)
    rw [hroots _ (List.mem_cons_self ..)] at h
    rw [splits_iff_card_roots, h]
    simp [natDegree_map]
  have ht : (RatFunc.X : RatFunc K)′ =
      algebraMap K (RatFunc K) η + algebraMap K (RatFunc K) e * RatFunc.X := by
    rw [ratFuncOfDeriv_X]
    simp [RatFunc.algebraMap_C, RatFunc.algebraMap_X]
  have hst : aeval (RatFunc.X : RatFunc K) s ≠ 0 := by
    rw [aeval_ratFuncX]
    exact RatFunc.algebraMap_ne_zero hsep.ne_zero
  classical
  obtain ⟨hconst, heq⟩ := rootSum_explicit (L := E) RatFunc.X η e ht s b r hsep hst hdeg hr hT
    hsplit
  rw [aeval_ratFuncX, aeval_ratFuncX] at heq
  have hnd := nodup_roots (hsep.map (f := algebraMap K E))
  have hsum : ∀ g : E → E, ((s.map (algebraMap K E)).roots.map g).sum =
      ∑ α ∈ (s.map (algebraMap K E)).roots.toFinset, g α := fun g ↦ by
    rw [Finset.sum_eq_multiset_sum, Multiset.toFinset_val, Multiset.dedup_eq_self.2 hnd]
  have hlogθ : logDeriv (algebraMap (RatFunc K) E θ) = algebraMap K E e := by
    rw [logDeriv_algebraMap, hθ]; rfl
  have heval : ∀ (p : K[X]) (γ : E),
      ((p.map (algebraMap K (RatFunc K))).map (algebraMap (RatFunc K) E)).eval γ = aeval γ p :=
    fun p γ ↦ by rw [hmap, eval_map_algebraMap]
  have hevalS : ∀ γ : E, ((C RatFunc.X - X : (RatFunc K)[X]).map
      (algebraMap (RatFunc K) E)).eval γ = algebraMap (RatFunc K) E RatFunc.X - γ := fun γ ↦ by
    simp
  have hevalθ : ∀ γ : E, ((C θ : (RatFunc K)[X]).map (algebraMap (RatFunc K) E)).eval γ =
      algebraMap (RatFunc K) E θ := fun γ ↦ by simp
  refine ⟨?_, ?_⟩
  · intro l hl γ hγ
    rw [hroots l hl] at hγ
    have hγ' := (hconst γ (Multiset.mem_toFinset.2 hγ)).1
    simp only [residueLogs, List.mem_cons, List.mem_nil_iff, or_false] at hl
    rcases hl with rfl | rfl
    · rwa [heval]
    · rw [Polynomial.map_neg, eval_neg, heval, Derivation.map_neg, hγ', neg_zero]
  · have h1 : (residueLogs s r θ).map (fun l ↦ l.value E) =
        [∑ α ∈ (s.map (algebraMap K E)).roots.toFinset,
            aeval α r * logDeriv (algebraMap (RatFunc K) E RatFunc.X - α),
          -((∑ α ∈ (s.map (algebraMap K E)).roots.toFinset, aeval α r) * algebraMap K E e)] := by
      simp only [residueLogs, List.map_cons, List.map_nil, LogPoly.value]
      rw [hroots _ (List.mem_cons_self ..), hroots _ (by simp [residueLogs]), hsum, hsum]
      simp only [Polynomial.map_neg, eval_neg, heval, hevalS, hevalθ, hlogθ, neg_mul,
        Finset.sum_neg_distrib, Finset.sum_mul]
    rw [h1, heq, map_zero, Derivation.map_zero]
    simp [sub_eq_add_neg]

end VerifiedRisch
