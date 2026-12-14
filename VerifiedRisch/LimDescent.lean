import VerifiedRisch.Descent

/-!
# Adjoining constants creates no new solutions of a limited-integration problem

`lim_descent`: let `F₀ ⊆ E` be differential fields of characteristic zero, `y` in `F₀(C)` (`C`
the constants of `E`) and `κ ∈ C`. If `y′ + f y = g + κ h` with `f, g, h ∈ F₀`, then
`y₀′ + f y₀ = g + e h` for some `y₀ ∈ F₀` and a constant `e ∈ F₀`.

This is what the polynomial part at a primitive level needs: there, `y′ = A − κ η` with an
unknown constant `κ` (Bronstein's limited integration). As in `VerifiedRisch.Descent`, the proof
adjoins one constant `x` at a time:
* `x` algebraic: reduce modulo the minimal polynomial and take constant coefficients;
* `x` transcendental: evaluate at a natural number `n` that is no pole. Since `x` and `n` are
  both constants, evaluation commutes with the derivation.
-/

open Polynomial Differential IntermediateField

namespace VerifiedRisch

variable {E : Type*} [Field E] [Differential E]

section Simple

variable {K : Type*} [Field K] [Differential K] [Algebra K E] [DifferentialAlgebra K E]

omit [Differential E] [Differential K] [DifferentialAlgebra K E] in
/-- A polynomial of degree below that of `minpoly x` vanishing at `x` is zero. -/
lemma eq_zero_of_aeval_of_natDegree_lt {x : E} (hint : IsIntegral K x) {F : K[X]}
    (hF : aeval x F = 0) (hd : F.natDegree < (minpoly K x).natDegree) : F = 0 := by
  by_contra hne
  have := minpoly.degree_le_of_ne_zero K x hne hF
  rw [degree_eq_natDegree (minpoly.ne_zero hint), degree_eq_natDegree hne] at this
  exact absurd (WithBot.coe_le_coe.1 this) (not_le.2 hd)

/-- Algebraic case of `lim_descent_simple`. -/
lemma lim_descent_algebraic {x : E} (hx : x′ = 0) (halg : IsAlgebraic K x) (f g h : K)
    (P Q : K[X]) (hκ : (aeval x Q)′ = 0)
    (heq : (aeval x P)′ + algebraMap K E f * aeval x P =
      algebraMap K E g + aeval x Q * algebraMap K E h) :
    ∃ y e : K, e′ = 0 ∧ y′ + f * y = g + e * h := by
  have hint := halg.isIntegral
  set m := minpoly K x
  have hm : m.Monic := minpoly.monic hint
  have hdm : 0 < m.natDegree := minpoly.natDegree_pos hint
  have hred : ∀ P : K[X], aeval x (P %ₘ m) = aeval x P := fun P ↦ by
    conv_rhs => rw [← modByMonic_add_div P m]
    rw [map_add, map_mul, minpoly.aeval, zero_mul, add_zero]
  have hlt : ∀ P : K[X], (P %ₘ m).natDegree < m.natDegree := fun P ↦
    natDegree_modByMonic_lt _ hm (minpoly.ne_one K x)
  set R := P %ₘ m
  set S := Q %ₘ m
  -- the constant `κ = S(x)` has constant coefficients
  have hS : mapCoeffs S = 0 := eq_zero_of_aeval_of_natDegree_lt hint
    (by rw [← deriv_aeval_const hx, hred, hκ]) (lt_of_le_of_lt (natDegree_mapCoeffs_le S) (hlt Q))
  set F := mapCoeffs R + C f * R - C g - S * C h
  have hF : aeval x F = 0 := by
    have hR : aeval x R = aeval x P := hred P
    have hS' : aeval x S = aeval x Q := hred Q
    simp only [F, map_sub, map_add, map_mul, aeval_C, ← deriv_aeval_const hx]
    rw [hR, hS', heq]; ring
  have hFd : F.natDegree < m.natDegree := by
    refine lt_of_le_of_lt (natDegree_sub_le _ _) (max_lt (lt_of_le_of_lt (natDegree_sub_le _ _)
      (max_lt (lt_of_le_of_lt (natDegree_add_le _ _) (max_lt (lt_of_le_of_lt
        (natDegree_mapCoeffs_le R) (hlt P)) (lt_of_le_of_lt (natDegree_C_mul_le _ _) (hlt P))))
        (by rw [natDegree_C]; exact hdm))) (lt_of_le_of_lt (natDegree_mul_C_le _ _) (hlt Q)))
  have hF0 := eq_zero_of_aeval_of_natDegree_lt hint hF hFd
  refine ⟨R.coeff 0, S.coeff 0, ?_, ?_⟩
  · have := congrArg (coeff · 0) hS
    simpa [coeff_mapCoeffs] using this
  · have := congrArg (coeff · 0) hF0
    simp only [F, coeff_sub, coeff_add, coeff_mapCoeffs, coeff_C_mul, coeff_C_zero, coeff_mul_C,
      coeff_zero] at this
    linear_combination this

/-- At a constant `c` of `K`, the derivative of `P(c)` is `P^D(c)`. -/
lemma deriv_eval_const {c : K} (hc : c′ = 0) (P : K[X]) : (P.eval c)′ = (mapCoeffs P).eval c := by
  let _ : DifferentialAlgebra K K := ⟨fun _ ↦ rfl⟩
  have := deriv_aeval_eq (A := K) c P
  simpa [hc, coe_aeval_eq_eval] using this

/-- Transcendental case of `lim_descent_simple`. -/
lemma lim_descent_transcendental [CharZero K] {x : E} (hx : x′ = 0) (htr : Transcendental K x)
    (f g h : K) (P Q S T : K[X]) (hQ : Q ≠ 0) (hT : T ≠ 0)
    (hκ : (aeval x S / aeval x T)′ = 0)
    (heq : (aeval x P / aeval x Q)′ + algebraMap K E f * (aeval x P / aeval x Q) =
      algebraMap K E g + aeval x S / aeval x T * algebraMap K E h) :
    ∃ y e : K, e′ = 0 ∧ y′ + f * y = g + e * h := by
  have hinj : ∀ p : K[X], aeval x p = 0 → p = 0 := fun p hp ↦ by
    by_contra hne; exact htr ⟨p, hne, hp⟩
  have hQx : aeval x Q ≠ 0 := fun h0 ↦ hQ (hinj _ h0)
  have hTx : aeval x T ≠ 0 := fun h0 ↦ hT (hinj _ h0)
  -- polynomial identities
  have I1 : mapCoeffs S * T - S * mapCoeffs T = 0 := by
    apply hinj
    rw [Derivation.leibniz_div, smul_eq_mul, smul_eq_mul, deriv_aeval_const hx,
      deriv_aeval_const hx] at hκ
    simp only [map_sub, map_mul]
    have := (mul_eq_zero.1 hκ).resolve_left (pow_ne_zero _ (inv_ne_zero hTx))
    linear_combination this
  have I2 : T * (mapCoeffs P * Q - P * mapCoeffs Q + C f * P * Q) =
      Q ^ 2 * (C g * T + S * C h) := by
    rw [← sub_eq_zero]
    apply hinj
    rw [Derivation.leibniz_div, smul_eq_mul, smul_eq_mul, deriv_aeval_const hx,
      deriv_aeval_const hx] at heq
    simp only [map_sub, map_add, map_mul, map_pow, aeval_C]
    field_simp at heq
    linear_combination heq
  -- a natural number that is no pole
  obtain ⟨n, hn⟩ : ∃ n : ℕ, (Q * T).eval (n : K) ≠ 0 := by
    by_contra hall
    push Not at hall
    refine mul_ne_zero hQ hT (eq_zero_of_infinite_isRoot _ ?_)
    exact Set.infinite_of_injective_forall_mem Nat.cast_injective fun n ↦ hall n
  rw [eval_mul] at hn
  have hQc := left_ne_zero_of_mul hn
  have hTc := right_ne_zero_of_mul hn
  have hc : (n : K)′ = 0 := by simp
  refine ⟨P.eval (n : K) / Q.eval (n : K), S.eval (n : K) / T.eval (n : K), ?_, ?_⟩
  · rw [Derivation.leibniz_div, smul_eq_mul, smul_eq_mul, deriv_eval_const hc,
      deriv_eval_const hc]
    have := congrArg (eval (n : K)) I1
    simp only [eval_sub, eval_mul, eval_zero] at this
    rw [smul_eq_mul]
    linear_combination (eval (n : K) T)⁻¹ ^ 2 * this
  · rw [Derivation.leibniz_div, smul_eq_mul, smul_eq_mul, deriv_eval_const hc,
      deriv_eval_const hc]
    have := congrArg (eval (n : K)) I2
    simp only [eval_sub, eval_add, eval_mul, eval_pow, eval_C] at this
    field_simp
    linear_combination this

omit [Differential E] [Differential K] [DifferentialAlgebra K E] in
/-- An element of `K(x)`, `x` transcendental, as a fraction with nonzero denominator. -/
lemma exists_frac_of_mem {x : E} {y : E} (hy : y ∈ K⟮x⟯) :
    ∃ P Q : K[X], Q ≠ 0 ∧ y = aeval x P / aeval x Q := by
  obtain ⟨r, s, rfl⟩ := (mem_adjoin_simple_iff K y).1 hy
  by_cases hs : s = 0
  · exact ⟨0, 1, one_ne_zero, by simp [hs]⟩
  · exact ⟨r, s, hs, rfl⟩

/-- **Adjoining one constant creates no new solutions** of `y′ + f y = g + κ h`. -/
theorem lim_descent_simple [CharZero K] {x : E} (hx : x′ = 0) (f g h : K) {y κ : E}
    (hy : y ∈ K⟮x⟯) (hκm : κ ∈ K⟮x⟯) (hκ : κ′ = 0)
    (heq : y′ + algebraMap K E f * y = algebraMap K E g + κ * algebraMap K E h) :
    ∃ y₀ e : K, e′ = 0 ∧ y₀′ + f * y₀ = g + e * h := by
  classical
  by_cases halg : IsAlgebraic K x
  · rw [← IntermediateField.mem_toSubalgebra,
      IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic halg,
      Algebra.adjoin_singleton_eq_range_aeval] at hy hκm
    obtain ⟨P, rfl⟩ := hy
    obtain ⟨Q, rfl⟩ := hκm
    exact lim_descent_algebraic hx halg f g h P Q hκ heq
  · obtain ⟨P, Q, hQ, rfl⟩ := exists_frac_of_mem hy
    obtain ⟨S, T, hT, rfl⟩ := exists_frac_of_mem hκm
    exact lim_descent_transcendental hx halg f g h P Q S T hQ hT hκ heq

end Simple

section Many

variable {F₀ : Type*} [Field F₀] [Differential F₀] [Algebra F₀ E] [DifferentialAlgebra F₀ E]
  [CharZero E]

/-- **Adjoining constants creates no new solutions of a limited-integration problem**: a
solution `y ∈ F₀(C)`, `κ ∈ C` of `y′ + f y = g + κ h` with `f, g, h ∈ F₀` gives one in `F₀`. -/
theorem lim_descent [CharZero F₀] (f g h : F₀) {y κ : E}
    (hy : y ∈ IntermediateField.adjoin F₀ {c : E | c′ = 0}) (hκ : κ′ = 0)
    (heq : y′ + algebraMap F₀ E f * y = algebraMap F₀ E g + κ * algebraMap F₀ E h) :
    ∃ y₀ e : F₀, e′ = 0 ∧ y₀′ + f * y₀ = g + e * h := by
  classical
  obtain ⟨T, hT, hyT⟩ := exists_finset_of_mem_adjoin hy
  let T' := insert κ T
  have hT' : (T' : Set E) ⊆ {c : E | c′ = 0} := by
    intro z hz
    rcases Finset.mem_insert.1 hz with rfl | hz
    · exact hκ
    · exact hT hz
  let P : IntermediateField F₀ E → Prop := fun M ↦ DerivClosed M ∧
    ∀ y ∈ M, ∀ κ ∈ M, κ′ = 0 →
      y′ + algebraMap F₀ E f * y = algebraMap F₀ E g + κ * algebraMap F₀ E h →
        ∃ y₀ e : F₀, e′ = 0 ∧ y₀′ + f * y₀ = g + e * h
  have hP : P (IntermediateField.adjoin F₀ (T' : Set E)) := by
    refine IntermediateField.induction_on_adjoin_finset T' P ⟨derivClosed_bot, ?_⟩ ?_
    · intro y hy κ hκm hκ heq
      obtain ⟨y₀, rfl⟩ := IntermediateField.mem_bot.1 hy
      obtain ⟨e, rfl⟩ := IntermediateField.mem_bot.1 hκm
      refine ⟨y₀, e, (algebraMap F₀ E).injective ?_, (algebraMap F₀ E).injective ?_⟩
      · rw [← deriv_algebraMap, hκ, map_zero]
      · rw [map_add, map_mul, ← deriv_algebraMap, heq, map_add, map_mul]
    · intro M x hxT ⟨hM, hdesc⟩
      have hx : x′ = 0 := hT' hxT
      refine ⟨derivClosed_adjoin_const hM hx, fun y hy κ hκm hκ heq ↦ ?_⟩
      let _ := differentialOfDerivClosed hM
      have := differentialAlgebra_of_derivClosed hM
      have : CharZero M := charZero_of_injective_algebraMap (algebraMap F₀ M).injective
      rw [IntermediateField.mem_restrictScalars] at hy hκm
      obtain ⟨y₁, e₁, he₁, hy₁⟩ := lim_descent_simple hx (algebraMap F₀ M f)
        (algebraMap F₀ M g) (algebraMap F₀ M h) hy hκm hκ heq
      have h1 := congrArg (algebraMap M E) hy₁
      have h2 := congrArg (algebraMap M E) he₁
      simp only [map_add, map_mul, map_zero, IntermediateField.algebraMap_apply] at h1 h2
      exact hdesc y₁ y₁.2 e₁ e₁.2 h2 h1
  have hyT' : y ∈ IntermediateField.adjoin F₀ (T' : Set E) :=
    IntermediateField.adjoin.mono _ _ _ (Finset.coe_subset.2 (Finset.subset_insert _ _)) hyT
  have hκT' : κ ∈ IntermediateField.adjoin F₀ (T' : Set E) :=
    IntermediateField.subset_adjoin _ _ (Finset.mem_coe.2 (Finset.mem_insert_self _ _))
  exact hP.2 y hyT' κ hκT' hκ heq

end Many

end VerifiedRisch
