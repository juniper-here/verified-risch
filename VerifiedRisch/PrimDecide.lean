import VerifiedRisch.ExpIntegrate
import VerifiedRisch.StepNonElem
import RischTragerBronstein.Liouville.ResidueTestSufficient

/-!
# One logarithmic level, decided up to the polynomial part

`K(t)` with `t′ = η`, `η = u′/u` (`t = log u`), with no constants outside `K`.

* `normalPart_shape_prim`, `prim_elem_iff_poly`: once step 1.5 succeeds (the residue test
  passed), the integrand has an elementary integral exactly when its polynomial part `A(t)` has
  one (the log part is elementary, RTB's `hasElementaryIntegralIn_of_residueTest`).
* `prim_poly_eq`: for a chain `pᵢ′ + (i + 1) η pᵢ₊₁ = Aᵢ` (`1 ≤ i ≤ d`, `p_{d+1}` constant),
  `A = (Σ pᵢ tⁱ)′ + (A₀ − η p₁)`.
* `prim_poly_iff`: so then `A(t)` has an elementary integral exactly when `A₀ − η p₁ ∈ K` has
  one over `K` (`K(t)` is an elementary extension of `K`).

That an elementary integral forces a chain is `primChain_none` with RTB's `poly_of_lift_prim`.
-/

universe u

open Polynomial Differential

namespace VerifiedRisch

variable {K : Type u} [Field K] [Differential K]

/-- **The polynomial part as a derivative plus an element of `K`.** -/
theorem prim_poly_eq (η : K) (W : K[X]) (hW : W = C η) (A G : K[X]) (d : ℕ) (hA : A.degree < (d + 1 : ℕ))
    (hG : G.degree < (d + 2 : ℕ)) (hG0 : G.coeff 0 = 0) (htop : (G.coeff (d + 1))′ = 0)
    (hrec : ∀ i, 1 ≤ i → i ≤ d →
      (G.coeff i)′ + ((i + 1 : ℕ) : K) * η * G.coeff (i + 1) = A.coeff i) :
    letI := ratFuncOfDeriv W
    algebraMap K[X] (RatFunc K) A = (algebraMap K[X] (RatFunc K) G)′ +
      algebraMap K (RatFunc K) (A.coeff 0 - η * G.coeff 1) := by
  subst hW
  let _ := ratFuncOfDeriv (C η)
  have _ := differentialAlgebra_ratFuncOfDeriv (C η)
  have hX : (RatFunc.X : RatFunc K)′ = algebraMap K (RatFunc K) η := by
    rw [ratFuncOfDeriv_X, RatFunc.algebraMap_C, RatFunc.algebraMap_eq_C]
  have hsum := Curves.prim_sum_deriv (RatFunc.X : RatFunc K) (algebraMap K (RatFunc K) η) hX
    (fun i ↦ algebraMap K (RatFunc K) (A.coeff i)) (fun i ↦ algebraMap K (RatFunc K) (G.coeff i))
    d (fun i h1 h2 ↦ by
      have := congrArg (algebraMap K (RatFunc K)) (hrec i h1 h2)
      simp only [map_add, map_mul, map_natCast] at this
      rwa [deriv_algebraMap]) (by rw [deriv_algebraMap, htop, map_zero])
  rw [algebraMap_eq_sum A (d + 1) hA, algebraMap_eq_sum G (d + 2) hG,
    Finset.sum_range_succ' (fun i ↦ algebraMap K (RatFunc K) (G.coeff i) * RatFunc.X ^ i) (d + 1),
    hG0, map_zero, zero_mul, add_zero, hsum, map_sub, map_mul]
  ring

/-- Over `K(t)` with `t = log u`, an element of `K` has an elementary integral exactly when it
has one over `K`. -/
theorem hasElementaryIntegral_ratFunc_log_iff [CharZero K] (u : K) (hu : u ≠ 0) (c : K) :
    letI := ratFuncOfDeriv (C (logDeriv u))
    HasElementaryIntegral (algebraMap K (RatFunc K) c) ↔ HasElementaryIntegral c := by
  let _ := ratFuncOfDeriv (C (logDeriv u))
  have _ := differentialAlgebra_ratFuncOfDeriv (C (logDeriv u))
  exact ⟨fun h ↦ HasElementaryIntegral.of_extension (isElementaryExtension_log u hu).1 h,
    fun h ↦ h.over_ext _⟩

/-- **The polynomial part, decided by one integral in `K`.** -/
theorem prim_poly_iff [CharZero K] (u : K) (hu : u ≠ 0) (W : K[X]) (hW : W = C (logDeriv u))
    (A G : K[X]) (d : ℕ) (hA : A.degree < (d + 1 : ℕ))
    (hG : G.degree < (d + 2 : ℕ)) (hG0 : G.coeff 0 = 0) (htop : (G.coeff (d + 1))′ = 0)
    (hrec : ∀ i, 1 ≤ i → i ≤ d → (G.coeff i)′ + ((i + 1 : ℕ) : K) * logDeriv u *
      G.coeff (i + 1) = A.coeff i) :
    letI := ratFuncOfDeriv W
    HasElementaryIntegral (algebraMap K[X] (RatFunc K) A) ↔
      HasElementaryIntegral (A.coeff 0 - logDeriv u * G.coeff 1) := by
  subst hW
  let _ := ratFuncOfDeriv (C (logDeriv u))
  rw [prim_poly_eq _ _ rfl A G d hA hG hG0 htop hrec, ← hasElementaryIntegral_ratFunc_log_iff u hu]
  constructor
  · intro h
    have := h.add (hasElementaryIntegral_of_deriv (-algebraMap K[X] (RatFunc K) G))
    rwa [map_neg, add_comm, ← add_assoc, neg_add_cancel, zero_add] at this
  · exact fun h ↦ (hasElementaryIntegral_of_deriv _).add h

variable {α : Type*} {O : COps α} (M : CField α K O)

/-- **The shape left by `normalPart`**, with the residue test passed. -/
theorem normalPart_shape (w A D : GPoly α) (θ : GFrac α) {g : GFrac α}
    {logs : List (LogTerm (GFrac α))} {q : GPoly α}
    (h : normalPart O w A D θ = some (some (g, logs, q))) :
    letI := ratFuncOfDeriv (GPoly.toPoly M w)
    ∃ b₀ s r : K[X], Squarefree s ∧ b₀.degree < s.degree ∧
      s ∣ r * implicitDeriv (GPoly.toPoly M w) s - b₀ ∧ s ∣ residueTest r s ∧
      GFrac.sem M (A, D) = (GFrac.sem M g)′ + algebraMap K[X] (RatFunc K) (GPoly.toPoly M q) +
        algebraMap K[X] (RatFunc K) b₀ / algebraMap K[X] (RatFunc K) s := by
  simp only [normalPart] at h
  split at h
  · simp at h
  rename_i g' q' b₀ s r hcore
  by_cases ht : GPoly.residueCheck O w b₀ s = true
  swap; · simp [ht] at h
  simp only [ht, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, -, rfl⟩ := h
  obtain ⟨hsq, hdeg, hbez, hr, hf⟩ := normalCore_spec M w A D hcore
  refine ⟨_, _, _, hsq, hdeg, hbez, ?_, hf⟩
  rw [hr, ← GPoly.residueCheck_iff M w b₀ s hsq.ne_zero]; exact ht

/-- A log part with constant residues is elementary (`t′ = η`). -/
theorem prim_logPart_elem [CharZero K] (η : K) (s b r : K[X]) (hsq : Squarefree s)
    (hdeg : b.degree < s.degree)
    (hbez : s ∣ r * implicitDeriv (C η) s - b) (hT : s ∣ residueTest r s) :
    letI := ratFuncOfDeriv (C η)
    HasElementaryIntegralIn (algebraMap K[X] (RatFunc K) b / algebraMap K[X] (RatFunc K) s) := by
  let _ := ratFuncOfDeriv (C η)
  have _ := differentialAlgebra_ratFuncOfDeriv (C η)
  have haev : ∀ P : K[X], aeval (RatFunc.X : RatFunc K) P = algebraMap K[X] (RatFunc K) P :=
    fun P ↦ by rw [← RatFunc.algebraMap_X, aeval_algebraMap_apply, aeval_X_left_apply]
  have := hasElementaryIntegralIn_of_residueTest (RatFunc.X : RatFunc K) η 0
    (by rw [ratFuncOfDeriv_X, map_zero, zero_mul, add_zero, RatFunc.algebraMap_C,
      RatFunc.algebraMap_eq_C]) 1 one_ne_zero (by rw [logDeriv_one, map_zero]) s b r
    (PerfectField.separable_iff_squarefree.2 hsq)
    (by rw [haev]; exact RatFunc.algebraMap_ne_zero hsq.ne_zero) hdeg
    (by simpa [implicitDeriv] using hbez) hT
  rwa [haev, haev] at this

/-- **After step 1.5, only the polynomial part matters** (`t′ = η`). -/
theorem prim_elem_iff_poly [CharZero K] (w A D : GPoly α) (θ : GFrac α) (η : K)
    (hw : GPoly.toPoly M w = C η) {g : GFrac α} {logs : List (LogTerm (GFrac α))} {q : GPoly α}
    (h : normalPart O w A D θ = some (some (g, logs, q))) :
    letI := ratFuncOfDeriv (GPoly.toPoly M w)
    HasElementaryIntegral (GFrac.sem M (A, D)) ↔
      HasElementaryIntegral (algebraMap K[X] (RatFunc K) (GPoly.toPoly M q)) := by
  obtain ⟨b₀, s, r, hsq, hdeg, hbez, hT, hf⟩ := normalPart_shape M w A D θ h
  revert hbez hf hw
  generalize GPoly.toPoly M w = W
  intro hw
  subst hw
  intro hbez hf
  let _ := ratFuncOfDeriv (C η)
  have _ := differentialAlgebra_ratFuncOfDeriv (C η)
  have hlog := prim_logPart_elem η s b₀ r hsq hdeg hbez hT
  rw [hf]
  constructor
  · intro hf'
    have := hf'.sub_in hlog
    have := this.add (hasElementaryIntegral_of_deriv (-GFrac.sem M g))
    rwa [map_neg, add_sub_cancel_right, add_comm, ← add_assoc, neg_add_cancel, zero_add] at this
  · intro hq
    exact ((hasElementaryIntegral_of_deriv _).add hq).add_in hlog

end VerifiedRisch
