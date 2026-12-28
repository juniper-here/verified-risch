import VerifiedRisch.ExpDecide
import VerifiedRisch.ExpPart

/-!
# What step 1.5 leaves at an exponential level, and what it means

* `holds_map`, `holds_add`, `holds_deriv`: answers in the sense of `Holds` can be read in an
  extension and added.
* `expNormalPart_shape`: when `expNormalPart` succeeds, the integrand is
  `g′ + Λ(t)/tᵏ + b₀/s` with `Λ = q tᵏ + v` and the residue test passed.
* `expNormalPart_decides`: then the integrand has an elementary integral exactly when every Risch
  equation `y′ + (j − k) u′ y = Λⱼ` (`j ≠ k`) has a solution in `K` and `Λₖ` has an elementary
  integral over `K` (`exp_decides`).
-/

universe u

open Polynomial Differential

namespace VerifiedRisch

section HoldsAlg

/-- A log term over `K`, read over an extension `L`. -/
noncomputable def LogPoly.mapAlg {K L : Type*} [Field K] [Field L] [Algebra K L]
    (l : LogPoly K) : LogPoly L :=
  ⟨l.R.map (algebraMap K L), l.C.map (algebraMap K L), l.S.map (algebraMap K L)⟩

variable {K L : Type u} [Field K] [Differential K] [Field L] [Differential L] [Algebra K L]
  [DifferentialAlgebra K L]

/-- An answer over `K` is an answer over any differential extension `L`. -/
theorem holds_map {f g : K} {logs : List (LogPoly K)} (h : Holds f g logs) :
    Holds (algebraMap K L f) (algebraMap K L g) (logs.map (LogPoly.mapAlg (L := L))) := by
  intro E _ _ _ _ hs
  let _ : Algebra K E := ((algebraMap L E).comp (algebraMap K L)).toAlgebra
  have hKE : ∀ a : K, algebraMap K E a = algebraMap L E (algebraMap K L a) := fun _ ↦ rfl
  have : DifferentialAlgebra K E :=
    ⟨fun a ↦ by rw [hKE, hKE, deriv_algebraMap, deriv_algebraMap]⟩
  have hmap : ∀ p : K[X], (p.map (algebraMap K L)).map (algebraMap L E) =
      p.map (algebraMap K E) := fun p ↦ by rw [Polynomial.map_map]; rfl
  have hroots : ∀ l : LogPoly K, (l.mapAlg (L := L)).roots E = l.roots E := fun l ↦ by
    simp only [LogPoly.roots, LogPoly.mapAlg, hmap]
  have hval : ∀ l : LogPoly K, (l.mapAlg (L := L)).value E = l.value E := fun l ↦ by
    simp only [LogPoly.value, hroots]
    simp only [LogPoly.mapAlg, hmap]
  obtain ⟨hc, he⟩ := h E fun l hl ↦ by
    have := hs _ (List.mem_map_of_mem hl)
    rw [hroots] at this
    simpa [LogPoly.mapAlg, natDegree_map] using this
  refine ⟨fun l hl γ hγ ↦ ?_, ?_⟩
  · obtain ⟨l₀, hl₀, rfl⟩ := List.mem_map.1 hl
    rw [hroots] at hγ
    simpa [LogPoly.mapAlg, hmap] using hc l₀ hl₀ γ hγ
  · rw [List.map_map]
    have : ((fun l : LogPoly L ↦ l.value E) ∘ LogPoly.mapAlg) = fun l : LogPoly K ↦ l.value E :=
      funext hval
    rw [this, ← hKE, ← hKE, he]

end HoldsAlg

section HoldsAdd

variable {F : Type u} [Field F] [Differential F]

/-- Answers add. -/
theorem holds_add {f₁ f₂ g₁ g₂ : F} {L₁ L₂ : List (LogPoly F)} (h₁ : Holds f₁ g₁ L₁)
    (h₂ : Holds f₂ g₂ L₂) : Holds (f₁ + f₂) (g₁ + g₂) (L₁ ++ L₂) := by
  intro E _ _ _ _ hs
  obtain ⟨hc₁, he₁⟩ := h₁ E fun l hl ↦ hs l (List.mem_append_left _ hl)
  obtain ⟨hc₂, he₂⟩ := h₂ E fun l hl ↦ hs l (List.mem_append_right _ hl)
  refine ⟨fun l hl ↦ (List.mem_append.1 hl).elim (hc₁ l) (hc₂ l), ?_⟩
  rw [map_add, map_add, he₁, he₂, List.map_append, List.sum_append, map_add]
  ring

/-- A derivative is its own answer. -/
theorem holds_deriv (h : F) : Holds h′ h [] := (holds_nil_iff _ _).2 rfl

end HoldsAdd

variable {α : Type*} {O : COps α} {K : Type u} [Field K] [Differential K] (M : CField α K O)

/-- Splitting off the power of `t` from a denominator. -/
lemma expSplit_sem (A D : GPoly α) (hD : GPoly.toPoly M D ≠ 0) :
    GFrac.sem M (A, D) = GFrac.sem M ((GPoly.expSplit O A D).1, (GPoly.splitX O D).2) +
      algebraMap K[X] (RatFunc K) (GPoly.toPoly M (GPoly.expSplit O A D).2.1) /
        RatFunc.X ^ (GPoly.splitX O D).1 := by
  obtain ⟨hA, hDk, -⟩ := GPoly.expSplit_spec M A D hD
  change _ = GFrac.sem M ((GPoly.expSplit O A D).1, (GPoly.expSplit O A D).2.2.2) +
    algebraMap K[X] (RatFunc K) (GPoly.toPoly M (GPoly.expSplit O A D).2.1) /
      RatFunc.X ^ (GPoly.expSplit O A D).2.2.1
  generalize GPoly.expSplit O A D = sp at hA hDk ⊢
  have hd₁ : GPoly.toPoly M sp.2.2.2 ≠ 0 := fun h0 ↦ hD (by rw [hDk, h0, mul_zero])
  simp only [GFrac.sem]
  rw [← hA, hDk]
  simp only [map_add, map_mul, map_pow, RatFunc.algebraMap_X]
  have hd' := RatFunc.algebraMap_ne_zero hd₁
  have hx : (RatFunc.X : RatFunc K) ^ sp.2.2.1 ≠ 0 := pow_ne_zero _ RatFunc.X_ne_zero
  generalize algebraMap K[X] (RatFunc K) (GPoly.toPoly M sp.2.2.2) = d at hd' ⊢
  generalize (RatFunc.X : RatFunc K) ^ sp.2.2.1 = x at hx ⊢
  field_simp

/-- **The shape left by `expNormalPart`.** -/
theorem expNormalPart_shape (w A D : GPoly α) (θ : GFrac α) (hD : GPoly.toPoly M D ≠ 0)
    {g : GFrac α} {logs : List (LogTerm (GFrac α))} {q v : GPoly α} {k : ℕ}
    (h : expNormalPart O w A D θ = some (some (g, logs, q, v, k))) :
    letI := ratFuncOfDeriv (GPoly.toPoly M w)
    ∃ b₀ s r : K[X], Squarefree s ∧ ¬X ∣ s ∧ b₀.degree < s.degree ∧
      s ∣ r * implicitDeriv (GPoly.toPoly M w) s - b₀ ∧ s ∣ residueTest r s ∧
      GFrac.sem M (A, D) = (GFrac.sem M g)′ +
        algebraMap K[X] (RatFunc K) (GPoly.toPoly M q * X ^ k + GPoly.toPoly M v) /
          RatFunc.X ^ k +
        algebraMap K[X] (RatFunc K) b₀ / algebraMap K[X] (RatFunc K) s := by
  let _ := ratFuncOfDeriv (GPoly.toPoly M w)
  set sp := GPoly.expSplit O A D with hsp
  simp only [expNormalPart, ← hsp] at h
  split at h
  · simp at h
  rename_i g' q' b₀ s r hcore
  by_cases hX0 : ((GPoly.splitX O s).1 != 0) = true
  · simp [hX0] at h
  by_cases ht : GPoly.residueCheck O w b₀ s = true
  swap; · simp [hX0, ht] at h
  simp only [hX0, ht, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, -, rfl, rfl, rfl⟩ := h
  obtain ⟨hsq, hdeg, hbez, hr, hf⟩ := normalCore_spec M w sp.1 sp.2.2.2 hcore
  have hs0 := hsq.ne_zero
  refine ⟨_, _, _, hsq, ?_, hdeg, hbez, ?_, ?_⟩
  · have hk : (GPoly.splitX O s).1 = 0 := by simpa using hX0
    have := GPoly.toPoly_splitX M s
    rw [hk, pow_zero, one_mul] at this
    rw [this]
    exact GPoly.not_X_dvd_splitX M s hs0
  · rw [hr, ← GPoly.residueCheck_iff M w b₀ s hs0]; exact ht
  · obtain ⟨hA, hDk, -⟩ := GPoly.expSplit_spec M A D hD
    rw [← hsp] at hA hDk
    have hd₁ : GPoly.toPoly M sp.2.2.2 ≠ 0 := fun h0 ↦ hD (by rw [hDk, h0, mul_zero])
    have h1 : GFrac.sem M (A, D) = GFrac.sem M (sp.1, sp.2.2.2) +
        algebraMap K[X] (RatFunc K) (GPoly.toPoly M sp.2.1) / RatFunc.X ^ sp.2.2.1 :=
      expSplit_sem M A D hD
    rw [h1, hf]
    simp only [map_add, map_mul, map_pow, RatFunc.algebraMap_X]
    have hx : (RatFunc.X : RatFunc K) ^ sp.2.2.1 ≠ 0 := pow_ne_zero _ RatFunc.X_ne_zero
    generalize (RatFunc.X : RatFunc K) ^ sp.2.2.1 = x at hx ⊢
    field_simp
    ring

/-- **What remains after `expNormalPart`, decided**: Risch equations in `K` and one integral
over `K`. -/
theorem expNormalPart_decides [CharZero K] (w A D : GPoly α) (θ : GFrac α) (u : K)
    (hw : GPoly.toPoly M w = C u′ * X)
    (hconst : letI := ratFuncOfDeriv (GPoly.toPoly M w)
      ∀ a : RatFunc K, a′ = 0 → a ∈ Set.range (algebraMap K (RatFunc K)))
    (hD : GPoly.toPoly M D ≠ 0)
    {g : GFrac α} {logs : List (LogTerm (GFrac α))} {q v : GPoly α} {k : ℕ}
    (h : expNormalPart O w A D θ = some (some (g, logs, q, v, k))) :
    letI := ratFuncOfDeriv (GPoly.toPoly M w)
    HasElementaryIntegral (GFrac.sem M (A, D)) ↔
      (∀ j, j ≠ k → ∃ y : K, y′ + ((j : K) - k) * u′ * y =
        (GPoly.toPoly M q * X ^ k + GPoly.toPoly M v).coeff j) ∧
      HasElementaryIntegral ((GPoly.toPoly M q * X ^ k + GPoly.toPoly M v).coeff k) := by
  obtain ⟨b₀, s, r, hsq, hXs, hdeg, hbez, hT, hf⟩ := expNormalPart_shape M w A D θ hD h
  revert hconst hbez hf hw
  generalize GPoly.toPoly M w = W
  intro hw
  subst hw
  intro hconst hbez hf
  rw [hf, exp_decides u hconst _ _ _ _ _ k hsq hXs hdeg (by simpa [implicitDeriv] using hbez)]
  exact and_iff_right hT

end VerifiedRisch
