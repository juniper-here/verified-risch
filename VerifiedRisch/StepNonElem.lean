import VerifiedRisch.ExpPart
import VerifiedRisch.NotElementary

/-!
# The "not elementary" answers of the computable step

`normalPart` (primitive level) and `expNormalPart` (exponential level) answer `some none` when
the residue test fails. Then the integrand has no elementary integral, provided the level adds no
new constants (`normalPart_nonElem`, `expNormalPart_nonElem`). This is the other half of step 1.5:
with `normalPart_sound` and `expNormalPart_sound`, every answer of the step is proved.
-/

universe u

open Polynomial Differential

namespace VerifiedRisch

variable {α : Type*} {O : COps α} {K : Type u} [Field K] [Differential K] (M : CField α K O)

/-- **`some none` is correct at a primitive level** (`t′ = η`). -/
theorem normalPart_nonElem [CharZero K] (w A D : GPoly α) (θ : GFrac α) (η : K)
    (hw : GPoly.toPoly M w = C η)
    (hconst : letI := ratFuncOfDeriv (GPoly.toPoly M w)
      ∀ a : RatFunc K, a′ = 0 → a ∈ Set.range (algebraMap K (RatFunc K)))
    (h : normalPart O w A D θ = some none) :
    letI := ratFuncOfDeriv (GPoly.toPoly M w)
    ¬HasElementaryIntegral (GFrac.sem M (A, D)) := by
  let _ := ratFuncOfDeriv (GPoly.toPoly M w)
  simp only [normalPart] at h
  split at h
  · simp at h
  rename_i g q b₀ s r hcore
  by_cases ht : GPoly.residueCheck O w b₀ s = true
  · simp [ht] at h
  obtain ⟨hsq, -, hbez, hr, hf⟩ := normalCore_spec M w A D hcore
  have hT : ¬GPoly.toPoly M s ∣ residueTest (GPoly.toPoly M r) (GPoly.toPoly M s) := by
    rw [hr, ← GPoly.residueCheck_iff M w b₀ s hsq.ne_zero]; exact ht
  rw [hf]
  clear hf ht h hcore
  revert hconst hbez
  generalize GPoly.toPoly M w = W at *
  subst hw
  intro hconst hbez
  exact not_hasElementaryIntegral_prim η hconst _ _ _ _ hsq (by simpa [implicitDeriv] using hbez)
    hT _

/-- **`some none` is correct at an exponential level** (`t′ = e t`). -/
theorem expNormalPart_nonElem [CharZero K] (w A D : GPoly α) (θ : GFrac α) (e : K)
    (hw : GPoly.toPoly M w = C e * X)
    (hconst : letI := ratFuncOfDeriv (GPoly.toPoly M w)
      ∀ a : RatFunc K, a′ = 0 → a ∈ Set.range (algebraMap K (RatFunc K)))
    (hD : GPoly.toPoly M D ≠ 0)
    (h : expNormalPart O w A D θ = some none) :
    letI := ratFuncOfDeriv (GPoly.toPoly M w)
    ¬HasElementaryIntegral (GFrac.sem M (A, D)) := by
  set sp := GPoly.expSplit O A D with hsp
  simp only [expNormalPart, ← hsp] at h
  split at h
  · simp at h
  rename_i g q b₀ s r hcore
  by_cases hX0 : ((GPoly.splitX O s).1 != 0) = true
  · simp [hX0] at h
  by_cases ht : GPoly.residueCheck O w b₀ s = true
  · simp [hX0, ht] at h
  obtain ⟨hsq, -, hbez, hr, hf⟩ := normalCore_spec M w sp.1 sp.2.2.2 hcore
  have hs0 := hsq.ne_zero
  have hT : ¬GPoly.toPoly M s ∣ residueTest (GPoly.toPoly M r) (GPoly.toPoly M s) := by
    rw [hr, ← GPoly.residueCheck_iff M w b₀ s hs0]; exact ht
  -- `t ∤ s`
  have hXs : ¬X ∣ GPoly.toPoly M s := by
    have hk : (GPoly.splitX O s).1 = 0 := by simpa using hX0
    have := GPoly.toPoly_splitX M s
    rw [hk, pow_zero, one_mul] at this
    rw [this]
    exact GPoly.not_X_dvd_splitX M s hs0
  -- the integrand as `g′ + Bn / (s tᵏ)`
  obtain ⟨hA, hDk, -⟩ := GPoly.expSplit_spec M A D hD
  rw [← hsp] at hA hDk
  have hd₁ : GPoly.toPoly M sp.2.2.2 ≠ 0 := fun h0 ↦ hD (by rw [hDk, h0, mul_zero])
  set Bn := (GPoly.toPoly M q * GPoly.toPoly M s + GPoly.toPoly M b₀) * X ^ sp.2.2.1 +
    GPoly.toPoly M sp.2.1 * GPoly.toPoly M s with hBn
  have hf' : letI := ratFuncOfDeriv (GPoly.toPoly M w)
      GFrac.sem M (A, D) = (GFrac.sem M g)′ + algebraMap K[X] (RatFunc K) Bn /
      (algebraMap K[X] (RatFunc K) (GPoly.toPoly M s) * RatFunc.X ^ sp.2.2.1) := by
    have h1 : GFrac.sem M (A, D) = GFrac.sem M (sp.1, sp.2.2.2) +
        algebraMap K[X] (RatFunc K) (GPoly.toPoly M sp.2.1) / RatFunc.X ^ sp.2.2.1 := by
      simp only [GFrac.sem]
      rw [← hA, hDk]
      simp only [map_add, map_mul, map_pow, RatFunc.algebraMap_X]
      have hd' := RatFunc.algebraMap_ne_zero hd₁
      have hx : (RatFunc.X : RatFunc K) ^ sp.2.2.1 ≠ 0 := pow_ne_zero _ RatFunc.X_ne_zero
      generalize algebraMap K[X] (RatFunc K) (GPoly.toPoly M sp.2.2.2) = d at hd' ⊢
      generalize (RatFunc.X : RatFunc K) ^ sp.2.2.1 = x at hx ⊢
      field_simp
    rw [h1, hf, hBn]
    simp only [map_add, map_mul, map_pow, RatFunc.algebraMap_X]
    have hs' := RatFunc.algebraMap_ne_zero hs0
    have hx : (RatFunc.X : RatFunc K) ^ sp.2.2.1 ≠ 0 := pow_ne_zero _ RatFunc.X_ne_zero
    generalize algebraMap K[X] (RatFunc K) (GPoly.toPoly M s) = d at hs' ⊢
    generalize (RatFunc.X : RatFunc K) ^ sp.2.2.1 = x at hx ⊢
    field_simp
    ring
  have hBdvd : GPoly.toPoly M s ∣ Bn - GPoly.toPoly M b₀ * X ^ sp.2.2.1 :=
    ⟨GPoly.toPoly M q * X ^ sp.2.2.1 + GPoly.toPoly M sp.2.1, by rw [hBn]; ring⟩
  rw [hf']
  clear_value Bn sp
  clear hf hf' ht h hcore hA hDk hBn hd₁ hr hX0 hsp hD
  revert hconst hbez
  generalize GPoly.toPoly M w = W at *
  subst hw
  intro hconst hbez
  have hb2 : GPoly.toPoly M s ∣ GPoly.toPoly M r * (mapCoeffs (GPoly.toPoly M s) +
      C e * X * derivative (GPoly.toPoly M s)) - GPoly.toPoly M b₀ := by
    simpa [implicitDeriv] using hbez
  exact not_hasElementaryIntegral_exp e hconst Bn (GPoly.toPoly M b₀) (GPoly.toPoly M s)
    (GPoly.toPoly M r) sp.2.2.1 hsq hXs hBdvd hb2 hT (GFrac.sem M g)

end VerifiedRisch
