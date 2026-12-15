import VerifiedRisch.NfShift

/-!
# The gcd with an irreducible factor of the norm is linear at a root

Trager's lemma, in the form the root finder needs. Let the conjugates of `Q_s` be pairwise coprime
and separable (`conjProd f Q s` separable), `γ ∈ NF f` a root of `Q_s` and `g ∈ ℚ[z]` irreducible
with `g(γ) = 0`. Then every gcd of `Q_s` and `g` over `NF f` has degree one and the root `γ`
(`gcd_linear`).

Proof: a second root `ρ` of the gcd, in `E`, is a root of `g`, so a conjugate of `φ₀(γ)` over `ℚ`.
An automorphism `τ` of `E` with `τ φ₀(γ) = ρ` gives a second embedding `τ ∘ φ₀`, and then `ρ` is a
root of two different conjugates of `Q_s`, which are coprime. `ρ = φ₀(γ)` is excluded because `g`
is separable.
-/

open Polynomial CPoly

namespace VerifiedRisch.Nf

variable (f : CPoly ℚ) [hf : Fact (Irreducible (toPoly f))]

lemma sig_comp (τ : E →ₐ[ℚ] E) (φ : A f →ₐ[ℚ] E) (x : NFK.NF f) :
    sig f (τ.comp φ) x = τ (sig f φ x) := rfl

lemma sig_algebraMap (φ : A f →ₐ[ℚ] E) :
    (sig f φ).comp (algebraMap ℚ (NFK.NF f)) = algebraMap ℚ E := RingHom.ext_rat _ _

/-- Two different conjugates of `Q_s` are coprime when their product is separable. -/
lemma coprime_conj {Q : CPoly (NFK.NF f)} {s : ℕ} (hsep : (conjProd f Q s).Separable)
    {φ ψ : A f →ₐ[ℚ] E} (h : φ ≠ ψ) :
    IsCoprime ((toPoly (qShift f Q s)).map (sig f φ)) ((toPoly (qShift f Q s)).map (sig f ψ)) := by
  classical
  rw [conjProd, ← Finset.mul_prod_erase _ _ (Finset.mem_univ φ),
    ← Finset.mul_prod_erase _ _ (Finset.mem_erase.2 ⟨h.symm, Finset.mem_univ ψ⟩), ← mul_assoc]
    at hsep
  exact (hsep.of_mul_left).isCoprime

/-- **Trager's lemma at a root.** -/
theorem gcd_linear {Q : CPoly (NFK.NF f)} {s : ℕ} (hsep : (conjProd f Q s).Separable)
    {γ : NFK.NF f} (hγ : (toPoly (qShift f Q s)).eval γ = 0)
    {g : ℚ[X]} (hg : Irreducible g) (hgγ : aeval γ g = 0)
    {h : (NFK.NF f)[X]} (hhP : h ∣ toPoly (qShift f Q s)) (hhG : h ∣ g.map (algebraMap ℚ _))
    (hdiv : ∀ k, k ∣ toPoly (qShift f Q s) → k ∣ g.map (algebraMap ℚ _) → k ∣ h) :
    h.natDegree = 1 ∧ h.eval γ = 0 := by
  classical
  set P := toPoly (qShift f Q s) with hP
  set G := g.map (algebraMap ℚ (NFK.NF f)) with hG
  have hGγ : G.eval γ = 0 := by rw [hG, eval_map_algebraMap]; exact hgγ
  have hXh : X - C γ ∣ h := hdiv _ (dvd_iff_isRoot.2 hγ) (dvd_iff_isRoot.2 hGγ)
  have hG0 : G ≠ 0 := (Polynomial.map_ne_zero hg.ne_zero)
  have hh0 : h ≠ 0 := fun h0 ↦ hG0 (zero_dvd_iff.1 (h0 ▸ hhG))
  refine ⟨?_, dvd_iff_isRoot.1 hXh⟩
  obtain ⟨h₂, rfl⟩ := hXh
  have h₂0 : h₂ ≠ 0 := right_ne_zero_of_mul hh0
  rw [natDegree_mul (X_sub_C_ne_zero γ) h₂0, natDegree_X_sub_C]
  by_contra hdeg
  have hpos : 0 < h₂.natDegree := by omega
  -- one embedding `φ₀`
  have hcard : 0 < Fintype.card (A f →ₐ[ℚ] E) := by
    rw [card_emb]; exact Irreducible.natDegree_pos hf.out
  obtain ⟨φ₀⟩ := Fintype.card_pos_iff.1 hcard
  set σ₀ := sig f φ₀ with hσ₀
  set γ₀ := σ₀ γ with hγ₀
  -- a root `ρ` of `σ₀(h₂)`
  obtain ⟨ρ, hρ⟩ := IsAlgClosed.exists_root (h₂.map σ₀)
    (by rw [degree_map]; exact (degree_pos_of_ne_zero_of_nonunit h₂0
      (fun hu ↦ by rw [natDegree_eq_zero_of_isUnit hu] at hpos; omega)).ne')
  have hGE : G.map σ₀ = g.map (algebraMap ℚ E) := by rw [hG, map_map, sig_algebraMap]
  have hdvdG : (X - C γ₀) * h₂.map σ₀ ∣ g.map (algebraMap ℚ E) := by
    rw [← hGE, ← map_X (f := σ₀), ← map_C, ← Polynomial.map_sub, ← Polynomial.map_mul]
    exact map_dvd σ₀ hhG
  have hdvdP : (X - C γ₀) * h₂.map σ₀ ∣ P.map σ₀ := by
    rw [← map_X (f := σ₀), ← map_C, ← Polynomial.map_sub, ← Polynomial.map_mul]
    exact map_dvd σ₀ hhP
  have hρG : aeval ρ g = 0 := by
    rw [aeval_def, eval₂_eq_eval_map]
    exact dvd_iff_isRoot.1 ((dvd_iff_isRoot.2 hρ).trans ((dvd_mul_left _ _).trans hdvdG))
  have hρP : (P.map σ₀).eval ρ = 0 :=
    dvd_iff_isRoot.1 ((dvd_iff_isRoot.2 hρ).trans ((dvd_mul_left _ _).trans hdvdP))
  have hPγ₀ : (P.map σ₀).eval γ₀ = 0 := by rw [hγ₀, eval_map, eval₂_at_apply, hγ, map_zero]
  have hγ₀G : aeval γ₀ g = 0 := by
    rw [aeval_def, eval₂_eq_eval_map, ← hGE, hγ₀, eval_map, eval₂_at_apply, hGγ, map_zero]
  -- `ρ ≠ γ₀`, as `g` is separable
  have hρne : ρ ≠ γ₀ := by
    intro he
    have hsepg : (g.map (algebraMap ℚ E)).Separable := hg.separable.map
    have hsq := hsepg.squarefree
    have hXρ : X - C γ₀ ∣ h₂.map σ₀ := dvd_iff_isRoot.2 (he ▸ hρ)
    exact not_isUnit_X_sub_C γ₀ (hsq _ ((mul_dvd_mul_left _ hXρ).trans hdvdG))
  -- `ρ` and `γ₀` are conjugate over `ℚ`
  have hint : IsIntegral ℚ ρ := (Algebra.IsAlgebraic.isAlgebraic ρ).isIntegral
  have hconj : IsConjRoot ℚ ρ γ₀ := by
    refine isConjRoot_of_aeval_eq_zero hint ?_
    obtain ⟨k, hk⟩ := (minpoly.irreducible hint).dvd_symm hg (minpoly.dvd ℚ ρ hρG)
    rw [hk, map_mul, hγ₀G, zero_mul]
  obtain ⟨τ, hτ⟩ := hconj.exists_algEquiv
  set φ₁ := (τ : E →ₐ[ℚ] E).comp φ₀ with hφ₁
  have hne : φ₀ ≠ φ₁ := by
    intro he
    have h1 : sig f φ₁ γ = sig f φ₀ γ := by rw [← he]
    rw [sig_comp] at h1
    exact hρne (hτ.symm.trans h1)
  have hmap₁ : P.map (sig f φ₁) = (P.map σ₀).map (τ : E →+* E) := by
    rw [map_map]; rfl
  have hρP₁ : (P.map (sig f φ₁)).eval ρ = 0 := by
    rw [hmap₁, ← hτ, eval_map, show τ γ₀ = (τ : E →+* E) γ₀ from rfl, eval₂_at_apply, hPγ₀,
      map_zero]
  have hcop := coprime_conj f hsep hne
  rw [Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed (k := E) E] at hcop
  rcases hcop ρ with h0 | h0 <;>
    simp only [aeval_def, Algebra.algebraMap_self, eval₂_id] at h0
  · exact h0 hρP
  · exact h0 hρP₁

end VerifiedRisch.Nf
