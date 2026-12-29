import VerifiedRisch.NfShift

/-!
# The gcd with an irreducible factor of the norm is linear at a root

Trager's lemma, in the form the root finder needs. Let the conjugates of `Q_s` be pairwise coprime
and separable (`conjProd f Q s` separable), `γ ∈ NF f` a root of `Q_s` and `g ∈ ℚ[z]` irreducible
with `g(γ) = 0`. Then every gcd of `Q_s` and `g` over `NF f` has degree one and the root `γ`
(`gcd_linear`).

Proof: otherwise the gcd is `(z − γ) h₂` with `h₂` nonconstant, and `z − γ`, `h₂` are coprime because
`g` is separable. That contradicts `not_coprime_pair`.
-/

open Polynomial CPoly

namespace VerifiedRisch.Nf

variable (f : CPoly ℚ) [hf : Fact (Irreducible (toPoly f))]

lemma sig_algebraMap (φ : A f →ₐ[ℚ] E) :
    (sig f φ).comp (algebraMap ℚ (NFK.NF f)) = algebraMap ℚ E := RingHom.ext_rat _ _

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
  -- `X − γ` and `h₂` are coprime, as `g` is separable
  have hcop : IsCoprime (X - C γ) h₂ :=
    (Separable.of_dvd (hg.separable.map (f := algebraMap ℚ (NFK.NF f))) hhG).isCoprime
  have hG' : g.map (algebraMap ℚ (A f)) = G.map (NFK.toARHom f) := by
    rw [hG, Polynomial.map_map]; congr 1; exact (RingHom.ext_rat _ _)
  rw [conjProd_eq] at hsep
  refine not_coprime_pair _ hsep hg (hcop.map (mapRingHom (NFK.toARHom f))) ?_ ?_ ?_ ?_ <;>
    simp only [coe_mapRingHom, natDegree_map]
  · simp
  · exact hpos
  · rw [← Polynomial.map_mul]; exact Polynomial.map_dvd _ hhP
  · rw [← Polynomial.map_mul, hG']; exact Polynomial.map_dvd _ hhG

end VerifiedRisch.Nf
