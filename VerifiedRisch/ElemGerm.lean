import VerifiedRisch.ParamForm
import RischTragerBronstein.Elementary.AlgDescent
import RischTragerBronstein.Transcendence.GermField

/-!
# Elementary functions near a point

`ElemGerm z₀ g`: the germ `g` at `z₀` comes from the constants and `x` by field operations, exponentials, logarithms and roots of polynomials.
`HasElementaryIntegral` speaks of extensions of a differential field; for a field of germs it covers every antiderivative of this kind
(`hasElementaryIntegral_of_logForm`).
-/

open Polynomial Differential IntermediateField RTB.Germ
open Curves (LiouvilleFormE liouvilleFormE_deriv)

namespace VerifiedRisch

/-- **Germs of elementary functions at `z₀`**: any branch of a logarithm, an exponential or an algebraic function. -/
inductive ElemGerm (z₀ : ℂ) : Mer z₀ → Prop
  | cst (c : ℂ) : ElemGerm z₀ (algebraMap ℂ (Mer z₀) c)
  | x : ElemGerm z₀ (Mer.mk id analyticAt_id.meromorphicAt)
  | add {a b : Mer z₀} : ElemGerm z₀ a → ElemGerm z₀ b → ElemGerm z₀ (a + b)
  | mul {a b : Mer z₀} : ElemGerm z₀ a → ElemGerm z₀ b → ElemGerm z₀ (a * b)
  | inv {a : Mer z₀} : ElemGerm z₀ a → ElemGerm z₀ a⁻¹
  | exp {u g : Mer z₀} : ElemGerm z₀ u → g ≠ 0 → g′ = u′ * g → ElemGerm z₀ g
  | log {u g : Mer z₀} : ElemGerm z₀ u → u ≠ 0 → g′ = logDeriv u → ElemGerm z₀ g
  | alg {p : (Mer z₀)[X]} {g : Mer z₀} : p ≠ 0 → (∀ i, ElemGerm z₀ (p.coeff i)) → p.eval g = 0 → ElemGerm z₀ g

variable {z₀ : ℂ} {F : Type} [Field F] [Differential F] [Algebra F (Mer z₀)]

omit [Differential F] in
/-- A field of an elementary tower with one more elementary germ. -/
lemma ElemGerm.exists_tower (hx : ∃ a : F, algebraMap F (Mer z₀) a = Mer.mk id analyticAt_id.meromorphicAt) {g : Mer z₀} (hg : ElemGerm z₀ g) :
    ∀ M : IntermediateField F (Mer z₀), IsElementaryTower M → ∃ M' : IntermediateField F (Mer z₀), IsElementaryTower M' ∧ M ≤ M' ∧ g ∈ M' := by
  have step : ∀ (M : IntermediateField F (Mer z₀)) (t : Mer z₀), IsElementaryTower M → IsElementaryOver M t →
      ∃ M' : IntermediateField F (Mer z₀), IsElementaryTower M' ∧ M ≤ M' ∧ t ∈ M' := fun M t hM ht ↦
    ⟨_, .adjoin M t hM ht, le_sup_left, (le_sup_right : F⟮t⟯ ≤ _) (mem_adjoin_simple_self F t)⟩
  induction hg with
  | cst c =>
    refine fun M hM ↦ step M _ hM (.inr (.inl ⟨1, one_mem _, one_ne_zero, ?_⟩))
    rw [Mer.deriv_algebraMap, Differential.logDeriv, Derivation.map_one_eq_zero, zero_div]
  | x => obtain ⟨a, ha⟩ := hx; exact fun M hM ↦ ⟨M, hM, le_rfl, ha ▸ M.algebraMap_mem a⟩
  | add _ _ iha ihb =>
    intro M hM
    obtain ⟨M₁, h₁, l₁, m₁⟩ := iha M hM
    obtain ⟨M₂, h₂, l₂, m₂⟩ := ihb M₁ h₁
    exact ⟨M₂, h₂, l₁.trans l₂, add_mem (l₂ m₁) m₂⟩
  | mul _ _ iha ihb =>
    intro M hM
    obtain ⟨M₁, h₁, l₁, m₁⟩ := iha M hM
    obtain ⟨M₂, h₂, l₂, m₂⟩ := ihb M₁ h₁
    exact ⟨M₂, h₂, l₁.trans l₂, mul_mem (l₂ m₁) m₂⟩
  | inv _ iha =>
    intro M hM
    obtain ⟨M₁, h₁, l₁, m₁⟩ := iha M hM
    exact ⟨M₁, h₁, l₁, inv_mem m₁⟩
  | exp _ h0 hd ih =>
    intro M hM
    obtain ⟨M₁, h₁, l₁, m₁⟩ := ih M hM
    obtain ⟨M₂, h₂, l₂, m₂⟩ := step M₁ _ h₁ (.inr (.inr ⟨h0, _, m₁, by rw [Differential.logDeriv, hd, mul_div_cancel_right₀ _ h0]⟩))
    exact ⟨M₂, h₂, l₁.trans l₂, m₂⟩
  | log _ h0 hd ih =>
    intro M hM
    obtain ⟨M₁, h₁, l₁, m₁⟩ := ih M hM
    obtain ⟨M₂, h₂, l₂, m₂⟩ := step M₁ _ h₁ (.inr (.inl ⟨_, m₁, h0, hd⟩))
    exact ⟨M₂, h₂, l₁.trans l₂, m₂⟩
  | @alg p g h0 _ hr ih =>
    intro M hM
    have key : ∀ n : ℕ, ∃ M' : IntermediateField F (Mer z₀), IsElementaryTower M' ∧ M ≤ M' ∧ ∀ i < n, p.coeff i ∈ M' := by
      intro n
      induction n with
      | zero => exact ⟨M, hM, le_rfl, fun _ h ↦ absurd h (Nat.not_lt_zero _)⟩
      | succ n ihn =>
        obtain ⟨M₁, h₁, l₁, m₁⟩ := ihn
        obtain ⟨M₂, h₂, l₂, m₂⟩ := ih n M₁ h₁
        refine ⟨M₂, h₂, l₁.trans l₂, fun i hi ↦ ?_⟩
        rcases (Nat.lt_succ_iff_lt_or_eq.1 hi) with hi | rfl
        exacts [l₂ (m₁ i hi), m₂]
    obtain ⟨M₁, h₁, l₁, m₁⟩ := key (p.natDegree + 1)
    have hm : ∀ i, p.coeff i ∈ (algebraMap M₁ (Mer z₀)).range := fun i ↦ by
      rcases lt_or_ge p.natDegree i with hi | hi
      · rw [coeff_eq_zero_of_natDegree_lt hi]; exact zero_mem _
      · exact ⟨⟨_, m₁ i (Nat.lt_succ_of_le hi)⟩, rfl⟩
    obtain ⟨q, rfl⟩ := (mem_lifts _).1 ((lifts_iff_coeff_lifts p).2 fun i ↦ (hm i))
    obtain ⟨M₂, h₂, l₂, m₂⟩ := step M₁ g h₁ (.inl ⟨q, fun h ↦ h0 (by rw [h, Polynomial.map_zero]), by rwa [aeval_def, ← eval_map]⟩)
    exact ⟨M₂, h₂, l₁.trans l₂, m₂⟩

/-- **`g = v′ + Σ cᵢ uᵢ′/uᵢ` with elementary germs `v`, `uᵢ` and constants `cᵢ`**: near `z₀`, `g` has the elementary antiderivative `v + Σ cᵢ log uᵢ`. At
`z₀` itself a `uᵢ` can have a zero or a pole. By Liouville's theorem every elementary antiderivative has this form. -/
def LogForm (z₀ : ℂ) (g : Mer z₀) : Prop :=
  ∃ (v : Mer z₀) (L : List (ℂ × Mer z₀)), ElemGerm z₀ v ∧ (∀ p ∈ L, ElemGerm z₀ p.2 ∧ p.2 ≠ 0) ∧
    g = v′ + (L.map fun p ↦ algebraMap ℂ (Mer z₀) p.1 * Differential.logDeriv p.2).sum

lemma ElemGerm.logForm {v : Mer z₀} (h : ElemGerm z₀ v) : LogForm z₀ v′ := ⟨v, [], h, by simp, by simp⟩

/-- **An elementary antiderivative near `z₀` is one in the sense of `HasElementaryIntegral`**, for every differential field `F` with an embedding into
the germs that has `x` in its image. -/
theorem hasElementaryIntegral_of_logForm [CharZero F] [DifferentialAlgebra F (Mer z₀)]
    (hx : ∃ a : F, algebraMap F (Mer z₀) a = Mer.mk id analyticAt_id.meromorphicAt) {f : F} (h : LogForm z₀ (algebraMap F (Mer z₀) f)) :
    HasElementaryIntegral f := by
  obtain ⟨v, L, hv, hL, e⟩ := h
  obtain ⟨M, hM, hvM, hLM⟩ : ∃ M : IntermediateField F (Mer z₀), IsElementaryTower M ∧ v ∈ M ∧
      ∀ p ∈ L, algebraMap ℂ (Mer z₀) p.1 ∈ M ∧ p.2 ∈ M := by
    clear e
    induction L with
    | nil => obtain ⟨M, hM, -, hvM⟩ := hv.exists_tower hx ⊥ .base; exact ⟨M, hM, hvM, by simp⟩
    | cons p L ih =>
      obtain ⟨M, hM, hvM, hLM⟩ := ih fun q hq ↦ hL q (List.mem_cons_of_mem _ hq)
      obtain ⟨M₁, h₁, l₁, m₁⟩ := (ElemGerm.cst p.1).exists_tower hx M hM
      obtain ⟨M₂, h₂, l₂, m₂⟩ := (hL p List.mem_cons_self).1.exists_tower hx M₁ h₁
      refine ⟨M₂, h₂, l₂ (l₁ hvM), fun q hq ↦ ?_⟩
      rcases List.mem_cons.1 hq with rfl | hq
      exacts [⟨l₂ m₁, m₂⟩, ⟨l₂ (l₁ (hLM q hq).1), l₂ (l₁ (hLM q hq).2)⟩]
  let := differentialOfDerivClosed hM.derivClosed
  have : DifferentialAlgebra F M := ⟨fun a ↦ Subtype.ext (deriv_algebraMap a)⟩
  have hE : IsElementaryExtension F M := hM.isElementaryExtension_sub hM.derivClosed
  refine (hasElementaryIntegral_elementary_iff hE f).1 ?_
  have key : LiouvilleFormE (algebraMap F M f) := by
    refine .of_range (algebraMap M (Mer z₀)) (fun a ↦ rfl) (v := v) (L := L.map fun p ↦ (algebraMap ℂ (Mer z₀) p.1, p.2)) ⟨⟨v, hvM⟩, rfl⟩ (fun p hp ↦ ?_) ?_
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
      exact ⟨Mer.deriv_algebraMap _, (hL q hq).2, ⟨⟨_, (hLM q hq).1⟩, rfl⟩, ⟨_, (hLM q hq).2⟩, rfl⟩
    · rw [List.map_map]; exact e
  exact key.hasElementaryIntegral

end VerifiedRisch
