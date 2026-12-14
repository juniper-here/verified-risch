import VerifiedRisch.ConstBridge
import VerifiedRisch.LimDescent
import RischTragerBronstein.Mixed.PrimGen

/-!
# Every monomial with no new constants has RTB's "lift"

RTB proves the residue criterion, the Risch-equation conditions and a full decision for one
exponential or primitive `t` over an arbitrary base `F₀` (`Mixed/ExpGen`, `Mixed/PrimGen`), given a
**lift**: inside each elementary extension `E ⊇ F₀(t)`, an intermediate field `F₁` over the
constants of `E`, closed under the derivation, containing `F₀`, over which `t` is transcendental.
RTB constructs lifts only for particular towers.

`exists_lift`: a lift exists whenever `t` is transcendental over `F₀` and `F₀(t)` has no
constants outside `F₀`; it is `F₁ = F₀(C)`, by the constants bridge (`VerifiedRisch.ConstBridge`).
-/

open Polynomial Differential

namespace VerifiedRisch

variable {F₀ K : Type*} [Field F₀] [Field K] [Algebra F₀ K]
variable [Differential F₀] [Differential K] [DifferentialAlgebra F₀ K] [CharZero K]

/-- **A lift exists** for any monomial without new constants. -/
theorem exists_lift (hconst : ∀ a : K, a′ = 0 → a ∈ Set.range (algebraMap F₀ K)) (t : K)
    (ht : Transcendental F₀ t)
    (E : Type*) [Field E] [Differential E] [Algebra K E] [DifferentialAlgebra K E] :
    ∃ F₁ : IntermediateField (constants E) E, DerivClosed F₁ ∧
      (∀ f : F₀, algebraMap K E (algebraMap F₀ K f) ∈ F₁) ∧
      Transcendental F₁ (algebraMap K E t) ∧
      (∀ y ∈ F₁, ∀ f g : F₀, y′ + algebraMap K E (algebraMap F₀ K f) * y =
        algebraMap K E (algebraMap F₀ K g) → ∃ y₀ : F₀, y₀′ + f * y₀ = g) ∧
      ∀ y ∈ F₁, ∀ κ : E, κ′ = 0 → ∀ f g h : F₀,
        y′ + algebraMap K E (algebraMap F₀ K f) * y = algebraMap K E (algebraMap F₀ K g) +
          κ * algebraMap K E (algebraMap F₀ K h) →
        ∃ y₀ e : F₀, e′ = 0 ∧ y₀′ + f * y₀ = g + e * h := by
  classical
  let j₀ : F₀ →+* E := (algebraMap K E).comp (algebraMap F₀ K)
  have hj₀ : ∀ f : F₀, (j₀ f)′ = j₀ f′ := fun f ↦ by
    change (algebraMap K E (algebraMap F₀ K f))′ = algebraMap K E (algebraMap F₀ K f′)
    rw [deriv_algebraMap, deriv_algebraMap]
  let F₁ : IntermediateField (constants E) E := IntermediateField.adjoin _ (Set.range j₀)
  let _ : Algebra F₀ E := j₀.toAlgebra
  have : IsScalarTower F₀ K E := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  set T := IntermediateField.adjoin F₀ {c : E | c′ = 0} with hTdef
  have hle : ∀ x ∈ F₁, x ∈ T := by
    intro x hx
    have hx' : x ∈ F₁.toSubfield := hx
    rw [IntermediateField.adjoin_toSubfield] at hx'
    refine (Subfield.closure_le (t := T.toSubfield).2 ?_) hx'
    rintro _ (⟨c, rfl⟩ | ⟨f, rfl⟩)
    · exact IntermediateField.subset_adjoin _ _ c.2
    · exact T.algebraMap_mem f
  refine ⟨F₁, ?_, fun f ↦ IntermediateField.subset_adjoin _ _ ⟨f, rfl⟩, ?_, ?_, ?_⟩
  · -- closed under the derivation
    let _ : Differential (constants E) := ⟨0⟩
    have : DifferentialAlgebra (constants E) E := ⟨fun c ↦ c.2⟩
    have : CharZero E := charZero_of_injective_algebraMap (algebraMap K E).injective
    have : CharZero (constants E) := ⟨fun m n h ↦ by
      have := congrArg (fun z : constants E ↦ (z : E)) h
      simpa using this⟩
    have h := (derivClosed_bot (F := constants E) (K := E)).adjoin_set (Set.range j₀) (by
      rintro _ ⟨f, rfl⟩
      rw [hj₀]
      exact (le_sup_right : IntermediateField.adjoin (constants E) (Set.range j₀) ≤ _)
        (IntermediateField.subset_adjoin _ _ ⟨_, rfl⟩))
    rwa [bot_sup_eq] at h
  · -- transcendental, by the constants bridge
    have hT := transcendental_adjoin_constants (K := F₀) (E := E) hconst t ht
    let φ : F₁ →+* T :=
      { toFun := fun x ↦ ⟨x, hle x x.2⟩
        map_one' := rfl
        map_mul' := fun _ _ ↦ rfl
        map_zero' := rfl
        map_add' := fun _ _ ↦ rfl }
    rintro ⟨p, hp0, hp⟩
    refine hT ⟨p.map φ, (Polynomial.map_ne_zero_iff φ.injective).2 hp0, ?_⟩
    rw [aeval_def, eval₂_map]
    exact hp
  · -- solutions of Risch equations descend
    intro y hy f g h
    have : DifferentialAlgebra F₀ E := ⟨hj₀⟩
    have : CharZero E := charZero_of_injective_algebraMap (algebraMap K E).injective
    have : CharZero F₀ := (algebraMap F₀ K).charZero
    exact rde_descent f g (hle y hy) h
  · -- limited-integration problems descend
    intro y hy κ hκ f g h heq
    have : DifferentialAlgebra F₀ E := ⟨hj₀⟩
    have : CharZero E := charZero_of_injective_algebraMap (algebraMap K E).injective
    have : CharZero F₀ := (algebraMap F₀ K).charZero
    exact lim_descent f g h (hle y hy) hκ heq

end VerifiedRisch
