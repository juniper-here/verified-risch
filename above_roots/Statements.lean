import VerifiedRisch.CurveSol
import VerifiedRisch.FactorKt
import VerifiedRisch.R2Decide
import VerifiedRisch.NewConst

open Polynomial Differential

/-! ## Piece 8: denominators at the finite places -/

namespace VerifiedRisch.R2
open GPoly Ech

/-- **A denominator for the solutions of `y′ + a y = Σ cⱼ gⱼ` on the curve**, at the finite places: `a` and the `gⱼ` are elements of the
curve `θⁿ + Σ fsᵢ θⁱ = 0` over `K(t)`. -/
def rdeDenL {α : Type*} (P : RischOps α) (n : ℕ) (fs : Row α) (exp : Bool) (η : α) (a : El α) (gs : List (El α)) : GPoly α :=
  sorry

theorem rdeDenL_spec {α K : Type*} [Field K] [Differential K] [CharZero K] {P : RischOps α} (R : RischField K P) {L F : Type*} [Field L]
    [Differential L] [Algebra K[X] L] [FaithfulSMul K[X] L] [Algebra K L] [IsScalarTower K K[X] L] [Field F] [Algebra K[X] F]
    [IsFractionRing K[X] F] [Algebra F L] [IsScalarTower K[X] F L] [FiniteDimensional F L] {θ : L} {k : ℕ} {fs : Row α}
    (S : Setup R.M θ k fs) (hsp : ⊤ ≤ Submodule.span F (Set.range fun i : Fin (k + 1) ↦ θ ^ (i : ℕ))) (exp : Bool) (η : α)
    (hD : ∀ p : K[X], (algebraMap K[X] L p)′ = algebraMap K[X] L (implicitDeriv (GPoly.toPoly R.M (ktW P.O exp η)) p))
    (hW : NoNewConst (GPoly.toPoly R.M (ktW P.O exp η))) (a : El α) (ha : ElOk R.M k a) (gs : List (El α))
    (hgs : ∀ g ∈ gs, ElOk R.M k g) (c : ℕ → K) (y : L)
    (hy : y′ + esem R.M θ k a * y = ∑ j ∈ Finset.range gs.length, algebraMap K L (c j) * esem R.M θ k (gs.getD j ([P.O.one], []))) :
    GPoly.toPoly R.M (rdeDenL P (k + 1) fs exp η a gs) ≠ 0 ∧ ∃ N : ℕ, (exp = false → N = 0) ∧
      IsIntegral K[X] (algebraMap K[X] L (GPoly.toPoly R.M (rdeDenL P (k + 1) fs exp η a gs) * X ^ N) * y) := by
  sorry
end VerifiedRisch.R2

/-! ## Piece 9: the algebraic closure of `K` in a curve -/

namespace VerifiedRisch.R2
open GPoly Ech

/-- **The algebraic closure of `K` in the function field `L` of the curve**: `(G, γ)`, a monic irreducible polynomial over `K` and a root of it in `L`
that generates the closure. -/
def closK {α β : Type*} (O : COps α) (n : ℕ) (fs : Row α) (E : LinOps α β) (T : ElCode α β) : GPoly α × β :=
  sorry

theorem closK_spec {α β K : Type*} [Field K] [Differential K] [CharZero K] {O : COps α} (M : CField α K O) {L : Type*} [Field L] [Differential L]
    [Algebra K[X] L] [FaithfulSMul K[X] L] [NzUnit K L] [Algebra K L] [IsScalarTower K K[X] L] [Algebra (RatFunc K) L]
    [IsScalarTower K[X] (RatFunc K) L] {E : LinOps α β} {N : CField β L E.Q} {T : ElCode α β} {θ : L} {k : ℕ} {fs : Row α}
    (hc : CurveOk M E N T θ k fs) :
    (GPoly.toPoly M (closK O (k + 1) fs E T).1).Monic ∧ Irreducible (GPoly.toPoly M (closK O (k + 1) fs E T).1) ∧
      aeval (N.sem (closK O (k + 1) fs E T).2) (GPoly.toPoly M (closK O (k + 1) fs E T).1) = 0 ∧
      ∀ x : L, IsIntegral K x → ∃ q : K[X], x = aeval (N.sem (closK O (k + 1) fs E T).2) q := by
  sorry

end VerifiedRisch.R2

/-! ## Piece 10: an extension of `K(t)` as an extension of `K₂(t)` -/

namespace VerifiedRisch
open R2

section

variable {α : Type*}

/-- The factor over `K₂(t)` that defines the extension. -/
def upPoly (O : COps α) (w : GPoly α) (w₂ : GPoly (GPoly α)) (G : GPoly α) (γ : GPoly (GFrac α)) (fac : GPoly (GFrac (GPoly α)) → List (GPoly (GFrac (GPoly α))))
    (Fc : GPoly (GFrac α)) : GPoly (GFrac (GPoly α)) :=
  sorry

/-- An element of `K(t)[Z]/(F)` as an element of `K₂(t)[Z]/(F₂)`. -/
def upCode (z : GPoly (GFrac α)) : GPoly (GFrac (GPoly α)) := z.map fun q ↦ (q.1.map fun a ↦ [a], q.2.map fun a ↦ [a])

/-- An element of `K₂(t)[Z]/(F₂)` as an element of `K(t)[Z]/(F)`. -/
def downCode (O : COps α) (w : GPoly α) (γ : GPoly (GFrac α)) (Fc : GPoly (GFrac α)) (z : GPoly (GFrac (GPoly α))) : GPoly (GFrac α) :=
  sorry

variable {O : COps α} {K : Type*} [Field K] [Differential K] [CharZero K] (M : CField α K O)

/-- **The extension over `K₂(t)`**, `K₂ = K[y]/(G)` the algebraic closure of `K` in it. -/
theorem upPoly_spec (w : GPoly α) (G : GPoly α) [Fact (Irreducible (GPoly.toPoly M G))] [Fact (GPoly.toPoly M G).Monic] (w₂ : GPoly (GPoly α))
    (hw₂ : GPoly.toPoly (algM M G) w₂ = (GPoly.toPoly M w).map (algebraMap K (AL M G))) :
    letI := ratFuncOfDeriv (GPoly.toPoly M w)
    letI := ratFuncOfDeriv (GPoly.toPoly (algM M G) w₂)
    let M₁ := CField.nmonomial M w
    let M₂ := CField.nmonomial (algM M G) w₂
    ∀ (Fc : GPoly (GFrac α)) [Fact (Irreducible (GPoly.toPoly M₁ Fc))] [Fact (GPoly.toPoly M₁ Fc).Monic]
      (γ : GPoly (GFrac α)) (_ : aeval ((algM M₁ Fc).sem γ) (GPoly.toPoly M G) = 0)
      (_ : ∀ x : AL M₁ Fc, IsIntegral K x → ∃ q : K[X], x = aeval ((algM M₁ Fc).sem γ) q)
      {fac : GPoly (GFrac (GPoly α)) → List (GPoly (GFrac (GPoly α)))} (_ : FacCl M₂ fac),
      ∃ (_ : Fact (Irreducible (GPoly.toPoly M₂ (upPoly O w w₂ G γ fac Fc)))) (_ : Fact (GPoly.toPoly M₂ (upPoly O w w₂ G γ fac Fc)).Monic)
        (e : AL M₁ Fc ≃+* AL M₂ (upPoly O w w₂ G γ fac Fc)),
        (∀ x, e x′ = (e x)′) ∧ (∀ z, (algM M₂ (upPoly O w w₂ G γ fac Fc)).sem (upCode z) = e ((algM M₁ Fc).sem z)) ∧
        (∀ z, e ((algM M₁ Fc).sem (downCode O w γ Fc z)) = (algM M₂ (upPoly O w w₂ G γ fac Fc)).sem z) ∧
        ∀ x : AL M₂ (upPoly O w w₂ G γ fac Fc), IsIntegral (AL M G) x → ∃ c : AL M G, x = algebraMap (AL M G)[X] _ (C c) := by
  sorry

end

end VerifiedRisch
