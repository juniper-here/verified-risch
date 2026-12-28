import VerifiedRisch.FinExt
import VerifiedRisch.Base
import VerifiedRisch.ParamField
import VerifiedRisch.R2Decide
import VerifiedRisch.R2PrimEltSpec
import VerifiedRisch.NewConst

open Polynomial Differential IntermediateField

namespace VerifiedRisch

variable {α : Type*} {O : COps α} {K : Type*} [Field K] [Differential K] [CharZero K]

/-! ## Piece 1: the equation over constants, and the two forms of its answer -/

/-- Over a field of constants the equation is linear algebra. -/
def constSol (O : COps α) (Fc a : GPoly α) (bs : List (GPoly α)) : List (List α × GPoly α) :=
  sorry

theorem constSol_spec (M : CField α K O) (hK : ∀ a : K, a′ = 0) : PrdeCl M (constSol O) := by
  sorry

/-- The conditions `cⱼ = Σₚ dₚ cₚⱼ` on `(c, d)`, as rows over `K[y]/(F)`. -/
def solRows (O : COps α) (Fc : GPoly α) (m : ℕ) (S : List (List α × GPoly α)) : List (List (GPoly α)) :=
  sorry

/-- A spanning list gives an answer in the form that `RischField.prde_spec` asks for. -/
theorem prdeSpec_of_solSpan (M : CField α K O) (Fc : GPoly α) [Fact (Irreducible (GPoly.toPoly M Fc))]
    [Fact (GPoly.toPoly M Fc).Monic]
    (hconst : ∀ a : AL M Fc, a′ = 0 → a ∈ Set.range (algebraMap K (AL M Fc))) (a : GPoly α) (bs : List (GPoly α))
    (S : List (List α × GPoly α)) (h : SolSpan M (algM M Fc) a bs S) :
    PRDESpec ((algM M Fc).sem a) (bs.map (algM M Fc).sem) ((S.map Prod.snd).map (algM M Fc).sem)
      ((solRows O Fc bs.length S).map fun ρ ↦ ρ.map (algM M Fc).sem) := by
  sorry

/-- A spanning list over `K` itself, from the field's own procedure. -/
def solOfPrde (P : RischOps α) (a : α) (bs : List α) : List (List α × α) :=
  sorry

theorem solOfPrde_spec {P : RischOps α} (R : RischField K P) (a : α) (bs : List α) :
    SolSpan R.M R.M a bs (solOfPrde P a bs) := by
  sorry

/-- Factors over `ℚ`, from RTB's `Kron.factorQ`. -/
def facRat (p : GPoly ℚ) : List (GPoly ℚ) :=
  sorry

theorem facRat_spec : FacCl ratRischField.M facRat := by
  sorry

/-! ## Piece 2: factors over `K(t)` -/

/-- Factors over `K(t)`, from factors over `K`. -/
def facKt (O : COps α) (fac : GPoly α → List (GPoly α)) (p : GPoly (GFrac α)) : List (GPoly (GFrac α)) :=
  sorry

/-- Factoring passes from `K` to `K(t)`. The derivation plays no role. -/
theorem facKt_spec (M : CField α K O) {fac : GPoly α → List (GPoly α)} (hfac : FacCl M fac) (w : GPoly α) :
    letI := ratFuncOfDeriv (GPoly.toPoly M w)
    FacCl (CField.nmonomial M w) (facKt O fac) := by
  sorry

/-! ## Piece 3: factors over `K[y]/(F)` -/

/-- Factors over `K[y]/(F)`, from factors over `K` (Trager). -/
def facAlg (O : COps α) (fac : GPoly α → List (GPoly α)) (Fc : GPoly α) (p : GPoly (GPoly α)) : List (GPoly (GPoly α)) :=
  sorry

/-- Factoring passes from `K` to `K[y]/(F)`. The derivation plays no role. -/
theorem facAlg_spec (M : CField α K O) {fac : GPoly α → List (GPoly α)} (hfac : FacCl M fac) (Fc : GPoly α)
    [Fact (Irreducible (GPoly.toPoly M Fc))] [Fact (GPoly.toPoly M Fc).Monic] : FacCl (algM M Fc) (facAlg O fac Fc) := by
  sorry

/-! ## Piece 4: a finite extension of a finite extension -/

/-- The multiplication table of `K[y]/(F)[z]/(G)` over `K`, in the basis `yⁱ zʲ`, `yⁱ zʲ` at the index `i + n j`. Pieces 3 and 4 both use it. -/
def stepTab (O : COps α) (Fc : GPoly α) (Gc : GPoly (GPoly α)) : List (List (List α)) :=
  sorry

theorem stepTab_spec (M : CField α K O) (Fc : GPoly α) [Fact (Irreducible (GPoly.toPoly M Fc))] [Fact (GPoly.toPoly M Fc).Monic]
    (Gc : GPoly (GPoly α)) (hm : (GPoly.toPoly (algM M Fc) Gc).Monic) :
    ∃ b : Module.Basis (Fin ((GPoly.toPoly (algM M Fc) Gc).natDegree * (GPoly.toPoly M Fc).natDegree)) K
        (AdjoinRoot (GPoly.toPoly (algM M Fc) Gc)),
      (∀ (j : Fin (GPoly.toPoly (algM M Fc) Gc).natDegree) (i : Fin (GPoly.toPoly M Fc).natDegree),
        b (finProdFinEquiv (j, i)) =
          AdjoinRoot.of _ (AdjoinRoot.root (GPoly.toPoly M Fc) ^ (i : ℕ)) * AdjoinRoot.root _ ^ (j : ℕ)) ∧
      R2.IsTable M _ b (stepTab O Fc Gc) := by
  sorry

/-- The equation over `K[y]/(F)[z]/(G)`, solved over a finite extension of `K` with one generator. -/
def algSol (O : COps α) (sol : GPoly α → GPoly α → List (GPoly α) → List (List α × GPoly α)) (Fc : GPoly α)
    (Gc a : GPoly (GPoly α)) (bs : List (GPoly (GPoly α))) : List (List (GPoly α) × GPoly (GPoly α)) :=
  sorry

/-- The equation over all finite extensions of `K` gives it over all finite extensions of `K[y]/(F)`. -/
theorem algSol_spec (M : CField α K O) {sol : GPoly α → GPoly α → List (GPoly α) → List (List α × GPoly α)}
    (hsol : PrdeCl M sol) (Fc : GPoly α) [Fact (Irreducible (GPoly.toPoly M Fc))] [Fact (GPoly.toPoly M Fc).Monic]
    (hconst : ∀ a : AL M Fc, a′ = 0 → a ∈ Set.range (algebraMap K (AL M Fc))) :
    PrdeCl (algM M Fc) (algSol O sol Fc) := by
  sorry

/-! ## Piece 5: an answer over larger constants, written over the field -/

universe u in
/-- `f = Z(γ)′ + Σ cᵢ(γ) uᵢ(γ)′/uᵢ(γ)` over `L(γ)`, `γ` a constant with minimal polynomial `R`, gives `∫ f` over `L`: the normalized trace
of `Z(γ)`, and for each `i` one sum over the roots of `R`. -/
theorem holds_of_constExt {L E : Type u} [Field L] [Differential L] [CharZero L] [Field E] [Differential E] [Algebra L E]
    [DifferentialAlgebra L E] (γ : E) (hγ : γ′ = 0) (R : L[X]) (hm : R.Monic) (hi : Irreducible R) (hR : aeval γ R = 0)
    (htop : L⟮γ⟯ = ⊤) (f : L) (Z : L[X]) (l : List (L[X] × L[X])) (hl : ∀ p ∈ l, (aeval γ p.1)′ = 0 ∧ aeval γ p.2 ≠ 0)
    (h : algebraMap L E f = (aeval γ Z)′ + (l.map fun p ↦ aeval γ p.1 * logDeriv (aeval γ p.2)).sum) :
    Holds f (R2.ntr L (aeval γ Z)) (l.map fun p ↦ ⟨R, C (R.natDegree : L)⁻¹ * p.1, p.2⟩) := by
  sorry

/-! ## Piece 6: the logarithmic derivative test over `K[y]/(F)`, given generators of the units -/

/-- `n f = v′/v + Σ cᵢ wᵢ` over `K[y]/(F)`, for `v` among the products of the `us` and an element of `K`, up to powers. -/
def algLdr (P : RischOps α) (Fc : GPoly α) (us : List (GPoly α)) (f : GPoly α) (ws : List (GPoly α)) :
    Option (ℤ × List ℚ × GPoly α) :=
  sorry

theorem algLdr_spec {P : RischOps α} (R : RischField K P) (hEC : ∀ a : K, IsEC K a → R.ldrOk a) (Fc : GPoly α)
    [Fact (Irreducible (GPoly.toPoly R.M Fc))] [Fact (GPoly.toPoly R.M Fc).Monic]
    (hconst : ∀ a : AL R.M Fc, a′ = 0 → a ∈ Set.range (algebraMap K (AL R.M Fc))) (us : List (GPoly α)) (f : GPoly α)
    (ws : List (GPoly α)) (hws : ∀ w ∈ ws, IsEC (AL R.M Fc) ((algM R.M Fc).sem w))
    (hus0 : ∀ u ∈ us, (algM R.M Fc).sem u ≠ 0)
    (hus : ∀ n c v, IsLogDerivRel ((algM R.M Fc).sem f) (ws.map (algM R.M Fc).sem) n c v →
      ∃ N : ℕ, N ≠ 0 ∧ ∃ a : K, a ≠ 0 ∧ ∃ m : ℕ → ℤ,
        v ^ N = algebraMap K (AL R.M Fc) a * ∏ i ∈ Finset.range us.length, (algM R.M Fc).sem (us.getD i []) ^ m i) :
    LogDerivRelSpec ((algM R.M Fc).sem f) (ws.map (algM R.M Fc).sem)
      ((algLdr P Fc us f ws).map fun r ↦ (r.1, r.2.1, (algM R.M Fc).sem r.2.2)) := by
  sorry

/-! ## Piece 7: the residue fields of a finite algebra -/

/-- **The residue fields of a finite algebra**, from its multiplication table `c` in a basis `b₀, …, b_{n-1}` and the coordinates `one` of
`1`: for every maximal ideal a triple `(m, z, u)`. The residue field is `K[Y]/(m)`, `zᵢ` is the image of `bᵢ` in it, and `u` are the coordinates
of an element that is `1` in this residue field and `0` in all others. -/
def resFields (O : COps α) (fac : GPoly α → List (GPoly α)) (n : ℕ) (c : List (List (List α))) (one : List α) :
    List (GPoly α × List (GPoly α) × List α) :=
  sorry

theorem resFields_spec (M : CField α K O) {fac : GPoly α → List (GPoly α)} (hfac : FacCl M fac) {A : Type*} [CommRing A] [Algebra K A]
    {n : ℕ} (b : Module.Basis (Fin n) K A) (c : List (List (List α))) (hc : R2.IsTable M n b c) (one : List α)
    (h1 : ∀ i : Fin n, M.sem (one.getD i O.zero) = b.repr 1 i) :
    ∃ ρ : ∀ j : Fin (resFields O fac n c one).length, A →ₐ[K] AdjoinRoot (GPoly.toPoly M ((resFields O fac n c one).get j).1),
      (∀ j, (GPoly.toPoly M ((resFields O fac n c one).get j).1).Monic ∧ Irreducible (GPoly.toPoly M ((resFields O fac n c one).get j).1) ∧
        Function.Surjective (ρ j) ∧
        (∀ i : Fin n, ρ j (b i) = AdjoinRoot.mk _ (GPoly.toPoly M (((resFields O fac n c one).get j).2.1.getD i []))) ∧
        ∀ j', ρ j' (R2.eltB M n b ((resFields O fac n c one).get j).2.2) = if j' = j then 1 else 0) ∧
      ∀ I : Ideal A, I.IsMaximal → ∃ j, RingHom.ker (ρ j) = I := by
  sorry

end VerifiedRisch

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
