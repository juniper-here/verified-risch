import VerifiedRisch.KtRat
import VerifiedRisch.ExpIntegrate
import RischTragerBronstein.Computable.CAlgVia

/-!
# An algebraic extension of a level: `K[y]/(F)` (step 1.11)

For a computable model `M` of a differential field `K` and the codes `Fc` of a monic irreducible
`F ∈ K[y]`, `AL M Fc = K[y]/(F)` carries Mathlib's derivation (the unique one extending `K`'s),
and RTB's `CField.algVia` models it by polynomials in `y` over `K`'s codes, reduced modulo `F`
(`algM`). For the curve, `K = ℚ(θ)(x)` and `F(x, y)` is the curve's equation.

The rational procedures of the interface reduce to `K`'s through the basis `1, y, …, yⁿ⁻¹`:
`Σ cⱼ aⱼ = 0` in `L` for `cⱼ ∈ K` exactly when it holds coefficientwise after reduction mod `F`
(`algRow_iff`).
-/

open Polynomial Differential

namespace VerifiedRisch

variable {α : Type*} {O : COps α} {K : Type*} [Field K] [Differential K] [CharZero K]
  (M : CField α K O)

variable (Fc : GPoly α) [Fact (Irreducible (GPoly.toPoly M Fc))] [Fact (GPoly.toPoly M Fc).Monic]

local notation "tp" => GPoly.toPoly M

/-- **`K[y]/(F)`**, with Mathlib's derivation. -/
abbrev AL : Type _ := AdjoinRoot (tp Fc)

instance : CharZero (AL M Fc) :=
  charZero_of_injective_algebraMap (algebraMap K (AL M Fc)).injective

/-- Mathlib's derivation on `mk Q` is the implicit one. -/
lemma algDeriv_mk (Q : K[X]) :
    (AdjoinRoot.mk (tp Fc) Q)′ = AdjoinRoot.mk (tp Fc) (Differential.mapCoeffs Q) +
      AdjoinRoot.mk (tp Fc) (derivative Q) * (AdjoinRoot.mk (tp Fc) X)′ := by
  have key : ∀ Q : K[X], (AdjoinRoot.mk (tp Fc) Q)′ = AdjoinRoot.mk (tp Fc)
      (implicitDeriv (AdjoinRoot.modByMonicHom (Fact.out : (tp Fc).Monic) <|
        -(aeval (AdjoinRoot.root (tp Fc)) (Differential.mapCoeffs (tp Fc))) /
          (aeval (AdjoinRoot.root (tp Fc)) (derivative (tp Fc)))) Q) := fun Q ↦
    Derivation.liftOfSurjective_apply _ _ _
  rw [key Q, key X, implicitDeriv_X]
  simp only [implicitDeriv, Derivation.coe_add, Derivation.coe_smul, Pi.add_apply, Pi.smul_apply,
    Derivation.restrictScalars_apply, derivative'_apply, smul_eq_mul, map_add, map_mul]
  ring

omit [CharZero K] [Fact (GPoly.toPoly M Fc).Monic] in
lemma algDeg_pos : 0 < (tp Fc).natDegree := Irreducible.natDegree_pos Fact.out

omit [CharZero K] [Fact (GPoly.toPoly M Fc).Monic] in
/-- `F` kills no non-zero polynomial of smaller degree. -/
lemma alg_min_poly (q : K[X]) (hq : q.natDegree < (tp Fc).natDegree)
    (h0 : AdjoinRoot.mk (tp Fc) q = 0) : q = 0 := by
  by_contra hne
  exact absurd (natDegree_le_of_dvd (AdjoinRoot.mk_eq_zero.mp h0) hne) (by omega)

/-- **The computable model of `K[y]/(F)`.** -/
noncomputable def algM : CField (GPoly α) (AL M Fc) (O.algExt Fc) :=
  M.algVia Fc _ Fact.out rfl (algDeg_pos M Fc) (AdjoinRoot.mk _) AdjoinRoot.mk_self
    (fun _ hq h0 ↦ alg_min_poly M Fc _ hq h0) (algDeriv_mk M Fc)

lemma algM_sem (a : GPoly α) : (algM M Fc).sem a = AdjoinRoot.mk (tp Fc) (tp a) := rfl

lemma algM_sem_algRed (a : GPoly α) :
    (algM M Fc).sem (GPoly.algRed O Fc a) = (algM M Fc).sem a :=
  CField.phi_algRed M Fc (AdjoinRoot.mk (tp Fc)) AdjoinRoot.mk_self a

omit [CharZero K] in
lemma natDegree_algRed_lt (a : GPoly α) : (tp (GPoly.algRed O Fc a)).natDegree < (tp Fc).natDegree := by
  have hF0 : tp Fc ≠ 0 := (Fact.out : (tp Fc).Monic).ne_zero
  have hlt := GPoly.divMod_degree_lt M a Fc hF0
  by_cases h0 : tp (GPoly.algRed O Fc a) = 0
  · rw [h0, natDegree_zero]; exact algDeg_pos M Fc
  · rw [GPoly.algRed, degree_eq_natDegree h0, degree_eq_natDegree hF0] at *
    exact_mod_cast hlt

/-- **Coefficientwise in `y`.** For `cⱼ ∈ K`, `Σ cⱼ aⱼ = 0` in `L` exactly when the reductions
modulo `F` satisfy it in `K[y]`. -/
lemma algRow_iff (ρ : List (GPoly α)) (N : ℕ) (c : ℕ → K) :
    ∑ j ∈ Finset.range N, (algM M Fc).sem (ρ.getD j []) * algebraMap K (AL M Fc) (c j) = 0 ↔
      ∑ j ∈ Finset.range N, tp ((ρ.map (GPoly.algRed O Fc)).getD j []) * C (c j) = 0 := by
  have hlt : ∀ j, (tp ((ρ.map (GPoly.algRed O Fc)).getD j [])).natDegree < (tp Fc).natDegree := by
    intro j
    by_cases hj : j < ρ.length
    · rw [List.getD_eq_getElem _ _ (by simpa using hj), List.getElem_map]
      exact natDegree_algRed_lt M Fc _
    · rw [List.getD_eq_default _ _ (by simpa using hj)]
      simpa using algDeg_pos M Fc
  have hterm : ∀ j, (algM M Fc).sem (ρ.getD j []) * algebraMap K (AL M Fc) (c j) =
      AdjoinRoot.mk (tp Fc) (tp ((ρ.map (GPoly.algRed O Fc)).getD j []) * C (c j)) := by
    intro j
    by_cases hj : j < ρ.length
    · rw [List.getD_eq_getElem _ _ hj, List.getD_eq_getElem _ _ (by simpa using hj),
        List.getElem_map, map_mul, ← algM_sem, algM_sem_algRed, AdjoinRoot.mk_C]
      rfl
    · rw [List.getD_eq_default _ _ (not_lt.1 hj), List.getD_eq_default _ _ (by simpa using hj),
        algM_sem]
      simp
  rw [Finset.sum_congr rfl fun j _ ↦ hterm j, ← map_sum]
  refine ⟨fun h ↦ alg_min_poly M Fc _ ?_ h, fun h ↦ by rw [h, map_zero]⟩
  refine lt_of_le_of_lt (natDegree_sum_le_of_forall_le _ _ (n := (tp Fc).natDegree - 1)
    fun j _ ↦ ?_) (by have := algDeg_pos M Fc; omega)
  refine (natDegree_mul_le).trans ?_
  rw [natDegree_C, add_zero]
  have := hlt j
  omega

lemma algM_getD_sem (l : List (GPoly α)) (j : ℕ) :
    (l.map (algM M Fc).sem).getD j 0 = (algM M Fc).sem (l.getD j []) :=
  getD_map_sem (algM M Fc) l j

/-- One row of a linear system over `L`, as rows over `K`. -/
lemma algRatApp_iff (N : ℕ) (ρ : List (GPoly α)) (x : ℕ → ℚ) :
    ratApp N (ρ.map (algM M Fc).sem) x = 0 ↔
      ∀ row ∈ expandRows O N (ρ.map (GPoly.algRed O Fc)), ratApp N (row.map M.sem) x = 0 := by
  have e1 : ratApp N (ρ.map (algM M Fc).sem) x =
      ∑ j ∈ Finset.range N, (algM M Fc).sem (ρ.getD j []) * algebraMap K (AL M Fc) (x j : K) :=
    Finset.sum_congr rfl fun j _ ↦ by rw [map_ratCast, algM_getD_sem]
  rw [e1, algRow_iff, ← expandRows_iff M]
  refine forall₂_congr fun row _ ↦ ?_
  unfold ratApp
  simp only [getD_map_sem]

end VerifiedRisch
