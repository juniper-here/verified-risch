import VerifiedRisch.Spec
import RischTragerBronstein.Elementary.ConstDescent
import Mathlib.FieldTheory.SplittingField.Construction

/-!
# An `elem` answer is an elementary integral

`hasElementaryIntegral_of_holds`: if `Holds f g logs` (the meaning of an `elem g logs` answer),
then `f` has an elementary integral. The witness is the splitting field of the `R`s, with the
derivation extended to it, where the answer is a Liouville form.
-/

open Polynomial Differential

universe u

namespace VerifiedRisch

variable {K : Type u} [Field K]

open Classical in
/-- One term `C(γ) · logDeriv (S(γ))` as a pair, with `(0, 1)` where `S(γ) = 0`. -/
noncomputable def logPair (E : Type u) [Field E] [Algebra K E] (l : LogPoly K) (γ : E) : E × E :=
  if (l.S.map (algebraMap K E)).eval γ = 0 then (0, 1)
  else ((l.C.map (algebraMap K E)).eval γ, (l.S.map (algebraMap K E)).eval γ)

lemma value_sum_eq (E : Type u) [Field E] [Differential E] [Algebra K E] (logs : List (LogPoly K)) :
    (logs.map fun l ↦ l.value E).sum =
      ((logs.flatMap fun l ↦ (l.roots E).toList.map (logPair E l)).map
        fun cw ↦ cw.1 * logDeriv cw.2).sum := by
  induction logs with
  | nil => simp
  | cons l ls ih =>
    rw [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons, ih]
    congr 1
    rw [LogPoly.value, ← Multiset.coe_toList (l.roots E), Multiset.map_coe, Multiset.sum_coe,
      Multiset.coe_toList, List.map_map]
    congr 1
    refine List.map_congr_left fun γ _ ↦ ?_
    simp only [Function.comp_apply, logPair]
    split_ifs with hS
    · simp [hS]
    · rfl

/-- **An `elem` answer is an elementary integral.** -/
theorem hasElementaryIntegral_of_holds [Differential K] [CharZero K] {f g : K}
    {logs : List (LogPoly K)} (h : Holds f g logs) : HasElementaryIntegral f := by
  classical
  set p : K[X] := (logs.map fun l ↦ if l.R = 0 then 1 else l.R).prod with hp_def
  have hp : p ≠ 0 := by
    refine List.prod_ne_zero fun h0 ↦ ?_
    obtain ⟨l, -, hl⟩ := List.mem_map.1 h0
    split_ifs at hl with hR
    · exact one_ne_zero hl
    · exact hR hl
  let _ : Differential p.SplittingField := differentialFiniteDimensional K p.SplittingField
  have : DifferentialAlgebra K p.SplittingField := differentialAlgebraFiniteDimensional
  have : Algebra.IsAlgebraic K p.SplittingField := Algebra.IsAlgebraic.of_finite _ _
  have hspl := SplittingField.splits p
  have hcard : ∀ l ∈ logs, Multiset.card (l.roots p.SplittingField) = l.R.natDegree := by
    intro l hl
    by_cases hR : l.R = 0
    · simp [LogPoly.roots, hR]
    · have hdvd : l.R ∣ p := by
        have := List.dvd_prod (List.mem_map_of_mem (f := fun l : LogPoly K ↦
          if l.R = 0 then 1 else l.R) hl)
        simpa [hR] using this
      have hs : (l.R.map (algebraMap K p.SplittingField)).Splits :=
        hspl.of_dvd (Polynomial.map_ne_zero hp) (Polynomial.map_dvd _ hdvd)
      rw [LogPoly.roots, ← hs.natDegree_eq_card_roots, natDegree_map]
  obtain ⟨hC, heq⟩ := h p.SplittingField hcard
  refine hasElementaryIntegral_of_liouville_algebraic f (algebraMap K p.SplittingField g)
    (logs.flatMap fun l ↦ (l.roots p.SplittingField).toList.map (logPair _ l)) ?_ ?_
  · intro cw hcw
    obtain ⟨l, hl, hcw⟩ := List.mem_flatMap.1 hcw
    obtain ⟨γ, hγ, rfl⟩ := List.mem_map.1 hcw
    have hγ' : γ ∈ l.roots p.SplittingField := Multiset.mem_toList.1 hγ
    simp only [logPair]
    split_ifs with hS
    · simp
    · exact ⟨hC l hl γ hγ', hS⟩
  · rw [heq, value_sum_eq]

/-- An answer that meets `IntSpec` decides: `nonElem` exactly when there is no elementary integral. -/
theorem IntSpec.hasElementaryIntegral_iff [Differential K] [CharZero K] {α : Type*} {sem : α → K} {tp : GPoly α → K[X]} {f : K} {r : IntResult α}
    (h : IntSpec sem tp f r) : HasElementaryIntegral f ↔ r ≠ .nonElem := by
  cases r with
  | nonElem => exact ⟨fun he ↦ absurd he h, fun hn ↦ absurd rfl hn⟩
  | elem g logs => exact ⟨fun _ ↦ by simp, fun _ ↦ hasElementaryIntegral_of_holds h⟩

end VerifiedRisch
