import RischTragerBronstein.Torsion.ValidExt
import VerifiedRisch.CurveEmb

/-!
# Facts about curve problems used by the existence proofs

* `shapeFacts`: what `shapeOK` says about `n`, `F`, its inversion, `R0` and `D · disc`;
* `bezoutMap`: a Bézout identity survives a ring map;
* `preOf`: chosen preimages of finitely many algebraic numbers in a number field.
-/

open Polynomial

namespace CurveNF

open CPoly Sup NFC Curves

section Shape

variable {F : Type*} [Field F] [DecidableEq F]

/-- What `shapeOK` gives: `n > 0`, `F` and its inversion are monic of degree `n`, the coefficient degrees
are bounded by `k`, and `R0` and `D · disc` are non-zero. -/
lemma shapeFacts (P : CurveProb F) (hS : P.shapeOK = true) :
    0 < P.n ∧ ((toB P.Fc).Monic ∧ (toB P.Fc).natDegree = P.n ∧ ∀ i, ((toB P.Fc).coeff i).natDegree ≤ P.k) ∧
      ((toB (invB P.Fc P.k (P.k * P.n))).Monic ∧
        (toB (invB P.Fc P.k (P.k * P.n))).natDegree = P.n) ∧
      toPoly P.R0 ≠ 0 ∧ toPoly (mul P.D (discRC P.Fc P.n P.k)) ≠ 0 := by
  simp only [CurveProb.shapeOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range, Bool.not_eq_true'] at hS
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, _⟩, h7⟩, _⟩, h9⟩, _⟩, _⟩ := hS
  have hR0 : toPoly P.R0 ≠ 0 := fun h0 ↦ by
    rw [← trim_eq_nil_iff] at h0; rw [h0] at h9; simp at h9
  refine ⟨h1, shape_monic P.Fc P.n P.k h2 h3 h7, monic_of_shape _ P.n h4 h5, hR0, ?_⟩
  rw [CPoly.toPoly_mul, mul_comm, ← CPoly.toPoly_mul, ← toPoly_trim]
  exact hR0

end Shape

/-- A Bézout identity `R = A W + B W′` after a ring map. -/
lemma bezoutMap {K L : Type*} [CommRing K] [CommRing L] (ι : K →+* L) (W : K[X][X]) (R : K[X])
    (A B : K[X][X]) (hAB : Polynomial.C R = A * W + B * derivative W) :
    Polynomial.C (R.map ι) = A.map (mapRingHom ι) * W.map (mapRingHom ι) +
      B.map (mapRingHom ι) * derivative (W.map (mapRingHom ι)) := by
  have h := congrArg (Polynomial.map (mapRingHom ι)) hAB
  rw [Polynomial.map_C, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul,
    ← Polynomial.derivative_map, coe_mapRingHom] at h
  exact h

/-- Chosen preimages under `ψ`, correct on every value that has one. -/
noncomputable def preOf {A B : Type*} [Zero A] (ψ : A → B) (x : B) : A := by
  classical
  exact if h : ∃ c, ψ c = x then h.choose else 0

lemma preOf_spec {A B : Type*} [Zero A] (ψ : A → B) {x : B} (h : ∃ c, ψ c = x) :
    ψ (preOf ψ x) = x := by
  classical
  unfold preOf
  simp only [h, ↓reduceDIte]
  exact h.choose_spec

section Root

variable (f : CPoly ℚ) [Fact (Irreducible (toPoly f))] (M : CPoly ℚ) [Fact (Irreducible (toPoly M))]

omit [Fact (Irreducible (toPoly f))] in
/-- A preimage of a root of `f` is a root of `f`. -/
lemma aeval_pre_root {R : Type*} [Field R] [CharZero R] (ψ : NF M →+* R) {z : R}
    (hz : aeval z (toPoly f) = 0) {r : NF M} (hr : ψ r = z) : aeval r (toPoly f) = 0 := by
  apply ψ.injective
  rw [map_zero, ← hz, ← hr]
  exact (Polynomial.aeval_algHom_apply ψ.toRatAlgHom r (toPoly f)).symm

end Root

end CurveNF
