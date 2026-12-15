import VerifiedRisch.CurveBar

/-!
# Absolute irreducibility of a curve by Eisenstein's criterion

`eisCheck C0 c`: the curve `F(x, y)`, monic in `y`, is Eisenstein at `x = c`: every coefficient
below the leading one vanishes at `c`, and the constant one only simply. Then `F` is irreducible
over `K̄[x]` (`absIrr_of_eisCheck`), the hypothesis `AbsIrr` of the curve level. This is a
sufficient check, not a decision: curves that fail it may still be absolutely irreducible.
-/

open Polynomial CPoly

namespace VerifiedRisch

namespace CurveBar

open Nf

variable {f : CPoly ℚ} [Fact (Irreducible (toPoly f))]

/-- **Eisenstein at `x = c`.** -/
def eisCheck (C0 : Curves.CurveProb (NFC.NF f)) (c : NFC.NF f) : Bool :=
  (List.range C0.n).all (fun i ↦ decide (Kron.evalC (C0.Fc.getD i []) c = 0)) &&
    decide (Kron.evalC (CPoly.deriv (C0.Fc.getD 0 [])) c ≠ 0)

lemma eval_map_ιb (q : (NFC.NF f)[X]) (c : NFC.NF f) :
    (q.map (ιb f)).eval (ιb f c) = ιb f (q.eval c) := by
  rw [eval_map, eval₂_at_apply]

/-- **Eisenstein's criterion gives absolute irreducibility.** -/
theorem absIrr_of_eisCheck {C0 : Curves.CurveProb (NFC.NF f)} (hS : C0.shapeOK = true)
    (c : NFC.NF f) (h : eisCheck C0 c = true) : AbsIrr f C0 := by
  simp only [eisCheck, Bool.and_eq_true, List.all_eq_true, List.mem_range,
    decide_eq_true_eq] at h
  obtain ⟨hlow, hd⟩ := h
  obtain ⟨hn0, ⟨-, hnat, -⟩, -⟩ := CurveNF.shapeFacts C0 hS
  have hmon := fbar_monic (f := f) hS
  set a := ιb f c
  set P : Ideal (Kbar f)[X] := Ideal.span {X - Polynomial.C a}
  have hprime : P.IsPrime := (Ideal.span_singleton_prime (X_sub_C_ne_zero a)).2 (prime_X_sub_C a)
  have hdeg : (Fbar f C0).natDegree = C0.n := by
    rw [Fbar, (CurveNF.shapeFacts C0 hS).2.1.1.natDegree_map, hnat]
  have hcoeff : ∀ j, (Fbar f C0).coeff j = (toPoly (C0.Fc.getD j [])).map (ιb f) := by
    intro j
    rw [Fbar, coeff_map, Sup.coeff_toB]; rfl
  have hmem : ∀ q : (NFC.NF f)[X], q.map (ιb f) ∈ P ↔ q.eval c = 0 := by
    intro q
    rw [Ideal.mem_span_singleton, dvd_iff_isRoot, IsRoot.def, eval_map_ιb,
      map_eq_zero_iff _ (ιb f).injective]
  refine Polynomial.IsEisensteinAt.irreducible ?_ hprime hmon.isPrimitive (by omega)
  refine ⟨?_, ?_, ?_⟩
  · rw [hmon.leadingCoeff]
    exact fun h1 ↦ hprime.ne_top (Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one)
  · intro j hj
    rw [hcoeff, hmem, ← Kron.evalC_eq]
    exact hlow j (by omega)
  · rw [hcoeff, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    rintro ⟨r, hr⟩
    apply hd
    rw [Kron.evalC_eq, toPoly_deriv]
    apply (ιb f).injective
    rw [map_zero, ← eval_map_ιb, ← derivative_map, hr]
    simp [derivative_mul, derivative_pow, a]
