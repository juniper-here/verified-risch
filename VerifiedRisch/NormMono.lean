import RischTragerBronstein.Computable.CFrac
import VerifiedRisch.NormFrac

/-!
# The tower step with fractions in lowest terms

`COps.nmonomial O w` is RTB's `COps.monomial O w` (fractions of coded polynomials, `t′ = w`) with
the results of `add`, `mul` and `deriv` put in lowest terms with a monic denominator (`normFrac`).
Without it the numerators and denominators grow at every operation. `CField.nmonomial M w`: it
models the same field `(K(t), t′ = W)` with the same semantics (`GFrac.sem M`), because `normFrac`
does not change the value (`normFrac_spec`).
-/

open Polynomial Differential

namespace COps

variable {α : Type*} (O : COps α)

/-- **The tower step in lowest terms**, operations. -/
def nmonomial (w : GPoly α) : COps (GFrac α) :=
  { O.monomial w with
    add := fun a b ↦ VerifiedRisch.normFrac O ((O.monomial w).add a b)
    mul := fun a b ↦ VerifiedRisch.normFrac O ((O.monomial w).mul a b)
    deriv := fun a ↦ VerifiedRisch.normFrac O ((O.monomial w).deriv a) }

end COps

namespace CField

variable {α K : Type*} [Field K] [Differential K] {O : COps α} (M : CField α K O)

lemma sem_normFrac (q : GFrac α) : GFrac.sem M (VerifiedRisch.normFrac O q) = GFrac.sem M q :=
  (VerifiedRisch.normFrac_spec M q).1

/-- **The tower step in lowest terms**, model: the same field and semantics as
`CField.monomial M w`. -/
noncomputable def nmonomial (w : GPoly α) :
    @CField (GFrac α) (RatFunc K) _ (ratFuncOfDeriv (GPoly.toPoly M w)) (O.nmonomial w) :=
  letI : Differential (RatFunc K) := ratFuncOfDeriv (GPoly.toPoly M w)
  let N := CField.monomial M w
  { sem := GFrac.sem M
    sem_zero := N.sem_zero
    sem_one := N.sem_one
    sem_add := fun a b ↦ (sem_normFrac M _).trans (N.sem_add a b)
    sem_neg := N.sem_neg
    sem_mul := fun a b ↦ (sem_normFrac M _).trans (N.sem_mul a b)
    sem_inv := N.sem_inv
    sem_deriv := fun a ↦ (sem_normFrac M _).trans (N.sem_deriv a)
    sem_natCast := N.sem_natCast
    isZero_iff := N.isZero_iff }

end CField
