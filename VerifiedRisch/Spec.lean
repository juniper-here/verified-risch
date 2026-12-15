import RischTragerBronstein.Elementary.Defs
import RischTragerBronstein.Computable.CField
import Mathlib.FieldTheory.Differential.Basic
import VerifiedRisch.LdrBasic

/-!
# What the integrator promises (milestone 1, step 1.1)

A differential field `K` is handled through a computable model in the sense of RTB's
`Computable/CField`: codes `α` with executable operations `COps α`, and a semantics `CField α K O`
into `K`. On top of the field operations, a field that the Risch algorithm can work over offers
procedures, collected in `RischOps`:

* `integrate f`: either an elementary antiderivative of `f`, in the form
  `f = g′ + Σ_{R(γ) = 0} C(γ) · (S(γ))′ / S(γ)` with every `C(γ)` a constant, or the verdict that
  `f` has no elementary antiderivative;
* `prde a bs`: all solutions `y` and constants `c` of the parametric equation
  `y′ + a y = Σ cᵢ bᵢ`, as a spanning family together with linear conditions;
* `logDerivRel f ws`: a relation `n f = v′ / v + Σ cᵢ wᵢ` with `n ≠ 0` and rational `cᵢ`, or the
  verdict that none exists;
* `intRoots p`: the integer roots of a nonzero polynomial whose coefficients are constants;
* `ratRoots p`: the rational roots of a nonzero polynomial;
* `ratNull N rows`: a basis of the rational solutions of a linear system;
* `cRoots p`: the constant roots of a nonzero polynomial whose coefficients are constants.

`logDerivRel` is only promised to be complete when every `wᵢ` lies in a class `ldrOk` that the
field chooses (closed under sums and constant multiples, containing all `g′` and `v′ / v`;
DESIGN D7).

`RischField` holds the proofs that these do what they say. The tower construction (later steps)
builds a `RischField` for `K(t)` from one for `K`; this file only states the contract, and
`VerifiedRisch.Base` gives the instance for `ℚ`.

The specification of a log part quantifies over every differential extension `E` of `K` in which
the polynomials `R` split, so it says nothing about how roots are represented. A Rothstein–Trager
log part is the case `C = z` (with `R` the resultant); a log part read off the residues of `b / s`
is `R = s`, `C = ` the residue polynomial, `S = t - z`. For an empty log part the specification
is just `f = g′`.
-/

universe u

open Polynomial Differential

namespace VerifiedRisch

/-- `Σ cᵢ bᵢ`. Extra entries of the longer list are ignored. -/
def combo {K : Type*} [Mul K] [AddCommMonoid K] (cs bs : List K) : K :=
  (List.zipWith (· * ·) cs bs).sum

@[simp] lemma combo_nil_left {K : Type*} [Mul K] [AddCommMonoid K] (bs : List K) :
    combo [] bs = 0 := rfl

@[simp] lemma combo_cons {K : Type*} [Mul K] [AddCommMonoid K] (c b : K) (cs bs : List K) :
    combo (c :: cs) (b :: bs) = c * b + combo cs bs := by
  simp [combo]

/-- One term `Σ_{R(γ) = 0} C(γ) · logDeriv (S(γ))` of a log part, as codes: `R`, `C` and `S` are
polynomials in a new variable `z` with coefficients in the field. -/
structure LogTerm (α : Type*) where
  R : GPoly α
  C : GPoly α
  S : GPoly α

/-- The answer of the integrator. -/
inductive IntResult (α : Type*)
  /-- `f = g′ + Σ` (log terms) -/
  | elem (g : α) (logs : List (LogTerm α))
  /-- `f` has no elementary antiderivative -/
  | nonElem

section Semantics

variable {K : Type u} [Field K] [Differential K]

/-- A log term `(R, C, S)` over `K`, as polynomials. -/
structure LogPoly (K : Type*) [Field K] where
  R : K[X]
  C : K[X]
  S : K[X]

/-- The roots in `E` of `R`, counted with multiplicity. -/
noncomputable def LogPoly.roots (E : Type u) [Field E] [Algebra K E] (l : LogPoly K) :
    Multiset E :=
  (l.R.map (algebraMap K E)).roots

/-- The value in `E` of one log term: the sum of `C(γ) · logDeriv (S(γ))` over the roots `γ` of
`R` in `E`, counted with multiplicity. -/
noncomputable def LogPoly.value (E : Type u) [Field E] [Differential E] [Algebra K E]
    (l : LogPoly K) : E :=
  (l.roots E |>.map fun γ ↦
    (l.C.map (algebraMap K E)).eval γ * logDeriv ((l.S.map (algebraMap K E)).eval γ)).sum

/-- In every differential extension `E` of `K` in which each `R` splits, every coefficient `C(γ)`
is a constant and `f = g′ + Σ (log terms)`. -/
def Holds (f g : K) (logs : List (LogPoly K)) : Prop :=
  ∀ (E : Type u) [Field E] [Differential E] [Algebra K E] [DifferentialAlgebra K E],
    (∀ l ∈ logs, Multiset.card (l.roots E) = l.R.natDegree) →
      (∀ l ∈ logs, ∀ γ ∈ l.roots E, ((l.C.map (algebraMap K E)).eval γ)′ = 0) ∧
      algebraMap K E f = (algebraMap K E g)′ + (logs.map fun l ↦ l.value E).sum

/-- With no log part, `Holds` is the equation `f = g′` in `K`. -/
lemma holds_nil_iff (f g : K) : Holds f g [] ↔ f = g′ := by
  constructor
  · intro h
    have := (h K (fun _ h ↦ by simp at h)).2
    simpa using this
  · intro h E _ _ _ _ _
    simp [h, deriv_algebraMap]

/-- The specification of `integrate` at `f`, given the semantics `sem` of codes and `toPoly` of
coefficient lists. -/
def IntSpec {α : Type*} (sem : α → K) (toPoly : GPoly α → K[X]) (f : K) : IntResult α → Prop
  | .elem g logs => Holds f (sem g) (logs.map fun l ↦ ⟨toPoly l.R, toPoly l.C, toPoly l.S⟩)
  | .nonElem => ¬ HasElementaryIntegral f

/-- The specification of `prde a bs = (hs, rows)`: for every `y` and constants `cs`, `y` solves
`y′ + a y = Σ cᵢ bᵢ` exactly when `y = Σ dⱼ hⱼ` for constants `ds` such that every row `ρ` of the
linear system satisfies `Σ ρₖ (cs ++ ds)ₖ = 0`. -/
def PRDESpec (a : K) (bs hs : List K) (rows : List (List K)) : Prop :=
  ∀ (y : K) (cs : List K), cs.length = bs.length → (∀ c ∈ cs, c′ = 0) →
    (y′ + a * y = combo cs bs ↔
      ∃ ds : List K, ds.length = hs.length ∧ (∀ d ∈ ds, d′ = 0) ∧ y = combo ds hs ∧
        ∀ ρ ∈ rows, combo ρ (cs ++ ds) = 0)

/-- `n f = logDeriv v + Σ cᵢ wᵢ` with `n ≠ 0`, rational `cᵢ` (one per `wᵢ`) and `v ≠ 0`. -/
def IsLogDerivRel [CharZero K] (f : K) (ws : List K) (n : ℤ) (cs : List ℚ) (v : K) : Prop :=
  n ≠ 0 ∧ cs.length = ws.length ∧ v ≠ 0 ∧
    (n : K) * f = logDeriv v + combo (cs.map fun c : ℚ ↦ (c : K)) ws

/-- The specification of `logDerivRel f ws`: a relation when it returns one, and none exists when
it returns `none`. -/
def LogDerivRelSpec [CharZero K] (f : K) (ws : List K) : Option (ℤ × List ℚ × K) → Prop
  | some (n, cs, v) => IsLogDerivRel f ws n cs v
  | none => ∀ n cs v, ¬ IsLogDerivRel f ws n cs v

/-- `Σ_{j<N} ρⱼ xⱼ` for a row `ρ` and rational `x`. -/
noncomputable def ratApp [CharZero K] (N : ℕ) (ρ : List K) (x : ℕ → ℚ) : K :=
  ∑ j ∈ Finset.range N, ρ.getD j 0 * (x j : K)

/-- The specification of `ratNull N rows = vs`: every `v ∈ vs` solves the system, and every
rational solution is a rational combination of the `vs` (in the first `N` entries). -/
def RatNullSpec [CharZero K] (N : ℕ) (rows : List (List K)) (vs : List (List ℚ)) : Prop :=
  (∀ v ∈ vs, ∀ ρ ∈ rows, ratApp N ρ (fun j ↦ v.getD j 0) = 0) ∧
    ∀ x : ℕ → ℚ, (∀ ρ ∈ rows, ratApp N ρ x = 0) →
      ∃ z : ℕ → ℚ, ∀ j < N, x j = ∑ l ∈ Finset.range vs.length, z l * (vs.getD l []).getD j 0

end Semantics

/-- The executable part of a field the Risch algorithm can work over: field operations and the
its procedures. Pure data, so that it can be evaluated. -/
structure RischOps (α : Type*) where
  O : COps α
  integrate : α → IntResult α
  prde : α → List α → List α × List (List α)
  logDerivRel : α → List α → Option (ℤ × List ℚ × α)
  intRoots : List α → List ℤ
  ratRoots : List α → List ℚ
  ratNull : ℕ → List (List α) → List (List ℚ)
  cRoots : List α → List α

/-- The proofs that `P` is correct for the differential field `K`. -/
structure RischField {α : Type*} (K : Type u) [Field K] [Differential K] [CharZero K]
    (P : RischOps α) where
  M : CField α K P.O
  integrate_spec : ∀ f, IntSpec M.sem (GPoly.toPoly M) (M.sem f) (P.integrate f)
  prde_spec : ∀ a bs, PRDESpec (M.sem a) (bs.map M.sem) ((P.prde a bs).1.map M.sem)
    ((P.prde a bs).2.map fun ρ ↦ ρ.map M.sem)
  /-- The `wᵢ` for which `logDerivRel` is complete (D7). -/
  ldrOk : K → Prop
  ldrOk_add : ∀ a b, ldrOk a → ldrOk b → ldrOk (a + b)
  ldrOk_csmul : ∀ c a, c′ = 0 → ldrOk a → ldrOk (c * a)
  ldrOk_deriv : ∀ g : K, ldrOk g′
  ldrOk_logDeriv : ∀ v : K, ldrOk (logDeriv v)
  logDerivRel_spec : ∀ f ws, (∀ w ∈ ws, ldrOk (M.sem w)) → LogDerivRelSpec (M.sem f) (ws.map M.sem)
    ((P.logDerivRel f ws).map fun r ↦ (r.1, r.2.1, M.sem r.2.2))
  intRoots_spec : ∀ p : List α, (∀ a ∈ p, (M.sem a)′ = 0) → GPoly.toPoly M p ≠ 0 →
    ∀ n : ℤ, n ∈ P.intRoots p ↔ (GPoly.toPoly M p).eval (n : K) = 0
  ratRoots_spec : ∀ p : List α, GPoly.toPoly M p ≠ 0 →
    ∀ r : ℚ, r ∈ P.ratRoots p ↔ (GPoly.toPoly M p).eval (r : K) = 0
  ratNull_spec : ∀ N rows, RatNullSpec N (rows.map fun ρ ↦ ρ.map M.sem) (P.ratNull N rows)
  cRoots_spec : ∀ p : List α, (∀ a ∈ p, (M.sem a)′ = 0) → GPoly.toPoly M p ≠ 0 →
    (∀ u ∈ P.cRoots p, (M.sem u)′ = 0 ∧ (GPoly.toPoly M p).eval (M.sem u) = 0) ∧
    ∀ c : K, c′ = 0 → (GPoly.toPoly M p).eval c = 0 → ∃ u ∈ P.cRoots p, M.sem u = c

/-- `ldrOk` is closed under rational multiples. -/
theorem RischField.ldrOk_qsmul {α : Type*} {K : Type u} [Field K] [Differential K] [CharZero K]
    {P : RischOps α} (R : RischField K P) (q : ℚ) (a : K) (h : R.ldrOk a) :
    R.ldrOk ((q : K) * a) :=
  R.ldrOk_csmul _ _ (deriv_ratCast q) h

/-- Sanity check of the specification: an answer without a log part is an elementary integral. -/
theorem hasElementaryIntegral_of_holds_nil {K : Type u} [Field K] [Differential K] {f g : K}
    (h : Holds f g []) : HasElementaryIntegral f := by
  rw [(holds_nil_iff f g).1 h]
  exact hasElementaryIntegral_of_deriv g

end VerifiedRisch
