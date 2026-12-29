import RischTragerBronstein.Computable.CField
import RischTragerBronstein.Algebraic.SupBivar

/-!
# Evaluating polynomials at codes

For a computable model `M` of `K` and a map `κ` from a coefficient ring `R` to codes that denotes a
ring homomorphism `γ : R → K`, Horner's rule evaluates a polynomial `p ∈ R[x]` at a code `xc`
(`evC`, value `p(x)` with coefficients through `γ`) and a bivariate `W ∈ R[x][y]` at codes
`xc, yc` (`evB`). Sums, powers and quotients of codes complete what RTB's witness formulas need.
-/

open Polynomial

namespace VerifiedRisch

namespace CodeEval

variable {α : Type*} (O : COps α) {R : Type*} [CommRing R] (κ : R → α)

/-- `p(x)` by Horner's rule. -/
def evC (xc : α) : CPoly R → α
  | [] => O.zero
  | a :: p => O.add (κ a) (O.mul xc (evC xc p))

/-- `W(x, y)`, `W` given by its `y`-coefficients. -/
def evB (xc yc : α) : Sup.BPoly R → α
  | [] => O.zero
  | a :: W => O.add (evC O κ xc a) (O.mul yc (evB xc yc W))

/-- `aᵏ`. -/
def powC (a : α) : ℕ → α
  | 0 => O.one
  | k + 1 => O.mul (powC a k) a

/-- Integer powers. -/
def zpowC (y : α) : ℤ → α
  | .ofNat n => powC O y n
  | .negSucc n => O.inv (powC O y (n + 1))

/-- `Σ aᵢ`. -/
def sumC : List α → α
  | [] => O.zero
  | a :: l => O.add a (sumC l)

/-- `a / b`. -/
def divC (a b : α) : α := O.mul a (O.inv b)

variable {K : Type*} [Field K] [Differential K] (M : CField α K O) (γ : R →+* K)
  (hκ : ∀ c, M.sem (κ c) = γ c)

include hκ in
lemma sem_evC (xc : α) (p : CPoly R) :
    M.sem (evC O κ xc p) = (CPoly.toPoly p).eval₂ γ (M.sem xc) := by
  induction p with
  | nil => simp [evC, M.sem_zero]
  | cons a p ih => simp [evC, M.sem_add, M.sem_mul, ih, hκ]

include hκ in
lemma sem_evB (xc yc : α) (W : Sup.BPoly R) :
    M.sem (evB O κ xc yc W) = ((Sup.toB W).map (eval₂RingHom γ (M.sem xc))).eval (M.sem yc) := by
  induction W with
  | nil => simp [evB, M.sem_zero]
  | cons a W ih => simp [evB, M.sem_add, M.sem_mul, ih, sem_evC O κ M γ hκ]

omit [CommRing R] in
lemma sem_powC (a : α) (k : ℕ) : M.sem (powC O a k) = M.sem a ^ k := by
  induction k with
  | zero => simp [powC, M.sem_one]
  | succ k ih => simp [powC, M.sem_mul, ih, pow_succ]

lemma sem_zpowC (y : α) (i : ℤ) : M.sem (zpowC O y i) = M.sem y ^ i := by
  cases i with
  | ofNat n => rw [zpowC, sem_powC]; exact (zpow_natCast _ _).symm
  | negSucc n => rw [zpowC, M.sem_inv, sem_powC, zpow_negSucc]

omit [CommRing R] in
lemma sem_sumC (l : List α) : M.sem (sumC O l) = (l.map M.sem).sum := by
  induction l with
  | nil => simp [sumC, M.sem_zero]
  | cons a l ih => simp [sumC, M.sem_add, ih]

omit [CommRing R] in
lemma sem_divC (a b : α) : M.sem (divC O a b) = M.sem a / M.sem b := by
  simp [divC, M.sem_mul, M.sem_inv, div_eq_mul_inv]

omit [CommRing R] in
/-- A sum over `range n`, as a list of codes. -/
lemma sem_sumC_range (n : ℕ) (g : ℕ → α) :
    M.sem (sumC O ((List.range n).map g)) = ∑ i ∈ Finset.range n, M.sem (g i) := by
  rw [sem_sumC, List.map_map]
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih,
      Finset.sum_range_succ]; simp

end CodeEval

section Horner

/-- Horner's scheme: the value of a polynomial at `τ`, its coefficients mapped by `f`. -/
def horner {α β : Type*} (O : COps β) (f : α → β) (τ : β) (p : GPoly α) : β :=
  p.foldr (fun a acc ↦ O.add (f a) (O.mul τ acc)) O.zero

variable {α β : Type*} {A : COps α} {O : COps β} {K E : Type*} [Field K] [Differential K]
  [Field E] [Differential E] (M : CField α K A) (N : CField β E O)

/-- `horner` evaluates at `τ`, when `f` is a homomorphism on codes. -/
lemma sem_horner_hom {f : α → β} (γ : K →+* E) (hf : ∀ a, N.sem (f a) = γ (M.sem a)) (τ : β)
    (p : GPoly α) : N.sem (horner O f τ p) = (GPoly.toPoly M p).eval₂ γ (N.sem τ) := by
  induction p with
  | nil => simp [horner, N.sem_zero]
  | cons a p ih =>
    rw [horner, List.foldr_cons, ← horner, N.sem_add, N.sem_mul, ih, hf, GPoly.toPoly_cons,
      eval₂_add, eval₂_C, eval₂_mul, eval₂_X]

/-- `horner` with the identity on coefficients. -/
lemma sem_horner_id (x : β) (p : GPoly β) :
    N.sem (horner O id x p) = (GPoly.toPoly N p).eval (N.sem x) :=
  sem_horner_hom N N (RingHom.id E) (fun _ ↦ rfl) x p

end Horner

end VerifiedRisch
