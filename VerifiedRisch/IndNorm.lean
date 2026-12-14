import VerifiedRisch.IndNormSem
import VerifiedRisch.ConstRoots
import RischTragerBronstein.Computable.DetF
import RischTragerBronstein.Computable.GEuclidDegree

/-!
# The indicial norm, computed

`indNorm q a b` computes, as a polynomial in `z` over `K`, the norm
`N(z) = det multMat(Q, A − z B)` of `A − z B` modulo `Q` (`Q, A, B` the polynomials in `t`
denoted by `q, a, b`, `Q` monic): the multiplication matrix by reductions `(A tʲ) mod Q`,
`(B tʲ) mod Q`, then RTB's Laplace determinant `detF` over polynomials in `z`.

* `eval_indNorm`: `N(e) = det multMat(Q, A − e B)`;
* `indNorm_eval_eq_zero`: a common irreducible factor of `Q` and `A − e B` makes `e` a root;
* `indNorm_ne_zero`: if `A` is prime to `Q`, `N ≠ 0`.

`indBound` is then a bound on the natural roots of `N` (`ConstRoots`).
-/

open Polynomial Differential

namespace VerifiedRisch

variable {α : Type*} (O : COps α)

/-- `p tʲ`. -/
def shiftX (j : ℕ) (p : GPoly α) : GPoly α := List.replicate j O.zero ++ p

/-- Coefficient `i` of `p mod q`. -/
def remCoeff (q p : GPoly α) (i : ℕ) : α := (GPoly.divMod O p q).2.getD i O.zero

/-- Entry `(i, j)` of `multMat(Q, A − z B)`, as a polynomial in `z`. -/
def indEntry (q a b : GPoly α) (i j : ℕ) : GPoly α :=
  [remCoeff O q (shiftX O j a) i, O.neg (remCoeff O q (shiftX O j b) i)]

/-- The indicial norm `det multMat(Q, A − z B)`, a polynomial in `z`. -/
def indNorm (q a b : GPoly α) : GPoly α :=
  Tower.Sys.detF [] [O.one] (GPoly.add O) (GPoly.mul O) (GPoly.neg O) ((GPoly.trim O q).length - 1)
    fun i j ↦ indEntry O q a b i j

/-- A bound on the natural roots of the indicial norm. -/
def indBound (P : RischOps α) (q a b : GPoly α) : ℕ := natRootBound P (indNorm P.O q a b)

section Semantics

variable {O} {K : Type*} [Field K] [Differential K] (M : CField α K O)

local notation "tp" => GPoly.toPoly M

lemma toPoly_replicate_zero (j : ℕ) : tp (List.replicate j O.zero) = 0 := by
  induction j with
  | zero => rfl
  | succ j ih => simp [List.replicate_succ, ih, M.sem_zero]

lemma toPoly_shiftX (j : ℕ) (p : GPoly α) : tp (shiftX O j p) = tp p * X ^ j := by
  rw [shiftX, GPoly.toPoly_append, toPoly_replicate_zero, List.length_replicate]; ring

lemma toPoly_rem (q p : GPoly α) (hq : (tp q).Monic) :
    tp (GPoly.divMod O p q).2 = tp p %ₘ tp q := by
  have h := GPoly.divMod_spec M p q
  have hlt := GPoly.divMod_degree_lt M p q hq.ne_zero
  exact ((div_modByMonic_unique (tp (GPoly.divMod O p q).1) _ hq ⟨by rw [h]; ring, hlt⟩).2).symm

lemma sem_remCoeff (q p : GPoly α) (hq : (tp q).Monic) (i : ℕ) :
    M.sem (remCoeff O q p i) = (tp p %ₘ tp q).coeff i := by
  rw [← toPoly_rem M q p hq, GPoly.coeff_toPoly, remCoeff, List.getD_eq_getElem?_getD,
    List.getD_eq_getElem?_getD, List.getElem?_map]
  cases (GPoly.divMod O p q).2[i]? <;> simp [M.sem_zero]

lemma eval_indEntry (q a b : GPoly α) (hq : (tp q).Monic) (i j : ℕ) (e : K) :
    (tp (indEntry O q a b i j)).eval e = (((tp a - C e * tp b) * X ^ j) %ₘ tp q).coeff i := by
  simp only [indEntry, GPoly.toPoly_cons, GPoly.toPoly_nil, M.sem_neg, sem_remCoeff M q _ hq,
    toPoly_shiftX, eval_add, eval_C, eval_mul, eval_X, mul_zero, add_zero]
  rw [sub_mul, sub_modByMonic, mul_assoc, ← smul_eq_C_mul, smul_modByMonic, coeff_sub,
    coeff_smul, smul_eq_mul]
  ring

lemma eval_detF_indEntry (q a b : GPoly α) (hq : (tp q).Monic) (e : K) (n : ℕ)
    (hn : n = (tp q).natDegree) :
    (tp (Tower.Sys.detF [] [O.one] (GPoly.add O) (GPoly.mul O) (GPoly.neg O) n
      fun i j ↦ indEntry O q a b i j)).eval e =
      (Tower.Sys.multMat (tp q) (tp a - C e * tp b)).det := by
  subst hn
  rw [Tower.Sys.detF_spec [] [O.one] (GPoly.add O) (GPoly.mul O) (GPoly.neg O) tp rfl
    (by simp [M.sem_one]) (GPoly.toPoly_add M) (GPoly.toPoly_mul M) (GPoly.toPoly_neg M)]
  rw [← coe_evalRingHom, RingHom.map_det]
  congr 1
  ext i j
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, coe_evalRingHom,
    eval_indEntry M q a b hq, Tower.Sys.multMat]

theorem eval_indNorm (q a b : GPoly α) (hq : (tp q).Monic) (e : K) :
    (tp (indNorm O q a b)).eval e = (Tower.Sys.multMat (tp q) (tp a - C e * tp b)).det := by
  refine eval_detF_indEntry M q a b hq e _ ?_
  have hne : GPoly.trim O q ≠ [] := fun h ↦ hq.ne_zero ((GPoly.trim_eq_nil_iff M q).mp h)
  exact (GPoly.natDegree_toPoly_of_trim_ne_nil M hne).1.symm

/-- **A common factor makes `e` a root of the indicial norm.** -/
theorem indNorm_eval_eq_zero (q a b : GPoly α) (hq : (tp q).Monic) (e : K) (p : K[X])
    (hp : Irreducible p) (hpq : p ∣ tp q) (hpP : p ∣ tp a - C e * tp b) :
    (tp (indNorm O q a b)).eval e = 0 := by
  rw [eval_indNorm M q a b hq]
  exact Tower.Sys.det_multMat_eq_zero _ _ p hq hp hpq hpP

/-- **The indicial norm is not zero** when `A` is prime to `Q`. -/
theorem indNorm_ne_zero [CharZero K] (q a b : GPoly α) (hq : (tp q).Monic)
    (hc : IsCoprime (tp a) (tp q)) : tp (indNorm O q a b) ≠ 0 := by
  obtain ⟨k, -, hk⟩ := exists_coprime_sub (tp a) (tp b) (tp q) hq.ne_zero hc
  intro h0
  have := eval_indNorm M q a b hq (k : K)
  rw [h0, eval_zero] at this
  exact det_multMat_ne_zero _ _ hq hk this.symm

/-- **The indicial bound**: every natural `e` for which `Q` and `A − e B` share an irreducible
factor is at most `indBound`. -/
theorem le_indBound {P : RischOps α} [CharZero K] (R : RischField K P) (q a b : GPoly α)
    (hq : (GPoly.toPoly R.M q).Monic) (hc : IsCoprime (GPoly.toPoly R.M a) (GPoly.toPoly R.M q))
    (e : ℕ) (p : K[X]) (hp : Irreducible p) (hpq : p ∣ GPoly.toPoly R.M q)
    (hpP : p ∣ GPoly.toPoly R.M a - C (e : K) * GPoly.toPoly R.M b) :
    e ≤ indBound P q a b :=
  natRootBound_spec R _ (indNorm_ne_zero R.M q a b hq hc) e
    (indNorm_eval_eq_zero R.M q a b hq e p hp hpq hpP)

end Semantics

end VerifiedRisch
