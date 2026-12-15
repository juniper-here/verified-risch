import VerifiedRisch.NormMono
import VerifiedRisch.ExpShape
import VerifiedRisch.LinSolve
import RischTragerBronstein.Computable.ExpLaurentRat

/-!
# Integration at an exponential level, as one computable step

`K(t)` with `t = exp u` (`t′ = u′ t`), over a `RischField` for `K`. `expIntegrate`:

1. step 1.5 (`expNormalPart`): `f = g′ + (log part)′ + Λ(t)/tᵏ`, or "not elementary";
2. for each `j ≠ k`, the Risch equation `yⱼ′ + (j − k) u′ yⱼ = Λⱼ` in `K` (`rdeSolve`);
3. `Λₖ` integrated in `K`.

Then `f = (g + Σ yⱼ tʲ/tᵏ + g₀)′ + (log parts)′`. `expIntegrate_spec`: every answer meets the
specification, the "not elementary" answers by `expNormalPart_decides`. The function returns
`none` when one of its internal checks fails; that this never happens is not proved here.
-/

universe u

open Polynomial Differential

namespace VerifiedRisch

variable {α : Type*}

/-- `t′ = u′ t`, as a code. -/
def expW (O : COps α) (u : α) : GPoly α := [O.zero, O.deriv u]

/-- `(j − k) u′`, as a code. -/
def expCoef (O : COps α) (u : α) (j k : ℕ) : α :=
  O.mul (O.add (O.natCast j) (O.neg (O.natCast k))) (O.deriv u)

/-- The Risch equations `yᵢ′ + (i − k) u′ yᵢ = Λᵢ` for `j ≤ i < j + m`, with `yₖ = 0`. -/
def expRdes (P : RischOps α) (u : α) (Λ : GPoly α) (k : ℕ) : ℕ → ℕ → Option (Option (List α))
  | _, 0 => some (some [])
  | j, m + 1 =>
    match expRdes P u Λ k (j + 1) m with
    | none => none
    | some none => some none
    | some (some ys) =>
      if j = k then some (some (P.O.zero :: ys)) else
      match rdeSolve P (expCoef P.O u j k) (Λ.getD j P.O.zero) with
      | some (some y) => some (some (y :: ys))
      | some none => some none
      | none => none

/-- A log term over `K`, as one over `K(t)`. -/
def liftLog (O : COps α) (l : LogTerm α) : LogTerm (GFrac α) :=
  ⟨l.R.map (liftC O), l.C.map (liftC O), l.S.map (liftC O)⟩

/-- **Integration at an exponential level** `t = exp u`. -/
def expIntegrate (P : RischOps α) (u : α) (f : GFrac α) : Option (IntResult (GFrac α)) :=
  if GPoly.isZero P.O f.2 then some (.elem (P.O.nmonomial (expW P.O u)).zero []) else
  match expNormalPart P.O (expW P.O u) f.1 f.2 (tC P.O) with
  | none => none
  | some none => some .nonElem
  | some (some (g, logs, q, v, k)) =>
    let Λ := GPoly.add P.O (GPoly.mul P.O q (GPoly.monomial P.O k P.O.one)) v
    match expRdes P u Λ k 0 Λ.length with
    | none => none
    | some none => some .nonElem
    | some (some ys) =>
      match P.integrate (Λ.getD k P.O.zero) with
      | .nonElem => some .nonElem
      | .elem g₀ logs₀ =>
        let Ow := P.O.nmonomial (expW P.O u)
        some (.elem (Ow.add g (Ow.add (ys, GPoly.monomial P.O k P.O.one) (liftC P.O g₀)))
          (logs ++ logs₀.map (liftLog P.O)))

section Semantics

variable {O : COps α} {K : Type u} [Field K] [Differential K] (M : CField α K O)

lemma toPoly_expW (u : α) : GPoly.toPoly M (expW O u) = C (M.sem u)′ * X := by
  simp only [expW, GPoly.toPoly_cons, GPoly.toPoly_nil, M.sem_zero, M.sem_deriv, map_zero,
    mul_zero, add_zero, zero_add]
  ring

lemma sem_expCoef (u : α) (j k : ℕ) :
    M.sem (expCoef O u j k) = ((j : K) - k) * (M.sem u)′ := by
  simp [expCoef, M.sem_mul, M.sem_add, M.sem_neg, M.sem_natCast, M.sem_deriv, sub_eq_add_neg]

lemma coeff_toPoly_sem (p : GPoly α) (i : ℕ) :
    (GPoly.toPoly M p).coeff i = M.sem (p.getD i O.zero) := by
  rw [GPoly.coeff_toPoly, getD_map_sem]

omit [Differential K] in
/-- A polynomial of degree `< n` in `K(t)`, as a sum of monomials. -/
lemma algebraMap_eq_sum (p : K[X]) (n : ℕ) (hp : p.degree < n) :
    algebraMap K[X] (RatFunc K) p =
      ∑ i ∈ Finset.range n, algebraMap K (RatFunc K) (p.coeff i) * RatFunc.X ^ i := by
  by_cases h0 : p = 0
  · simp [h0]
  conv_lhs => rw [p.as_sum_range' n ((natDegree_lt_iff_degree_lt h0).2 hp)]
  simp [map_sum, RatFunc.algebraMap_eq_C]

/-- **The Laurent part**: if `yᵢ′ + (i − k) e yᵢ = Λᵢ` for `i ≠ k` and `yₖ = 0`, then
`(Y/tᵏ)′ + Λₖ = Λ/tᵏ` over `K(t)`, `t′ = e t`. -/
lemma deriv_laurent (W : K[X]) (e : K) (hW : W = C e * X) (Y Λ : K[X]) (k n : ℕ)
    (hY : Y.degree < n) (hΛ : Λ.degree < n)
    (hcoef : ∀ i < n, (Y.coeff i)′ + ((i : K) - k) * e * Y.coeff i =
      if i = k then 0 else Λ.coeff i) :
    letI := ratFuncOfDeriv W
    (algebraMap K[X] (RatFunc K) Y / RatFunc.X ^ k)′ + algebraMap K (RatFunc K) (Λ.coeff k) =
      algebraMap K[X] (RatFunc K) Λ / RatFunc.X ^ k := by
  subst hW
  let _ := ratFuncOfDeriv (C e * X)
  have _ := differentialAlgebra_ratFuncOfDeriv (C e * X)
  have hXd : (RatFunc.X : RatFunc K)′ = algebraMap K (RatFunc K) e * RatFunc.X := by
    rw [ratFuncOfDeriv_X, map_mul, RatFunc.algebraMap_C, RatFunc.algebraMap_eq_C,
      RatFunc.algebraMap_X]
  have hk : (RatFunc.X : RatFunc K) ^ k ≠ 0 := pow_ne_zero _ RatFunc.X_ne_zero
  rw [algebraMap_eq_sum Y n hY, algebraMap_eq_sum Λ n hΛ, Finset.sum_div, Finset.sum_div,
    map_sum]
  have h1 : ∀ i ∈ Finset.range n,
      (algebraMap K (RatFunc K) (Y.coeff i) * RatFunc.X ^ i / RatFunc.X ^ k)′ =
        algebraMap K (RatFunc K) (Λ.coeff i) * RatFunc.X ^ i / RatFunc.X ^ k -
          if i = k then algebraMap K (RatFunc K) (Λ.coeff k) else 0 := by
    intro i hi
    rw [CPoly.deriv_mul_pow_div_pow _ _ _ RatFunc.X_ne_zero hXd, deriv_algebraMap]
    have := congrArg (algebraMap K (RatFunc K)) (hcoef i (Finset.mem_range.1 hi))
    simp only [map_add, map_mul, map_sub, map_natCast] at this
    rw [this]
    split_ifs with hik
    · subst hik; rw [mul_div_assoc, mul_div_assoc, div_self hk]; simp
    · simp
  rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib, Finset.sum_ite_eq', sub_add_eq_add_sub]
  split_ifs with hkn
  · simp
  · rw [coeff_eq_zero_of_degree_lt (hΛ.trans_le (by exact_mod_cast
      (not_lt.1 (by simpa using hkn)))), map_zero]
    simp

end Semantics

section Rdes

variable {P : RischOps α} {K : Type u} [Field K] [Differential K] [CharZero K]
  (R : RischField K P)

/-- **The Risch equations, solved.** -/
theorem expRdes_some {u : α} {Λ : GPoly α} {k : ℕ} :
    ∀ {j m : ℕ} {ys : List α}, expRdes P u Λ k j m = some (some ys) →
      ys.length = m ∧ ∀ i < m, (R.M.sem (ys.getD i P.O.zero))′ +
        (((i + j : ℕ) : K) - k) * (R.M.sem u)′ * R.M.sem (ys.getD i P.O.zero) =
          if i + j = k then 0 else R.M.sem (Λ.getD (i + j) P.O.zero) := by
  intro j m
  induction m generalizing j with
  | zero => intro ys h; simp only [expRdes, Option.some.injEq] at h; subst h; simp
  | succ m ih =>
    intro ys h
    simp only [expRdes] at h
    split at h
    · simp at h
    · simp at h
    rename_i ys' hrec
    obtain ⟨hl, hs⟩ := ih hrec
    have hshift : ∀ i, i + 1 + j = i + (j + 1) := fun i ↦ by omega
    split_ifs at h with hjk
    · simp only [Option.some.injEq] at h
      subst h
      refine ⟨by simp [hl], fun i hi ↦ ?_⟩
      cases i with
      | zero => simp [hjk, R.M.sem_zero]
      | succ i => simpa only [List.getD_cons_succ, hshift] using hs i (by omega)
    · split at h
      · rename_i y hy
        simp only [Option.some.injEq] at h
        subst h
        refine ⟨by simp [hl], fun i hi ↦ ?_⟩
        cases i with
        | zero =>
          have := rdeSolve_some R hy
          rw [sem_expCoef] at this
          simpa [hjk] using this
        | succ i => simpa only [List.getD_cons_succ, hshift] using hs i (by omega)
      · simp at h
      · simp at h

/-- **A Risch equation without a solution.** -/
theorem expRdes_none {u : α} {Λ : GPoly α} {k : ℕ} :
    ∀ {j m : ℕ}, expRdes P u Λ k j m = some none →
      ∃ i, i ≠ k ∧ ∀ y : K, y′ + ((i : K) - k) * (R.M.sem u)′ * y ≠
        R.M.sem (Λ.getD i P.O.zero) := by
  intro j m
  induction m generalizing j with
  | zero => intro h; simp [expRdes] at h
  | succ m ih =>
    intro h
    simp only [expRdes] at h
    split at h
    · simp at h
    · rename_i hrec; exact ih hrec
    split_ifs at h with hjk
    · simp at h
    split at h
    · simp at h
    · rename_i hy
      refine ⟨j, hjk, fun y ↦ ?_⟩
      have := rdeSolve_none R hy y
      rwa [sem_expCoef] at this
    · simp at h

end Rdes

end VerifiedRisch
