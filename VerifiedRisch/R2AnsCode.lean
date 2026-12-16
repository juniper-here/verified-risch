import VerifiedRisch.R2RdeAns
import VerifiedRisch.R2AnsBi
import VerifiedRisch.KtIntRoots

/-!
# Step 7 proofs: what the code of `ansBounds` and `ansQ` computes

* `degZ`, `lcP`, `coefM1` (the coefficient of `t^(d−1)`), `derivT [1]` (the derivative over the
  constants) and `gpow` in terms of the polynomials they denote;
* `wdegEl` bounds `deg pᵢ − eᵢ − deg h` (`le_wdegEl`);
* the bounds `ans_inf` and `ans_fin` need: `le_ansC` (from `κ(a) = a`) and `le_ansBi`.
-/

open Polynomial Differential

namespace VerifiedRisch.R2

set_option linter.unusedSectionVars false

open GPoly Ech

section Sem

variable {α K : Type*} [Field K] [Differential K] {O : COps α} (M : CField α K O)

local notation "tp" => GPoly.toPoly M

lemma degZ_of_ne (p : GPoly α) (hp : tp p ≠ 0) : degZ O p = (tp p).natDegree := by
  have hne : GPoly.trim O p ≠ [] := fun h ↦ hp ((GPoly.trim_eq_nil_iff M p).1 h)
  have h1 := (GPoly.natDegree_toPoly_of_trim_ne_nil M hne).1
  have hl : 0 < (GPoly.trim O p).length := List.length_pos_iff.2 hne
  rw [degZ, h1]; omega

lemma degZ_of_eq (p : GPoly α) (hp : tp p = 0) : degZ O p = -1 := by
  rw [degZ, (GPoly.trim_eq_nil_iff M p).2 hp]; rfl

lemma sem_lcP (p : GPoly α) : M.sem (lcP O p) = (tp p).leadingCoeff := sem_lead_trim M p

/-- `coefM1` is the coefficient of `t^(d−1)` of `fa`, `deg fa < d = deg fq`. -/
lemma sem_coefM1 (fa fq : GPoly α) (hq : (tp fq).Monic)
    (hlt : (tp fa).natDegree < (tp fq).natDegree) :
    M.sem (coefM1 O fa fq) = (tp fa).coeff ((tp fq).natDegree - 1) := by
  have hr : tp (GPoly.trim O (GPoly.divMod O fa fq).2) = tp fa := by
    rw [toPoly_trim, toPoly_rem M fq fa hq, (modByMonic_eq_self_iff hq).2]
    exact degree_lt_degree hlt
  have hdq := degZ_of_ne M fq hq.ne_zero
  unfold coefM1
  dsimp only
  rcases eq_or_ne (tp fa) 0 with h0 | h0
  · rw [degZ_of_eq M (GPoly.trim O (GPoly.divMod O fa fq).2) (hr.trans h0), h0,
      Polynomial.coeff_zero, hdq]
    split_ifs with hc
    · omega
    · exact M.sem_zero
  · rw [degZ_of_ne M (GPoly.trim O (GPoly.divMod O fa fq).2) (by rwa [hr]), hr, hdq]
    split_ifs with hc
    · rw [sem_lcP, hr, Polynomial.leadingCoeff]; congr 1; omega
    · rw [M.sem_zero, coeff_eq_zero_of_natDegree_lt (by omega)]

lemma toPoly_derivT_one (hC : ∀ c : K, c′ = 0) (p : GPoly α) :
    tp (GPoly.derivT O (ktW O false O.one) p) = derivative (tp p) := by
  rw [GPoly.toPoly_derivT, ktW]
  have h0 : mapCoeffs (tp p) = 0 := by ext n; simp [hC]
  simp [Differential.implicitDeriv, h0, M.sem_one]

lemma toPoly_gpow (p : GPoly α) (n : ℕ) : tp (gpow O p n) = tp p ^ n := by
  induction n with
  | zero => simp [gpow, M.sem_one]
  | succ n ih => rw [gpow, GPoly.toPoly_mul, ih, pow_succ]

/-- A `foldl` of `max` over the entries with a nonnegative degree: above the start and every
such entry. -/
lemma le_foldl_maxIf {β : Type*} (l : List β) (c : β → Prop) [DecidablePred c] (v : β → ℤ)
    (m : ℤ) : m ≤ l.foldl (fun m i ↦ if c i then m else max m (v i)) m ∧
      ∀ i ∈ l, ¬ c i → v i ≤ l.foldl (fun m i ↦ if c i then m else max m (v i)) m := by
  induction l generalizing m with
  | nil => simp
  | cons a l ih =>
    simp only [List.foldl_cons, List.mem_cons, forall_eq_or_imp]
    by_cases ha : c a
    · simp only [ha, ↓reduceIte, not_true_eq_false, false_imp_iff, true_and]
      exact ih m
    · simp only [ha, ↓reduceIte, not_false_eq_true, forall_const]
      obtain ⟨h1, h2⟩ := ih (max m (v a))
      exact ⟨(le_max_left _ _).trans h1, (le_max_right _ _).trans h1, h2⟩

lemma le_foldl_max {β : Type*} (l : List β) (v : β → ℤ) (m : ℤ) :
    m ≤ l.foldl (fun m q ↦ max m (v q)) m ∧ ∀ q ∈ l, v q ≤ l.foldl (fun m q ↦ max m (v q)) m := by
  have := le_foldl_maxIf l (fun _ ↦ False) v m
  simpa using this

lemma wdegEl_nonneg (n : ℕ) (e : List ℤ) (q : El α) : 0 ≤ wdegEl O n e q :=
  (le_foldl_maxIf _ _ _ 0).1

/-- `wdegEl` bounds `deg pᵢ − eᵢ − deg h` for every nonzero coordinate `pᵢ`. -/
lemma le_wdegEl (n : ℕ) (e : List ℤ) (q : El α) (hq : tp q.1 ≠ 0) (i : ℕ) (hi : i < n)
    (hp : tp (ent i q.2) ≠ 0) :
    ((tp (ent i q.2)).natDegree : ℤ) - e.getD i 0 - (tp q.1).natDegree ≤ wdegEl O n e q := by
  have h := (le_foldl_maxIf (List.range n) (fun i ↦ degZ O (ent i q.2) < 0)
    (fun i ↦ degZ O (ent i q.2) - e.getD i 0 - degZ O q.1) 0).2 i (List.mem_range.2 hi)
  have e1 := degZ_of_ne M _ hp
  have e2 := degZ_of_ne M _ hq
  calc _ = degZ O (ent i q.2) - e.getD i 0 - degZ O q.1 := by rw [e1, e2]
    _ ≤ _ := h (by omega)

end Sem

variable {α K : Type*} [Field K] [Differential K] [CharZero K] {P : RischOps α}

/-- **The bound at infinity from `κ(a) = a`**: a rational `q > 0` with `a = −q` is at most the
rational root bound of `X + a`. -/
theorem le_ansC (R : RischField K P) (fa fq : GPoly α) (hq : (GPoly.toPoly R.M fq).Monic)
    (hlt : (GPoly.toPoly R.M fa).natDegree < (GPoly.toPoly R.M fq).natDegree) (q : ℚ)
    (he : (GPoly.toPoly R.M fa).coeff ((GPoly.toPoly R.M fq).natDegree - 1) = -(q : K)) :
    q ≤ ratRootBound P [coefM1 P.O fa fq, P.O.one] := by
  have hs := sem_coefM1 R.M fa fq hq hlt
  have htp : GPoly.toPoly R.M [coefM1 P.O fa fq, P.O.one] = X + Polynomial.C (-(q : K)) := by
    simp [GPoly.toPoly_cons, R.M.sem_one, hs, he]; ring
  refine le_ratRootBound R _ ?_ q ?_
  · rw [htp]; exact X_add_C_ne_zero _
  · rw [htp]; simp

/-- **The bound at the poles of `f`**: at a root `e` of `fq`, a rational `q` with
`fa(e) = q fq′(e)` is at most `Bi`. -/
theorem le_ansBi (R : RischField K P) (hC : ∀ c : K, c′ = 0) (fr : GPoly α × GPoly α)
    {K' : Type*} [Field K'] [Algebra K K'] (e : K')
    (he : ((GPoly.toPoly R.M (normFrac P.O fr).2).map (algebraMap K K')).eval e = 0) (q : ℚ)
    (h : ((GPoly.toPoly R.M (normFrac P.O fr).1).map (algebraMap K K')).eval e =
      q * ((GPoly.toPoly R.M (normFrac P.O fr).2).map (algebraMap K K')).derivative.eval e) :
    q ≤ ratRootBound P (indNorm P.O (normFrac P.O fr).2 (normFrac P.O fr).1
      (GPoly.derivT P.O (ktW P.O false P.O.one) (normFrac P.O fr).2)) := by
  obtain ⟨-, hm, hcop⟩ := normFrac_spec R.M fr
  refine le_ratRootBound_ind R _ _ _ hm hcop e he q ?_
  rwa [toPoly_derivT_one R.M hC, ← derivative_map]

end VerifiedRisch.R2
