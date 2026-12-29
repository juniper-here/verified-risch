import VerifiedRisch.FactorAlgNorm
import VerifiedRisch.KtRoots
import VerifiedRisch.LdrRows
import Mathlib.Algebra.Polynomial.Bivariate

/-!
# Lifting a factor from one point

Let `P ∈ K[t][Y]` be monic in `Y` and `P(a, Y)` squarefree. A monic divisor `G` of `P` is determined by its value `g₀ = G(a, Y)`: write `G = Σ sⁱ Gᵢ(Y)`,
`s = t − a`, and `P = G H`. Then `Gₖ h₀ + g₀ Hₖ = eₖ`, where `eₖ = Pₖ − Σ Gᵢ Hₖ₋ᵢ` (`0 < i < k`) comes from the terms before, and `deg Gₖ < deg g₀`. With
`u h₀ ≡ 1` modulo `g₀` this gives `Gₖ = u eₖ mod g₀` (`coeff_lift`).

`liftVals` computes the values `G(b, Y)`, `b = 0, …, B`, from `g₀` (`liftVals_spec`). So there is one candidate for each divisor of `P(a, Y)`, not one
for each combination of divisors at `B + 1` points.
-/

open Polynomial Polynomial.Bivariate Differential

namespace VerifiedRisch.FKt

section Math

variable {K : Type*} [Field K]

/-- **The terms of a divisor are determined one after the other.** -/
lemma coeff_lift {G H P : K[X][X]} (hP : G * H = P) {u v : K[X]} (hg : (G.coeff 0).Monic) (huv : u * H.coeff 0 + v * G.coeff 0 = 1) {k : ℕ} (hk : k ≠ 0)
    (hdeg : (G.coeff k).degree < (G.coeff 0).degree) {e : K[X]} (he : e = P.coeff k - ∑ i ∈ Finset.Ico 1 k, G.coeff i * H.coeff (k - i)) :
    (u * e) %ₘ G.coeff 0 = G.coeff k ∧ (e - G.coeff k * H.coeff 0) /ₘ G.coeff 0 = H.coeff k := by
  have h1 : e = G.coeff 0 * H.coeff k + G.coeff k * H.coeff 0 := by
    rw [he, ← hP, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦ G.coeff i * H.coeff j), Finset.sum_range_succ, Finset.range_eq_Ico,
      Finset.sum_eq_sum_Ico_succ_bot (Nat.pos_of_ne_zero hk), Nat.sub_zero, Nat.sub_self]
    ring
  refine ⟨?_, ?_⟩
  · refine (div_modByMonic_unique (u * H.coeff k - v * G.coeff k) (G.coeff k) hg ⟨?_, hdeg⟩).2
    rw [h1]
    linear_combination (G.coeff k) * (-huv)
  · rw [h1, add_sub_cancel_right]
    exact mul_divByMonic_cancel_left _ hg

/-- `F ∈ K[t][Y]` as a polynomial in `t − a` over `K[Y]`. -/
noncomputable def expandAt (a : K) : K[X][X] →+* K[X][X] := (swap (R := K) : K[X][X] →+* K[X][X]).comp (mapRingHom (compRingHom (X + C a)))

lemma coeff_expandAt (a : K) (F : K[X][X]) (i j : ℕ) : ((expandAt a F).coeff i).coeff j = ((F.coeff j).comp (X + C a)).coeff i := by
  have h : ∀ F : K[X][X], ((swap F).coeff i).coeff j = (F.coeff j).coeff i := fun F ↦ by
    induction F using Polynomial.induction_on' with
    | add p q hp hq => simp [hp, hq]
    | monomial n a =>
      induction a using Polynomial.induction_on' with
      | add p q hp hq => simp [hp, hq]
      | monomial m r =>
        rw [swap_monomial_monomial, coeff_monomial, coeff_monomial]
        by_cases h1 : n = j <;> by_cases h2 : m = i <;> simp [h1, h2, coeff_monomial]
  exact (h _).trans (by rw [coe_mapRingHom, coeff_map]; rfl)

lemma coeff_zero_expandAt (a : K) (F : K[X][X]) : (expandAt a F).coeff 0 = F.map (evalRingHom a) := by
  ext j
  rw [coeff_expandAt, coeff_zero_eq_eval_zero, eval_comp, coeff_map]
  simp

lemma natDegree_expandAt_le (a : K) {F : K[X][X]} {B : ℕ} (h : ∀ j, (F.coeff j).natDegree ≤ B) : (expandAt a F).natDegree ≤ B := by
  refine natDegree_le_iff_coeff_eq_zero.2 fun i hi ↦ ?_
  ext j
  rw [coeff_expandAt, coeff_zero]
  refine coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (natDegree_comp_le.trans ?_) hi)
  rw [natDegree_X_add_C, mul_one]; exact h j

lemma degree_coeff_expandAt_lt (a : K) {F : K[X][X]} (hF : F.Monic) {i : ℕ} (hi : i ≠ 0) : ((expandAt a F).coeff i).degree < F.natDegree := by
  refine (degree_lt_iff_coeff_zero _ _).2 fun j hj ↦ ?_
  rw [coeff_expandAt]
  rcases hj.lt_or_eq with h | h
  · rw [coeff_eq_zero_of_natDegree_lt h]; simp
  · rw [← h, ← leadingCoeff, hF.leadingCoeff, one_comp, coeff_one, ite_eq_right hi]

lemma sum_expandAt (a b : K) (F : K[X][X]) {n : ℕ} (hn : (expandAt a F).natDegree < n) :
    ∑ i ∈ Finset.range n, (expandAt a F).coeff i * C ((b - a) ^ i) = F.map (evalRingHom b) := by
  ext j
  rw [finsetSum_coeff, coeff_map, coe_evalRingHom]
  have h1 : (F.coeff j).eval b = ((F.coeff j).comp (X + C a)).eval (b - a) := by simp [eval_comp]
  rw [h1, eval_eq_sum_range' (n := max n (((F.coeff j).comp (X + C a)).natDegree + 1)) (by omega)]
  simp only [coeff_mul_C, coeff_expandAt]
  refine Finset.sum_subset (Finset.range_mono (le_max_left _ _)) fun i _ hi ↦ ?_
  rw [← coeff_expandAt, coeff_eq_zero_of_natDegree_lt (hn.trans_le (by simpa using hi)), coeff_zero, zero_mul]

end Math

section Code

variable {α : Type*} (O : COps α)

/-- The terms `G₀, …, Gₙ` and `H₀, …, Hₙ`, from `g₀`, `h₀`, the terms `Pₖ` and `u`. -/
def liftTerms (g h u : GPoly α) (P : ℕ → GPoly α) : ℕ → List (GPoly α) × List (GPoly α)
  | 0 => ([g], [h])
  | n + 1 =>
    let r := liftTerms g h u P n
    let e := (List.range n).foldl (fun e i ↦ GPoly.sub O e (GPoly.mul O (r.1.getD (i + 1) []) (r.2.getD (n - i) []))) (P (n + 1))
    let x := (GPoly.divMod O (GPoly.mul O u e) g).2
    (r.1 ++ [x], r.2 ++ [(GPoly.divMod O (GPoly.sub O e (GPoly.mul O x h)) g).1])

/-- The term of degree `i` in `t − a` of the monic `Σ qⱼ(t) Yʲ + Yⁿ`, from the shifted coefficients. -/
def liftTerm (q' : List (GPoly α)) (i : ℕ) : GPoly α := q'.map (fun c ↦ c.getD i O.zero) ++ [if i = 0 then O.one else O.zero]

/-- The values at `0, …, B` of the divisor of `Σ qⱼ(t) Yʲ + Yⁿ` with the value `g` at `t = a`; `Pa` is the value of the whole polynomial there. -/
def liftVals (q : List (GPoly α)) (a B : ℕ) (Pa g : GPoly α) : List (GPoly α) :=
  let q' := q.map (R2.shiftP O (O.natCast a))
  let h := (GPoly.divMod O Pa g).1
  let r := GPoly.egcd O h g
  let u := GPoly.smul O (O.inv (r.1.getD 0 O.zero)) r.2.1
  let G := (liftTerms O g h u (liftTerm O q') B).1
  (List.range (B + 1)).map fun b ↦
    let c := O.add (O.natCast b) (O.neg (O.natCast a))
    G.foldr (fun g acc ↦ GPoly.add O g (GPoly.smul O c acc)) []

end Code

section Spec

variable {α : Type*} {O : COps α} {K : Type*} [Field K] [Differential K] [CharZero K] (M : CField α K O)

local notation "tp" => GPoly.toPoly M

omit [CharZero K] in
lemma toPoly_foldl_sub (f : ℕ → GPoly α) (n : ℕ) (e : GPoly α) :
    tp ((List.range n).foldl (fun e i ↦ GPoly.sub O e (f i)) e) = tp e - ∑ i ∈ Finset.range n, tp (f i) := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, GPoly.toPoly_sub, ih, Finset.sum_range_succ]; ring

omit [CharZero K] in
lemma toPoly_divMod_monic (p : GPoly α) {q : GPoly α} (hq : (tp q).Monic) :
    tp (GPoly.divMod O p q).1 = tp p /ₘ tp q ∧ tp (GPoly.divMod O p q).2 = tp p %ₘ tp q := by
  have h := div_modByMonic_unique (f := tp p) (tp (GPoly.divMod O p q).1) (tp (GPoly.divMod O p q).2) hq
    ⟨by rw [GPoly.divMod_spec M p q]; ring, GPoly.divMod_degree_lt M p q hq.ne_zero⟩
  exact ⟨h.1.symm, h.2.symm⟩

omit [CharZero K] in
lemma liftTerms_spec {G H P : K[X][X]} (hP : G * H = P) {g h u : GPoly α} {Pc : ℕ → GPoly α} {v : K[X]} (hgm : (G.coeff 0).Monic) (hg : tp g = G.coeff 0)
    (hh : tp h = H.coeff 0) (huv : tp u * H.coeff 0 + v * G.coeff 0 = 1) (hPc : ∀ k, k ≠ 0 → tp (Pc k) = P.coeff k)
    (hdeg : ∀ k, k ≠ 0 → (G.coeff k).degree < (G.coeff 0).degree) (n : ℕ) :
    (liftTerms O g h u Pc n).1.length = n + 1 ∧ (liftTerms O g h u Pc n).2.length = n + 1 ∧
      ∀ i ≤ n, tp ((liftTerms O g h u Pc n).1.getD i []) = G.coeff i ∧ tp ((liftTerms O g h u Pc n).2.getD i []) = H.coeff i := by
  induction n with
  | zero => exact ⟨rfl, rfl, fun i hi ↦ by obtain rfl := Nat.le_zero.1 hi; exact ⟨hg, hh⟩⟩
  | succ n ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    set r := liftTerms O g h u Pc n with hr
    set e := (List.range n).foldl (fun e i ↦ GPoly.sub O e (GPoly.mul O (r.1.getD (i + 1) []) (r.2.getD (n - i) []))) (Pc (n + 1)) with he
    have hte : tp e = P.coeff (n + 1) - ∑ i ∈ Finset.Ico 1 (n + 1), G.coeff i * H.coeff (n + 1 - i) := by
      rw [he, toPoly_foldl_sub, hPc _ (Nat.succ_ne_zero n), Finset.sum_Ico_eq_sum_range]
      refine congrArg _ (Finset.sum_congr rfl fun i hi ↦ ?_)
      have hi := Finset.mem_range.1 hi
      rw [GPoly.toPoly_mul, (h3 (i + 1) (by omega)).1, (h3 (n - i) (by omega)).2, Nat.add_comm 1 i, show n + 1 - (i + 1) = n - i by omega]
    obtain ⟨h4, h5⟩ := coeff_lift hP hgm huv (Nat.succ_ne_zero n) (hdeg _ (Nat.succ_ne_zero n)) hte
    have hgm' : (tp g).Monic := hg ▸ hgm
    have hx : tp (GPoly.divMod O (GPoly.mul O u e) g).2 = G.coeff (n + 1) := by
      rw [(toPoly_divMod_monic M _ hgm').2, GPoly.toPoly_mul, hg, h4]
    have hy : tp (GPoly.divMod O (GPoly.sub O e (GPoly.mul O (GPoly.divMod O (GPoly.mul O u e) g).2 h)) g).1 = H.coeff (n + 1) := by
      rw [(toPoly_divMod_monic M _ hgm').1, GPoly.toPoly_sub, GPoly.toPoly_mul, hx, hh, hg, h5]
    have hstep : liftTerms O g h u Pc (n + 1) = (r.1 ++ [(GPoly.divMod O (GPoly.mul O u e) g).2],
        r.2 ++ [(GPoly.divMod O (GPoly.sub O e (GPoly.mul O (GPoly.divMod O (GPoly.mul O u e) g).2 h)) g).1]) := rfl
    rw [hstep]
    refine ⟨by simp [h1], by simp [h2], fun i hi ↦ ?_⟩
    rcases hi.lt_or_eq with hi | rfl
    · rw [List.getD_append _ _ _ _ (by omega), List.getD_append _ _ _ _ (by omega)]
      exact h3 i (by omega)
    · rw [List.getD_append_right _ _ _ _ (by omega), List.getD_append_right _ _ _ _ (by omega), h1, h2, Nat.sub_self]
      exact ⟨hx, hy⟩

omit [CharZero K] in
/-- **The lifted values are those of the divisor.** -/
theorem liftVals_spec {q : List (GPoly α)} {G H : K[X][X]} (hP : G * H = toPP M (q ++ [[O.one]])) (hG : G.Monic) {B : ℕ} (hB : ∀ j, (G.coeff j).natDegree ≤ B)
    (a : ℕ) {Pa g : GPoly α} (hPa : tp Pa = (toPP M (q ++ [[O.one]])).map (evalRingHom (a : K))) (hsq : Squarefree (tp Pa))
    (hg : tp g = G.map (evalRingHom (a : K))) :
    (liftVals O q a B Pa g).length = B + 1 ∧ ∀ b ≤ B, tp ((liftVals O q a B Pa g).getD b []) = G.map (evalRingHom (b : K)) := by
  set P := toPP M (q ++ [[O.one]]) with hPd
  set H₀ := H.map (evalRingHom (a : K)) with hH₀
  have hgm : (tp g).Monic := hg ▸ hG.map _
  have hprod : tp Pa = tp g * H₀ := by rw [hPa, ← hP, Polynomial.map_mul, hg]
  set h := (GPoly.divMod O Pa g).1 with hhd
  have hh : tp h = H₀ := by rw [hhd, (toPoly_divMod_monic M _ hgm).1, hprod, mul_divByMonic_cancel_left _ hgm]
  -- the inverse of `h` modulo `g`
  set r := GPoly.egcd O h g with hr
  set u := GPoly.smul O (O.inv (r.1.getD 0 O.zero)) r.2.1 with hu
  obtain ⟨v, huv⟩ : ∃ v : K[X], tp u * H₀ + v * tp g = 1 := by
    have hcop : IsCoprime (tp h) (tp g) := by
      rw [hh]
      rw [hprod] at hsq
      exact ((squarefree_mul_iff.1 hsq).1.isCoprime).symm
    have hun : IsUnit (tp r.1) := hcop.isUnit_of_dvd' (GPoly.egcd_dvd M h g).1 (GPoly.egcd_dvd M h g).2
    obtain ⟨c, hc, hc'⟩ := Polynomial.isUnit_iff.1 hun
    have hc0 : M.sem (r.1.getD 0 O.zero) = c := by rw [← coeff_toPoly_sem, ← hc', coeff_C_zero]
    refine ⟨C c⁻¹ * tp r.2.2, ?_⟩
    have h1 := GPoly.egcd_spec M h g
    rw [← hr, ← hc', hh] at h1
    rw [hu, GPoly.toPoly_smul, M.sem_inv, hc0]
    have h2 : C c⁻¹ * C c = (1 : K[X]) := by rw [← C_mul, inv_mul_cancel₀ hc.ne_zero, C_1]
    linear_combination C c⁻¹ * h1 + h2
  set q' := q.map (R2.shiftP O (O.natCast a)) with hq'
  have hterm : ∀ k, tp (liftTerm O q' k) = (expandAt (a : K) P).coeff k := fun k ↦ by
    ext j
    rw [coeff_expandAt, hPd, coeff_toPP, coeff_toPoly_sem, liftTerm]
    rcases lt_trichotomy j q.length with hj | rfl | hj
    · rw [List.getD_append _ _ _ _ (by simpa [hq'] using hj), List.getD_append _ _ _ _ hj, List.getD_eq_getElem _ _ (by simpa [hq'] using hj),
        List.getD_eq_getElem _ _ hj, List.getElem_map, List.getElem_map, ← coeff_toPoly_sem, shiftP_spec M, M.sem_natCast]
    · rw [List.getD_append_right _ _ _ _ (by simp [hq']), List.getD_append_right _ _ _ _ le_rfl]
      by_cases hk : k = 0 <;> simp [hq', hk, M.sem_one, M.sem_zero, coeff_one]
    · rw [List.getD_eq_default _ _ (by simp [hq']; omega), List.getD_eq_default _ _ (by simp; omega)]
      simp [M.sem_zero]
  have hG0 : (expandAt (a : K) G).coeff 0 = tp g := by rw [coeff_zero_expandAt, hg]
  have hdeg : ∀ k, k ≠ 0 → ((expandAt (a : K) G).coeff k).degree < ((expandAt (a : K) G).coeff 0).degree := fun k hk ↦ by
    rw [hG0, degree_eq_natDegree hgm.ne_zero, hg, hG.natDegree_map]
    exact degree_coeff_expandAt_lt _ hG hk
  obtain ⟨h1, -, h3⟩ := liftTerms_spec M (G := expandAt (a : K) G) (H := expandAt (a : K) H) (P := expandAt (a : K) P) (by rw [← map_mul, hP])
    (g := g) (h := h) (u := u) (Pc := liftTerm O q') (v := v) (hG0 ▸ hgm) hG0.symm (by rw [coeff_zero_expandAt, hh]) (by rw [hG0, coeff_zero_expandAt]; exact huv)
    (fun k _ ↦ hterm k) hdeg B
  have hval : liftVals O q a B Pa g = (List.range (B + 1)).map fun b ↦
      (liftTerms O g h u (liftTerm O q') B).1.foldr (fun g acc ↦ GPoly.add O g (GPoly.smul O (O.add (O.natCast b) (O.neg (O.natCast a))) acc)) [] := rfl
  refine ⟨by simp [hval], fun b hb ↦ ?_⟩
  rw [hval, List.getD_eq_getElem _ _ (by simpa using Nat.lt_succ_of_le hb), List.getElem_map, List.getElem_range]
  have hfold : ∀ (l : List (GPoly α)) (c : α), tp (l.foldr (fun g acc ↦ GPoly.add O g (GPoly.smul O c acc)) []) =
      ∑ i ∈ Finset.range l.length, tp (l.getD i []) * C (M.sem c ^ i) := fun l c ↦ by
    induction l with
    | nil => simp
    | cons x l ih =>
      rw [List.foldr_cons, GPoly.toPoly_add, GPoly.toPoly_smul, ih, List.length_cons, Finset.sum_range_succ', Finset.mul_sum, add_comm]
      refine congrArg₂ _ (Finset.sum_congr rfl fun i _ ↦ ?_) (by simp)
      rw [List.getD_cons_succ, pow_succ, C_mul]; ring
  rw [hfold, h1, M.sem_add, M.sem_neg, M.sem_natCast, M.sem_natCast, ← sub_eq_add_neg,
    ← sum_expandAt (a : K) (b : K) G (Nat.lt_succ_of_le (natDegree_expandAt_le _ hB))]
  exact Finset.sum_congr rfl fun i hi ↦ by rw [(h3 i (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))).1]

end Spec

end VerifiedRisch.FKt
