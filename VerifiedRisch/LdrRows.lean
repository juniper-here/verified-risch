import VerifiedRisch.KtRat
import VerifiedRisch.Spec

/-!
# The linear conditions of the log-derivative test (DESIGN D7)

With `xᵢ = Bᵢ / D + Lᵢ / t^K` (`ldrDecomp`), `D = Q R` where `Q = gcd(D, D′)`, a rational
combination `Σ yᵢ xᵢ` can only be a rational multiple of a logarithmic derivative if

* (C1) `Q ∣ Σ yᵢ Bᵢ` (only simple poles), and
* (C2) `Σ yᵢ Lᵢ` has no coefficient but that of `t^K` (no polynomial part).

Both are linear in `y` over `K`; `ldrRows` lists them as rows, read by `expandRows`
(`ldrRows_iff`). Rational numbers are passed to `K` as codes (`ratCode`), and rational
combinations of polynomial codes are `gcombo`.
-/

open Polynomial Differential

namespace VerifiedRisch

variable {α : Type*} (O : COps α)

/-- The code of an integer. -/
def intCode : ℤ → α
  | .ofNat n => O.natCast n
  | .negSucc n => O.neg (O.natCast (n + 1))

/-- The code of a rational number. -/
def ratCode (q : ℚ) : α := O.mul (intCode O q.num) (O.inv (O.natCast q.den))

/-- `Σⱼ yⱼ Pⱼ` for rational `yⱼ`. -/
def gcombo : List ℚ → List (GPoly α) → GPoly α
  | y :: ys, P :: Ps => GPoly.add O (GPoly.smul O (ratCode O y) P) (gcombo ys Ps)
  | _, _ => []

/-- `Q = gcd(D, D′)`. -/
def ldrQ (D : GPoly α) : GPoly α := GPoly.gcd O D (GPoly.derivX O D)

/-- `R = D / Q`, the squarefree part. -/
def ldrR (D : GPoly α) : GPoly α := GPoly.div O D (ldrQ O D)

/-- The rows of (C1) and (C2), with `N` unknowns. -/
def ldrRows (N : ℕ) (Q : GPoly α) (Bs Ls : List (GPoly α)) (K : ℕ) : List (List α) :=
  expandRows O N (Bs.map fun B ↦ (GPoly.divMod O B Q).2) ++
    expandRows O N (Ls.map fun L ↦ L.set K O.zero)

variable {O} {K : Type*} [Field K] [Differential K] (M : CField α K O)

local notation "tp" => GPoly.toPoly M

lemma sem_intCode (z : ℤ) : M.sem (intCode O z) = (z : K) := by
  cases z with
  | ofNat n => simp [intCode, M.sem_natCast]
  | negSucc n => simp [intCode, M.sem_neg, M.sem_natCast]

lemma sem_ratCode [CharZero K] (q : ℚ) : M.sem (ratCode O q) = (q : K) := by
  rw [ratCode, M.sem_mul, M.sem_inv, M.sem_natCast, sem_intCode, Rat.cast_def, div_eq_mul_inv]

lemma toPoly_gcombo [CharZero K] (ys : List ℚ) (Ps : List (GPoly α)) (hl : Ps.length ≤ ys.length) :
    tp (gcombo O ys Ps) =
      ∑ j ∈ Finset.range Ps.length, C ((ys.getD j 0 : ℚ) : K) * tp (Ps.getD j []) := by
  induction Ps generalizing ys with
  | nil => cases ys <;> simp [gcombo]
  | cons P Ps ih =>
    cases ys with
    | nil => simp at hl
    | cons y ys =>
      simp only [List.length_cons, Nat.add_le_add_iff_right] at hl
      rw [gcombo, GPoly.toPoly_add, GPoly.toPoly_smul, sem_ratCode, ih ys hl, List.length_cons,
        Finset.sum_range_succ']
      simp [add_comm]

lemma getD_map_lt {β γ : Type*} (l : List β) (f : β → γ) (d : β) (e : γ) {j : ℕ}
    (hj : j < l.length) : (l.map f).getD j e = f (l.getD j d) := by
  rw [List.getD_eq_getElem _ _ (by simpa using hj), List.getD_eq_getElem _ _ hj, List.getElem_map]

/-- Rows from `expandRows`, read with rational unknowns. -/
lemma expandRows_ratApp_iff [CharZero K] (N : ℕ) (Ns : List (GPoly α)) (y : ℕ → ℚ) :
    (∀ ρ ∈ (expandRows O N Ns).map (List.map M.sem), ratApp N ρ y = 0) ↔
      ∑ j ∈ Finset.range N, tp (Ns.getD j []) * C ((y j : ℚ) : K) = 0 := by
  rw [← expandRows_iff M N Ns]
  simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, ratApp,
    getD_map_sem]

lemma toPoly_set_coeff (L : GPoly α) (K₀ k : ℕ) :
    (tp (L.set K₀ O.zero)).coeff k = if k = K₀ then 0 else (tp L).coeff k := by
  rw [coeff_toPoly_sem, coeff_toPoly_sem, List.getD_eq_getElem?_getD, List.getElem?_set,
    List.getD_eq_getElem?_getD]
  by_cases hk : k = K₀
  · subst hk
    by_cases hl : k < L.length
    · simp [hl, M.sem_zero]
    · simp [hl, M.sem_zero]
  · simp [hk, Ne.symm hk]

/-- **The rows of (C1) and (C2).** -/
theorem ldrRows_iff [CharZero K] (N : ℕ) (Q : GPoly α) (hQ : tp Q ≠ 0) (Bs Ls : List (GPoly α))
    (hB : Bs.length = N) (hL : Ls.length = N) (K₀ : ℕ) (y : ℕ → ℚ) :
    (∀ ρ ∈ (ldrRows O N Q Bs Ls K₀).map (List.map M.sem), ratApp N ρ y = 0) ↔
      tp Q ∣ ∑ j ∈ Finset.range N, tp (Bs.getD j []) * C ((y j : ℚ) : K) ∧
        ∀ k ≠ K₀, (∑ j ∈ Finset.range N, tp (Ls.getD j []) * C ((y j : ℚ) : K)).coeff k = 0 := by
  rw [ldrRows, List.map_append]
  simp only [List.mem_append]
  rw [show (∀ ρ, _ ∨ _ → _) ↔ _ ∧ _ from ⟨fun h ↦ ⟨fun ρ hρ ↦ h ρ (Or.inl hρ),
    fun ρ hρ ↦ h ρ (Or.inr hρ)⟩, fun h ρ hρ ↦ hρ.elim (h.1 ρ) (h.2 ρ)⟩,
    expandRows_ratApp_iff, expandRows_ratApp_iff]
  apply and_congr
  · have e : ∀ j ∈ Finset.range N,
        tp ((Bs.map fun B ↦ (GPoly.divMod O B Q).2).getD j []) * C ((y j : ℚ) : K) =
          tp (Bs.getD j []) * C ((y j : ℚ) : K) -
            Q.toPoly M * (tp (GPoly.divMod O (Bs.getD j []) Q).1 * C ((y j : ℚ) : K)) := by
      intro j hj
      rw [getD_map_lt _ _ [] [] (by rw [hB]; exact Finset.mem_range.mp hj)]
      have := GPoly.divMod_spec M (Bs.getD j []) Q
      rw [this]; ring
    rw [Finset.sum_congr rfl e, Finset.sum_sub_distrib, ← Finset.mul_sum]
    set S := ∑ j ∈ Finset.range N, tp (Bs.getD j []) * C ((y j : ℚ) : K)
    set T := ∑ j ∈ Finset.range N, tp (GPoly.divMod O (Bs.getD j []) Q).1 * C ((y j : ℚ) : K)
    constructor
    · intro h; exact ⟨T, by rw [sub_eq_zero] at h; rw [h]⟩
    · intro h
      have hdeg : (S - tp Q * T).degree < (tp Q).degree := by
        have e2 : S - tp Q * T = ∑ j ∈ Finset.range N,
            tp (GPoly.divMod O (Bs.getD j []) Q).2 * C ((y j : ℚ) : K) := by
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          have := GPoly.divMod_spec M (Bs.getD j []) Q
          rw [this]; ring
        rw [e2]
        refine lt_of_le_of_lt (degree_sum_le _ _) ((Finset.sup_lt_iff
          (WithBot.bot_lt_iff_ne_bot.mpr (degree_ne_bot.mpr hQ))).mpr fun j _ ↦ ?_)
        by_cases hy : ((y j : ℚ) : K) = 0
        · rw [hy, C_0, mul_zero, degree_zero]
          exact WithBot.bot_lt_iff_ne_bot.mpr (degree_ne_bot.mpr hQ)
        · rw [degree_mul_C hy]; exact GPoly.divMod_degree_lt M _ _ hQ
      exact eq_zero_of_dvd_of_degree_lt (dvd_sub h (dvd_mul_right _ _)) hdeg
  · rw [Polynomial.ext_iff]
    simp only [finsetSum_coeff, coeff_mul_C, coeff_zero]
    constructor
    · intro h k hk
      rw [← h k]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [getD_map_lt _ _ [] [] (by rw [hL]; exact Finset.mem_range.mp hj), toPoly_set_coeff,
        ite_eq_right hk]
    · intro h k
      by_cases hk : k = K₀
      · refine Finset.sum_eq_zero fun j hj ↦ ?_
        rw [getD_map_lt _ _ [] [] (by rw [hL]; exact Finset.mem_range.mp hj), toPoly_set_coeff,
          ite_eq_left hk, zero_mul]
      · rw [← h k hk]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [getD_map_lt _ _ [] [] (by rw [hL]; exact Finset.mem_range.mp hj), toPoly_set_coeff,
          ite_eq_right hk]

end VerifiedRisch
