import VerifiedRisch.LdrKtStepOk
import VerifiedRisch.ConstField

/-!
# All rational relations modulo logarithmic derivatives

For `z₁, …, zₙ ∈ K` the vectors `r ∈ ℚⁿ` such that a multiple `m Σ rⱼ zⱼ`, `m ≠ 0` an integer, is
the logarithmic derivative of an element of `K` form a `ℚ`-space. `relBasis` returns a list that
spans it, in triangular form:
`logDerivRel`, which finds one relation that involves a given `zⱼ`, is asked for every `zⱼ` against
the later ones (`relBasis_spec`). For `zⱼ = uⱼ′` these are the `r` for which `exp (Σ rⱼ uⱼ)` is
algebraic over `K`.
-/

universe u

open Differential

namespace VerifiedRisch

variable {α : Type*}

/-- A spanning list of the rational relations between the `zⱼ` modulo logarithmic derivatives. -/
def relBasis (P : RischOps α) : List α → List (List ℚ)
  | [] => []
  | z :: zs =>
    let Bs := (relBasis P zs).map (0 :: ·)
    match P.logDerivRel z zs with
    | some (n, cs, _) => ((n : ℚ) :: cs.map Neg.neg) :: Bs
    | none => Bs

section Semantics

variable {K : Type u} [Field K] [Differential K]

/-- An integer multiple of `f`, not by zero, is a logarithmic derivative. -/
def RatLogDeriv (f : K) : Prop := ∃ m : ℤ, m ≠ 0 ∧ ∃ v : K, v ≠ 0 ∧ (m : K) * f = logDeriv v

lemma RatLogDeriv.add {f g : K} (hf : RatLogDeriv f) (hg : RatLogDeriv g) :
    RatLogDeriv (f + g) := by
  obtain ⟨m, hm, v, hv, h1⟩ := hf
  obtain ⟨n, hn, w, hw, h2⟩ := hg
  refine ⟨m * n, mul_ne_zero hm hn, v ^ n * w ^ m, mul_ne_zero (zpow_ne_zero _ hv)
    (zpow_ne_zero _ hw), ?_⟩
  rw [logDeriv_mul _ _ (zpow_ne_zero _ hv) (zpow_ne_zero _ hw), logDeriv_zpowZ, logDeriv_zpowZ,
    ← h1, ← h2]
  push_cast; ring

lemma RatLogDeriv.ratCast_mul [CharZero K] {f : K} (hf : RatLogDeriv f) (q : ℚ) :
    RatLogDeriv ((q : K) * f) := by
  obtain ⟨m, hm, v, hv, h⟩ := hf
  refine ⟨m * q.den, mul_ne_zero hm (by exact_mod_cast q.den_ne_zero), v ^ q.num,
    zpow_ne_zero _ hv, ?_⟩
  have hd : (q.den : K) ≠ 0 := by exact_mod_cast q.den_ne_zero
  rw [logDeriv_zpowZ, ← h, Rat.cast_def]
  push_cast; field_simp

variable [CharZero K] {P : RischOps α} (R : RischField K P)

/-- `Σⱼ xⱼ zⱼ` is a logarithmic derivative up to an integer factor. -/
def IsRel (zs : List α) (x : ℕ → ℚ) : Prop :=
  RatLogDeriv (ratApp zs.length (zs.map R.M.sem) x)

omit [Differential K] in
lemma combo_eq_ratApp (cs : List ℚ) (bs : List K) :
    combo (cs.map fun c : ℚ ↦ (c : K)) bs = ratApp bs.length bs fun j ↦ cs.getD j 0 := by
  rw [combo_eq_sum, ratApp]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [mul_comm]
  congr 1
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases cs[j]? <;> simp

lemma isRel_cons (z : α) (zs : List α) (x : ℕ → ℚ) : IsRel R (z :: zs) x ↔
    RatLogDeriv (R.M.sem z * (x 0 : K) + ratApp zs.length (zs.map R.M.sem) fun j ↦ x (j + 1)) := by
  rw [IsRel, List.length_cons, List.map_cons, ratApp_cons]

/-- **`relBasis` spans the rational relations.** -/
theorem relBasis_spec : ∀ (zs : List α), (∀ z ∈ zs, R.ldrOk (R.M.sem z)) →
    (∀ v ∈ relBasis P zs, IsRel R zs fun j ↦ v.getD j 0) ∧
      ∀ x : ℕ → ℚ, IsRel R zs x → ∃ y : ℕ → ℚ, ∀ j < zs.length,
        x j = ∑ l ∈ Finset.range (relBasis P zs).length, y l * ((relBasis P zs).getD l []).getD j 0
  | [], _ => ⟨by simp [relBasis], fun x _ ↦ ⟨0, by simp⟩⟩
  | z :: zs, hok => by
    obtain ⟨ih1, ih2⟩ := relBasis_spec zs fun w hw ↦ hok w (List.mem_cons_of_mem _ hw)
    have hrel := R.logDerivRel_spec z zs fun w hw ↦ hok w (List.mem_cons_of_mem _ hw)
    have hzero : ∀ v ∈ relBasis P zs, IsRel R (z :: zs) fun j ↦ (0 :: v).getD j 0 := fun v hv ↦ by
      rw [isRel_cons]; simpa [IsRel] using ih1 v hv
    -- a relation with first entry `0`
    have htail : ∀ x : ℕ → ℚ, IsRel R (z :: zs) x → x 0 = 0 → ∃ y : ℕ → ℚ, ∀ j < zs.length + 1,
        x j = ∑ l ∈ Finset.range (relBasis P zs).length,
          y l * (((relBasis P zs).map (0 :: ·)).getD l []).getD j 0 := fun x hx h0 ↦ by
      rw [isRel_cons, h0, Rat.cast_zero, mul_zero, zero_add] at hx
      obtain ⟨y, hy⟩ := ih2 _ hx
      refine ⟨y, fun j hj ↦ ?_⟩
      cases j with
      | zero =>
        rw [h0, Finset.sum_eq_zero fun l hl ↦ ?_]
        rw [getD_map_nil _ _ _ (by simpa using hl), List.getD_cons_zero, mul_zero]
      | succ j =>
        rw [hy j (by omega)]
        refine Finset.sum_congr rfl fun l hl ↦ ?_
        rw [getD_map_nil _ _ _ (by simpa using hl), List.getD_cons_succ]
    simp only [relBasis]
    cases hr : P.logDerivRel z zs with
    | none =>
      rw [hr] at hrel
      dsimp only
      refine ⟨fun v hv ↦ ?_, fun x hx ↦ ?_⟩
      · obtain ⟨v, hv', rfl⟩ := List.mem_map.1 hv; exact hzero v hv'
      · have h0 : x 0 = 0 := by
          by_contra h0
          rw [isRel_cons] at hx
          obtain ⟨m, hm, v, hv, h⟩ := hx
          refine hrel (m * (x 0).num)
            ((List.range zs.length).map fun j ↦ -(m * (x 0).den) * x (j + 1))
            (v ^ ((x 0).den : ℤ)) ⟨mul_ne_zero hm (Rat.num_ne_zero.2 h0), by simp,
              zpow_ne_zero _ hv, ?_⟩
          have hS : combo (((List.range zs.length).map fun j ↦
              -((m : ℚ) * (x 0).den) * x (j + 1)).map fun c : ℚ ↦ (c : K)) (zs.map R.M.sem) =
              -((m : K) * (x 0).den) * ratApp zs.length (zs.map R.M.sem) fun j ↦ x (j + 1) := by
            rw [combo_eq_ratApp, List.length_map, ratApp, ratApp, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j hj ↦ ?_
            rw [getD_range_map' _ _ _ _ (Finset.mem_range.1 hj)]
            push_cast; ring
          rw [hS, logDeriv_zpowZ, ← h]
          have hx0 : ((x 0 : ℚ) : K) * ((x 0).den : K) = ((x 0).num : K) := by
            exact_mod_cast Rat.mul_den_eq_num (x 0)
          push_cast
          linear_combination -(m : K) * R.M.sem z * hx0
        simpa using htail x hx h0
    | some r =>
      obtain ⟨n, cs, v₀⟩ := r
      rw [hr] at hrel
      obtain ⟨hn, hlen, hv₀, h⟩ :
        IsLogDerivRel (R.M.sem z) (zs.map R.M.sem) n cs (R.M.sem v₀) := hrel
      dsimp only
      have hnew : IsRel R (z :: zs) fun j ↦ ((n : ℚ) :: cs.map Neg.neg).getD j 0 := by
        rw [isRel_cons]
        refine ⟨1, one_ne_zero, _, hv₀, ?_⟩
        rw [combo_eq_ratApp, List.length_map] at h
        have hneg : (ratApp zs.length (zs.map R.M.sem) fun j ↦
            ((n : ℚ) :: cs.map Neg.neg).getD (j + 1) 0) =
            -ratApp zs.length (zs.map R.M.sem) fun j ↦ cs.getD j 0 := by
          rw [ratApp, ratApp, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [List.getD_cons_succ, ← mul_neg]
          congr 1
          rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
          cases cs[j]? <;> simp
        rw [hneg, List.getD_cons_zero, Rat.cast_intCast, Int.cast_one, one_mul]
        linear_combination h
      refine ⟨fun v hv ↦ ?_, fun x hx ↦ ?_⟩
      · rcases List.mem_cons.1 hv with rfl | hv
        · exact hnew
        · obtain ⟨v, hv', rfl⟩ := List.mem_map.1 hv; exact hzero v hv'
      · have hn' : (n : ℚ) ≠ 0 := by exact_mod_cast hn
        obtain ⟨y, hy⟩ := htail
          (fun j ↦ (1 : ℚ) * x j + -(x 0 / n) * ((n : ℚ) :: cs.map Neg.neg).getD j 0) (by
            rw [IsRel, ratApp_lin, Rat.cast_one, one_mul]
            exact RatLogDeriv.add hx (hnew.ratCast_mul _)) (by
            rw [List.getD_cons_zero]; field_simp; ring)
        refine ⟨fun l ↦ Nat.casesOn l (x 0 / n) y, fun j hj ↦ ?_⟩
        rw [List.length_cons, Finset.sum_range_succ', List.getD_cons_zero, List.length_map]
        have := hy j (by simpa using hj)
        simp only [List.getD_cons_succ] at this ⊢
        change x j = _ + x 0 / n * ((n : ℚ) :: cs.map Neg.neg).getD j 0
        linear_combination this

end Semantics

end VerifiedRisch
