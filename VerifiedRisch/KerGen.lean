import VerifiedRisch.ParSpan

/-!
# The solutions of `y′ + a y = 0`

They are the constant multiples of one of them. `kerGen P a` returns a nonzero solution, or `none`
when `0` is the only one (`kerGen_spec`).
-/

universe u

open Differential

namespace VerifiedRisch

variable {α : Type*}

/-- A nonzero solution of `y′ + a y = 0`, if there is one. -/
def kerGen (P : RischOps α) (a : α) : Option α :=
  let r := P.prde a []
  ((constNull P.O r.1.length r.2).map fun v ↦ dotC P.O r.1.length v r.1).find?
    fun y ↦ !P.O.isZero y

variable {P : RischOps α} {K : Type u} [Field K] [Differential K] [CharZero K] (R : RischField K P)

/-- **`kerGen` generates the solutions of `y′ + a y = 0`.** -/
theorem kerGen_spec (a : α) :
    match kerGen P a with
    | some y₀ => R.M.sem y₀ ≠ 0 ∧
        ∀ y : K, y′ + R.M.sem a * y = 0 ↔ ∃ c : K, c′ = 0 ∧ y = c * R.M.sem y₀
    | none => ∀ y : K, y′ + R.M.sem a * y = 0 → y = 0 := by
  have hiff : ∀ y : K, y′ + R.M.sem a * y = 0 ↔ ∃ d : ℕ → K, (∀ j, (d j)′ = 0) ∧
      y = lsum R.M (P.prde a []).1 d ∧
        ∀ ρ ∈ (P.prde a []).2, rapp R.M (P.prde a []).1.length ρ d = 0 := fun y ↦ by
    have := prde_iff R a [] y (fun _ ↦ 0) (fun _ _ ↦ map_zero _)
    simpa [lsum] using this
  obtain ⟨h1, h2, h3⟩ := constNull_spec R.M (P.prde a []).1.length (P.prde a []).2
  set hs := (P.prde a []).1
  set vs := constNull P.O hs.length (P.prde a []).2
  have hsem : ∀ v, R.M.sem (dotC P.O hs.length v hs) = lsum R.M hs (vec R.M v) := fun v ↦ by
    rw [sem_dotC, dotN, lsum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [getD_map_sem, getD_map_sem, vec]
  unfold kerGen
  split
  · rename_i y₀ hy₀
    obtain ⟨v, hv, rfl⟩ := List.mem_map.1 (List.mem_of_find?_eq_some hy₀)
    have h0 : R.M.sem (dotC P.O hs.length v hs) ≠ 0 := by
      have := List.find?_some hy₀
      simpa [← R.M.isZero_iff] using this
    have hsol := (hiff _).2 ⟨_, h1 v hv, hsem v, h2 v hv⟩
    refine ⟨h0, fun y ↦ ⟨fun hy ↦ ⟨y / R.M.sem (dotC P.O hs.length v hs), ?_,
      (div_mul_cancel₀ _ h0).symm⟩, ?_⟩⟩
    · rw [Derivation.leibniz_div]
      simp only [smul_eq_mul]
      rw [show R.M.sem (dotC P.O hs.length v hs) * y′ - y * (R.M.sem (dotC P.O hs.length v hs))′ = 0
        by linear_combination R.M.sem (dotC P.O hs.length v hs) * hy - y * hsol, mul_zero]
    · rintro ⟨c, hc, rfl⟩
      rw [deriv_const_mul hc]
      linear_combination c * hsol
  · rename_i hnone
    intro y hy
    obtain ⟨d, hd, rfl, hrows⟩ := (hiff y).1 hy
    obtain ⟨z, hz, hzx⟩ := h3 d (fun j _ ↦ hd j) hrows
    have hzero : ∀ v ∈ vs, lsum R.M hs (vec R.M v) = 0 := fun v hv ↦ by
      have := List.find?_eq_none.1 hnone _ (List.mem_map_of_mem hv)
      rw [← hsem]
      simpa [R.M.isZero_iff] using this
    have : lsum R.M hs d =
        ∑ l ∈ Finset.range vs.length, z l * lsum R.M hs (vec R.M (vs.getD l [])) := by
      rw [lsum_congr R.M hs _ _ hzx]
      simp only [lsum, bval, Finset.sum_mul, Finset.mul_sum, mul_assoc]
      exact Finset.sum_comm
    rw [this]
    refine Finset.sum_eq_zero fun l hl ↦ ?_
    have hl := Finset.mem_range.1 hl
    rw [List.getD_eq_getElem _ _ hl, hzero _ (List.getElem_mem hl), mul_zero]

end VerifiedRisch
