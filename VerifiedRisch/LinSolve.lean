import VerifiedRisch.ConstNull

/-!
# Linear systems over the constants

The `prde` of a `RischField` describes its solutions by a spanning family `hs` and linear
conditions `rows` on the constants. Asking for one particular equation, say `c₀ = 1`, needs the
solvability of a linear system `Σₖ ρₖ₊₁ dₖ = −ρ₀` (one per row `ρ`) in constants `dₖ`.

`linSolve` takes the constant solutions of the homogeneous system (`constNull`) and looks for one
whose first entry is not zero:

* if there is one, scaled to first entry `1` it is a solution in constants
  (`linSolve_sound_some`);
* if not, no constants `ds` solve the system (`linSolve_sound_none`).

It never gives up (`linSolve_ne_none`).
-/

open Differential

namespace VerifiedRisch

variable {α : Type*} (O : COps α)

/-- **Solution of the system in constants**: `some (some ds)` (a solution) or `some none` (none
exists). The outer `none` never happens. -/
def linSolve (m : ℕ) (rows : List (List α)) : Option (Option (List α)) :=
  match (constNull O (m + 1) rows).find? (fun v ↦ !O.isZero (v.getD 0 O.zero)) with
  | some v => some (some ((List.range m).map fun k ↦
      O.mul (v.getD (k + 1) O.zero) (O.inv (v.getD 0 O.zero))))
  | none => some none

theorem linSolve_ne_none (m : ℕ) (rows : List (List α)) : linSolve O m rows ≠ none := by
  unfold linSolve; split <;> simp

section Semantics

variable {O} {K : Type*} [Field K] [Differential K] (M : CField α K O)

lemma deriv_inv_eq_zero {a : K} (ha : a′ = 0) : (a⁻¹)′ = 0 := by
  rcases eq_or_ne a 0 with h | h
  · rw [h, inv_zero, map_zero]
  · have := congrArg (fun y : K ↦ y′) (mul_inv_cancel₀ h)
    simp only [Derivation.leibniz, ha, add_zero, smul_eq_mul, mul_zero,
      Derivation.map_one_eq_zero] at this
    exact (mul_eq_zero.mp this).resolve_left h

/-- `combo` of a row with `x` as a sum, for `x` of length `m + 1`. -/
lemma combo_rapp (m : ℕ) (ρ : List α) (x : List K) (hx : x.length = m + 1) :
    combo (ρ.map M.sem) x = rapp M (m + 1) ρ (fun j ↦ x.getD j 0) := by
  rw [combo_eq_dotN _ _ (m + 1) hx.le, dotN, rapp]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [getD_map_sem]

/-- **A returned solution is one, in constants.** -/
theorem linSolve_sound_some {m : ℕ} {rows : List (List α)} {ds : List α}
    (h : linSolve O m rows = some (some ds)) :
    ds.length = m ∧ (∀ ρ ∈ rows, combo (ρ.map M.sem) (1 :: ds.map M.sem) = 0) ∧
      ∀ d ∈ ds, (M.sem d)′ = 0 := by
  unfold linSolve at h
  split at h
  · rename_i v hv
    cases h
    obtain ⟨h1, h2, -⟩ := constNull_spec M (m + 1) rows
    have hvm := List.mem_of_find?_eq_some hv
    have hv0 : M.sem (v.getD 0 O.zero) ≠ 0 := by
      have := List.find?_some hv
      intro h0; rw [← M.isZero_iff, List.getD_eq_getElem?_getD] at h0; simp [h0] at this
    have hds : ∀ k < m, (((List.range m).map fun k ↦
        O.mul (v.getD (k + 1) O.zero) (O.inv (v.getD 0 O.zero))).map M.sem).getD k 0 =
        vec M v (k + 1) * (vec M v 0)⁻¹ := fun k hk ↦ by
      rw [List.getD_eq_getElem _ _ (by simpa using hk)]
      simp [M.sem_mul, M.sem_inv, vec]
    refine ⟨by simp, fun ρ hρ ↦ ?_, fun d hd ↦ ?_⟩
    · rw [combo_rapp M m ρ _ (by simp)]
      have h0 := h2 v hvm ρ hρ
      rw [rapp] at h0 ⊢
      rw [Finset.sum_range_succ'] at h0 ⊢
      have : ∀ k ∈ Finset.range m, M.sem (ρ.getD (k + 1) O.zero) *
          (1 :: ((List.range m).map fun k ↦
            O.mul (v.getD (k + 1) O.zero) (O.inv (v.getD 0 O.zero))).map M.sem).getD (k + 1) 0 =
          (vec M v 0)⁻¹ * (M.sem (ρ.getD (k + 1) O.zero) * vec M v (k + 1)) := fun k hk ↦ by
        rw [List.getD_cons_succ, hds k (by simpa using hk)]; ring
      rw [Finset.sum_congr rfl this, ← Finset.mul_sum, List.getD_cons_zero, mul_one]
      have hv0' : vec M v 0 ≠ 0 := hv0
      field_simp
      linear_combination h0
    · simp only [List.mem_map, List.mem_range] at hd
      obtain ⟨k, -, rfl⟩ := hd
      have hc0 := h1 v hvm 0
      have hck := h1 v hvm (k + 1)
      simp only [vec] at hc0 hck
      rw [M.sem_mul, M.sem_inv, Derivation.leibniz, deriv_inv_eq_zero hc0, hck]
      simp
  · cases h

/-- **"No solution" is correct**: no constants solve the system. -/
theorem linSolve_sound_none {m : ℕ} {rows : List (List α)}
    (h : linSolve O m rows = some none) (ds : List K) (hds : ds.length = m)
    (hc : ∀ d ∈ ds, d′ = 0) :
    ∃ ρ ∈ rows, combo (ρ.map M.sem) (1 :: ds) ≠ 0 := by
  unfold linSolve at h
  split at h
  · cases h
  rename_i hfind
  by_contra hall
  push Not at hall
  obtain ⟨-, -, h3⟩ := constNull_spec M (m + 1) rows
  obtain ⟨z, -, hz⟩ := h3 (fun j ↦ (1 :: ds).getD j 0)
    (fun j _ ↦ deriv_getD_eq_zero (1 :: ds) (fun v hv ↦ by
      rcases List.mem_cons.mp hv with rfl | h
      · exact Derivation.map_one_eq_zero _
      · exact hc v h) j)
    (fun ρ hρ ↦ by rw [← combo_rapp M m ρ _ (by simp [hds])]; exact hall ρ hρ)
  have := hz 0 (by omega)
  simp only [List.getD_cons_zero, bval] at this
  rw [Finset.sum_eq_zero fun l hl ↦ ?_] at this
  · exact one_ne_zero this
  · have hmem : (constNull O (m + 1) rows).getD l [] ∈ constNull O (m + 1) rows := by
      rw [List.getD_eq_getElem _ _ (by simpa using hl)]; exact List.getElem_mem _
    have h' : O.isZero (((constNull O (m + 1) rows).getD l []).getD 0 O.zero) = true := by
      simpa using List.find?_eq_none.mp hfind _ hmem
    rw [vec, (M.isZero_iff _).mp h', mul_zero]

end Semantics

/-! ### The Risch equation from the parametric one -/

/-- `y′ + a y = b` in `K`, from the `prde` of a `RischField` and `linSolve`: `some (some y)`
(a solution), `some none` (no solution), `none` (gave up). -/
def rdeSolve (P : RischOps α) (a b : α) : Option (Option α) :=
  let hr := P.prde a [b]
  match linSolve P.O hr.1.length hr.2 with
  | some (some ds) => some (some (dotC P.O hr.1.length ds hr.1))
  | some none => some none
  | none => none

section Rde

variable {P : RischOps α} {K : Type*} [Field K] [Differential K] [CharZero K]
  (R : RischField K P)

/-- **A returned solution solves the Risch equation.** -/
theorem rdeSolve_some {a b y : α} (h : rdeSolve P a b = some (some y)) :
    (R.M.sem y)′ + R.M.sem a * R.M.sem y = R.M.sem b := by
  have hspec := R.prde_spec a [b]
  unfold rdeSolve at h
  dsimp only at h
  generalize P.prde a [b] = hr at h hspec
  obtain ⟨hs, rows⟩ := hr
  dsimp only at h hspec
  split at h
  · rename_i ds hds
    cases h
    obtain ⟨hl, hrows, hcst⟩ := linSolve_sound_some R.M hds
    have := (hspec (R.M.sem (dotC P.O hs.length ds hs)) [1] rfl (by simp)).2
      ⟨ds.map R.M.sem, by simp [hl], by simpa using hcst, ?_, ?_⟩
    · simpa [combo] using this
    · rw [sem_dotC, combo_eq_dotN _ _ hs.length (by simp)]
    · intro ρ hρ
      obtain ⟨ρ, hρ', rfl⟩ := List.mem_map.1 hρ
      simpa using hrows ρ hρ'
  · simp at h
  · simp at h

/-- **`some none` is correct**: the Risch equation has no solution in `K`. -/
theorem rdeSolve_none {a b : α} (h : rdeSolve P a b = some none) (y : K) :
    y′ + R.M.sem a * y ≠ R.M.sem b := by
  have hspec := R.prde_spec a [b]
  unfold rdeSolve at h
  dsimp only at h
  generalize P.prde a [b] = hr at h hspec
  obtain ⟨hs, rows⟩ := hr
  dsimp only at h hspec
  intro hy
  split at h
  · simp at h
  · rename_i hn
    obtain ⟨ds, hl, hdc, -, hrows⟩ := (hspec y [1] rfl (by simp)).1 (by simpa [combo] using hy)
    obtain ⟨ρ, hρ, hne⟩ := linSolve_sound_none R.M hn ds (by simpa using hl) hdc
    exact hne (by simpa using hrows (ρ.map R.M.sem) (List.mem_map.2 ⟨ρ, hρ, rfl⟩))
  · simp at h

end Rde

end VerifiedRisch
