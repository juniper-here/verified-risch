import VerifiedRisch.ParSpan

/-!
# Linear systems with free unknowns and constant unknowns

* `mixNull n N rows`: the system `Σⱼ ρⱼ xⱼ = 0` over `K` in `n` free unknowns and `N` unknowns that must be constant. The answer spans
  the constant parts of all solutions, each with one choice of the free part (`mixNull_spec`).
* `linNull N rows`: all solutions over `K`, by `constNull` for the zero derivation (`linNull_spec`).
-/

open Differential

namespace VerifiedRisch

variable {α : Type*} (O : COps α)

/-- Solutions of `rows` in `n` free unknowns, then `N` constant ones: a spanning list for the constant parts, with the free unknowns
that elimination leaves over set to zero. -/
def mixNull : ℕ → ℕ → List (List α) → List (List α)
  | 0, N, rows => constNull O N rows
  | n + 1, N, rows =>
    match rows.find? (fun ρ ↦ !O.isZero (ρ.getD 0 O.zero)) with
    | none => (mixNull n N (rows.map List.tail)).map (O.zero :: ·)
    | some r =>
      let a := fSmul O (O.inv (r.getD 0 O.zero)) r.tail
      (mixNull n N (rows.map (rowSub O a))).map fun v ↦ O.neg (dotC O (n + N) a v) :: v

/-- The same operations with the zero derivation. -/
def zeroDeriv : COps α := { O with deriv := fun _ ↦ O.zero }

/-- A spanning list of the solutions of `rows` over `K`. -/
def linNull (N : ℕ) (rows : List (List α)) : List (List α) := constNull (zeroDeriv O) N rows

section Semantics

variable {O} {K : Type*} [Field K]

/-- What `mixNull` computes. -/
def MixSpec [Differential K] (M : CField α K O) (n N : ℕ) (rows vs : List (List α)) : Prop :=
  (∀ v ∈ vs, ∀ j, (vec M v (n + j))′ = 0) ∧ (∀ v ∈ vs, ∀ ρ ∈ rows, rapp M (n + N) ρ (vec M v) = 0) ∧
    ∀ x : ℕ → K, (∀ j < N, (x (n + j))′ = 0) → (∀ ρ ∈ rows, rapp M (n + N) ρ x = 0) →
      ∃ z : ℕ → K, (∀ l, (z l)′ = 0) ∧ ∀ j < N, x (n + j) = bval M vs z (n + j)

/-- **`mixNull` is exact.** -/
theorem mixNull_spec [Differential K] (M : CField α K O) (n N : ℕ) (rows : List (List α)) :
    MixSpec M n N rows (mixNull O n N rows) := by
  induction n generalizing rows with
  | zero => simpa only [MixSpec, NullSpec, mixNull, Nat.zero_add] using constNull_spec M N rows
  | succ n ih =>
    have key : ∀ (hd : List α → α) (vs : List (List α)) (z : ℕ → K) (j : ℕ),
        bval M (vs.map fun v ↦ hd v :: v) z (n + 1 + j) = bval M vs z (n + j) := fun hd vs z j ↦ by
      simp only [bval, List.length_map]
      refine Finset.sum_congr rfl fun l hl ↦ ?_
      rw [List.getD_eq_getElem _ _ (by simpa using hl), List.getElem_map, List.getD_eq_getElem vs _ (by simpa using hl),
        show n + 1 + j = n + j + 1 by omega]
      simp [vec]
    have hcons : ∀ (a : α) (v : List α) (j : ℕ), vec M (a :: v) (n + 1 + j) = vec M v (n + j) := fun a v j ↦ by
      rw [show n + 1 + j = n + j + 1 by omega]; simp [vec]
    have hN : n + 1 + N = n + N + 1 := by omega
    simp only [mixNull]
    split
    · rename_i hfind
      have h0 : ∀ ρ ∈ rows, M.sem (ρ.getD 0 O.zero) = 0 := fun ρ hρ ↦ by
        have := List.find?_eq_none.mp hfind ρ hρ
        simpa [M.isZero_iff] using this
      obtain ⟨ih1, ih2, ih3⟩ := ih (rows.map List.tail)
      refine ⟨?_, ?_, fun x hx hrows ↦ ?_⟩
      · simp only [List.mem_map]
        rintro _ ⟨w, hw, rfl⟩ j
        rw [hcons]; exact ih1 w hw j
      · simp only [List.mem_map]
        rintro _ ⟨w, hw, rfl⟩ ρ hρ
        rw [hN, rapp_succ, h0 ρ hρ, zero_mul, zero_add]
        exact ih2 w hw _ (List.mem_map_of_mem hρ)
      · obtain ⟨z, hz, hzx⟩ := ih3 (fun j ↦ x (j + 1)) (fun j hj ↦ by
          have := hx j hj; rwa [show n + 1 + j = n + j + 1 by omega] at this) (by
          simp only [List.mem_map]
          rintro _ ⟨ρ, hρ, rfl⟩
          have := hrows ρ hρ
          rwa [hN, rapp_succ, h0 ρ hρ, zero_mul, zero_add] at this)
        refine ⟨z, hz, fun j hj ↦ ?_⟩
        rw [key (fun _ ↦ O.zero), ← hzx j hj, show n + 1 + j = n + j + 1 by omega]
    · rename_i r hfind
      have hr := List.mem_of_find?_eq_some hfind
      have hr0 : M.sem (r.getD 0 O.zero) ≠ 0 := by
        have := List.find?_some hfind
        intro h; rw [← M.isZero_iff, List.getD_eq_getElem?_getD] at h; simp [h] at this
      set a := fSmul O (O.inv (r.getD 0 O.zero)) r.tail with ha
      obtain ⟨ih1, ih2, ih3⟩ := ih (rows.map (rowSub O a))
      have hrow : ∀ ρ (x : ℕ → K), x 0 = -rapp M (n + N) a (fun j ↦ x (j + 1)) →
          rapp M (n + N + 1) ρ x = rapp M (n + N) (rowSub O a ρ) (fun j ↦ x (j + 1)) := fun ρ x h ↦ by
        rw [rapp_succ, rapp_rowSub, h]; ring
      refine ⟨?_, ?_, fun x hx hrows ↦ ?_⟩
      · simp only [List.mem_map]
        rintro _ ⟨w, hw, rfl⟩ j
        rw [hcons]; exact ih1 w hw j
      · simp only [List.mem_map]
        rintro _ ⟨w, hw, rfl⟩ ρ hρ
        rw [hN, hrow]
        · exact ih2 w hw _ (List.mem_map_of_mem hρ)
        · simp only [vec, List.getD_cons_zero, List.getD_cons_succ, M.sem_neg, sem_dotC_rapp]
          rfl
      · have hx0 : x 0 = -rapp M (n + N) a (fun j ↦ x (j + 1)) := by
          have h := hrows r hr
          rw [hN, rapp_succ] at h
          rw [ha, rapp_fSmul, M.sem_inv]
          field_simp
          linear_combination h
        obtain ⟨z, hz, hzx⟩ := ih3 (fun j ↦ x (j + 1)) (fun j hj ↦ by
          have := hx j hj; rwa [show n + 1 + j = n + j + 1 by omega] at this) (by
          simp only [List.mem_map]
          rintro _ ⟨ρ, hρ, rfl⟩
          rw [← hrow ρ x hx0, ← hN]; exact hrows ρ hρ)
        refine ⟨z, hz, fun j hj ↦ ?_⟩
        rw [key (fun v ↦ O.neg (dotC O (n + N) a v)), ← hzx j hj, show n + 1 + j = n + j + 1 by omega]

/-- The model with the zero derivation. -/
noncomputable def modelZeroDeriv [Differential K] (M : CField α K O) : @CField α K _ ⟨0⟩ (zeroDeriv O) :=
  @CField.mk α K _ ⟨0⟩ (zeroDeriv O) M.sem M.sem_zero M.sem_one M.sem_add M.sem_neg M.sem_mul M.sem_inv (fun _ ↦ M.sem_zero)
    M.sem_natCast M.isZero_iff

/-- **`linNull` spans the solutions over `K`.** -/
theorem linNull_spec [Differential K] (M : CField α K O) (N : ℕ) (rows : List (List α)) :
    (∀ v ∈ linNull O N rows, ∀ ρ ∈ rows, rapp M N ρ (vec M v) = 0) ∧
      ∀ x : ℕ → K, (∀ ρ ∈ rows, rapp M N ρ x = 0) → ∃ z : ℕ → K, ∀ j < N, x j = bval M (linNull O N rows) z j := by
  obtain ⟨-, h2, h3⟩ := @constNull_spec α (zeroDeriv O) K _ ⟨0⟩ (modelZeroDeriv M) N rows
  exact ⟨h2, fun x hx ↦ (h3 x (fun _ _ ↦ rfl) hx).imp fun _ h ↦ h.2⟩

end Semantics

end VerifiedRisch
