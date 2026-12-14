import VerifiedRisch.LinSolve
import VerifiedRisch.ConstRoots

/-!
# The special degree at a primitive level

A special degree `D` (`PrimDeg`) has `u′ = −β − D w₀` for some `u ∈ K`. Since `w₀` is not a
derivative in `K` (no new constants), at most one constant `κ` makes `−β − κ w₀` a derivative.
`primSpecBound` finds it: `K`'s `prde` for `y′ = c₁ (−β) + c₂ (−w₀)`, then `linSolve` with
`c₁ = 1`; the special degree, if any, is a natural root of `t − κ`, bounded by `natRootBound`
(`primSpecBound_spec`).
-/

open Polynomial Differential

namespace VerifiedRisch

variable {α : Type*}

/-- A bound on the special degree at a primitive level. -/
def primSpecBound (P : RischOps α) (bt w0 : α) : ℕ :=
  let hr := P.prde P.O.zero [P.O.neg bt, P.O.neg w0]
  match linSolve P.O (hr.1.length + 1) hr.2 with
  | some (some ds) => natRootBound P [P.O.neg (ds.headD P.O.zero), P.O.one]
  | _ => 0

variable {P : RischOps α} {K : Type*} [Field K] [Differential K] [CharZero K]
  (R : RischField K P)

/-- **No special degree above `primSpecBound`.** -/
theorem primSpecBound_spec (bt w0 : α) (hnd : ∀ u : K, u′ ≠ R.M.sem w0) (D : ℕ)
    (hD : ∃ u : K, u′ = -R.M.sem bt - D * R.M.sem w0) : D ≤ primSpecBound P bt w0 := by
  obtain ⟨u, hu⟩ := hD
  have hspec := R.prde_spec P.O.zero [P.O.neg bt, P.O.neg w0]
  unfold primSpecBound
  dsimp only
  generalize P.prde P.O.zero [P.O.neg bt, P.O.neg w0] = hr at hspec ⊢
  obtain ⟨hs, rows⟩ := hr
  dsimp only at hspec ⊢
  simp only [List.map_cons, List.map_nil, R.M.sem_neg, R.M.sem_zero] at hspec
  obtain ⟨ds, hdl, hdc, -, hrows⟩ := (hspec u [1, (D : K)] rfl (by
    intro c hc; simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl <;> simp)).1 (by
      simp only [zero_mul, add_zero, combo_cons, combo_nil_left, hu]; ring)
  have hrows' : ∀ ρ ∈ rows, combo (ρ.map R.M.sem) (1 :: ((D : K) :: ds)) = 0 :=
    fun ρ hρ ↦ hrows _ (List.mem_map.mpr ⟨ρ, hρ, rfl⟩)
  rcases hls : linSolve P.O (hs.length + 1) rows with _ | _ | ds'
  · exact absurd hls (linSolve_ne_none P.O _ _)
  · obtain ⟨ρ, hρ, hne⟩ := linSolve_sound_none R.M hls ((D : K) :: ds)
      (by simp [hdl]) (by
        intro d hd; rcases List.mem_cons.mp hd with rfl | hd
        · simp
        · exact hdc d hd)
    exact absurd (hrows' ρ hρ) hne
  · obtain ⟨hl', hrw, hcst⟩ := linSolve_sound_some R.M hls
    obtain ⟨k, rest, rfl⟩ : ∃ k rest, ds' = k :: rest := by
      cases ds' with
      | nil => simp at hl'
      | cons k rest => exact ⟨k, rest, rfl⟩
    have hk' : (R.M.sem k)′ = 0 := hcst k (by simp)
    -- `y′ = −β − κ w₀` for `κ = sem k`
    have hy := (hspec (combo (rest.map R.M.sem) (hs.map R.M.sem)) [1, R.M.sem k] rfl (by
      intro c hc; simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl <;> simp [hk'])).2
      ⟨rest.map R.M.sem, by simpa using hl', fun d hd ↦ by
        obtain ⟨d, hd', rfl⟩ := List.mem_map.mp hd; exact hcst d (by simp [hd']), rfl,
        fun ρ hρ ↦ by
          obtain ⟨ρ, hρ', rfl⟩ := List.mem_map.mp hρ
          simpa using hrw ρ hρ'⟩
    simp only [zero_mul, add_zero, combo_cons, combo_nil_left] at hy
    set y := combo (rest.map R.M.sem) (hs.map R.M.sem)
    -- hence `κ = D`
    have hkD : R.M.sem k = D := by
      by_contra hne
      have hne' : R.M.sem k - D ≠ 0 := sub_ne_zero.mpr hne
      apply hnd ((u - y) / (R.M.sem k - D))
      have hkd : (R.M.sem k - (D : K))′ = 0 := by simp [hk']
      rw [Derivation.leibniz_div, hkd, map_sub, hu, hy]
      simp only [smul_eq_mul, mul_zero, sub_zero]
      field_simp
      ring
    simp only [List.headD_cons]
    refine natRootBound_spec R _ ?_ D ?_
    · simp only [GPoly.toPoly_cons, GPoly.toPoly_nil, R.M.sem_neg, R.M.sem_one]
      intro h0
      have := congrArg (fun p : K[X] ↦ p.coeff 1) h0
      simp at this
    · simp only [GPoly.toPoly_cons, GPoly.toPoly_nil, R.M.sem_neg, R.M.sem_one, hkD]
      simp

end VerifiedRisch
