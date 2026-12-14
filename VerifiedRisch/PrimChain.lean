import VerifiedRisch.LinSolve
import RischTragerBronstein.Elementary.Closed
import RischTragerBronstein.Differential.Constants

/-!
# The polynomial part at a primitive level: the chain of limited integrations

At a primitive level `t′ = η`, an elementary integral of `A(t) = Σ Aᵢ tⁱ` (`i ≤ d`) forces
`pᵢ` with `pᵢ′ + (i + 1) η pᵢ₊₁ = Aᵢ` for `1 ≤ i ≤ d` and `p_{d+1}` constant (RTB's
`poly_of_lift_prim`). `primChain` finds such `pᵢ` from the top down, Bronstein's way: at index
`i` it solves the limited-integration problem `y′ + e (i + 1) η = Aᵢ − (i + 1) η ỹ` for `y` and a
constant `e` (`limSolve`, from the field's parametric Risch equation), which fixes
`pᵢ₊₁ = ỹ + e` and leaves `pᵢ = y` up to a constant.

* `primChain_some`: a returned chain is one.
* `primChain_none`: when `primChain` reports that some step has no solution, no chain exists,
  even with coefficients in a larger field `F₁` over which `η` has no antiderivative and whose
  limited-integration problems descend to `K`. At each step the constant `e` is then forced,
  so the greedy choice loses nothing.
-/

open Polynomial Differential

namespace VerifiedRisch

variable {α : Type*}

/-- `y′ + e w = b` with `e` a constant: `some (some (y, e))`, `some none` (no solution), `none`
(gave up). -/
def limSolve (P : RischOps α) (b w : α) : Option (Option (α × α)) :=
  let hr := P.prde P.O.zero [b, w]
  match linSolve P.O (hr.1.length + 1) hr.2 with
  | some (some (c :: ds)) => some (some (dotC P.O hr.1.length ds hr.1, P.O.neg c))
  | some (some []) => none
  | some none => some none
  | none => none

/-- The chain, from index `n` down to `1`, with `pₙ₊₁ − ỹ` constant: returns `[0, p₁, …, pₙ₊₁]`. -/
def primChain (P : RischOps α) (η : α) (Λ : GPoly α) : ℕ → α → Option (Option (List α))
  | 0, yt => some (some [P.O.zero, yt])
  | n + 1, yt =>
    let w := P.O.mul (P.O.natCast (n + 2)) η
    match limSolve P (P.O.add (Λ.getD (n + 1) P.O.zero) (P.O.neg (P.O.mul w yt))) w with
    | some (some (y, e)) => (primChain P η Λ n y).map (Option.map (· ++ [P.O.add yt e]))
    | some none => some none
    | none => none

section Semantics

variable {P : RischOps α} {K : Type*} [Field K] [Differential K] [CharZero K]
  (R : RischField K P)

/-- **A returned solution solves the limited-integration problem.** -/
theorem limSolve_some {b w y e : α} (h : limSolve P b w = some (some (y, e))) :
    (R.M.sem e)′ = 0 ∧ (R.M.sem y)′ + R.M.sem e * R.M.sem w = R.M.sem b := by
  have hspec := R.prde_spec P.O.zero [b, w]
  unfold limSolve at h
  dsimp only at h
  generalize P.prde P.O.zero [b, w] = hr at h hspec
  obtain ⟨hs, rows⟩ := hr
  dsimp only at h hspec
  split at h
  · rename_i c ds hds
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨hl, hrows, hcst⟩ := linSolve_sound_some R.M hds
    have hc : (R.M.sem c)′ = 0 := hcst c (by simp)
    have := (hspec (R.M.sem (dotC P.O hs.length ds hs)) [1, R.M.sem c] (by simp)
      (by simp [hc])).2 ⟨ds.map R.M.sem, by simpa using hl, fun d hd ↦ ?_, ?_, ?_⟩
    · refine ⟨by rw [R.M.sem_neg, map_neg, hc, neg_zero], ?_⟩
      rw [R.M.sem_zero, zero_mul, add_zero] at this
      simp only [List.map_cons, List.map_nil, combo_cons, combo_nil_left, one_mul,
        add_zero] at this
      rw [this, R.M.sem_neg]; ring
    · obtain ⟨d, hd', rfl⟩ := List.mem_map.1 hd
      exact hcst d (by simp [hd'])
    · rw [sem_dotC, combo_eq_dotN _ _ hs.length (by simp)]
    · intro ρ hρ
      obtain ⟨ρ, hρ', rfl⟩ := List.mem_map.1 hρ
      simpa using hrows ρ hρ'
  · simp at h
  · simp at h
  · simp at h

/-- **`some none` is correct**: the limited-integration problem has no solution in `K`. -/
theorem limSolve_none {b w : α} (h : limSolve P b w = some none) (y e : K) (he : e′ = 0) :
    y′ + e * R.M.sem w ≠ R.M.sem b := by
  have hspec := R.prde_spec P.O.zero [b, w]
  unfold limSolve at h
  dsimp only at h
  generalize P.prde P.O.zero [b, w] = hr at h hspec
  obtain ⟨hs, rows⟩ := hr
  dsimp only at h hspec
  intro hy
  split at h
  · simp at h
  · simp at h
  · rename_i hn
    obtain ⟨ds, hl, hdc, -, hrows⟩ := (hspec y [1, -e] (by simp) (by simp [he])).1 (by
      simp only [List.map_cons, List.map_nil, combo_cons, combo_nil_left, R.M.sem_zero]
      rw [← hy]; ring)
    obtain ⟨ρ, hρ, hne⟩ := linSolve_sound_none R.M hn (-e :: ds) (by simp [hl]) (fun d hd ↦ by
      rcases List.mem_cons.mp hd with rfl | h
      · rw [map_neg, he, neg_zero]
      · exact hdc d h)
    exact hne (by simpa using hrows (ρ.map R.M.sem) (List.mem_map.2 ⟨ρ, hρ, rfl⟩))
  · simp at h

/-- The value at index `i` of a chain. -/
noncomputable abbrev chainAt (ps : List α) (i : ℕ) : K := R.M.sem (ps.getD i P.O.zero)

/-- **A returned chain is one.** -/
theorem primChain_some {η : α} {Λ : GPoly α} :
    ∀ {n : ℕ} {yt : α} {ps : List α}, primChain P η Λ n yt = some (some ps) →
      ps.length = n + 2 ∧ chainAt R ps 0 = 0 ∧ (chainAt R ps (n + 1) - R.M.sem yt)′ = 0 ∧
      ∀ i, 1 ≤ i → i ≤ n → (chainAt R ps i)′ + ((i + 1 : ℕ) : K) * R.M.sem η *
        chainAt R ps (i + 1) = R.M.sem (Λ.getD i P.O.zero) := by
  intro n
  induction n with
  | zero =>
    intro yt ps h
    simp only [primChain, Option.some.injEq] at h
    subst h
    refine ⟨rfl, by simp [chainAt, R.M.sem_zero], by simp [chainAt], fun i h1 h2 ↦ by omega⟩
  | succ n ih =>
    intro yt ps h
    simp only [primChain] at h
    split at h
    · rename_i y e hlim
      cases hrec : primChain P η Λ n y with
      | none => simp [hrec] at h
      | some r =>
        cases r with
        | none => simp [hrec] at h
        | some ps' =>
          simp only [hrec, Option.map_some, Option.some.injEq] at h
          subst h
          obtain ⟨hl, h0, htop, hchain⟩ := ih hrec
          obtain ⟨he, hy⟩ := limSolve_some R hlim
          have hget : ∀ i, i < ps'.length →
              chainAt R (ps' ++ [P.O.add yt e]) i = chainAt R ps' i := fun i hi ↦ by
            simp [chainAt, List.getElem?_append_left hi]
          have hlast : chainAt R (ps' ++ [P.O.add yt e]) (n + 2) =
              R.M.sem yt + R.M.sem e := by
            simp [chainAt, hl, R.M.sem_add]
          refine ⟨by simp [hl], by rw [hget 0 (by omega), h0], ?_, fun i h1 h2 ↦ ?_⟩
          · rw [hlast, add_sub_cancel_left, he]
          · rcases Nat.lt_or_ge i (n + 1) with hi | hi
            · rw [hget i (by omega), hget (i + 1) (by omega)]
              exact hchain i h1 (by omega)
            · obtain rfl : i = n + 1 := by omega
              rw [hget (n + 1) (by omega), hlast]
              have hd : (chainAt R ps' (n + 1))′ = (R.M.sem y)′ := by
                rw [← sub_eq_zero, ← map_sub]; exact htop
              rw [hd]
              simp only [R.M.sem_add, R.M.sem_neg, R.M.sem_mul, R.M.sem_natCast] at hy
              push_cast at hy ⊢
              linear_combination hy
    · simp at h
    · simp at h

end Semantics

section Lift

variable {P : RischOps α} {K : Type*} [Field K] [Differential K] [CharZero K]
  (R : RischField K P) {E : Type*} [Field E] [Differential E] [Algebra K E]
  [DifferentialAlgebra K E] (F₁ : IntermediateField (constants E) E)

/-- **`some none` is correct**: no chain exists, even with coefficients in a field `F₁ ⊇ K`
over which `η` has no antiderivative and whose limited-integration problems descend to `K`. -/
theorem primChain_none {η : α} {Λ : GPoly α} (hK : ∀ k : K, algebraMap K E k ∈ F₁)
    (hnd : ∀ z ∈ F₁, z′ ≠ algebraMap K E (R.M.sem η))
    (hdesc : ∀ y ∈ F₁, ∀ κ : E, κ′ = 0 → ∀ g h : K,
      y′ = algebraMap K E g + κ * algebraMap K E h → ∃ y₀ e : K, e′ = 0 ∧ y₀′ = g + e * h) :
    ∀ {n : ℕ} {yt : α}, primChain P η Λ n yt = some none →
      ∀ p : ℕ → E, (∀ i, p i ∈ F₁) → (p (n + 1) - algebraMap K E (R.M.sem yt))′ = 0 →
      (∀ i, 1 ≤ i → i ≤ n → (p i)′ + ((i + 1 : ℕ) : E) * algebraMap K E (R.M.sem η) *
        p (i + 1) = algebraMap K E (R.M.sem (Λ.getD i P.O.zero))) → False := by
  intro n
  induction n with
  | zero => intro yt h; simp [primChain] at h
  | succ n ih =>
    intro yt h p hp htop hchain
    set ι := algebraMap K E
    set κ := p (n + 2) - ι (R.M.sem yt) with hκ
    have h1 := hchain (n + 1) (by omega) le_rfl
    simp only [primChain] at h
    split at h
    · rename_i y e hlim
      obtain ⟨he, hy⟩ := limSolve_some R hlim
      cases hrec : primChain P η Λ n y with
      | none => simp [hrec] at h
      | some r =>
        cases r with
        | some _ => simp [hrec] at h
        | none =>
          refine ih hrec p hp ?_ fun i h1 h2 ↦ hchain i h1 (by omega)
          -- `p (n + 1) − y` has derivative `c η` with `c` constant, so `c = 0`
          set z := p (n + 1) - ι (R.M.sem y)
          set c := ((n + 2 : ℕ) : E) * (ι (R.M.sem e) - κ)
          have hιe : (ι (R.M.sem e))′ = 0 := by
            simp only [ι]; rw [deriv_algebraMap, he, map_zero]
          have hc : c′ = 0 := by
            simp only [c]
            rw [Derivation.leibniz, map_sub, hιe, htop, sub_zero, smul_zero, zero_add,
              Derivation.map_natCast, smul_zero]
          have hz : z′ = c * ι (R.M.sem η) := by
            have hιy : (ι (R.M.sem y))′ = ι (R.M.sem y)′ := by
              simp only [ι]; exact deriv_algebraMap _
            have hy' := congrArg ι hy
            simp only [R.M.sem_add, R.M.sem_neg, R.M.sem_mul, R.M.sem_natCast, map_add,
              map_neg, map_mul, map_natCast] at hy'
            simp only [z, c, κ, map_sub]
            push_cast at h1 hy' ⊢
            linear_combination h1 - hy' - hιy
          by_contra hne
          have hc0 : c ≠ 0 := by
            rintro hc0; exact hne (by rw [hz, hc0, zero_mul])
          refine hnd (z / c) (div_mem (sub_mem (hp _) (hK _)) ?_) ?_
          · exact F₁.algebraMap_mem (⟨c, hc⟩ : constants E)
          · rw [Derivation.leibniz_div, hz, hc, smul_zero, sub_zero, smul_eq_mul]
            field_simp
            rw [smul_eq_mul]; ring
    · rename_i hlim
      have hκ' : κ′ = 0 := htop
      obtain ⟨y₀, e, he, hy₀⟩ := hdesc (p (n + 1)) (hp _) (-κ) (by rw [map_neg, hκ', neg_zero])
        (R.M.sem (P.O.add (Λ.getD (n + 1) P.O.zero)
          (P.O.neg (P.O.mul (P.O.mul (P.O.natCast (n + 2)) η) yt))))
        (R.M.sem (P.O.mul (P.O.natCast (n + 2)) η)) (by
          simp only [R.M.sem_add, R.M.sem_neg, R.M.sem_mul, R.M.sem_natCast, map_add, map_neg,
            map_mul, map_natCast, κ]
          push_cast at h1 ⊢
          linear_combination h1)
      exact limSolve_none R hlim y₀ (-e) (by rw [map_neg, he, neg_zero]) (by rw [hy₀]; ring)
    · simp at h

end Lift

end VerifiedRisch
