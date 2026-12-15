import RischTragerBronstein.Curves.CertBranch
import RischTragerBronstein.Computable.ResultantC

/-!
# Branches above a point by shifting and dividing

After `x = a + Tᴺ` with a suitable `N`, the `n` roots of a monic `G(T, Y)` are power series in
`T`. `brE rm d W` computes them modulo `Tᵈ` with no Newton polygon: the constant terms are the
roots `c` of `W(0, Y)`, with multiplicities `μ`, and the roots through `c` continue as the roots
of `W(T, c + T·Y) / T^μ` (`shiftB`, `dropB`). `rm` returns all roots with multiplicities when
`W(0, Y)` splits over `F` (`RMSpec`).

Errors: `error (some g)` when `g = W(0, Y)` does not split over `F` (adjoin a root), and
`error none` when `T^μ` does not divide (the ramification `N` is too small).

Semantics here: `toPoly_at0`, `toB_shiftB`, `toB_dropB`. Correctness: `PuiseuxShiftSpec`.
-/

open Polynomial

set_option linter.unusedSectionVars false

namespace Puis

open CPoly Sup Curves

variable {F : Type*} [Field F] [DecidableEq F]

/-- `W(0, Y)`. -/
def at0 (W : BPoly F) : CPoly F := W.map fun g ↦ g.getD 0 0

/-- `W(T, c + T·Y)`. -/
def shiftB (W : BPoly F) (c : F) : BPoly F :=
  W.foldr (fun g acc ↦ addB [g] (mulB [[c], [0, 1]] acc)) []

/-- `T^μ` divides every coefficient. -/
def divOK (W : BPoly F) (μ : ℕ) : Bool := W.all fun g ↦ (g.take μ).all (· = 0)

/-- Division by `T^μ` (exact when `divOK`). -/
def dropB (W : BPoly F) (μ : ℕ) : BPoly F := W.map (List.drop μ)

/-- A root finder with multiplicities. -/
abbrev RootsM (F : Type*) := CPoly F → Option (List (F × ℕ))

/-- `rm` is sound: an answer lists distinct roots whose multiplicities factor the polynomial. -/
def RMSpec (rm : RootsM F) : Prop :=
  ∀ P L, rm P = some L → (L.map Prod.fst).Nodup ∧
    ∃ lc : F, toPoly P = Polynomial.C lc * (L.map fun p ↦ (X - Polynomial.C p.1) ^ p.2).prod

/-- One root `c` of multiplicity `μ`: the branches through it, added to `acc`. -/
def brStep (r : BPoly F → Except (Option (CPoly F)) (List (CPoly F))) (W : BPoly F) (p : F × ℕ)
    (acc : Except (Option (CPoly F)) (List (CPoly F))) : Except (Option (CPoly F)) (List (CPoly F)) :=
  if divOK (shiftB W p.1) p.2 then
    match r (dropB (shiftB W p.1) p.2), acc with
    | .ok b, .ok a => .ok (b.map (p.1 :: ·) ++ a)
    | .error e, _ => .error e
    | .ok _, .error e => .error e
  else .error none

/-- **The branches modulo `Tᵈ`.** -/
def brE (rm : RootsM F) : ℕ → BPoly F → Except (Option (CPoly F)) (List (CPoly F))
  | 0, W => .ok (List.replicate (degT (at0 W)) [])
  | d + 1, W =>
    match rm (at0 W) with
    | none => .error (some (at0 W))
    | some L => L.foldr (brStep (brE rm d) W) (.ok [])

lemma brStep_ok {r : BPoly F → Except (Option (CPoly F)) (List (CPoly F))} {W : BPoly F}
    {p : F × ℕ} {acc : Except (Option (CPoly F)) (List (CPoly F))} {ys : List (CPoly F)}
    (h : brStep r W p acc = .ok ys) : divOK (shiftB W p.1) p.2 = true ∧ ∃ b a,
      r (dropB (shiftB W p.1) p.2) = .ok b ∧ acc = .ok a ∧ ys = b.map (p.1 :: ·) ++ a := by
  unfold brStep at h
  split_ifs at h with hd
  refine ⟨hd, ?_⟩
  cases hr : r (dropB (shiftB W p.1) p.2) with
  | error e => rw [hr] at h; cases h
  | ok b =>
    cases acc with
    | error e => rw [hr] at h; cases h
    | ok a => rw [hr] at h; exact ⟨b, a, rfl, rfl, by cases h; rfl⟩

lemma brStep_err {r : BPoly F → Except (Option (CPoly F)) (List (CPoly F))} {W : BPoly F}
    {p : F × ℕ} {acc : Except (Option (CPoly F)) (List (CPoly F))} {e : Option (CPoly F)}
    (h : brStep r W p acc = .error e) : divOK (shiftB W p.1) p.2 = false ∨
      r (dropB (shiftB W p.1) p.2) = .error e ∨ acc = .error e := by
  unfold brStep at h
  split_ifs at h with hd
  · cases hr : r (dropB (shiftB W p.1) p.2) with
    | error e' => rw [hr] at h; cases h; exact Or.inr (Or.inl rfl)
    | ok b =>
      cases acc with
      | error e' => rw [hr] at h; cases h; exact Or.inr (Or.inr rfl)
      | ok a => rw [hr] at h; cases h
  · exact Or.inl (by simpa using hd)

/-! ### Semantics -/

lemma toB_at0_coeff (W : BPoly F) (l : ℕ) : (at0 W).getD l 0 = (W.getD l []).getD 0 0 := by
  unfold at0
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  rcases h : W[l]? with _ | g <;> simp [h, List.getD_eq_getElem?_getD]

lemma toB_shiftB (W : BPoly F) (c : F) :
    toB (shiftB W c) = (toB W).comp (Polynomial.C (Polynomial.C c) + X * Polynomial.C X) := by
  induction W with
  | nil => simp [shiftB]
  | cons g W ih =>
    simp only [shiftB, List.foldr_cons] at ih ⊢
    rw [toB_addB, toB_mulB, ih]
    simp [toB_cons, toPoly_cons, add_comp, mul_comp]

lemma toPoly_zeros (l : CPoly F) (h : l.all (· = 0) = true) : toPoly l = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [toPoly_cons, h.1, ih h.2]; simp

lemma toPoly_take_drop (g : CPoly F) (μ : ℕ) (h : (g.take μ).all (· = 0) = true) :
    toPoly g = X ^ μ * toPoly (g.drop μ) := by
  have e := toPoly_append (g.take μ) (g.drop μ)
  rw [List.take_append_drop, toPoly_zeros _ h, zero_add] at e
  rw [e]
  by_cases hμ : μ ≤ g.length
  · rw [List.length_take, min_eq_left hμ]
  · rw [List.drop_eq_nil_of_le (by omega)]; simp

lemma toB_dropB (W : BPoly F) (μ : ℕ) (h : divOK W μ = true) :
    toB W = Polynomial.C (X ^ μ) * toB (dropB W μ) := by
  induction W with
  | nil => simp [dropB]
  | cons g W ih =>
    simp only [divOK, List.all_cons, Bool.and_eq_true] at h
    simp only [dropB, List.map_cons, toB_cons] at ih ⊢
    rw [ih h.2, toPoly_take_drop g μ h.1, map_mul]; ring

end Puis
