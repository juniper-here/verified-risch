import AntiderivCheck.Factor
import AntiderivCheck.RealForm.ReIm

/-!
# Polynomials in factors, powers of a factor and partial fractions

The rewriting steps for one fraction, each with the theorem that it keeps the value. Where a factor or a quotient comes from plays no part
in the proofs: a product is multiplied back by exact division, and a remainder is computed as a difference.
-/

namespace AntiderivCheck

set_option linter.unusedSectionVars false
variable [ParVal]

namespace RealForm.Short

open Expr

/-! ### Factors -/

/-- How often `q` divides `p`, and the rest. -/
def count (q : Poly) : ℕ → Poly → ℕ × Poly
  | 0, p => (0, p)
  | n + 1, p => if p.length < q.length then (0, p) else match PP.div? p q with
    | some p' => let (k, r) := count q n p'; (k + 1, r)
    | none => (0, p)

/-- `p = qᵏ r`. -/
theorem count_spec (q : Poly) (v : ℕ → ℝ) : ∀ (n : ℕ) (p : Poly),
    Poly.eval v p = Poly.eval v q ^ (count q n p).1 * Poly.eval v (count q n p).2
  | 0, p => by simp [count]
  | n + 1, p => by
    unfold count
    split_ifs
    · simp
    · split
      · next p' h => rw [PP.eval_div? h v, count_spec q v n p', pow_succ]; ring
      · simp

/-- Factors with their multiplicity: those in `hints`, then square-free ones; the constant is left out. A suggestion for `constant`. -/
def factorsOf (hints : List Poly) (p : Poly) : List (Poly × ℕ) :=
  let step (a : List (Poly × ℕ) × Poly) (q : Poly) : List (Poly × ℕ) × Poly :=
    if q.length < 2 then a else let (k, r) := count q 60 a.2; if k = 0 then a else ((q, k) :: a.1, r)
  let a := hints.foldl step ([], p)
  let a := ((factors a.2 Factor.gcdQ).map (·.1)).foldl step a
  if a.2.length < 2 then a.1 else (a.2, 1) :: a.1

/-- Irreducible factors over `ℚ`. A suggestion for `constant`. -/
def irreducible (fs : List (Poly × ℕ)) : List (Poly × ℕ) :=
  (fs.flatMap fun f => (Factor.irreducible f.1).map fun q => (q, f.2)).foldl (fun a f =>
    if a.any (·.1 = f.1) then a.map fun g => if g.1 = f.1 then (g.1, g.2 + f.2) else g else f :: a) []

/-- The product of the factors. -/
noncomputable def prodVal (v : ℕ → ℝ) (fs : List (Poly × ℕ)) : ℝ := (fs.map fun f => Poly.eval v f.1 ^ f.2).prod

/-- The constant `c` with `p = c ∏ fs`, by exact division; `none` if there is none. -/
def constant : List (Poly × ℕ) → Poly → Option ℚ
  | [], p => PP.rat? p
  | f :: fs, p => let r := count f.1 f.2 p; if r.1 = f.2 then constant fs r.2 else none

/-- **Factoring.** The product of the factors is the polynomial. -/
theorem constant_spec (v : ℕ → ℝ) : ∀ {fs : List (Poly × ℕ)} {p : Poly} {c : ℚ}, constant fs p = some c →
    Poly.eval v p = c * prodVal v fs
  | [], p, c, h => by simp [prodVal, eval_rat? h v]
  | f :: fs, p, c, h => by
    simp only [constant] at h
    split_ifs at h with h1
    rw [count_spec f.1 v f.2 p, h1, constant_spec v h]
    simp only [prodVal, List.map_cons, List.prod_cons]; ring

/-! ### Powers of a factor -/

/-- Quotient and remainder in atom `i`, for `q` with a rational leading coefficient there. -/
def divMod (i : ℕ) (p q : Poly) : Option (Poly × Poly) := do
  let c :: t := (PP.coeffs i q).reverse | none
  let c ← PP.rat? c
  if c = 0 then none
  let t := t.map (PP.smul (-1 / c))
  let rec go : ℕ → List Poly → List Poly → List Poly
    | n + 1, u, a :: r => go n (a :: u) (List.zipWithAll (fun x y => PP.add (x.getD []) (PP.mul a (y.getD []))) r t)
    | _, u, _ => u
  let a := PP.coeffs i p
  let u := PP.smul (1 / c) (PP.ofCoeffs i (go (a.length - t.length) [] a.reverse))
  pure (u, PP.sub p (PP.mul u q))

theorem divMod_spec {i : ℕ} {p q : Poly} {r : Poly × Poly} (h : divMod i p q = some r) (v : ℕ → ℝ) :
    Poly.eval v p = Poly.eval v r.1 * Poly.eval v q + Poly.eval v r.2 := by
  unfold divMod at h
  split at h
  · obtain ⟨c, _, h⟩ := Option.bind_eq_some_iff.1 h
    split_ifs at h
    · simp at h
    · simp only [Option.pure_def, Option.some.injEq] at h
      subst h
      rw [PP.eval_sub, PP.eval_mul]; ring
  · cases h

/-- `p = ∑ cₖ qᵏ` with the degree of `cₖ` below that of `q`: the non-zero `(cₖ, k)`. -/
def adic (i : ℕ) (q : Poly) : ℕ → ℕ → Poly → Option (List (Poly × ℕ))
  | 0, _, _ => none
  | n + 1, k, p => if p = [] then some [] else do
    let (u, r) ← divMod i p q
    let l ← adic i q n (k + 1) u
    pure (if r = [] then l else (r, k) :: l)

/-- `∑ cₖ yᵏ`. -/
noncomputable def powVal (v : ℕ → ℝ) (y : ℝ) (l : List (Poly × ℕ)) : ℝ := (l.map fun c => Poly.eval v c.1 * y ^ c.2).sum

/-- **Powers of a factor.** `∑ cₖ qᵏ` is the polynomial, here times `q ^ k`. -/
theorem adic_spec {i : ℕ} {q : Poly} (v : ℕ → ℝ) : ∀ {n k : ℕ} {p : Poly} {l : List (Poly × ℕ)}, adic i q n k p = some l →
    Poly.eval v p * Poly.eval v q ^ k = powVal v (Poly.eval v q) l
  | 0, _, _, _, h => by simp [adic] at h
  | n + 1, k, p, l, h => by
    unfold adic at h
    split_ifs at h with hp
    · cases h; simp [hp, powVal]
    · obtain ⟨⟨u, r⟩, h1, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨m, h2, h⟩ := Option.bind_eq_some_iff.1 h
      cases h
      have e : Poly.eval v p * Poly.eval v q ^ k = Poly.eval v r * Poly.eval v q ^ k + powVal v (Poly.eval v q) m := by
        rw [divMod_spec h1 v, ← adic_spec v h2, pow_succ]; ring
      rw [e]
      split_ifs with hr
      · simp [hr]
      · simp [powVal]

/-- `p` in powers of a factor in one atom, if that is not much longer. -/
def powersOf (q p : Poly) : List (Poly × ℕ) :=
  match PP.vars q with
  | [i] => if q.length < 2 ∨ 40 < PP.degree i p then [] else
    let l := (adic i q 50 0 p).getD []
    if l.length < 2 ∨ p.length + 3 < l.length then [] else l
  | _ => []

theorem powersOf_spec {q p : Poly} (h : powersOf q p ≠ []) (v : ℕ → ℝ) :
    Poly.eval v p = powVal v (Poly.eval v q) (powersOf q p) := by
  unfold powersOf at h ⊢
  split at h
  · next i _ =>
    split_ifs at h ⊢ with h1
    · exact absurd rfl h
    · cases ha : adic i q 50 0 p with
      | none => simp [ha] at h
      | some l =>
        simp only [ha, Option.getD_some] at h ⊢
        split_ifs at h ⊢
        · exact absurd rfl h
        · simpa using adic_spec v ha
  · exact absurd rfl h

/-! ### Partial fractions -/

/-- `n / d = a + ∑ c / qᵏ`, for `d` in one atom with the factors `fs`: `a` and the `(c, q, k)`. -/
def partialFractions (n d : Poly) (fs : List (Poly × ℕ)) : Option (Poly × List (Poly × Poly × ℕ)) := do
  let [i] := PP.vars d | none
  if 16 < PP.degree i d then none
  let up (p : Poly) : UP := UP.trim ((PP.coeffs i p).map fun c => match PP.rat? c with
    | some c => if c = 0 then [] else [(c, 1)]
    | none => [])
  let ofUp (p : UP) : Poly := PP.ofCoeffs i (p.map fun c => PP.ofRat ((c.head?.map (·.1)).getD 0))
  let l ← fs.mapM fun (q, e) => do
    let Q := PP.pow q e
    let r ← PP.div? d Q
    -- the inverse of the other factors modulo `Q`
    let (s, _, [g]) := UP.xgcd (up r) (up Q) | none
    let (_, m) ← divMod i (PP.mul n (ofUp (UP.smul (MQ.inv g) s))) Q
    pure (← adic i q 50 0 m, q, e)
  whole n d l
where
  /-- `n` without these numerators. -/
  rest (d : Poly) : List (List (Poly × ℕ) × Poly × ℕ) → Poly → Option Poly
    | [], a => some a
    | (m, q, e) :: l, a => match PP.div? d (PP.pow q e) with
      | some r => rest d l (m.foldl (fun a ck => PP.sub a (PP.mul (PP.mul ck.1 (PP.pow q ck.2)) r)) a)
      | none => none
  /-- The part without a denominator, if there is one for these numerators `∑ cₖ qᵏ` over `q ^ e`. -/
  whole (n d : Poly) (l : List (List (Poly × ℕ) × Poly × ℕ)) : Option (Poly × List (Poly × Poly × ℕ)) := do
    let a ← rest d l n
    if l.any fun t => t.1.any (t.2.2 < ·.2) then none else (if a = [] then some [] else PP.div? a d).map fun b =>
      (b, l.flatMap fun t => t.1.map fun ck => (ck.1, t.2.1, t.2.2 - ck.2))

theorem foldl_sub (v : ℕ → ℝ) (q r : Poly) : ∀ (l : List (Poly × ℕ)) (a : Poly),
    Poly.eval v (l.foldl (fun a ck => PP.sub a (PP.mul (PP.mul ck.1 (PP.pow q ck.2)) r)) a) =
      Poly.eval v a - powVal v (Poly.eval v q) l * Poly.eval v r
  | [], a => by simp [powVal]
  | c :: l, a => by
    rw [List.foldl_cons, foldl_sub v q r l, PP.eval_sub, PP.eval_mul, PP.eval_mul, PP.eval_pow]
    simp only [powVal, List.map_cons, List.sum_cons]; ring

/-- The value of the fractions `c / q ^ k`. -/
noncomputable def fracVal (v : ℕ → ℝ) (l : List (Poly × Poly × ℕ)) : ℝ :=
  (l.map fun t => Poly.eval v t.1 / Poly.eval v t.2.1 ^ t.2.2).sum

theorem whole_aux {d a : Poly} {v : ℕ → ℝ} (hd : Poly.eval v d ≠ 0) : ∀ {l : List (List (Poly × ℕ) × Poly × ℕ)} {n : Poly},
    partialFractions.rest d l n = some a → ¬(l.any fun t => t.1.any (t.2.2 < ·.2)) = true →
    Poly.eval v n / Poly.eval v d = Poly.eval v a / Poly.eval v d +
      fracVal v (l.flatMap fun t => t.1.map fun ck => (ck.1, t.2.1, t.2.2 - ck.2)) := by
  intro l n h1 h2
  induction l generalizing n with
  | nil => cases h1; simp [fracVal]
  | cons t l ih =>
    obtain ⟨m, q, e⟩ := t
    simp only [partialFractions.rest] at h1
    split at h1
    swap
    · cases h1
    next r h5 =>
    simp only [List.any_cons, Bool.or_eq_true, not_or, Bool.not_eq_true] at h2
    have h7 := ih h1 (by simpa using h2.2)
    rw [foldl_sub, sub_div] at h7
    have hr := PP.eval_div? h5 v
    rw [PP.eval_pow] at hr
    have hq : Poly.eval v r ≠ 0 ∧ Poly.eval v q ^ e ≠ 0 := by rw [hr] at hd; exact mul_ne_zero_iff.1 hd
    have key : powVal v (Poly.eval v q) m * Poly.eval v r / Poly.eval v d = fracVal v (m.map fun ck => (ck.1, q, e - ck.2)) := by
      rw [hr, mul_comm (Poly.eval v r), mul_div_mul_right _ _ hq.1]
      have h8 := h2.1
      clear h1 h2 h5 h7 ih
      induction m with
      | nil => simp [powVal, fracVal]
      | cons c m ih =>
        simp only [List.any_cons, Bool.or_eq_false_iff, decide_eq_false_iff_not, not_lt] at h8
        have := ih h8.2
        simp only [powVal, fracVal, List.map_cons, List.sum_cons] at this ⊢
        rw [add_div, this, ← Nat.sub_add_cancel h8.1, pow_add, Nat.add_sub_cancel, ← div_div, mul_div_assoc]
        have h9 : Poly.eval v q ^ c.2 ≠ 0 := by
          rw [← Nat.sub_add_cancel h8.1, pow_add] at hq; exact (mul_ne_zero_iff.1 hq.2).2
        field_simp
    rw [List.flatMap_cons]
    have : fracVal v ((m.map fun ck => (ck.1, q, e - ck.2)) ++ l.flatMap fun t => t.1.map fun ck => (ck.1, t.2.1, t.2.2 - ck.2)) =
      fracVal v (m.map fun ck => (ck.1, q, e - ck.2)) + fracVal v (l.flatMap fun t => t.1.map fun ck => (ck.1, t.2.1, t.2.2 - ck.2)) := by
      simp [fracVal]
    rw [this]
    linarith

/-- **Partial fractions.** The sum of the parts is the fraction. -/
theorem whole_spec {n d : Poly} {l : List (List (Poly × ℕ) × Poly × ℕ)} {r : Poly × List (Poly × Poly × ℕ)}
    (h : partialFractions.whole n d l = some r) {v : ℕ → ℝ} (hd : Poly.eval v d ≠ 0) :
    Poly.eval v n / Poly.eval v d = Poly.eval v r.1 + fracVal v r.2 := by
  obtain ⟨a, h1, h⟩ := Option.bind_eq_some_iff.1 h
  split_ifs at h with h2 h0
  all_goals obtain ⟨b, h3, h⟩ := Option.map_eq_some_iff.1 h
  all_goals subst h
  all_goals dsimp only
  · cases h3
    have hb : Poly.eval v [] = Poly.eval v a / Poly.eval v d := by simp [h0]
    rw [hb]; exact whole_aux hd h1 h2
  · have hb : Poly.eval v b = Poly.eval v a / Poly.eval v d := by rw [PP.eval_div? h3 v]; field_simp
    rw [hb]; exact whole_aux hd h1 h2

theorem rest_ne {d a : Poly} {v : ℕ → ℝ} (hd : Poly.eval v d ≠ 0) : ∀ {l : List (List (Poly × ℕ) × Poly × ℕ)} {n : Poly},
    partialFractions.rest d l n = some a → ∀ t ∈ l, Poly.eval v t.2.1 ^ t.2.2 ≠ 0
  | [], _, _ => by simp
  | (m, q, e) :: l, n, h => by
    simp only [partialFractions.rest] at h
    split at h
    swap
    · cases h
    next r h5 =>
    intro t ht
    rcases List.mem_cons.1 ht with rfl | ht
    · have := PP.eval_div? h5 v
      rw [PP.eval_pow] at this
      rw [this] at hd; exact right_ne_zero_of_mul hd
    · exact rest_ne hd h t ht

/-- The denominators of the parts are not zero either. -/
theorem whole_ne {n d : Poly} {l : List (List (Poly × ℕ) × Poly × ℕ)} {r : Poly × List (Poly × Poly × ℕ)}
    (h : partialFractions.whole n d l = some r) {v : ℕ → ℝ} (hd : Poly.eval v d ≠ 0) :
    ∀ t ∈ r.2, Poly.eval v t.2.1 ^ t.2.2 ≠ 0 := by
  obtain ⟨a, h1, h⟩ := Option.bind_eq_some_iff.1 h
  split_ifs at h with h2 h0
  all_goals
    obtain ⟨b, h3, h⟩ := Option.map_eq_some_iff.1 h
    subst h
    intro t ht
    obtain ⟨s, hs, ht⟩ := List.mem_flatMap.1 ht
    obtain ⟨c, _, rfl⟩ := List.mem_map.1 ht
    intro h0
    refine rest_ne hd h1 s hs ?_
    have h5 := eq_zero_of_pow_eq_zero h0
    have h6 : s.2.2 ≠ 0 := fun h => by simp [h] at h0
    simp [h5, h6]

theorem partialFractions_spec {n d : Poly} {fs : List (Poly × ℕ)} {r : Poly × List (Poly × Poly × ℕ)}
    (h : partialFractions n d fs = some r) {v : ℕ → ℝ} (hd : Poly.eval v d ≠ 0) :
    Poly.eval v n / Poly.eval v d = Poly.eval v r.1 + fracVal v r.2 ∧ ∀ t ∈ r.2, Poly.eval v t.2.1 ^ t.2.2 ≠ 0 := by
  unfold partialFractions at h
  split at h
  · split_ifs at h
    · simp at h
    · obtain ⟨l, _, h⟩ := Option.bind_eq_some_iff.1 h
      exact ⟨whole_spec h hd, whole_ne h hd⟩
  · cases h

end RealForm.Short

end AntiderivCheck
