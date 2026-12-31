import VerifiedRisch.FlatRed
import VerifiedRisch.Recode

/-!
# Fractions in all atoms at once

A code of `C(a₁, …, a_r)`, where `C` is `ℚ` with roots, is one fraction of polynomials in the roots and the parameters (`Fl R N`), for any `r`. Before this, it was a
fraction of polynomials in `a_r` with fractions as coefficients, and so on, and one sum of such fractions could take many gcds on every level.

* `Fl.pack n d`: the code of `n / d`, sorted, with exponents of the roots below their degrees.
* `ops R N`: the field operations. Divisors that the gcd finds are divided out, and a division is checked, so nothing depends on the gcd.
* `Vals R N g`: the atoms have the values `g`, the relations of the roots hold for them, and no sorted polynomial except `0` has the value `0`.
* `Fl.model`: the operations are right for such values.
-/

open Polynomial Differential

namespace VerifiedRisch.Flat

open AntiderivCheck

/-- Fractions of sorted polynomials in the atoms before `N`; the first of them are roots with the relations `R`. An empty denominator stands for `0`. -/
def Fl (R : Rels) (N : ℕ) : Type := {q : Frac // Ok (Low R N) q.1 ∧ Ok (Low R N) q.2}

/-! ### Operations -/

/-- A product with low exponents of the roots. -/
def pm (R : Rels) (a b : Poly) : Poly := red R (PP.mul a b)

/-- `n / d` in lowest terms, or as it is if `low`. -/
def lowest (low : Bool) (n d : Poly) : Frac := if low then (n, d) else Frac.mk n d

/-- `a + b`, not sorted for relations yet. -/
def addF (R : Rels) (a b : Frac) : Frac :=
  if a.1 = [] ∨ a.2 = [] then b else if b.1 = [] ∨ b.2 = [] then a else
  if a.2 = b.2 then (if a.2 = PP.one then (PP.add a.1 b.1, PP.one) else Frac.mk (PP.add a.1 b.1) a.2)
  else if a.2 = PP.one then (PP.add (pm R a.1 b.2) b.1, b.2)
  else if b.2 = PP.one then (PP.add (pm R b.1 a.2) a.1, a.2)
  else
    let g := PP.gcd 30 a.2 b.2
    match PP.div? a.2 g, PP.div? b.2 g with
    | some a₂, some b₂ =>
      -- without a common factor of the denominators the sum is in lowest terms
      lowest (g = PP.one) (PP.add (pm R a.1 b₂) (pm R b.1 a₂)) (pm R a₂ b.2)
    | _, _ => Frac.mk (PP.add (pm R a.1 b.2) (pm R b.1 a.2)) (pm R a.2 b.2)

def mulF (R : Rels) (a b : Frac) : Frac :=
  if a.1 = [] ∨ b.1 = [] ∨ a.2 = [] ∨ b.2 = [] then ([], []) else
  if a.2 = PP.one ∧ b.2 = PP.one then (pm R a.1 b.1, PP.one) else
  let p := lowest (b.2 = PP.one) a.1 b.2
  let q := lowest (a.2 = PP.one) b.1 a.2
  lowest R.isEmpty (pm R p.1 q.1) (pm R p.2 q.2)

/-- `c₀ + c₁ (s − y)` for `p = c₀ + c₁ y` and `y² = s y + t`: the conjugate. -/
def conj (R : Rels) (j : ℕ) (q p : Poly) : Poly :=
  let c := PP.coeffs j p
  let c₁ := c.getD 1 []
  PP.add (PP.add (c.getD 0 []) (pm R c₁ ((PP.coeffs j q).getD 1 []))) (PP.neg (PP.mul c₁ (Poly.atom j)))

/-- `n / d` with the square roots taken out of `d`, the last one first. -/
def rat (R : Rels) (N : ℕ) : Rels → Frac → Frac
  | [], a => a
  | r :: R', a =>
    if r.1 = 2 ∧ a.2.any (fun t ↦ t.2.getD R'.length 0 ≠ 0) then
      let k := conj R R'.length r.2 a.2
      let d := fix R N (pm R a.2 k)
      if d = [] then a else rat R N R' (pm R a.1 k, d)
    else rat R N R' a

/-- The content of `p` with the sign of its first coefficient. -/
def unit (p : Poly) : ℚ := PP.content p * (if (p.head?.map (·.1)).getD 1 < 0 then -1 else 1)

lemma unit_ne_zero (p : Poly) : unit p ≠ 0 := mul_ne_zero (PP.content_pos p).ne' (by split_ifs <;> norm_num)

def invF (R : Rels) (N : ℕ) (a : Frac) : Frac :=
  if a.1 = [] ∨ a.2 = [] then ([], []) else
  if R = [] then (PP.smul (1 / unit a.1) a.2, PP.smul (1 / unit a.1) a.1)
  else let q := rat R N R (a.2, a.1); Frac.mk q.1 q.2

variable {R : Rels} {N : ℕ}

namespace Fl

/-- The code of `n / d`. -/
def pack (q : Frac) : Fl R N := ⟨(fix R N q.1, fix R N q.2), fix_ok R N q.1, fix_ok R N q.2⟩

/-- A polynomial. -/
def ofPoly (p : Poly) : Fl R N := pack (p, PP.one)

/-- With more atoms allowed. -/
def up (a : Fl R N) : Fl R (N + 1) := ⟨a.1, a.2.1.imp fun _ h ↦ ⟨h.1, h.2.1.trans (Nat.le_succ N), h.2.2⟩, a.2.2.imp fun _ h ↦ ⟨h.1, h.2.1.trans (Nat.le_succ N), h.2.2⟩⟩

end Fl

/-- **The field operations.** -/
def ops (R : Rels) (N : ℕ) : COps (Fl R N) where
  zero := ⟨([], []), .nil, .nil⟩
  one := .pack (PP.one, PP.one)
  add a b := .pack (addF R a.1 b.1)
  neg a := .pack (Frac.neg a.1)
  mul a b := .pack (mulF R a.1 b.1)
  inv a := .pack (invF R N a.1)
  deriv _ := ⟨([], []), .nil, .nil⟩
  isZero a := a.1.1.isEmpty || a.1.2.isEmpty
  natCast n := .pack (Frac.ofRat n)

/-! ### Values -/

variable {K : Type*} [Field K]

/-- The value of a fraction. -/
noncomputable def ev (g : ℕ → K) (q : Frac) : K := Poly.eval g q.1 / Poly.eval g q.2

/-- **Values of the atoms** for which the relations hold and no polynomial except `0` has the value `0`. -/
structure Vals (R : Rels) (N : ℕ) (g : ℕ → K) : Prop where
  rels : RelVal R g
  zero : ∀ j, N ≤ j → g j = 0
  ne : ∀ p, Ok (Low R N) p → p ≠ [] → Poly.eval g p ≠ 0

variable {g : ℕ → K}

lemma ev_nil_left {b : Poly} : ev g ([], b) = 0 := by simp [ev]
lemma ev_nil_right {a : Poly} : ev g (a, []) = 0 := by simp [ev]

lemma ev_one_right {a b : Poly} (h : b = PP.one) : ev g (a, b) = Poly.eval g a := by rw [ev, h, PP.eval_one, div_one]

variable [CharZero K]

lemma ev_mk (n d : Poly) (h : Poly.eval g d ≠ 0) : ev g (Frac.mk n d) = Poly.eval g n / Poly.eval g d ∧ Poly.eval g (Frac.mk n d).2 ≠ 0 :=
  ⟨(Frac.mk_spec h).2, (Frac.mk_spec h).1⟩

lemma ev_neg (a : Frac) : ev g (Frac.neg a) = -ev g a := by simp only [ev, Frac.neg, PP.eval_neg]; ring

lemma ev_lowest (low : Bool) (n d : Poly) (h : Poly.eval g d ≠ 0) :
    ev g (lowest low n d) = Poly.eval g n / Poly.eval g d ∧ Poly.eval g (lowest low n d).2 ≠ 0 := by
  unfold lowest
  split_ifs
  · exact ⟨rfl, h⟩
  · exact ev_mk n d h

section

variable (V : Vals R N g)
include V

lemma ev_pack (q : Frac) : ev g (Fl.pack (R := R) (N := N) q).1 = ev g q := by
  simp only [ev, Fl.pack, eval_fix V.rels V.zero]

lemma eval_pm (a b : Poly) : Poly.eval g (pm R a b) = Poly.eval g a * Poly.eval g b := by rw [pm, eval_red R _ V.rels, PP.eval_mul]

lemma ev_addF (a b : Fl R N) : ev g (addF R a.1 b.1) = ev g a.1 + ev g b.1 := by
  obtain ⟨⟨a1, a2⟩, ha1, ha2⟩ := a
  obtain ⟨⟨b1, b2⟩, hb1, hb2⟩ := b
  have hP := eval_pm V
  dsimp only at ha1 ha2 hb1 hb2
  unfold addF
  dsimp only
  split_ifs with h1 h2 h3 h4 h5 h6
  · have : ev g (a1, a2) = 0 := by rcases h1 with rfl | rfl; exacts [ev_nil_left, ev_nil_right]
    rw [this, zero_add]
  · have : ev g (b1, b2) = 0 := by rcases h2 with rfl | rfl; exacts [ev_nil_left, ev_nil_right]
    rw [this, add_zero]
  · subst h3
    rw [ev_one_right rfl, ev_one_right h4, ev_one_right h4, PP.eval_add]
  · subst h3
    rw [(ev_mk _ _ (V.ne a2 ha2 fun h ↦ h1 (.inr h))).1, PP.eval_add, add_div]; rfl
  all_goals
    have hA := V.ne a2 ha2 fun h ↦ h1 (.inr h)
    have hB := V.ne b2 hb2 fun h ↦ h2 (.inr h)
  · rw [ev_one_right h5, ev, ev, PP.eval_add, hP]; field_simp
  · rw [ev_one_right h6, ev, ev, PP.eval_add, hP]; field_simp; ring
  · split
    · next a' b' e1 e2 =>
      have e1 := PP.eval_div? e1 g
      have e2 := PP.eval_div? e2 g
      have hA' := hA
      rw [e1] at hA'
      have hg := right_ne_zero_of_mul hA'
      have ha' := left_ne_zero_of_mul hA'
      have hb' : Poly.eval g b' ≠ 0 := left_ne_zero_of_mul (e2 ▸ hB)
      rw [(ev_lowest _ _ _ (by rw [hP]; exact mul_ne_zero ha' hB)).1]
      simp only [ev, PP.eval_add, hP]
      rw [e1, e2]
      field_simp
    · rw [(ev_mk _ _ (by rw [hP]; exact mul_ne_zero hA hB)).1]
      simp only [ev, PP.eval_add, hP]
      field_simp

lemma ev_mulF (a b : Fl R N) : ev g (mulF R a.1 b.1) = ev g a.1 * ev g b.1 := by
  obtain ⟨⟨a1, a2⟩, ha1, ha2⟩ := a
  obtain ⟨⟨b1, b2⟩, hb1, hb2⟩ := b
  have hP := eval_pm V
  dsimp only at ha1 ha2 hb1 hb2
  unfold mulF
  dsimp only
  split_ifs with h1 h2
  · rcases h1 with rfl | rfl | rfl | rfl <;> simp [ev]
  · rw [ev_one_right rfl, ev_one_right h2.1, ev_one_right h2.2, hP]
  push Not at h1
  have hA := V.ne a2 ha2 h1.2.2.1
  have hB := V.ne b2 hb2 h1.2.2.2
  obtain ⟨h4, h6⟩ := ev_lowest (decide (b2 = PP.one)) a1 b2 hB
  obtain ⟨h7, h8⟩ := ev_lowest (decide (a2 = PP.one)) b1 a2 hA
  rw [(ev_lowest _ _ _ (by rw [hP]; exact mul_ne_zero h6 h8)).1, hP, hP, mul_div_mul_comm, ← ev, ← ev, h4, h7]
  simp only [ev]; field_simp

lemma ev_rat : ∀ (R' : Rels) (a : Frac), Poly.eval g a.2 ≠ 0 → ev g (rat R N R' a) = ev g a ∧ Poly.eval g (rat R N R' a).2 ≠ 0
  | [], a, h => ⟨rfl, h⟩
  | r :: R', a, h => by
    unfold rat
    dsimp only
    split_ifs with h1 h2
    · exact ⟨rfl, h⟩
    · have h3 := V.ne _ (fix_ok R N _) h2
      rw [eval_fix V.rels V.zero, eval_pm V] at h3
      have h4 := right_ne_zero_of_mul h3
      obtain ⟨h5, h6⟩ := ev_rat R' (pm R a.1 (conj R R'.length r.2 a.2), fix R N (pm R a.2 (conj R R'.length r.2 a.2)))
        (by rwa [eval_fix V.rels V.zero, eval_pm V])
      refine ⟨h5.trans ?_, h6⟩
      simp only [ev, eval_fix V.rels V.zero, eval_pm V]
      rw [mul_div_mul_right _ _ h4]
    · exact ev_rat R' a h

lemma ev_invF (a : Fl R N) : ev g (invF R N a.1) = (ev g a.1)⁻¹ := by
  obtain ⟨⟨a1, a2⟩, ha1, ha2⟩ := a
  dsimp only at ha1 ha2
  unfold invF
  dsimp only
  split_ifs with h1 h2
  · rcases h1 with rfl | rfl <;> simp [ev]
  all_goals
    push Not at h1
    have hA := V.ne a1 ha1 h1.1
  · have hc : ((1 / unit a1 : ℚ) : K) ≠ 0 := by exact_mod_cast one_div_ne_zero (unit_ne_zero a1)
    simp only [ev, PP.eval_smul]
    rw [mul_div_mul_left _ _ hc, inv_div]
  · obtain ⟨h3, h4⟩ := ev_rat V R (a2, a1) hA
    rw [(ev_mk _ _ h4).1, ← ev, h3, ev, ev, inv_div]

end

/-- **The operations are right.** -/
noncomputable def Fl.model [Differential K] (V : Vals R N g) (hK : ∀ a : K, a′ = 0) : CField (Fl R N) K (ops R N) where
  sem a := ev g a.1
  sem_zero := ev_nil_left
  sem_one := (ev_pack V _).trans (by simp [ev, PP.eval_one])
  sem_add a b := (ev_pack V _).trans (ev_addF V a b)
  sem_neg a := (ev_pack V _).trans (ev_neg _)
  sem_mul a b := (ev_pack V _).trans (ev_mulF V a b)
  sem_inv a := (ev_pack V _).trans (ev_invF V a)
  sem_deriv a := by rw [hK]; exact ev_nil_left
  sem_natCast n := (ev_pack V _).trans (by simp [ev, Frac.ofRat, PP.eval_one, PP.eval_ofRat])
  isZero_iff a := by
    show (a.1.1.isEmpty || a.1.2.isEmpty) = true ↔ ev g a.1 = 0
    rw [Bool.or_eq_true, List.isEmpty_iff, List.isEmpty_iff, ev, div_eq_zero_iff]
    exact or_congr ⟨fun h ↦ by rw [h]; rfl, fun h ↦ by_contra fun h' ↦ V.ne _ a.2.1 h' h⟩ ⟨fun h ↦ by rw [h]; rfl, fun h ↦ by_contra fun h' ↦ V.ne _ a.2.2 h' h⟩

end VerifiedRisch.Flat
