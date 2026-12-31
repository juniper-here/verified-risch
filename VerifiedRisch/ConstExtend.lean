import VerifiedRisch.ConstTest

/-!
# A field of constants with one more number

`Rel.level`: from a level `L` and a number `x` with a search `R : Rel L x`, the level `L(x)`. Its
codes are polynomials over `L` and fractions of such, with a denominator that is not `0` at `x`; the zero test is
`Rel.isRoot`. It is not known, and not asked, whether `x` is transcendental over `L`.
Fractions are kept reduced, and modulo a polynomial with root `x` if one is known (`redMod`), only
for speed.

`Ext L x` is a level over `L` with a code for `x`. `Rel.adjoin` gives one, and stays in `L` when the
first steps of the search show that `x` is in `L`.
-/

open Polynomial

namespace VerifiedRisch.ExpLog

attribute [local instance] zeroDiff

variable {L : CLevel} {x : ℂ}

local notation "tp" => GPoly.toPoly L.M

namespace CLevel

@[simp] lemma ev_nil : L.ev x [] = 0 := by simp [ev]
@[simp] lemma ev_cons (a : L.α) (p : GPoly L.α) : L.ev x (a :: p) = L.sem a + x * L.ev x p := by
  simp [ev]
@[simp] lemma ev_add (p q : GPoly L.α) : L.ev x (GPoly.add L.O p q) = L.ev x p + L.ev x q := by
  simp [ev]
@[simp] lemma ev_mul (p q : GPoly L.α) : L.ev x (GPoly.mul L.O p q) = L.ev x p * L.ev x q := by
  simp [ev]
@[simp] lemma ev_neg (p : GPoly L.α) : L.ev x (GPoly.neg L.O p) = -L.ev x p := by simp [ev]
@[simp] lemma ev_smul (a : L.α) (p : GPoly L.α) :
    L.ev x (GPoly.smul L.O a p) = L.sem a * L.ev x p := by simp [ev]
@[simp] lemma ev_trim (p : GPoly L.α) : L.ev x (GPoly.trim L.O p) = L.ev x p := by simp [ev]
@[simp] lemma sem_zero : L.sem L.O.zero = 0 := L.model.zero
@[simp] lemma sem_one : L.sem L.O.one = 1 := L.model.one
@[simp] lemma sem_natCast (n : ℕ) : L.sem (L.O.natCast n) = n := L.model.natCast n
@[simp] lemma sem_add (a b : L.α) : L.sem (L.O.add a b) = L.sem a + L.sem b := L.model.add a b
@[simp] lemma sem_mul (a b : L.α) : L.sem (L.O.mul a b) = L.sem a * L.sem b := L.model.mul a b
@[simp] lemma sem_neg (a : L.α) : L.sem (L.O.neg a) = -L.sem a := L.model.neg a
@[simp] lemma sem_inv (a : L.α) : L.sem (L.O.inv a) = (L.sem a)⁻¹ := L.model.inv a
lemma isZero_iff (a : L.α) : L.O.isZero a = true ↔ L.sem a = 0 := L.model.isZero a
lemma exp_sem {g : L.α × L.α} (h : g ∈ L.gs) : Complex.exp (L.sem g.1) = L.sem g.2 := L.exp_gs g h
lemma sem_mem (a : L.α) : L.sem a ∈ AC (gens L.zs) := L.alg a
lemma tower_zs (L : CLevel) : ExpTower L.zs := L.tower

end CLevel

/-! ### Reduced fractions -/

/-- A polynomial, or a fraction. -/
abbrev PFrac (α : Type) := GPoly α × Option (GPoly α)

/-- The denominator. -/
def den {α : Type} (O : COps α) (q : PFrac α) : GPoly α := q.2.getD [O.one]

/-- Divide by the leading coefficient of the denominator. -/
def scale {α : Type} (O : COps α) (q : GFrac α) : PFrac α :=
  let d := GPoly.trim O q.2
  let c := O.inv (GPoly.lead O d)
  (GPoly.smul O c q.1, if d.length ≤ 1 then none else some (GPoly.smul O c d))

/-- Divide by the common factor. -/
def cancel {α : Type} (O : COps α) (q : GFrac α) : GFrac α :=
  let g := GPoly.trim O (GPoly.egcd O q.1 q.2).1
  if g.length ≤ 1 then q else ((GPoly.divMod O q.1 g).1, (GPoly.divMod O q.2 g).1)

/-- The reduced fraction. -/
def red {α : Type} (O : COps α) (q : GFrac α) : PFrac α :=
  let p := GPoly.trim O q.1
  let d := GPoly.trim O q.2
  if p.length = 0 then ([], none)
  else scale O (if d.length ≤ 1 then (p, d) else cancel O (p, d))

/-- `p / d` is the same fraction as `q` at `x`, with a denominator that is not `0`. -/
def SameAt (L : CLevel) (x : ℂ) (q : GFrac L.α) (p d : GPoly L.α) : Prop :=
  L.ev x d ≠ 0 ∧ L.ev x p / L.ev x d = L.ev x q.1 / L.ev x q.2

lemma scale_spec {q : GFrac L.α} (h : L.ev x q.2 ≠ 0) : SameAt L x q (scale L.O q).1 (den L.O (scale L.O q)) := by
  have hne : GPoly.trim L.O q.2 ≠ [] := fun h0 ↦ h (by rw [← CLevel.ev_trim, h0, CLevel.ev_nil])
  have hc : L.sem (GPoly.lead L.O (GPoly.trim L.O q.2)) ≠ 0 :=
    (GPoly.natDegree_toPoly_of_trim_ne_nil L.M hne).2.2
  have key : L.ev x (den L.O (scale L.O q)) =
      (L.sem (GPoly.lead L.O (GPoly.trim L.O q.2)))⁻¹ * L.ev x q.2 := by
    simp only [scale, den]
    split_ifs with hl
    · obtain ⟨a, ha⟩ : ∃ a, GPoly.trim L.O q.2 = [a] :=
        List.length_eq_one_iff.1 (le_antisymm hl (List.length_pos_of_ne_nil hne))
      rw [← CLevel.ev_trim q.2]
      rw [ha] at hc ⊢
      have hc' : L.sem a ≠ 0 := by simpa [GPoly.lead] using hc
      simp [GPoly.lead, hc']
    · simp
  refine ⟨by rw [key]; exact mul_ne_zero (inv_ne_zero hc) h, ?_⟩
  rw [key]
  simp only [scale, CLevel.ev_smul, CLevel.sem_inv]
  exact mul_div_mul_left _ _ (inv_ne_zero hc)

lemma cancel_spec {q : GFrac L.α} (h : L.ev x q.2 ≠ 0) : SameAt L x q (cancel L.O q).1 (cancel L.O q).2 := by
  simp only [cancel]
  split_ifs with hl
  · exact ⟨h, rfl⟩
  · set g := GPoly.trim L.O (GPoly.egcd L.O q.1 q.2).1 with hg
    have hg' : tp g = tp (GPoly.egcd L.O q.1 q.2).1 := GPoly.toPoly_trim L.M _
    obtain ⟨h1, h2⟩ := GPoly.egcd_dvd L.M q.1 q.2
    rw [← hg'] at h1 h2
    have h0 : tp g ≠ 0 := fun h0 ↦ h (by
      rw [h0] at h2; rw [CLevel.ev, zero_dvd_iff.1 h2, eval_zero])
    have e1 := congrArg (eval x) (GPoly.div_mul_of_dvd L.M q.1 g h0 h1)
    have e2 := congrArg (eval x) (GPoly.div_mul_of_dvd L.M q.2 g h0 h2)
    rw [eval_mul] at e1 e2
    change L.ev x q.1 = L.ev x _ * L.ev x g at e1
    change L.ev x q.2 = L.ev x _ * L.ev x g at e2
    rw [e2] at h
    exact ⟨left_ne_zero_of_mul h, by
      rw [e1, e2, mul_div_mul_right _ _ (right_ne_zero_of_mul h)]⟩

lemma red_spec {q : GFrac L.α} (h : L.ev x q.2 ≠ 0) : SameAt L x q (red L.O q).1 (den L.O (red L.O q)) := by
  simp only [red]
  split_ifs with h0 h1
  · have : L.ev x q.1 = 0 := by rw [← CLevel.ev_trim, List.length_eq_zero_iff.1 h0, CLevel.ev_nil]
    exact ⟨by simp [den], by simp [this]⟩
  · have := scale_spec (x := x) (q := (GPoly.trim L.O q.1, GPoly.trim L.O q.2)) (by simpa using h)
    simpa [SameAt] using this
  · have h2 := cancel_spec (x := x) (q := (GPoly.trim L.O q.1, GPoly.trim L.O q.2)) (by simpa using h)
    have h3 := scale_spec h2.1
    exact ⟨h3.1, by rw [h3.2, h2.2]; simp⟩

/-- The reduced fraction when a polynomial with root `x` may be known: numerator and denominator are
reduced modulo it, and the denominator is inverted if it is prime to it. -/
def redMod {α : Type} (O : COps α) (m : Option (GPoly α)) (q : GFrac α) : PFrac α :=
  match m with
  | none => red O q
  | some P =>
    let p := (GPoly.divMod O q.1 P).2
    let d := (GPoly.divMod O q.2 P).2
    if (GPoly.trim O d).length ≤ 1 then red O (p, d) else
    let e := GPoly.egcd O d P
    if (GPoly.trim O e.1).length ≤ 1 then scale O ((GPoly.divMod O (GPoly.mul O p e.2.1) P).2, e.1)
    else red O (p, d)

/-- The same for a polynomial. -/
def polyMod {α : Type} (O : COps α) (m : Option (GPoly α)) (p : GPoly α) : GPoly α :=
  match m with
  | none => GPoly.trim O p
  | some P => GPoly.trim O (if p.length < P.length then p else (GPoly.divMod O p P).2)

lemma ev_mod {P : GPoly L.α} (hP : L.ev x P = 0) (p : GPoly L.α) :
    L.ev x (GPoly.divMod L.O p P).2 = L.ev x p := by
  have h := congrArg (eval x) (GPoly.divMod_spec L.M p P)
  rw [eval_add, eval_mul] at h
  change L.ev x p = L.ev x _ * L.ev x P + L.ev x _ at h
  rw [h, hP, mul_zero, zero_add]

lemma ev_polyMod {m : Option (GPoly L.α)} (hm : ∀ P, m = some P → L.ev x P = 0) (p : GPoly L.α) :
    L.ev x (polyMod L.O m p) = L.ev x p := by
  cases m with
  | none => simp [polyMod]
  | some P =>
    simp only [polyMod, CLevel.ev_trim]
    split_ifs
    exacts [rfl, ev_mod (hm P rfl) p]

lemma redMod_spec {m : Option (GPoly L.α)} (hm : ∀ P, m = some P → L.ev x P = 0) {q : GFrac L.α}
    (h : L.ev x q.2 ≠ 0) : SameAt L x q (redMod L.O m q).1 (den L.O (redMod L.O m q)) := by
  cases m with
  | none => exact red_spec h
  | some P =>
    have hP := hm P rfl
    have h1 : L.ev x (GPoly.divMod L.O q.2 P).2 ≠ 0 := by rwa [ev_mod hP]
    have h2 := red_spec (x := x) (q := ((GPoly.divMod L.O q.1 P).2, (GPoly.divMod L.O q.2 P).2)) h1
    simp only [SameAt, ev_mod hP] at h2
    simp only [redMod]
    split_ifs
    · exact h2
    · set d := (GPoly.divMod L.O q.2 P).2
      have he := congrArg (eval x) (GPoly.egcd_spec L.M d P)
      rw [eval_add, eval_mul, eval_mul] at he
      change L.ev x _ * L.ev x d + L.ev x _ * L.ev x P = L.ev x _ at he
      rw [hP, mul_zero, add_zero, ev_mod hP] at he
      obtain ⟨t, ht⟩ := (GPoly.egcd_dvd L.M d P).1
      have h3 : L.ev x (GPoly.egcd L.O d P).1 ≠ 0 := fun h0 ↦ h1 (by
        rw [CLevel.ev, ht, eval_mul]; exact mul_eq_zero_of_left h0 _)
      have h4 := scale_spec (x := x)
        (q := ((GPoly.divMod L.O (GPoly.mul L.O (GPoly.divMod L.O q.1 P).2 (GPoly.egcd L.O d P).2.1) P).2,
          (GPoly.egcd L.O d P).1)) h3
      refine ⟨h4.1, h4.2.trans ?_⟩
      simp only [ev_mod hP, CLevel.ev_mul]
      rw [← he] at h3 ⊢
      rw [mul_comm (L.ev x q.1), mul_div_mul_left _ _ (left_ne_zero_of_mul h3)]
    · exact h2

/-! ### The level `L(x)` -/

/-- Codes for `L(x)`: polynomials, and fractions whose denominator is not `0` at `x`. -/
def Fr (L : CLevel) (x : CNum) : Type := {q : PFrac L.α // L.ev x.val (den L.O q) ≠ 0}

namespace Fr

variable {L : CLevel} {x : CNum} (m : Known L x)

/-- The value. -/
noncomputable def val (q : Fr L x) : ℂ := L.ev x.val q.1.1 / L.ev x.val (den L.O q.1)

/-- A reduced fraction. -/
def mk' (q : GFrac L.α) (h : L.ev x.val q.2 ≠ 0) : Fr L x :=
  ⟨redMod L.O m.1 q, (redMod_spec (fun P h ↦ (m.2 P h).2) h).1⟩

@[simp] lemma val_mk' (q : GFrac L.α) (h : L.ev x.val q.2 ≠ 0) :
    (mk' m q h).val = L.ev x.val q.1 / L.ev x.val q.2 :=
  (redMod_spec (fun P h ↦ (m.2 P h).2) h).2

/-- A polynomial in `x`. -/
def ofPoly (p : GPoly L.α) : Fr L x := ⟨(p, none), by simp [den]⟩

@[simp] lemma val_ofPoly (p : GPoly L.α) : (ofPoly p : Fr L x).val = L.ev x.val p := by
  simp [val, ofPoly, den]

/-- An element of `L`. -/
def up (a : L.α) : Fr L x := ofPoly [a]

@[simp] lemma val_up (a : L.α) : (up a : Fr L x).val = L.sem a := by simp [up]

/-- The number `x`. -/
def gen : Fr L x := ofPoly [L.O.zero, L.O.one]

@[simp] lemma val_gen : (gen : Fr L x).val = x.val := by simp [gen]

/-- The balls of the value. -/
def seq (q : Fr L x) : CSeq :=
  match q.1.2 with
  | none => L.horner x.f q.1.1
  | some d => ((L.horner x.f q.1.1).mul (L.horner x.f d).inv).round

lemma seq_to (q : Fr L x) : q.seq.To q.val := by
  obtain ⟨⟨p, d⟩, h⟩ := q
  cases d with
  | none => exact (CLevel.horner_to x.to_val p).cast (by simp [val, den])
  | some d =>
    exact ((CLevel.horner_to x.to_val _).mul ((CLevel.horner_to x.to_val _).inv h)).round.cast
      (div_eq_mul_inv _ _).symm

/-- The value, computed. -/
def num (q : Fr L x) : CNum := .of q.seq ⟨_, q.seq_to⟩

@[simp] lemma val_num (q : Fr L x) : q.num.val = q.val := CNum.val_of q.seq_to

/-- Sum. -/
def add (a b : Fr L x) : Fr L x :=
  match a.1.2, b.1.2 with
  | none, none => ofPoly (polyMod L.O m.1 (GPoly.add L.O a.1.1 b.1.1))
  | _, _ => mk' m (GPoly.add L.O (GPoly.mul L.O a.1.1 (den L.O b.1)) (GPoly.mul L.O b.1.1 (den L.O a.1)),
      GPoly.mul L.O (den L.O a.1) (den L.O b.1)) (by rw [CLevel.ev_mul]; exact mul_ne_zero a.2 b.2)

lemma val_add (a b : Fr L x) : (add m a b).val = a.val + b.val := by
  unfold add
  split
  · rename_i ha hb
    rw [val_ofPoly, ev_polyMod fun P h ↦ (m.2 P h).2]
    simp [val, den, ha, hb]
  · simp only [val_mk', CLevel.ev_add, CLevel.ev_mul]
    rw [val, val, div_add_div _ _ a.2 b.2, mul_comm (L.ev x.val (den L.O a.1)) (L.ev x.val b.1.1)]

/-- Product. -/
def mul (a b : Fr L x) : Fr L x :=
  match a.1.2, b.1.2 with
  | none, none => ofPoly (polyMod L.O m.1 (GPoly.mul L.O a.1.1 b.1.1))
  | _, _ => mk' m (GPoly.mul L.O a.1.1 b.1.1, GPoly.mul L.O (den L.O a.1) (den L.O b.1))
      (by rw [CLevel.ev_mul]; exact mul_ne_zero a.2 b.2)

lemma val_mul (a b : Fr L x) : (mul m a b).val = a.val * b.val := by
  unfold mul
  split
  · rename_i ha hb
    rw [val_ofPoly, ev_polyMod fun P h ↦ (m.2 P h).2]
    simp [val, den, ha, hb]
  · simp only [val_mk', CLevel.ev_mul]
    exact mul_div_mul_comm _ _ _ _

end Fr

namespace Rel

variable {L : CLevel} {x : CNum} (R : Rel L x) (m : Known L x)

/-- What the first two steps of the search find. -/
def quick : Known L x := ⟨(R.rel 0).or (R.rel 1), fun P h ↦ by
  rcases Option.or_eq_some_iff.1 h with h | ⟨-, h⟩
  exacts [R.root _ P h, R.root _ P h]⟩

/-- The operations of `L(x)`. -/
def ops : COps (Fr L x) where
  zero := .ofPoly []
  one := .ofPoly [L.O.one]
  add := .add m
  neg a := ⟨(GPoly.neg L.O a.1.1, a.1.2), a.2⟩
  mul := .mul m
  inv a := if h : R.isRoot m a.1.1 = true then .ofPoly [] else
    .mk' m (den L.O a.1, a.1.1) fun h0 ↦ h ((R.isRoot_iff m _).2 h0)
  deriv _ := .ofPoly []
  isZero a := R.isRoot m a.1.1
  natCast n := .ofPoly [L.O.natCast n]

lemma ops_isModel : IsModel (R.ops m) Fr.val where
  zero := by simp [ops]
  one := by simp [ops]
  add := Fr.val_add m
  neg a := by simp [ops, Fr.val, den, neg_div]
  mul := Fr.val_mul m
  inv a := by
    simp only [ops]
    split_ifs with h
    · rw [Fr.val_ofPoly, Fr.val, (R.isRoot_iff m _).1 h]; simp
    · rw [Fr.val_mk', Fr.val, inv_div]
  deriv a := by simp [ops]
  natCast n := by simp [ops]
  isZero a := by simp only [ops, R.isRoot_iff, Fr.val, div_eq_zero_iff, a.2, or_false]

lemma zs_up : ((L.gs.map fun g ↦ ((.up g.1, .up g.2) : Fr L x × Fr L x)).map
    fun g ↦ (Fr.num g.1).val) = L.zs := by
  rw [List.map_map, CLevel.zs]; exact List.map_congr_left fun g _ ↦ by simp

/-- **The level `L(x)`**, with a new pair `g = (z, exp z)` if `g` is given, and none if `x` is
algebraic over `L`. -/
def level (g : Option (Fr L x × Fr L x)) (hg : ∀ p ∈ g, Complex.exp p.1.val = p.2.val)
    (ht : ∀ p ∈ g, p.1.val ∈ AC (gens L.zs) ∨ Complex.exp p.1.val ∈ AC (gens L.zs))
    (hx : x.val ∈ AC (gens ((g.toList.map fun p ↦ p.1.val) ++ L.zs))) : CLevel where
  α := Fr L x
  O := R.ops m
  num := Fr.num
  gs := g.toList ++ L.gs.map fun g ↦ (.up g.1, .up g.2)
  model := by simpa using R.ops_isModel m
  exp_gs := by
    simp only [List.mem_append, Option.mem_toList, List.mem_map, Fr.val_num]
    rintro _ (h | ⟨g, h, rfl⟩)
    · exact hg _ h
    · simpa using CLevel.exp_sem h
  tower := by
    rw [List.map_append, zs_up]
    cases g with
    | none => exact L.tower_zs
    | some p => simpa using ⟨ht p rfl, L.tower_zs⟩
  alg q := by
    rw [List.map_append, zs_up, Fr.val_num]
    have hs (a : L.α) : L.sem a ∈ AC (gens ((g.toList.map fun p ↦ p.1.val) ++ L.zs)) :=
      AC_mono (fun y (hy : y ∈ gens L.zs) ↦ by
        obtain ⟨z, hz, hy⟩ := hy; exact ⟨z, List.mem_append_right _ hz, hy⟩) (L.sem_mem a)
    simp only [Fr.val_num] at hx hs ⊢
    exact div_mem (CLevel.ev_mem hs hx _) (CLevel.ev_mem hs hx _)

end Rel

/-! ### Adjoining a number -/

/-- A level over `L` with a code `c` for the number `x`. -/
structure Ext (L : CLevel) (x : ℂ) where
  lvl : CLevel
  up : L.α → lvl.α
  sem_up : ∀ a, lvl.sem (up a) = L.sem a
  c : lvl.α
  sem_c : lvl.sem c = x

namespace Rel

variable {L : CLevel} {x : CNum} (R : Rel L x)

/-- The root of a linear polynomial. -/
def linRoot {α : Type} (O : COps α) : Option (GPoly α) → Option α
  | some [a, b] => if O.isZero b then none else some (O.neg (O.mul a (O.inv b)))
  | _ => none

lemma sem_linRoot {m : Known L x} {a : L.α} (h : linRoot L.O m.1 = some a) : L.sem a = x.val := by
  obtain ⟨m, hm⟩ := m
  match m, hm, h with
  | some [a, b], hm, h =>
    have hx : L.sem a + x.val * L.sem b = 0 := by simpa using (hm _ rfl).2
    rw [linRoot] at h
    split_ifs at h with hb
    cases h
    have hb' : L.sem b ≠ 0 := fun h ↦ hb ((L.isZero_iff b).2 h)
    simp only [CLevel.sem_neg, CLevel.sem_mul, CLevel.sem_inv]
    field_simp
    linear_combination -hx

/-- A level over `L` with a code for `x`, as in `level`. If the first steps of the search show
that `x` is in `L`, it is `L` itself. -/
def adjoinG (g : Option (Fr L x × Fr L x)) (hg : ∀ p ∈ g, Complex.exp p.1.val = p.2.val)
    (ht : ∀ p ∈ g, p.1.val ∈ AC (gens L.zs) ∨ Complex.exp p.1.val ∈ AC (gens L.zs))
    (hx : x.val ∈ AC (gens ((g.toList.map fun p ↦ p.1.val) ++ L.zs))) : Ext L x.val :=
  let m := R.quick
  match h : linRoot L.O m.1 with
  | some a => ⟨L, id, fun _ ↦ rfl, a, sem_linRoot h⟩
  | none =>
    { lvl := R.level m g hg ht hx
      up := Fr.up
      sem_up := fun a ↦ (Fr.val_num _).trans (Fr.val_up a)
      c := Fr.gen
      sem_c := (Fr.val_num _).trans Fr.val_gen }

/-- **A level with a code for `x`**, with the new pair `g = (z, exp z)`. -/
def adjoin (g : Fr L x × Fr L x) (hg : Complex.exp g.1.val = g.2.val)
    (ht : g.1.val ∈ AC (gens L.zs) ∨ Complex.exp g.1.val ∈ AC (gens L.zs))
    (hx : x.val ∈ AC (gens (g.1.val :: L.zs))) : Ext L x.val :=
  R.adjoinG (some g) (fun p hp ↦ by cases Option.mem_some_iff.1 hp; exact hg)
    (fun p hp ↦ by cases Option.mem_some_iff.1 hp; exact ht) hx

/-- A search that has already succeeded. -/
def ofKnown (P : GPoly L.α) (hP : IsRel L x P) : Rel L x where
  rel _ := some P
  root _ _ h := by cases h; exact hP
  ex _ _ _ := ⟨0, rfl⟩
  tab := #[]
  tab_get _ h := absurd h (Nat.not_lt_zero _)

/-- **A level with a code for an algebraic number `x`**, given a squarefree `P` with root `x`.
No search is made, and Schanuel's conjecture is not used. -/
def adjoinAlg (P : GPoly L.α) (hP : IsRel L x P) : Ext L x.val :=
  (ofKnown P hP).adjoinG none (by simp) (by simp)
    (by simpa using CLevel.mem_of_root L.sem_mem P hP.1.ne_zero hP.2)

end Rel

end VerifiedRisch.ExpLog
