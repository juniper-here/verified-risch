import VerifiedRisch.FlatTower
import VerifiedRisch.TowerBuild
import RischTragerBronstein.Transcendence.GermField

/-!
# Constants for the tower builder, read off at a point

The steps are functions near a point `x₀`, elements of the field `Mer x₀` of meromorphic germs. A constant such as `log(2x) − log x` is found by its value at
`x₀`: the expression is evaluated there (`Ex.at`), with the principal value of each step (`TStep.at`), and the value gets a code in a tower of constants
(`towerR`).

* `supply x₀ v` is a `ConstSupply` whose fields are such towers, enlarged one constant at a time. It is right given Schanuel's conjecture (`supply_ok`).
* `exists_germs₀`: germs at `x₀` that solve the equations of the steps, with the principal values. `towerAt` (`TowerRootSupply`) builds the tower of a
  list of steps with them.

A root has to be a radical, `c yⁿ + a`. Each logarithm and each root needs an argument that is not `0` at `x₀`, and no denominator may vanish at `x₀`.
-/

open Polynomial Differential Filter Topology

namespace VerifiedRisch

open CTower RTB.Germ

/-! ### Constant expressions, with numbers combined -/

namespace CExpr

def cadd : CExpr → CExpr → CExpr
  | .num a, .num b => .num (a + b)
  | .num a, b => if a = 0 then b else .add (.num a) b
  | a, .num b => if b = 0 then a else .add a (.num b)
  | a, b => .add a b

def cneg : CExpr → CExpr
  | .num a => .num (-a)
  | .neg a => a
  | a => .neg a

def cmul : CExpr → CExpr → CExpr
  | .num a, .num b => .num (QI.mul a b)
  | .num a, b => if a = 0 then .num 0 else if a = (1, 0) then b else .mul (.num a) b
  | a, .num b => if b = 0 then .num 0 else if b = (1, 0) then a else .mul a (.num b)
  | a, b => .mul a b

def cinv : CExpr → CExpr
  | .num a => .num (QI.inv a)
  | a => .inv a

/-- Seen to be real; seen to be positive. -/
def kind : CExpr → Bool × Bool
  | .num a => (a.2 = 0, a.2 = 0 ∧ 0 < a.1)
  | .add a b | .mul a b => (a.kind.1 && b.kind.1, a.kind.2 && b.kind.2)
  | .neg a => (a.kind.1, false)
  | .inv a => a.kind
  | .exp a => (a.kind.1, a.kind.1)
  | .log a => (a.kind.2, match a with | .num q => decide (q.2 = 0 ∧ 1 < q.1) | _ => false)

lemma kind_spec : ∀ a : CExpr, (a.kind.1 = true → ∃ r : ℝ, a.val = r) ∧ (a.kind.2 = true → ∃ r : ℝ, 0 < r ∧ a.val = r)
  | .num a => by
    have h : a.2 = 0 → (CExpr.num a).val = ((a.1 : ℝ) : ℂ) := fun h ↦ by
      rw [val, show a = (a.1, 0) from Prod.ext rfl h, QI.toC_rat]; push_cast; rfl
    simp only [kind, decide_eq_true_eq]
    exact ⟨fun h1 ↦ ⟨_, h h1⟩, fun h1 ↦ ⟨_, by exact_mod_cast h1.2, h h1.1⟩⟩
  | .add a b => by
    simp only [kind, Bool.and_eq_true, val]
    constructor
    · rintro ⟨ha, hb⟩
      obtain ⟨x, hx⟩ := (kind_spec a).1 ha
      obtain ⟨y, hy⟩ := (kind_spec b).1 hb
      exact ⟨x + y, by rw [hx, hy]; push_cast; rfl⟩
    · rintro ⟨ha, hb⟩
      obtain ⟨x, hx0, hx⟩ := (kind_spec a).2 ha
      obtain ⟨y, hy0, hy⟩ := (kind_spec b).2 hb
      exact ⟨x + y, add_pos hx0 hy0, by rw [hx, hy]; push_cast; rfl⟩
  | .mul a b => by
    simp only [kind, Bool.and_eq_true, val]
    constructor
    · rintro ⟨ha, hb⟩
      obtain ⟨x, hx⟩ := (kind_spec a).1 ha
      obtain ⟨y, hy⟩ := (kind_spec b).1 hb
      exact ⟨x * y, by rw [hx, hy]; push_cast; rfl⟩
    · rintro ⟨ha, hb⟩
      obtain ⟨x, hx0, hx⟩ := (kind_spec a).2 ha
      obtain ⟨y, hy0, hy⟩ := (kind_spec b).2 hb
      exact ⟨x * y, mul_pos hx0 hy0, by rw [hx, hy]; push_cast; rfl⟩
  | .neg a => ⟨fun ha ↦ by
      obtain ⟨x, hx⟩ := (kind_spec a).1 ha
      exact ⟨-x, by rw [val, hx]; push_cast; rfl⟩, fun h ↦ by cases h⟩
  | .inv a => ⟨fun ha ↦ by
      obtain ⟨x, hx⟩ := (kind_spec a).1 ha
      exact ⟨x⁻¹, by rw [val, hx]; push_cast; rfl⟩, fun ha ↦ by
      obtain ⟨x, hx0, hx⟩ := (kind_spec a).2 ha
      exact ⟨x⁻¹, inv_pos.2 hx0, by rw [val, hx]; push_cast; rfl⟩⟩
  | .exp a => by
    have h : a.kind.1 = true → ∃ r : ℝ, 0 < r ∧ (CExpr.exp a).val = r := fun ha ↦ by
      obtain ⟨x, hx⟩ := (kind_spec a).1 ha
      exact ⟨Real.exp x, Real.exp_pos x, by rw [val, hx, Complex.ofReal_exp]⟩
    exact ⟨fun ha ↦ (h ha).imp fun _ ↦ And.right, h⟩
  | .log a => ⟨fun ha ↦ by
      obtain ⟨x, hx0, hx⟩ := (kind_spec a).2 ha
      exact ⟨Real.log x, by rw [val, hx, Complex.ofReal_log hx0.le]⟩, fun h ↦ by
      cases a with
      | num q =>
        simp only [kind, decide_eq_true_eq] at h
        exact ⟨Real.log q.1, Real.log_pos (by exact_mod_cast h.2), by
          rw [val, val, show q = (q.1, 0) from Prod.ext rfl h.1, QI.toC_rat, Complex.ofReal_log (by exact_mod_cast (one_pos.trans h.2).le)]; push_cast; rfl⟩
      | _ => simp [kind] at h⟩

def clog : CExpr → CExpr
  | .num a => if a = (1, 0) then .num 0 else .log (.num a)
  | .exp a => if a.kind.1 then a else .log (.exp a)
  | a => .log a

/-- `a ^ e` for rational `a > 0` and `e > 0`, if it is rational. -/
def ratPow? (a e : QI) : Option ℚ :=
  let r : ℚ := (Nat.nthRoot e.1.den a.1.num.natAbs : ℚ) / Nat.nthRoot e.1.den a.1.den
  if a.2 = 0 ∧ e.2 = 0 ∧ 0 < e.1 ∧ 0 < r ∧ r ^ e.1.den = a.1 then some (r ^ e.1.num.natAbs) else none

lemma ratPow?_spec {a e : QI} {r : ℚ} (h : ratPow? a e = some r) : Complex.exp (Complex.log (QI.toC a) * QI.toC e) = r := by
  obtain ⟨a, a'⟩ := a
  obtain ⟨e, e'⟩ := e
  unfold ratPow? at h
  dsimp only at h
  generalize (Nat.nthRoot e.den a.num.natAbs : ℚ) / Nat.nthRoot e.den a.den = s at h
  split_ifs at h with h1
  obtain ⟨rfl, rfl, he, hs, rfl⟩ := h1
  cases h
  have hs' : (0 : ℝ) < s := by exact_mod_cast hs
  have h2 : ((s ^ e.den : ℚ) : ℂ) = ((s : ℝ) ^ e.den : ℝ) := by push_cast; rfl
  have h3 : ((e.den : ℕ) : ℂ) * (e : ℂ) = (e.num.natAbs : ℕ) := by
    have h4 : (e.den : ℚ) * e = (e.num.natAbs : ℕ) := by
      rw [Rat.den_mul_eq_num, ← Int.cast_natCast (n := e.num.natAbs), Int.natAbs_of_nonneg (Rat.num_nonneg.2 he.le)]
    exact_mod_cast h4
  rw [QI.toC_rat, QI.toC_rat, h2, ← Complex.ofReal_log (pow_pos hs' _).le, Real.log_pow, Complex.ofReal_mul, Complex.ofReal_natCast,
    mul_comm (e.den : ℂ), mul_assoc, h3, mul_comm, Complex.exp_nat_mul, ← Complex.ofReal_exp, Real.exp_log hs']
  push_cast; rfl

lemma toC_one' : QI.toC (1, 0) = 1 := by rw [QI.toC_rat, Rat.cast_one]

@[simp] lemma cadd_val (a b : CExpr) : (cadd a b).val = a.val + b.val := by
  unfold cadd; split <;> (try split_ifs) <;> simp_all [val]

@[simp] lemma cneg_val (a : CExpr) : (cneg a).val = -a.val := by unfold cneg; split <;> simp [val]

@[simp] lemma cmul_val (a b : CExpr) : (cmul a b).val = a.val * b.val := by
  unfold cmul; split <;> (try split_ifs) <;> simp_all [val, toC_one']

@[simp] lemma cinv_val (a : CExpr) : (cinv a).val = a.val⁻¹ := by unfold cinv; split <;> simp [val]

@[simp] lemma clog_val (a : CExpr) : (clog a).val = Complex.log a.val := by
  unfold clog
  split
  · split_ifs with h <;> simp [val, h, toC_one']
  · split_ifs with h
    · obtain ⟨r, hr⟩ := (kind_spec _).1 h
      rw [val, hr, ← Complex.ofReal_exp, ← Complex.ofReal_log (Real.exp_pos r).le, Real.log_exp]
    · rfl
  · rfl

/-- The rational number that is written there. -/
def rat? : CExpr → Option ℚ
  | .num q => if q.2 = 0 then some q.1 else none
  | _ => none

lemma rat?_val {e : CExpr} {q : ℚ} (h : rat? e = some q) : e.val = q := by
  unfold rat? at h
  split at h
  · split_ifs at h with h0
    cases h
    rw [val, ← QI.toC_rat, ← h0]
  · cases h

/-! ### Digits -/

end CExpr

namespace CSeq

/-- `f k`, looked up in a table for small `k`. -/
@[noinline] def lookLow (f : CSeq) (t : Array (Thunk (Option CBall))) (k : ℕ) : Option CBall := match t[k]? with
  | some a => a.get
  | none => f k

/-- The same sequence, if there is one, with its first values stored once they are computed. -/
def keep : Option CSeq → Option CSeq
  | some f => some (lookLow f (Array.ofFn fun k : Fin 100 ↦ Thunk.mk fun _ ↦ f k))
  | none => none

@[simp] lemma keep_eq (f : Option CSeq) : keep f = f := by
  cases f with
  | none => rfl
  | some f =>
    refine congrArg some (funext fun k ↦ ?_)
    unfold lookLow
    rw [Array.getElem?_ofFn]
    split_ifs <;> rfl

end CSeq

namespace CExpr

/-- The value by certified digits; `none` if a divisor or the argument of a logarithm is not seen to be other than `0`. -/
def digits : CExpr → Option CSeq
  | .num q => some (.const q)
  | .add a b => CSeq.keep do return ((← digits a).add (← digits b)).round
  | .neg a => do return (← digits a).neg
  | .mul a b => CSeq.keep do return ((← digits a).mul (← digits b)).round
  | .inv a => CSeq.keep do let f ← digits a; if f.sep 64 then some f.inv.round else none
  | .exp a => CSeq.keep do return (← digits a).exp
  | .log a => CSeq.keep <| match rat? a with
    | some q => some (Tower.logRatNum q)
    | none => do let f ← digits a; let q ← logQ f; return f.logNear q

lemma digits_to : ∀ {e : CExpr} {f : CSeq}, digits e = some f → f.To e.val
  | .num q, f, h => by cases h; exact CSeq.to_const q
  | .add a b, f, h => by
    obtain ⟨u, hu, v, hv, rfl⟩ : ∃ u, digits a = some u ∧ ∃ v, digits b = some v ∧ (u.add v).round = f := by
      simpa [digits, Option.bind_eq_some_iff] using h
    exact ((digits_to hu).add (digits_to hv)).round
  | .neg a, f, h => by
    obtain ⟨u, hu, rfl⟩ : ∃ u, digits a = some u ∧ u.neg = f := by simpa [digits, Option.bind_eq_some_iff] using h
    exact (digits_to hu).neg
  | .mul a b, f, h => by
    obtain ⟨u, hu, v, hv, rfl⟩ : ∃ u, digits a = some u ∧ ∃ v, digits b = some v ∧ (u.mul v).round = f := by
      simpa [digits, Option.bind_eq_some_iff] using h
    exact ((digits_to hu).mul (digits_to hv)).round
  | .inv a, f, h => by
    obtain ⟨u, hu, h0, rfl⟩ : ∃ u, digits a = some u ∧ u.sep 64 = true ∧ u.inv.round = f := by
      simpa [digits, Option.bind_eq_some_iff] using h
    exact ((digits_to hu).inv ((digits_to hu).ne_of_sep h0)).round
  | .exp a, f, h => by
    obtain ⟨u, hu, rfl⟩ : ∃ u, digits a = some u ∧ u.exp = f := by simpa [digits, Option.bind_eq_some_iff] using h
    exact (digits_to hu).exp
  | .log a, f, h => by
    rw [digits, CSeq.keep_eq] at h
    split at h
    · rename_i q hq
      cases h
      exact (Tower.logRatNum_to q).cast (by rw [val, rat?_val hq])
    obtain ⟨u, hu, q, hq, rfl⟩ : ∃ u, digits a = some u ∧ ∃ q, logQ u = some q ∧ u.logNear q = f := by
      simpa [digits, Option.bind_eq_some_iff] using h
    have h1 := logQ_spec (digits_to hu) hq
    exact (digits_to hu).logNear (Complex.exp_log h1.1) h1.2

/-- Seen not to be `0` by digits. -/
def seenNz (a : CExpr) : Bool := (digits a).any fun f ↦ [24, 64].any fun k ↦ f.sep k

lemma seenNz_spec {a : CExpr} (h : a.seenNz = true) : a.val ≠ 0 := by
  obtain ⟨f, hf, h⟩ := (Option.any_eq_true _ _).1 h
  obtain ⟨k, -, h⟩ := List.any_eq_true.1 h
  exact (digits_to hf).ne_of_sep h

/-- Seen to be positive, by its form and digits. -/
def seenPos (a : CExpr) : Bool :=
  a.kind.2 || a.kind.1 && (digits a).any fun f ↦ [24, 64].any fun k ↦ (f k).any fun b ↦ b.2 < b.1.1

lemma seenPos_spec {a : CExpr} (h : a.seenPos = true) : ∃ r : ℝ, 0 < r ∧ a.val = r := by
  rcases Bool.or_eq_true_iff.1 h with h | h
  · exact (kind_spec a).2 h
  · obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 h
    obtain ⟨r, hr⟩ := (kind_spec a).1 h1
    obtain ⟨f, hf, h⟩ := (Option.any_eq_true _ _).1 h2
    obtain ⟨k, -, h⟩ := List.any_eq_true.1 h
    obtain ⟨b, hb, h⟩ := (Option.any_eq_true _ _).1 h
    have h3 := (ExpLog.re_im_near ((digits_to hf).1 k b hb)).1
    rw [hr, Complex.ofReal_re, abs_le] at h3
    have h4 : (b.2 : ℝ) < b.1.1 := by exact_mod_cast of_decide_eq_true h
    exact ⟨r, by linarith, hr⟩

deriving instance DecidableEq for CExpr

/-- `x^k` times the product `l` of powers. -/
def insFactor (x : CExpr) (k : ℤ) : List (CExpr × ℤ) → List (CExpr × ℤ)
  | [] => [(x, k)]
  | p :: l => if p.1 = x then (x, p.2 + k) :: l else p :: insFactor x k l

/-- `a^k` times `± l`, with the factors of `a`; `true` for `−`. -/
def factorsOf : CExpr → ℤ → Bool × List (CExpr × ℤ) → Bool × List (CExpr × ℤ)
  | .mul a b, k, l => factorsOf a k (factorsOf b k l)
  | .inv a, k, l => factorsOf a (-k) l
  | .neg a, k, l => let r := factorsOf a k l; (r.1 != (k % 2 != 0), r.2)
  | .num q, k, l => if q.2 = 0 ∧ q.1 < 0 then (l.1 != (k % 2 != 0), insFactor (.num (-q.1, 0)) k l.2) else (l.1, insFactor (.num q) k l.2)
  | a, k, l => (l.1, insFactor a k l.2)

noncomputable def powVal (l : List (CExpr × ℤ)) : ℂ := (l.map fun p ↦ p.1.val ^ p.2).prod

noncomputable def sgnVal (s : Bool) : ℂ := if s then -1 else 1

lemma insFactor_mem {x : CExpr} {k : ℤ} : ∀ {l : List (CExpr × ℤ)}, (∃ p ∈ insFactor x k l, p.1 = x) ∧ ∀ q ∈ l, ∃ p ∈ insFactor x k l, p.1 = q.1
  | [] => ⟨⟨_, List.mem_cons_self, rfl⟩, by simp⟩
  | p :: l => by
    unfold insFactor
    split_ifs with h
    · refine ⟨⟨_, List.mem_cons_self, rfl⟩, fun q hq ↦ ?_⟩
      rcases List.mem_cons.1 hq with rfl | hq
      · exact ⟨_, List.mem_cons_self, h.symm⟩
      · exact ⟨q, List.mem_cons_of_mem _ hq, rfl⟩
    · obtain ⟨⟨r, hr, e⟩, h2⟩ := insFactor_mem (x := x) (k := k) (l := l)
      refine ⟨⟨r, List.mem_cons_of_mem _ hr, e⟩, fun q hq ↦ ?_⟩
      rcases List.mem_cons.1 hq with rfl | hq
      · exact ⟨_, List.mem_cons_self, rfl⟩
      · obtain ⟨r, hr, e⟩ := h2 q hq; exact ⟨r, List.mem_cons_of_mem _ hr, e⟩

lemma insFactor_val {x : CExpr} {k : ℤ} (hx : x.val ≠ 0) : ∀ l, powVal (insFactor x k l) = x.val ^ k * powVal l
  | [] => by simp [insFactor, powVal]
  | p :: l => by
    unfold insFactor
    split_ifs with h
    · simp only [powVal, List.map_cons, List.prod_cons, h, zpow_add₀ hx]; ring
    · have := insFactor_val (k := k) hx l
      simp only [powVal, List.map_cons, List.prod_cons] at this ⊢
      rw [this]; ring

lemma sgnVal_flip (s : Bool) (k : ℤ) : sgnVal (s != (k % 2 != 0)) = (-1) ^ k * sgnVal s := by
  rcases Int.emod_two_eq_zero_or_one k with h | h
  · rw [h, (Int.even_iff.2 h).neg_one_zpow]; cases s <;> simp [sgnVal]
  · rw [h, (Int.odd_iff.2 h).neg_one_zpow]; cases s <;> simp [sgnVal]

/-- The factors that are collected are `≠ 0` if the list has only such factors in the end. -/
lemma factorsOf_val : ∀ (a : CExpr) (k : ℤ) (l : Bool × List (CExpr × ℤ)), (∀ p ∈ (factorsOf a k l).2, p.1.val ≠ 0) →
    sgnVal (factorsOf a k l).1 * powVal (factorsOf a k l).2 = a.val ^ k * (sgnVal l.1 * powVal l.2) ∧ ∀ p ∈ l.2, p.1.val ≠ 0 := by
  have leaf : ∀ (a : CExpr) (k : ℤ) (l : List (CExpr × ℤ)), (∀ p ∈ insFactor a k l, p.1.val ≠ 0) →
      powVal (insFactor a k l) = a.val ^ k * powVal l ∧ ∀ p ∈ l, p.1.val ≠ 0 := by
    intro a k l h
    obtain ⟨⟨p, hp, e⟩, h2⟩ := insFactor_mem (x := a) (k := k) (l := l)
    exact ⟨insFactor_val (e ▸ h p hp) l, fun q hq ↦ by obtain ⟨r, hr, e⟩ := h2 q hq; exact e ▸ h r hr⟩
  intro a
  induction a with
  | mul a b iha ihb =>
    intro k l h
    obtain ⟨h1, h2⟩ := iha k _ h
    obtain ⟨h3, h4⟩ := ihb k l h2
    exact ⟨by rw [factorsOf, h1, h3, val, mul_zpow]; ring, h4⟩
  | inv a ih =>
    intro k l h
    obtain ⟨h1, h2⟩ := ih (-k) l h
    exact ⟨by rw [factorsOf, h1, val, inv_zpow, zpow_neg], h2⟩
  | neg a ih =>
    intro k l h
    obtain ⟨h1, h2⟩ := ih k l h
    refine ⟨?_, h2⟩
    simp only [factorsOf]
    rw [sgnVal_flip, mul_assoc, h1, val, ← neg_one_mul a.val, mul_zpow]; ring
  | num q =>
    intro k l h
    unfold factorsOf at h ⊢
    split_ifs at h ⊢ with h0
    · obtain ⟨h1, h2⟩ := leaf _ k _ h
      refine ⟨?_, h2⟩
      simp only
      rw [sgnVal_flip, h1, show (CExpr.num q).val = -1 * (CExpr.num (-q.1, 0)).val by
        rw [val, val, show q = (q.1, 0) from Prod.ext rfl h0.1, QI.toC_rat, QI.toC_rat]; push_cast; ring, mul_zpow]
      ring
    · obtain ⟨h1, h2⟩ := leaf _ k _ h
      exact ⟨by simp only; rw [h1]; ring, h2⟩
  | add | exp | log =>
    intro k l h
    obtain ⟨h1, h2⟩ := leaf _ k _ h
    exact ⟨by simp only [factorsOf]; rw [h1]; ring, h2⟩

/-- `exp (e log a)` for a rational `e`, with `a` split into positive factors and a sign if possible: `√(a b²)` is `√a b`. -/
def expLogMul (a : CExpr) (e : QI) : CExpr :=
  let raw := CExpr.exp (.mul (.log a) (.num e))
  if e.2 ≠ 0 then raw else
  if e.1.den = 1 ∧ a.seenNz then zpowOf a e.1.num else
  let (s, l) := factorsOf a 1 (false, [])
  if l.all (·.1.seenPos) then
    let p := (l.map fun p ↦ if ((p.2 : ℚ) * e.1).den = 1 then zpowOf p.1 ((p.2 : ℚ) * e.1).num else
      .exp (.mul (.log p.1) (.num ((p.2 : ℚ) * e.1, 0)))).foldr cmul (.num (1, 0))
    if s then cmul (.exp (.mul (.log (.num (-1, 0))) (.num e))) p else p
  else raw

lemma expLogMul_val (a : CExpr) (e : QI) : (expLogMul a e).val = Complex.exp (Complex.log a.val * e.toC) := by
  unfold expLogMul
  dsimp only
  split_ifs with h h0 h1 h2
  · rfl
  all_goals have h := not_not.1 h
  all_goals have he : e.toC = ((e.1 : ℝ) : ℂ) := by rw [show e = (e.1, 0) from Prod.ext rfl h, QI.toC_rat]; push_cast; rfl
  · rw [zpowOf_val, he]
    have h3 : ((e.1 : ℝ) : ℂ) = ((e.1.num : ℤ) : ℂ) := by exact_mod_cast congrArg (fun q : ℚ ↦ (q : ℂ)) ((Rat.den_eq_one_iff _).1 h0.1).symm
    rw [h3, mul_comm, Complex.exp_int_mul, Complex.exp_log (seenNz_spec h0.2)]
  all_goals try rfl
  all_goals
    have hl := fun p hp ↦ seenPos_spec (List.all_eq_true.1 h1 p hp)
    obtain ⟨h3, -⟩ := factorsOf_val a 1 (false, []) fun p hp ↦ by
      obtain ⟨r, hr, e⟩ := hl p hp; rw [e]; exact_mod_cast hr.ne'
    generalize factorsOf a 1 (false, []) = r at *
    have key : ∀ l : List (CExpr × ℤ), (∀ p ∈ l, ∃ r : ℝ, 0 < r ∧ p.1.val = r) → ∃ V : ℝ, 0 < V ∧ powVal l = V ∧
        ((l.map fun p ↦ if ((p.2 : ℚ) * e.1).den = 1 then zpowOf p.1 ((p.2 : ℚ) * e.1).num else
          .exp (.mul (.log p.1) (.num ((p.2 : ℚ) * e.1, 0)))).foldr cmul (.num (1, 0))).val = Complex.exp (Real.log V * (e.1 : ℝ)) := by
      intro l
      induction l with
      | nil => exact fun _ ↦ ⟨1, one_pos, by simp [powVal], by simp [val, toC_one']⟩
      | cons p l ih =>
        intro hl
        obtain ⟨V, hV, h4, h5⟩ := ih fun q hq ↦ hl q (List.mem_cons_of_mem _ hq)
        obtain ⟨x, hx, h6⟩ := hl p List.mem_cons_self
        refine ⟨x ^ p.2 * V, mul_pos (zpow_pos hx _) hV, ?_, ?_⟩
        · rw [powVal, List.map_cons, List.prod_cons, h6, show (l.map fun p ↦ p.1.val ^ p.2).prod = V from h4]; push_cast; rfl
        · rw [List.map_cons, List.foldr_cons, cmul_val, h5, Real.log_mul (zpow_pos hx _).ne' hV.ne', Real.log_zpow]
          have h7 : (if ((p.2 : ℚ) * e.1).den = 1 then zpowOf p.1 ((p.2 : ℚ) * e.1).num else
              .exp (.mul (.log p.1) (.num ((p.2 : ℚ) * e.1, 0)))).val = Complex.exp (Real.log x * (p.2 * (e.1 : ℝ))) := by
            split_ifs with hd
            · have h8 : ((p.2 : ℂ) * ((e.1 : ℝ) : ℂ)) = (((p.2 : ℚ) * e.1).num : ℤ) := by
                have := congrArg (fun q : ℚ ↦ (q : ℂ)) ((Rat.den_eq_one_iff _).1 hd)
                push_cast at this ⊢; exact this.symm
              rw [zpowOf_val, h8, mul_comm (Real.log x : ℂ), Complex.exp_int_mul, ← Complex.ofReal_exp, Real.exp_log hx, h6]
            · rw [val, val, val, val, h6, QI.toC_rat, ← Complex.ofReal_log hx.le]; push_cast; rfl
          rw [h7, ← Complex.exp_add]; congr 1; push_cast; ring
    obtain ⟨V, hV, h4, h5⟩ := key r.2 hl
    have ha : a.val = sgnVal r.1 * V := by rw [← h4, h3]; simp [sgnVal, powVal]
  · rw [cmul_val, h5, ha, h2, val, val, val, val, he, show (sgnVal true) = -1 from rfl, mul_comm (-1 : ℂ),
      Complex.log_ofReal_mul hV (by norm_num), ← Complex.exp_add, show (CExpr.num (-1, 0)).val = -1 by rw [val, QI.toC_rat]; push_cast; rfl]
    congr 1; ring
  · rw [h5, ha, he, show sgnVal r.1 = 1 by rw [Bool.not_eq_true] at h2; rw [h2]; rfl, one_mul, ← Complex.ofReal_log hV.le]

/-- `exp a`, with a sum in the exponent as a product and logarithms there with a rational factor behind them, as the tower of constants reads them. -/
def cexp : CExpr → CExpr
  | .num a => if a = 0 then .num (1, 0) else .exp (.num a)
  | .add a b => cmul (cexp a) (cexp b)
  | .log a => expLogMul a (1, 0)
  | .neg (.log a) => expLogMul a (-1, 0)
  | .mul (.num e) (.log a) => expLogMul a e
  | .mul (.log (.num a)) (.num e) => match ratPow? a e with
    | some r => .num (r, 0)
    | none => .exp (.mul (.log (.num a)) (.num e))
  | .mul (.log a) (.num e) => expLogMul a e
  | a => .exp a

@[simp] lemma cexp_val (a : CExpr) : (cexp a).val = Complex.exp a.val := by
  induction a using cexp.induct with
  | case1 => simp [cexp, val, toC_one']
  | case2 a h => simp [cexp, h, val]
  | case3 a b iha ihb => rw [cexp, cmul_val, iha, ihb, val, Complex.exp_add]
  | case4 a => rw [cexp, expLogMul_val]; simp [val, toC_one']
  | case5 a => rw [cexp, expLogMul_val]; simp [val, QI.toC_rat]
  | case6 e a => rw [cexp, expLogMul_val, val, val, val, mul_comm]
  | case7 a e r h => simp only [cexp, h]; rw [val, val, val, val, val, QI.toC_rat, ratPow?_spec h]
  | case8 a e h => simp only [cexp, h]; rfl
  | case9 a e h => rw [cexp, expLogMul_val] <;> first | assumption | rfl
  | case10 a h1 h2 h3 h4 h5 h6 h7 => rw [cexp] <;> first | assumption | rfl

/-- Shown not to be `0` by digits or by the zero test. -/
def nz : CExpr → Bool
  | .num a => a != 0
  | a => a.seenNz || zeroRoots a == some false

lemma nz_spec (hS : RTB.Schanuel.Statement) {a : CExpr} (h : a.nz = true) : a.val ≠ 0 := by
  unfold nz at h
  split at h
  · rename_i q
    rw [val, ← QI.toC_zero]
    exact fun h0 ↦ by simp [QI.toC_injective h0] at h
  · rcases Bool.or_eq_true_iff.1 h with h | h
    · exact seenNz_spec h
    · exact zeroRoots_ne_zero hS (by simpa using h)

end CExpr

/-! ### Values at a point -/

/-- The value at `x₀`, for the values `v` of the steps there. -/
def Ex.at (x₀ : CExpr) (v : ℕ → CExpr) : Ex CExpr → CExpr
  | .x => x₀
  | .rat q => .num (q, 0)
  | .const c => c
  | .step i => v i
  | .add a b => .cadd (a.at x₀ v) (b.at x₀ v)
  | .mul a b => .cmul (a.at x₀ v) (b.at x₀ v)
  | .neg a => .cneg (a.at x₀ v)
  | .inv a => .cinv (a.at x₀ v)

/-- The named constants. -/
def Ex.consts {κ : Type} : Ex κ → List κ
  | .const c => [c]
  | .add a b | .mul a b => a.consts ++ b.consts
  | .neg a | .inv a => a.consts
  | _ => []

/-- No denominator vanishes at `x₀`. -/
def Ex.reg (x₀ : CExpr) (v : ℕ → CExpr) : Ex CExpr → Bool
  | .add a b | .mul a b => a.reg x₀ v && b.reg x₀ v
  | .neg a => a.reg x₀ v
  | .inv a => a.reg x₀ v && (a.at x₀ v).nz
  | _ => true

/-- The germ `a` is analytic, with the value `z`. -/
def At {z₀ : ℂ} (a : Mer z₀) (z : ℂ) : Prop := ∃ (f : ℂ → ℂ) (hf : AnalyticAt ℂ f z₀), a = Mer.mk f hf.meromorphicAt ∧ f z₀ = z

section At

variable {z₀ : ℂ} {a b : Mer z₀} {y z : ℂ}

lemma At.cst (c : ℂ) : At (Mer.cst c : Mer z₀) c := ⟨fun _ ↦ c, analyticAt_const, rfl, rfl⟩

lemma At.add (ha : At a y) (hb : At b z) : At (a + b) (y + z) := by
  obtain ⟨f, hf, rfl, rfl⟩ := ha
  obtain ⟨g, hg, rfl, rfl⟩ := hb
  exact ⟨f + g, hf.add hg, Mer.mk_add _ _ _ _, rfl⟩

lemma At.mul (ha : At a y) (hb : At b z) : At (a * b) (y * z) := by
  obtain ⟨f, hf, rfl, rfl⟩ := ha
  obtain ⟨g, hg, rfl, rfl⟩ := hb
  exact ⟨f * g, hf.mul hg, Mer.mk_mul _ _ _ _, rfl⟩

lemma At.neg (ha : At a y) : At (-a) (-y) := by
  obtain ⟨f, hf, rfl, rfl⟩ := ha
  exact ⟨-f, hf.neg, Mer.mk_neg _ _, rfl⟩

lemma At.inv (ha : At a y) (hy : y ≠ 0) : At a⁻¹ y⁻¹ := by
  obtain ⟨f, hf, rfl, rfl⟩ := ha
  exact ⟨f⁻¹, hf.inv hy, Mer.mk_inv _ _, rfl⟩

lemma At.ne_zero (ha : At a y) (hy : y ≠ 0) : a ≠ 0 := by
  obtain ⟨f, hf, rfl, rfl⟩ := ha
  exact Mer.mk_ne_zero_of_continuousAt f _ hf.continuousAt hy

/-- **A constant germ is its value.** -/
lemma At.const (ha : At a y) (h : a′ = 0) : a = Mer.cst y := by
  obtain ⟨c, rfl⟩ := Mer.const_of_deriv_eq_zero a h
  obtain ⟨f, hf, h1, rfl⟩ := ha
  rw [Mer.algebraMap_eq, Mer.mk_eq_mk] at h1
  have h2 := (hf.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' h1.symm
  rw [tendsto_nhds_unique h2 tendsto_const_nhds]
  rfl

/-- The germ of the identity. -/
noncomputable def germX (z₀ : ℂ) : Mer z₀ := Mer.mk id analyticAt_id.meromorphicAt

lemma germX_at : At (germX z₀) z₀ := ⟨id, analyticAt_id, rfl, rfl⟩

lemma germX_deriv : (germX z₀)′ = 1 := by
  rw [germX, Mer.deriv_mk, Mer.mk_one, Mer.mk_eq_mk]
  exact .of_forall fun z ↦ by simp

/-- A germ with a derivative that is known near `z₀`. -/
lemma mk_deriv {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f z₀) (hg : MeromorphicAt g z₀) (h : ∀ᶠ z in 𝓝 z₀, HasDerivAt f (g z) z) :
    (Mer.mk f hf.meromorphicAt)′ = Mer.mk g hg := by
  rw [Mer.deriv_mk, Mer.mk_eq_mk]
  exact (h.filter_mono nhdsWithin_le_nhds).mono fun z hz ↦ hz.deriv

/-- A logarithm near `z₀` with the principal value there. -/
lemma exists_logFun {f : ℂ → ℂ} (hf : AnalyticAt ℂ f z₀) (h0 : f z₀ ≠ 0) : ∃ g : ℂ → ℂ, AnalyticAt ℂ g z₀ ∧ g z₀ = Complex.log (f z₀) ∧
    (∀ᶠ z in 𝓝 z₀, HasDerivAt g (deriv f z / f z) z) ∧ ∀ᶠ z in 𝓝 z₀, Complex.exp (g z) = f z := by
  have h1 : AnalyticAt ℂ (fun z ↦ f z / f z₀) z₀ := hf.div analyticAt_const h0
  have h2 : f z₀ / f z₀ ∈ Complex.slitPlane := by rw [div_self h0]; exact Complex.one_mem_slitPlane
  have h3 : ∀ᶠ z in 𝓝 z₀, f z / f z₀ ∈ Complex.slitPlane := h1.continuousAt.eventually_mem (Complex.isOpen_slitPlane.mem_nhds h2)
  refine ⟨fun z ↦ Complex.log (f z / f z₀) + Complex.log (f z₀), (h1.clog h2).add analyticAt_const, by simp [div_self h0], ?_, ?_⟩
  · filter_upwards [h3, hf.eventually_analyticAt, hf.continuousAt.eventually_ne h0] with z hz hz' hz0
    have := ((hz'.differentiableAt.hasDerivAt.div_const (f z₀)).clog hz).add_const (Complex.log (f z₀))
    rwa [div_div_div_cancel_right₀ h0] at this
  · filter_upwards [hf.continuousAt.eventually_ne h0] with z hz0
    rw [Complex.exp_add, Complex.exp_log (div_ne_zero hz0 h0), Complex.exp_log h0, div_mul_cancel₀ _ h0]

lemma At.exists_log (ha : At a y) (hy : y ≠ 0) : ∃ l : Mer z₀, l′ = Differential.logDeriv a ∧ At l (Complex.log y) := by
  obtain ⟨f, hf, rfl, rfl⟩ := ha
  obtain ⟨g, hg, h1, h2, -⟩ := exists_logFun hf hy
  refine ⟨_, ?_, g, hg, rfl, h1⟩
  rw [mk_deriv hg (hf.deriv.meromorphicAt.div hf.meromorphicAt) h2, Differential.logDeriv, Mer.deriv_mk]
  refine Eq.trans ?_ (div_eq_mul_inv _ _).symm
  rw [Mer.mk_inv, Mer.mk_mul, Mer.mk_eq_mk]
  exact .of_forall fun z ↦ div_eq_mul_inv _ _

lemma At.exists_exp (ha : At a y) : ∃ e : Mer z₀, e ≠ 0 ∧ e′ = a′ * e ∧ At e (Complex.exp y) := by
  obtain ⟨f, hf, rfl, rfl⟩ := ha
  have hg : AnalyticAt ℂ (fun z ↦ Complex.exp (f z)) z₀ := hf.cexp
  have h : At (Mer.mk _ hg.meromorphicAt) (Complex.exp (f z₀)) := ⟨_, hg, rfl, rfl⟩
  refine ⟨_, h.ne_zero (Complex.exp_ne_zero _), ?_, h⟩
  rw [mk_deriv hg (hf.deriv.meromorphicAt.mul hg.meromorphicAt), Mer.deriv_mk, Mer.mk_mul]
  filter_upwards [hf.eventually_analyticAt] with z hz
  have := hz.differentiableAt.hasDerivAt.cexp
  rwa [mul_comm] at this

lemma At.exists_root (ha : At a y) (hy : y ≠ 0) {n : ℕ} (hn : 0 < n) : ∃ r : Mer z₀, r ^ n = a ∧ At r (Complex.exp (Complex.log y * (1 / n : ℂ))) := by
  obtain ⟨f, hf, rfl, rfl⟩ := ha
  obtain ⟨g, hg, h1, -, h3⟩ := exists_logFun hf hy
  have hr : AnalyticAt ℂ (fun z ↦ Complex.exp (g z * (1 / n : ℂ))) z₀ := (hg.mul analyticAt_const).cexp
  refine ⟨Mer.mk _ hr.meromorphicAt, ?_, _, hr, rfl, by rw [h1]⟩
  rw [Mer.mk_pow, Mer.mk_eq_mk]
  refine (h3.filter_mono nhdsWithin_le_nhds).mono fun z hz ↦ ?_
  rw [← hz, Pi.pow_apply, ← Complex.exp_nat_mul]
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  congr 1
  field_simp

end At

section Val

variable {x₀ : CExpr} {v : ℕ → CExpr} {s : ℕ → Mer x₀.val}

/-- The value of a named constant. -/
noncomputable abbrev cstOf (z₀ : ℂ) (k : CExpr) : Mer z₀ := Mer.cst k.val

lemma cstOf_deriv {z₀ : ℂ} (k : CExpr) : (cstOf z₀ k)′ = 0 := Mer.deriv_algebraMap _

/-- **The value of an expression at `x₀`.** -/
lemma Ex.at_val (hS : RTB.Schanuel.Statement) (hs : ∀ i, At (s i) (v i).val) : ∀ {e : Ex CExpr}, e.reg x₀ v = true →
    At (e.val (cstOf x₀.val) (germX x₀.val) s) (e.at x₀ v).val
  | .x, _ => germX_at
  | .rat q, _ => by
    rw [Ex.val, Ex.at, CExpr.val, QI.toC_rat, ← map_ratCast (Mer.cst (z₀ := x₀.val))]
    exact .cst _
  | .const c, _ => .cst _
  | .step i, _ => hs i
  | .add a b, h => by
    have h := Bool.and_eq_true_iff.1 h
    rw [Ex.at, CExpr.cadd_val]
    exact (at_val hS hs h.1).add (at_val hS hs h.2)
  | .mul a b, h => by
    have h := Bool.and_eq_true_iff.1 h
    rw [Ex.at, CExpr.cmul_val]
    exact (at_val hS hs h.1).mul (at_val hS hs h.2)
  | .neg a, h => by
    rw [Ex.at, CExpr.cneg_val, Ex.val]
    exact (at_val hS hs (e := a) h).neg
  | .inv a, h => by
    have h := Bool.and_eq_true_iff.1 h
    rw [Ex.at, CExpr.cinv_val]
    exact (at_val hS hs h.1).inv (CExpr.nz_spec hS h.2)

end Val

/-! ### The supply -/

section Code

variable {β : Type}

/-- A monomial as an expression, for expressions `p j` of the atoms. -/
def monoAt (p : ℕ → CExpr) : ℕ → AntiderivCheck.Mono → CExpr
  | _, [] => .num (1, 0)
  | j, e :: m => .cmul (.zpowOf (p j) e) (monoAt p (j + 1) m)

lemma monoAt_val (p : ℕ → CExpr) : ∀ (m : AntiderivCheck.Mono) (j : ℕ), (monoAt p j m).val = m.eval fun i ↦ (p (j + i)).val
  | [], _ => by rw [monoAt, CExpr.val, QI.toC_rat, AntiderivCheck.Mono.eval]; exact Rat.cast_one
  | e :: m, j => by
    rw [monoAt, CExpr.cmul_val, CExpr.zpowOf_val, monoAt_val p m, AntiderivCheck.Mono.eval, zpow_natCast]
    exact congrArg (_ * AntiderivCheck.Mono.eval · m) (funext fun i ↦ by rw [add_assoc, add_comm 1 i])

/-- A polynomial as an expression. -/
def polyAt (p : ℕ → CExpr) (q : AntiderivCheck.Poly) : CExpr := q.foldr (fun t s ↦ .cadd (.cmul (.num (t.1, 0)) (monoAt p 0 t.2)) s) (.num (0, 0))

lemma polyAt_val (p : ℕ → CExpr) : ∀ q : AntiderivCheck.Poly, (polyAt p q).val = q.eval fun i ↦ (p i).val
  | [] => by rw [polyAt, List.foldr_nil, CExpr.val, QI.toC_rat, AntiderivCheck.Poly.eval_nil]; exact Rat.cast_zero
  | t :: q => by
    have ih := polyAt_val p q
    rw [polyAt] at ih ⊢
    rw [List.foldr_cons, CExpr.cadd_val, ih, CExpr.cmul_val, monoAt_val, CExpr.val, QI.toC_rat, AntiderivCheck.Poly.eval_cons]
    simp only [zero_add]

/-- The atoms as expressions: the roots `ys` of `C`, then the parameters of the tower. -/
def atomEx (T : CTower.Tower β) (b : β → CExpr) (ys : List CExpr) (j : ℕ) : CExpr :=
  if j < ys.length then ys.getD j (.num (0, 0)) else if j < ys.length + T.r then T.par b (j - ys.length) else .num (0, 0)

/-- The code of a constant: field operations are done with the fractions, and an atom is found by its expression. The rest is left to `Tower.code`. -/
def codeAt (T : CTower.Tower β) (D : Flat.Base β) (p : ℕ → CExpr) : CExpr → Option (Flat.Fl D.R (D.R.length + T.r))
  | .add a b => do return (Flat.ops _ _).add (← codeAt T D p a) (← codeAt T D p b)
  | .mul a b => do return (Flat.ops _ _).mul (← codeAt T D p a) (← codeAt T D p b)
  | .neg a => do return (Flat.ops _ _).neg (← codeAt T D p a)
  | .inv a => do return (Flat.ops _ _).inv (← codeAt T D p a)
  | e => match (List.range (D.R.length + T.r)).find? fun j ↦ p j = e with
    | some j => some (.ofPoly (AntiderivCheck.Poly.atom j))
    | none => (T.code e).map (flatOf D T.r)

/-- The field of a tower as code, for expressions `b` of the elements of `C`, with the roots `D` of `C` and their expressions `ys`. A constant expression is evaluated
at `x₀`. -/
def towerCode (T : CTower.Tower β) (fac : GPoly β → List (GPoly β)) (b : β → CExpr) (D : Flat.Base β) (ys : List CExpr) (x₀ : CExpr) (v : ℕ → CExpr) :
    ConstCode CExpr where
  α := Flat.Lz D.R (D.R.length + T.r)
  P := (flatOps D T.P T.r).recode (Flat.Lz.lzOps _ _) Flat.Lz.get .of
  fac p := (flatFac D T.P fac T.r (p.map Flat.Lz.get)).map (·.map .of)
  toEx c := .const (.cmul (polyAt (atomEx T b ys) c.get.1.1) (.cinv (polyAt (atomEx T b ys) c.get.1.2)))
  ofEx e := if e.reg x₀ v then (codeAt T D (atomEx T b ys) (piNorm (e.at x₀ v))).map .of else none

/-- The field of values of a tower, as germs. -/
noncomputable def towerIm (z₀ : ℂ) (hS : RTB.Schanuel.Statement) {T : CTower.Tower β} {ω : ℕ → ℂ} {M0 : Model T.P} (hT : T.Sound ω M0)
    {fac : GPoly β → List (GPoly β)} (hf : FacCl M0.R.M fac) (h1 : ∀ a, M0.R.ldrOk a) : Subfield (Mer z₀) :=
  ((Mer.cst (z₀ := z₀)).comp (CTower.Tower.levelEv hT hS hf h1)).fieldRange

variable (hS : RTB.Schanuel.Statement) {T : CTower.Tower β} {ω : ℕ → ℂ} {M0 : Model T.P} (hT : T.Sound ω M0) {fac : GPoly β → List (GPoly β)}
    (hf : FacCl M0.R.M fac) (h1 : ∀ a, M0.R.ldrOk a) {b : β → CExpr} (hb : ∀ c, (b c).val = M0.val c)
include hb

/-- The value of an expression with a code is in the field. -/
lemma mem_towerIm {z₀ : ℂ} {e : CExpr} {c : PT β T.r} (hc : T.code (piNorm e) = some c) : (Mer.cst e.val : Mer z₀) ∈ towerIm z₀ hS hT hf h1 := by
  refine ⟨(CTower.Tower.level hT hS hf h1).R.M.sem c, congrArg Mer.cst ?_⟩
  exact (CTower.Tower.levelEv_sem hT hS hf h1 hb c).trans ((CTower.Tower.ex_val hT hb hS c).trans ((CTower.Tower.code_val hS hT _ hc).trans (piNorm_val _)))

/-- The field of values lies in every field that has the generators. -/
lemma towerIm_le {z₀ : ℂ} {F : Subfield (Mer z₀)} (h0 : ∀ a, (Mer.cst (M0.ev a) : Mer z₀) ∈ F)
    (hF : ∀ j < T.r, (Mer.cst (T.par b j).val : Mer z₀) ∈ F) : towerIm z₀ hS hT hf h1 ≤ F := by
  let F' : IntermediateField ℚ ℂ := (F.comap (Mer.cst (z₀ := z₀))).toIntermediateField fun q ↦ by
    rw [Subfield.mem_comap, eq_ratCast, map_ratCast]
    exact SubfieldClass.ratCast_mem _ q
  rintro _ ⟨a, rfl⟩
  exact CTower.Tower.levelEv_mem hT hS hf h1 (F := F') h0 (fun j hj ↦ by rw [← CTower.Tower.par_val hT hb j]; exact hF j hj) a

lemma towerCode_ok {D : Flat.Base β} (hD : D.Ok M0.R.M) {ys : List CExpr} (hy : List.Forall₂ (fun g e ↦ M0.val g = e.val) D.gens ys) {x₀ : CExpr} {v : ℕ → CExpr}
    {s : ℕ → Mer x₀.val} (hs : ∀ i, At (s i) (v i).val) :
    COk (cstOf x₀.val) (germX x₀.val) s (towerIm x₀.val hS hT hf h1) (towerCode T fac b D ys x₀ v) := by
  have hl : ys.length = D.R.length := hy.length_eq.symm.trans hD.len
  have h0 : (CExpr.num (0, 0)).val = 0 := by rw [CExpr.val, QI.toC_rat]; exact Rat.cast_zero
  have hp : (fun j ↦ (atomEx T b ys j).val) = atomVal D M0 (T.wv ω M0) T.r := funext fun j ↦ by
    rw [atomEx, atomVal, hl]
    split_ifs with h2 h3
    · rw [Flat.Base.val, List.getD_eq_getElem _ _ (hl ▸ h2), List.getD_eq_getElem _ _ (hD.len ▸ h2)]
      exact (List.forall₂_iff_get.1 hy).2 j (hD.len ▸ h2) (hl ▸ h2) |>.symm
    · exact CTower.Tower.par_val hT hb _
    · exact h0
  have hx : ∀ c : Flat.Fl D.R (D.R.length + T.r), CTower.Tower.levelEv hT hS hf h1 ((CTower.Tower.flat hT hS hf h1 hD).R.M.sem c) =
      (CExpr.cmul (polyAt (atomEx T b ys) c.1.1) (.cinv (polyAt (atomEx T b ys) c.1.2))).val := fun c ↦ by
    refine (CTower.Tower.flat_ev hT hS hf h1 hD c).trans ?_
    rw [CExpr.cmul_val, CExpr.cinv_val, polyAt_val, polyAt_val, hp, ← div_eq_mul_inv]; rfl
  have key : ∀ (e : CExpr) (c : _), codeAt T D (atomEx T b ys) e = some c →
      CTower.Tower.levelEv hT hS hf h1 ((CTower.Tower.flat hT hS hf h1 hD).R.M.sem c) = e.val := by
    obtain ⟨g, hg1, hg2, hg3⟩ := CTower.Tower.flat_sem hT hS hf h1 hD
    have leaf : ∀ (e : CExpr) (c : _), (match (List.range (D.R.length + T.r)).find? fun j ↦ atomEx T b ys j = e with
        | some j => some (.ofPoly (AntiderivCheck.Poly.atom j))
        | none => (T.code e).map (flatOf D T.r)) = some c → CTower.Tower.levelEv hT hS hf h1 ((CTower.Tower.flat hT hS hf h1 hD).R.M.sem c) = e.val := by
      intro e c hc
      split at hc
      · next j hj =>
        cases hc
        have h2 : atomEx T b ys j = e := by simpa using List.find?_some hj
        rw [hg2, Flat.Fl.ofPoly, Flat.ev_pack hg1, Flat.ev_one_right rfl, AntiderivCheck.Poly.eval_atom, hg3, ← hp]
        exact congrArg CExpr.val h2
      · obtain ⟨c', hc', rfl⟩ := Option.map_eq_some_iff.1 hc
        rw [CTower.Tower.flat_of, CTower.Tower.levelEv_sem hT hS hf h1 hb]
        exact (CTower.Tower.ex_val hT hb hS c').trans (CTower.Tower.code_val hS hT _ hc')
    intro e
    induction e with
    | add a b' iha ihb =>
      intro c hc
      obtain ⟨u, hu, w, hw, rfl⟩ : ∃ u, codeAt T D (atomEx T b ys) a = some u ∧ ∃ w, codeAt T D (atomEx T b ys) b' = some w ∧ (Flat.ops _ _).add u w = c := by
        simpa [codeAt, Option.bind_eq_some_iff] using hc
      rw [CExpr.val, ← iha u hu, ← ihb w hw, hg2, hg2, hg2, ← map_add]
      exact congrArg _ ((Flat.ev_pack hg1 _).trans (Flat.ev_addF hg1 u w))
    | mul a b' iha ihb =>
      intro c hc
      obtain ⟨u, hu, w, hw, rfl⟩ : ∃ u, codeAt T D (atomEx T b ys) a = some u ∧ ∃ w, codeAt T D (atomEx T b ys) b' = some w ∧ (Flat.ops _ _).mul u w = c := by
        simpa [codeAt, Option.bind_eq_some_iff] using hc
      rw [CExpr.val, ← iha u hu, ← ihb w hw, hg2, hg2, hg2, ← map_mul]
      exact congrArg _ ((Flat.ev_pack hg1 _).trans (Flat.ev_mulF hg1 u w))
    | neg a iha =>
      intro c hc
      obtain ⟨u, hu, rfl⟩ : ∃ u, codeAt T D (atomEx T b ys) a = some u ∧ (Flat.ops _ _).neg u = c := by simpa [codeAt, Option.bind_eq_some_iff] using hc
      rw [CExpr.val, ← iha u hu, hg2, hg2, ← map_neg]
      exact congrArg _ ((Flat.ev_pack hg1 _).trans (Flat.ev_neg u.1))
    | inv a iha =>
      intro c hc
      obtain ⟨u, hu, rfl⟩ : ∃ u, codeAt T D (atomEx T b ys) a = some u ∧ (Flat.ops _ _).inv u = c := by simpa [codeAt, Option.bind_eq_some_iff] using hc
      rw [CExpr.val, ← iha u hu, hg2, hg2, ← map_inv₀]
      exact congrArg _ ((Flat.ev_pack hg1 _).trans (Flat.ev_invF hg1 u))
    | num _ => exact fun c hc ↦ leaf _ c hc
    | exp _ => exact fun c hc ↦ leaf _ c hc
    | log _ => exact fun c hc ↦ leaf _ c hc
  have hx' : ∀ c : Flat.Lz D.R (D.R.length + T.r), CTower.Tower.levelEv hT hS hf h1 ((CTower.Tower.lazy hT hS hf h1 hD).R.M.sem c) =
      (CExpr.cmul (polyAt (atomEx T b ys) c.get.1.1) (.cinv (polyAt (atomEx T b ys) c.get.1.2))).val := fun c ↦
    (congrArg _ (CTower.Tower.lazy_sem hT hS hf h1 hD c)).trans (hx c.get)
  refine COk.mk (CTower.Tower.lazy hT hS hf h1 hD) ⟨Mer.cst.comp (CTower.Tower.levelEv hT hS hf h1), fun a ↦ ?_⟩ _ _
    (fun c ↦ congrArg Mer.cst (hx' c)) (fun e c he hc ↦ ?_) rfl
  · rw [ConstLevel.const, map_zero]; exact Mer.deriv_algebraMap _
  · obtain ⟨hr, c', hc1, rfl⟩ : e.reg x₀ v = true ∧ ∃ c', codeAt T D (atomEx T b ys) (piNorm (e.at x₀ v)) = some c' ∧ .of c' = c := by
      revert hc
      split_ifs with hr
      · exact fun hc ↦ ⟨hr, Option.map_eq_some_iff.1 hc⟩
      · exact fun hc ↦ by cases hc
    have h2 := (key _ c' hc1).trans (piNorm_val _)
    exact (congrArg Mer.cst ((hx _).symm.trans h2)).trans ((Ex.at_val hS hs hr).const he).symm

end Code

/-- Constants whose tower passes its checks. -/
def CList : Type := {es : List CExpr // rcOk (rootsFor es) = true ∧ (towerR (rootsFor es) es).check = true}

/-- The field of the tower of the constants, as code. -/
def CList.code (x₀ : CExpr) (v : ℕ → CExpr) (es : CList) : ConstCode CExpr :=
  towerCode (towerR (rootsFor es.1) es.1) (rcData (rootsFor es.1)).2 (rcEx _) (Flat.rcBase _) (genExs (rootsFor es.1)).reverse x₀ v

/-- Generators of the field of the tower of the constants. -/
def CList.gens (es : CList) : List CExpr :=
  genExs (rootsFor es.1) ++ (List.range (towerR (rootsFor es.1) es.1).r).map ((towerR (rootsFor es.1) es.1).par (rcEx _))

/-- **Constants named by expressions that are constant near `x₀`**, read off at `x₀`. A larger tower has to have codes for the generators of the one
before. -/
def supply (x₀ : CExpr) (v : ℕ → CExpr) : ConstSupply CExpr where
  S := CList
  code := CList.code x₀ v
  add es e :=
    let fs := piNorm (e.at x₀ v) :: es.1
    if h : rcOk (rootsFor fs) = true ∧ (towerR (rootsFor fs) fs).check = true then
      let es' : CList := ⟨fs, h⟩
      if ((es'.code x₀ v).ofEx e).isSome && es.gens.all fun g ↦ ((towerR (rootsFor fs) fs).code (piNorm g)).isSome then some es' else none
    else none
  pick l :=
    let ok := l.map fun e ↦ e.reg x₀ v && (e.at x₀ v).nz
    (List.range l.length).find? fun j ↦ (ok.eraseIdx j).all id

/-- The field of values of the constants. -/
noncomputable def CList.im (z₀ : ℂ) (hS : RTB.Schanuel.Statement) (es : CList) : Subfield (Mer z₀) :=
  towerIm z₀ hS (soundR _ es.2.1 es.1 es.2.2) (rcModel _ es.2.1).hfac (rcModel_ok _ es.2.1)

section Supply

variable (hS : RTB.Schanuel.Statement)
include hS

omit hS in
lemma rcModel_cst_mem {z₀ : ℂ} {rs : List RStep} (hrs : rcOk rs = true) {F : Subfield (Mer z₀)} (h : ∀ g ∈ genExs rs, (Mer.cst g.val : Mer z₀) ∈ F)
    (a : (rcModel rs hrs).M.K) : (Mer.cst ((rcModel rs hrs).M.ev a) : Mer z₀) ∈ F := by
  let F' : IntermediateField ℚ ℂ := (F.comap (Mer.cst (z₀ := z₀))).toIntermediateField fun q ↦ by
    rw [Subfield.mem_comap, eq_ratCast, map_ratCast]
    exact SubfieldClass.ratCast_mem _ q
  exact rcModel_mem (F := F') _ hrs h a

lemma towerR_im_le {z₀ : ℂ} {rs : List RStep} {es : List CExpr} (hr : rcOk rs = true) (hc : (towerR rs es).check = true) {F : Subfield (Mer z₀)}
    (h1 : ∀ g ∈ genExs rs, (Mer.cst g.val : Mer z₀) ∈ F) (h2 : ∀ j < (towerR rs es).r, (Mer.cst ((towerR rs es).par (rcEx _) j).val : Mer z₀) ∈ F) :
    towerIm z₀ hS (soundR _ hr es hc) (rcModel _ hr).hfac (rcModel_ok _ hr) ≤ F := by
  have h3 : ∀ a, (Mer.cst ((rcModel _ hr).M.ev a) : Mer z₀) ∈ F := rcModel_cst_mem hr h1
  exact towerIm_le hS _ _ _ (rcEx_val _ hr) h3 h2

lemma CList.im_le {z₀ : ℂ} (es : CList) {F : Subfield (Mer z₀)} (h : ∀ g ∈ es.gens, (Mer.cst g.val : Mer z₀) ∈ F) : es.im z₀ hS ≤ F := by
  refine towerR_im_le hS es.2.1 es.2.2 (fun g hg ↦ h g ?_) fun j hj ↦ h _ ?_ <;> rw [CList.gens]
  · exact List.mem_append_left _ hg
  · exact List.mem_append_right _ (List.mem_map_of_mem (List.mem_range.2 hj))

lemma CList.mem_im {z₀ : ℂ} (es : CList) {g : CExpr} (h : ((towerR (rootsFor es.1) es.1).code (piNorm g)).isSome) :
    (Mer.cst g.val : Mer z₀) ∈ es.im z₀ hS := by
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 h
  exact mem_towerIm hS (soundR _ es.2.1 es.1 es.2.2) (rcModel _ es.2.1).hfac (rcModel_ok _ es.2.1) (rcEx_val _ es.2.1) hc

lemma CList.code_ok (es : CList) {x₀ : CExpr} {v : ℕ → CExpr} {s : ℕ → Mer x₀.val} (hs : ∀ i, At (s i) (v i).val) :
    COk (cstOf x₀.val) (germX x₀.val) s (es.im x₀.val hS) (es.code x₀ v) := towerCode_ok hS (soundR _ es.2.1 es.1 es.2.2) (rcModel _ es.2.1).hfac (rcModel_ok _ es.2.1) (rcEx_val _ es.2.1) (Flat.rcBase_ok _ es.2.1) (rcBase_exs _ es.2.1) hs

omit hS in
lemma supply_add {x₀ : CExpr} {v : ℕ → CExpr} {es es' : CList} {e : Ex CExpr} (h : (supply x₀ v).add es e = some es') :
    ((es'.code x₀ v).ofEx e).isSome ∧ ∀ g ∈ es.gens, ((towerR (rootsFor es'.1) es'.1).code (piNorm g)).isSome := by
  unfold supply at h
  dsimp only at h
  split_ifs at h with h3 h4
  cases h
  rw [Bool.and_eq_true, List.all_eq_true] at h4
  exact h4

/-- **The supply is right**, assuming Schanuel's conjecture. -/
theorem supply_ok {x₀ : CExpr} {v : ℕ → CExpr} {s : ℕ → Mer x₀.val} (hs : ∀ i, At (s i) (v i).val) :
    SupplyOk (cstOf x₀.val) (germX x₀.val) s (supply x₀ v) (CList.im x₀.val hS) where
  deriv := cstOf_deriv
  code es := es.code_ok hS hs
  add _ _ es' he h := ⟨CList.im_le hS _ fun _ hg ↦ es'.mem_im hS ((supply_add h).2 _ hg), (es'.code_ok hS hs).mem he (supply_add h).1⟩
  pick l j e hl hj he := by
    have hj := List.find?_some hj
    obtain ⟨e', he', h0⟩ := hl
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 he'
    obtain ⟨hj', rfl⟩ := List.getElem?_eq_some_iff.1 he
    by_cases hij : i = j
    · subst hij; exact h0
    · rw [List.all_eq_true] at hj
      have := hj _ (List.mem_eraseIdx_iff_getElem.2 ⟨i, by simpa using hi, hij, rfl⟩)
      rw [id, List.getElem_map, Bool.and_eq_true] at this
      exact absurd h0 ((Ex.at_val hS hs this.1).ne_zero (CExpr.nz_spec hS this.2))

end Supply

/-! ### The steps at a point -/

/-- Only earlier steps occur. -/
def Ex.before {κ : Type} (n : ℕ) : Ex κ → Bool
  | .step i => i < n
  | .add a b | .mul a b => a.before n && b.before n
  | .neg a | .inv a => a.before n
  | _ => true

/-- An expression that can be used in step `n`: earlier steps only, and no denominator that vanishes at `x₀`. -/
def Ex.good (x₀ : CExpr) (v : ℕ → CExpr) (n : ℕ) (e : Ex CExpr) : Bool := e.before n && e.reg x₀ v

/-- The expressions in a step. -/
def TStep.args {κ : Type} : TStep κ → List (Ex κ)
  | .log u | .exp u => [u]
  | .root p => p

/-- `(a, n, c)` for the polynomial `c yⁿ + a`. -/
def radical {κ : Type} : List (Ex κ) → Option (Ex κ × ℕ × Ex κ)
  | [] | [_] => none
  | a :: b :: p => if (b :: p).dropLast.all (fun e ↦ match e with | .rat q => q = 0 | _ => false) then
      some (a, p.length + 1, (b :: p).getLast (by simp)) else none

/-- The value of step `n` at `x₀`: the principal logarithm, the exponential, or the principal root of a radical. -/
def TStep.at (x₀ : CExpr) (v : ℕ → CExpr) (n : ℕ) : TStep CExpr → Option CExpr
  | .log u => if u.good x₀ v n && (u.at x₀ v).nz then some (.clog (u.at x₀ v)) else none
  | .exp u => if u.good x₀ v n then some (.cexp (u.at x₀ v)) else none
  | .root p => match radical p with
    | some (a, k, c) =>
      let w := CExpr.cneg (.cmul (a.at x₀ v) (.cinv (c.at x₀ v)))
      if a.good x₀ v n && c.good x₀ v n && (c.at x₀ v).nz && w.nz then some (.cexp (.cmul (.clog w) (.num (1 / k, 0)))) else none
    | none => none

/-- The list of values as a function. -/
def valFn (vs : List CExpr) (i : ℕ) : CExpr := vs.getD i (.num 0)

/-- The values of the steps at `x₀`, after those in `vs`. -/
def stepVals (x₀ : CExpr) : List CExpr → List (TStep CExpr) → Option (List CExpr)
  | vs, [] => some vs
  | vs, t :: ts => (t.at x₀ (valFn vs) vs.length).bind fun c ↦ stepVals x₀ (vs ++ [c]) ts

/-- The result of `towerAt`. -/
inductive AtResult where
  | ok (B : BState CExpr)
  /-- A step has no value at the point: an argument or a denominator is not shown to be nonzero there, or a root is no radical. -/
  | noValue
  /-- There is no field for the constants of the input. -/
  | noConsts
  | stop (w : Stop CExpr)

section Steps

variable {κ : Type} {E : Type*} [Field E] [Differential E] {vc : κ → E} {x : E} {s s' : ℕ → E}

omit [Differential E] in
lemma Ex.val_congr {n : ℕ} (h : ∀ i < n, s i = s' i) : ∀ {e : Ex κ}, e.before n = true → e.val vc x s = e.val vc x s'
  | .x, _ | .rat _, _ | .const _, _ => rfl
  | .step i, hi => h i (by simpa [Ex.before] using hi)
  | .add a b, h1 => by
    have h1 := Bool.and_eq_true_iff.1 h1
    rw [Ex.val, Ex.val, val_congr h h1.1, val_congr h h1.2]
  | .mul a b, h1 => by
    have h1 := Bool.and_eq_true_iff.1 h1
    rw [Ex.val, Ex.val, val_congr h h1.1, val_congr h h1.2]
  | .neg a, h1 => by rw [Ex.val, Ex.val, val_congr (e := a) h h1]
  | .inv a, h1 => by rw [Ex.val, Ex.val, val_congr (e := a) h h1]

omit [Differential E] in
lemma horner_last (g : Ex κ) : ∀ (b : Ex κ) (p : List (Ex κ)), (b :: p).dropLast.all (fun e ↦ match e with | .rat q => q = 0 | _ => false) = true →
    (Ex.horner g (b :: p)).val vc x s = ((b :: p).getLast (by simp)).val vc x s * g.val vc x s ^ p.length
  | b, [], _ => by simp [Ex.horner, Ex.val]
  | b, c :: p, h => by
    rw [List.dropLast_cons_cons, List.all_cons, Bool.and_eq_true] at h
    have hb : b.val vc x s = 0 := by
      have := h.1
      split at this
      · simp only [decide_eq_true_eq] at this
        subst this; simp [Ex.val]
      · cases this
    rw [Ex.horner, Ex.val, Ex.val, horner_last g c p h.2, hb, zero_add, List.getLast_cons_cons, List.length_cons, pow_succ']
    ring

omit [Differential E] in
lemma radical_val {p : List (Ex κ)} {a c : Ex κ} {n : ℕ} (h : radical p = some (a, n, c)) (g : Ex κ) :
    0 < n ∧ (Ex.horner g p).val vc x s = a.val vc x s + c.val vc x s * g.val vc x s ^ n := by
  unfold radical at h
  split at h
  · cases h
  · cases h
  · split_ifs at h with h1
    obtain ⟨rfl, rfl, rfl⟩ : _ ∧ _ ∧ _ := by simpa using h
    refine ⟨Nat.succ_pos _, ?_⟩
    rw [Ex.horner, Ex.val, Ex.val, horner_last g _ _ h1, pow_succ']
    ring

omit [Field E] [Differential E] in
lemma radical_before {p : List (Ex κ)} {a c : Ex κ} {n m : ℕ} (h : radical p = some (a, n, c)) (ha : a.before m = true) (hc : c.before m = true) :
    ∀ e ∈ p, e.before m = true := by
  unfold radical at h
  split at h
  · cases h
  · cases h
  · rename_i a' b p
    split_ifs at h with h1
    obtain ⟨rfl, rfl, rfl⟩ : _ ∧ _ ∧ _ := by simpa using h
    intro e he
    rcases List.mem_cons.1 he with rfl | he
    · exact ha
    · rw [← List.dropLast_append_getLast (l := b :: p) (by simp), List.mem_append, List.mem_singleton] at he
      rcases he with he | rfl
      · have := List.all_eq_true.1 h1 e he
        split at this
        · rfl
        · cases this
      · exact hc

/-- The equation of step `n` involves the steps up to `n` only. -/
lemma TStep.Holds.congr {t : TStep κ} {n : ℕ} (h : t.Holds vc x s n) (hb : ∀ e ∈ t.args, e.before n = true) (hs : ∀ i ≤ n, s i = s' i) :
    t.Holds vc x s' n := by
  have hv : ∀ e : Ex κ, e.before n = true → e.val vc x s' = e.val vc x s := fun e he ↦ (Ex.val_congr (fun i hi ↦ hs i hi.le) he).symm
  cases t with
  | log u => rw [TStep.Holds, ← hs n le_rfl, hv u (hb u (by simp [TStep.args]))]; exact h
  | exp u => rw [TStep.Holds, ← hs n le_rfl, hv u (hb u (by simp [TStep.args]))]; exact h
  | root p =>
    have key : ∀ q : List (Ex κ), (∀ e ∈ q, e.before n = true) → (Ex.horner (.step n) q).val vc x s' = (Ex.horner (.step n) q).val vc x s := by
      intro q hq
      induction q with
      | nil => rfl
      | cons a q ih =>
        have h1 := ih fun e he ↦ hq e (List.mem_cons_of_mem _ he)
        rw [Ex.horner, Ex.val, Ex.val, Ex.val, Ex.val, h1, hv a (hq a List.mem_cons_self), Ex.val, Ex.val, hs n le_rfl]
    rw [TStep.Holds, key p hb]; exact h

end Steps

section Exist

variable (hS : RTB.Schanuel.Statement) {x₀ : CExpr}
include hS

local notation "V" => Ex.val (cstOf x₀.val) (germX x₀.val)

/-- **A step has a germ** with the value `TStep.at`. -/
lemma TStep.exists_germ {v : ℕ → CExpr} {s : ℕ → Mer x₀.val} (hs : ∀ i, At (s i) (v i).val) {n : ℕ} {t : TStep CExpr} {c : CExpr}
    (h : t.at x₀ v n = some c) : ∃ g : Mer x₀.val, At g c.val ∧ t.Holds (cstOf x₀.val) (germX x₀.val) (Function.update s n g) n := by
  have hv : ∀ {e : Ex CExpr} (g : Mer x₀.val), e.good x₀ v n = true → At (V s e) (e.at x₀ v).val ∧ V (Function.update s n g) e = V s e := fun g he ↦ by
    have he := Bool.and_eq_true_iff.1 he
    exact ⟨Ex.at_val hS hs he.2, Ex.val_congr (fun i hi ↦ Function.update_of_ne hi.ne _ _) he.1⟩
  cases t with
  | log u =>
    simp only [TStep.at] at h
    split_ifs at h with h1
    cases h
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 h1
    obtain ⟨l, hl, hl'⟩ := (hv 0 h1).1.exists_log (CExpr.nz_spec hS h2)
    exact ⟨l, by rwa [CExpr.clog_val], by rw [TStep.Holds, Function.update_self, (hv l h1).2, hl]⟩
  | exp u =>
    simp only [TStep.at] at h
    split_ifs at h with h1
    cases h
    obtain ⟨e, he, he', hl⟩ := (hv 0 h1).1.exists_exp
    exact ⟨e, by rwa [CExpr.cexp_val], by rw [TStep.Holds, Function.update_self, (hv e h1).2]; exact ⟨he, he'⟩⟩
  | root p =>
    simp only [TStep.at] at h
    split at h
    · rename_i a k c' hp
      split_ifs at h with h1
      cases h
      simp only [Bool.and_eq_true] at h1
      obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h1
      have hc := CExpr.nz_spec hS h3
      have hw := CExpr.nz_spec hS h4
      rw [CExpr.cneg_val, CExpr.cmul_val, CExpr.cinv_val] at hw
      obtain ⟨r, hr, hr'⟩ := ((hv 0 h1).1.mul ((hv 0 h2).1.inv hc)).neg.exists_root hw (radical_val (vc := cstOf x₀.val) (x := germX x₀.val) (s := s) hp .x).1
      refine ⟨r, by simpa [CExpr.val, QI.toC_rat] using hr', ?_⟩
      have h0 := (hv 0 h2).1.ne_zero hc
      rw [TStep.Holds, (radical_val hp _).2, (hv r h1).2, (hv r h2).2, Ex.val, Function.update_self, hr]
      field_simp
      ring
    · cases h

omit hS in
lemma TStep.at_before {v : ℕ → CExpr} {n : ℕ} {t : TStep CExpr} {c : CExpr} (h : t.at x₀ v n = some c) : ∀ e ∈ t.args, e.before n = true := by
  cases t with
  | log u =>
    simp only [TStep.at] at h
    split_ifs at h with h1
    simp only [Ex.good, Bool.and_eq_true] at h1
    simpa [TStep.args] using h1.1.1
  | exp u =>
    simp only [TStep.at] at h
    split_ifs at h with h1
    simp only [Ex.good, Bool.and_eq_true] at h1
    simpa [TStep.args] using h1.1
  | root p =>
    simp only [TStep.at] at h
    split at h
    · rename_i a k c' hp
      split_ifs at h with h1
      simp only [Ex.good, Bool.and_eq_true] at h1
      exact radical_before hp h1.1.1.1.1 h1.1.1.2.1
    · cases h

omit hS in
/-- An expression that uses only earlier steps depends only on their values. -/
lemma Ex.at_congr {v w : ℕ → CExpr} {n : ℕ} (h : ∀ j < n, v j = w j) : ∀ {e : Ex CExpr}, e.before n = true → e.reg x₀ v = e.reg x₀ w ∧ e.at x₀ v = e.at x₀ w
  | .x, _ | .rat _, _ | .const _, _ => ⟨rfl, rfl⟩
  | .step i, hi => ⟨rfl, h i (by simpa [Ex.before] using hi)⟩
  | .add a b, hi | .mul a b, hi => by
    have hi := Bool.and_eq_true_iff.1 hi
    have ha := at_congr h hi.1
    have hb := at_congr h hi.2
    simp only [Ex.reg, Ex.at, ha.1, ha.2, hb.1, hb.2, and_self]
  | .neg a, hi => by
    have ha := at_congr h (e := a) hi
    exact ⟨ha.1, by simp only [Ex.at, ha.2]⟩
  | .inv a, hi => by
    have ha := at_congr h (e := a) hi
    simp only [Ex.reg, Ex.at, ha.1, ha.2, and_self]

omit hS in
lemma TStep.at_congr {v w : ℕ → CExpr} {n : ℕ} (h : ∀ j < n, v j = w j) {t : TStep CExpr} : t.at x₀ v n = t.at x₀ w n := by
  have hg : ∀ e : Ex CExpr, e.good x₀ v n = e.good x₀ w n ∧ (e.good x₀ w n = true → e.at x₀ v = e.at x₀ w) := fun e ↦ by
    cases hb : e.before n
    · simp [Ex.good, hb]
    · simp [Ex.good, hb, (Ex.at_congr h hb).1, (Ex.at_congr h hb).2]
  cases t with
  | log u =>
    cases h1 : u.good x₀ w n
    · simp [TStep.at, (hg u).1, h1]
    · simp [TStep.at, (hg u).1, h1, (hg u).2 h1]
  | exp u =>
    cases h1 : u.good x₀ w n
    · simp [TStep.at, (hg u).1, h1]
    · simp [TStep.at, (hg u).1, h1, (hg u).2 h1]
  | root p =>
    simp only [TStep.at]
    split
    · rename_i a k c _
      cases h1 : a.good x₀ w n
      · simp [(hg a).1, h1]
      · cases h2 : c.good x₀ w n
        · simp [(hg c).1, h2]
        · simp [(hg a).1, (hg c).1, h1, h2, (hg a).2 h1, (hg c).2 h2]
    · rfl

omit hS in
/-- `stepVals` gives every step its value. -/
lemma stepVals_at' : ∀ (ts : List (TStep CExpr)) (vs ws : List CExpr) (_ : stepVals x₀ vs ts = some ws), (∃ us, ws = vs ++ us) ∧
    ∀ (i : ℕ) (t : TStep CExpr), ts[i]? = some t → t.at x₀ (valFn ws) (vs.length + i) = some (valFn ws (vs.length + i))
  | [], vs, ws, h => by cases h; exact ⟨⟨[], by simp⟩, fun i t ht ↦ by simp at ht⟩
  | t :: ts, vs, ws, h => by
    obtain ⟨c, hc, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨⟨us, rfl⟩, h2⟩ := stepVals_at' ts _ _ h
    refine ⟨⟨c :: us, by simp⟩, fun i t' ht ↦ ?_⟩
    cases i with
    | zero =>
      cases ht
      have h3 : ∀ j < vs.length, valFn (vs ++ [c] ++ us) j = valFn vs j := fun j hj ↦ by
        simp [valFn, List.getD_eq_getElem?_getD, List.getElem?_append, hj, Nat.lt_succ_of_lt hj]
      rw [add_zero, TStep.at_congr h3, hc]
      simp [valFn, List.getD_eq_getElem?_getD, List.getElem?_append]
    | succ i => simpa [add_assoc, add_comm 1] using h2 i t' (by simpa using ht)

omit hS in
lemma stepVals_at {ts : List (TStep CExpr)} {vs : List CExpr} (h : stepVals x₀ [] ts = some vs) {i : ℕ} {t : TStep CExpr} (ht : ts[i]? = some t) :
    t.at x₀ (valFn vs) i = some (valFn vs i) := by
  simpa using (stepVals_at' ts _ _ h).2 i t ht

/-- **The steps have germs** with the values of `stepVals`. -/
lemma exists_germs : ∀ (ts : List (TStep CExpr)) (vs ws : List CExpr) (_ : stepVals x₀ vs ts = some ws) (s : ℕ → Mer x₀.val)
    (_ : ∀ i, At (s i) (valFn vs i).val), ∃ s' : ℕ → Mer x₀.val, (∀ i, At (s' i) (valFn ws i).val) ∧ (∀ i < vs.length, s' i = s i) ∧
      ∀ (i : ℕ) (t : TStep CExpr), ts[i]? = some t → t.Holds (cstOf x₀.val) (germX x₀.val) s' (vs.length + i)
  | [], vs, ws, h, s, hs => by cases h; exact ⟨s, hs, fun _ _ ↦ rfl, fun i t ht ↦ by simp at ht⟩
  | t :: ts, vs, ws, h, s, hs => by
    obtain ⟨c, hc, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨g, hg, hg'⟩ := TStep.exists_germ hS hs hc
    obtain ⟨s', h1, h2, h3⟩ := exists_germs ts _ _ h (Function.update s vs.length g) fun i ↦ by
      by_cases hi : i = vs.length
      · subst hi; simpa [valFn] using hg
      · rw [Function.update_of_ne hi]
        have : valFn (vs ++ [c]) i = valFn vs i := by
          simp only [valFn, List.getD_eq_getElem?_getD, List.getElem?_append, List.getElem?_singleton]
          split_ifs <;> first | rfl | omega | rw [List.getElem?_eq_none (by omega)]
        rw [this]; exact hs i
    refine ⟨s', h1, fun i hi ↦ ?_, fun i t' ht ↦ ?_⟩
    · rw [h2 i (by simp; omega), Function.update_of_ne hi.ne]
    · cases i with
      | zero =>
        cases ht
        exact hg'.congr (TStep.at_before hc) fun i hi ↦ (h2 i (by simp; omega)).symm
      | succ i => simpa [add_assoc, add_comm 1] using h3 i t' (by simpa using ht)

lemma exists_germs₀ {steps : List (TStep CExpr)} {vs : List CExpr} (hvs : stepVals x₀ [] steps = some vs) :
    ∃ s : ℕ → Mer x₀.val, (∀ i, At (s i) (valFn vs i).val) ∧
      ∀ (i : ℕ) (t : TStep CExpr), steps[i]? = some t → t.Holds (cstOf x₀.val) (germX x₀.val) s i := by
  obtain ⟨s, h1, -, h3⟩ := exists_germs hS steps [] vs hvs (fun _ ↦ 0) fun i ↦ by
    have : (0 : Mer x₀.val) = Mer.cst 0 := (map_zero _).symm
    rw [this]; simpa [valFn, CExpr.val] using At.cst (z₀ := x₀.val) 0
  exact ⟨s, h1, by simpa using h3⟩

end Exist

end VerifiedRisch
