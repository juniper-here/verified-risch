import VerifiedRisch.CodeEval
import VerifiedRisch.ConstExtend
import Mathlib.Logic.Equiv.List

/-!
# Adjoining an exponential or a logarithm

`base` is the field `ℚ(i)`. `adjoinExp z` gives a level with a code for `exp z`, for any `z` of a
level, `adjoinLog w l` one with a code for a given logarithm `l` of `w`. Neither asks whether the
new number is algebraic over the level. `adjoinRoot` adjoins a root of `Xⁿ = aᵖ` without a search.

The search (`Rel`) looks for integers `n > 0`, `mⱼ` with `n z = Σ mⱼ zⱼ` over the exponents `zⱼ` of
the level. Every candidate is tested exactly, so candidates may come from anywhere: `guess i` is a
list of suggestions for step `i`, and the vectors with numbers up to `4 ^ i` in an enumeration of all
vectors are added, so that no vector is missed. That the search ends when it has to is where Schanuel's conjecture is used
(`exists_relation`); it is an argument of both functions.
-/

open Polynomial RTB.Schanuel

namespace VerifiedRisch.ExpLog

attribute [local instance] zeroDiff

/-! ### The base field -/

/-- The operations of `ℚ(i)`. -/
def baseOps : COps QI where
  zero := 0
  one := (1, 0)
  add := (· + ·)
  neg := (-·)
  mul := QI.mul
  inv := QI.inv
  deriv _ := 0
  isZero a := decide (a = 0)
  natCast n := (n, 0)

/-- `ℚ(i)`, with no generator. -/
def base : CLevel where
  α := QI
  O := baseOps
  num q := .of (CSeq.const q) ⟨_, CSeq.to_const q⟩
  gs := []
  model := by
    have e : (fun a : QI ↦ (CNum.of (CSeq.const a) ⟨_, CSeq.to_const a⟩).val) = QI.toC :=
      funext fun a ↦ CNum.val_of (CSeq.to_const a)
    rw [e]
    constructor <;> intros <;> simp [baseOps]
    rw [← QI.toC_zero, QI.toC_injective.eq_iff]
  exp_gs := by simp
  tower := trivial
  alg a := by
    rw [CNum.val_of (CSeq.to_const a)]
    have hI : Complex.I ∈ AC (gens []) := AC_of_pow two_pos (by rw [Complex.I_sq]; simp)
    have e : QI.toC a = (a.1 : ℂ) + (a.2 : ℂ) * Complex.I := by
      apply Complex.ext <;> simp [QI.toC]
    have hq (q : ℚ) : (q : ℂ) ∈ AC (gens []) := by
      simp
    simpa [e] using add_mem (hq a.1) (mul_mem (hq a.2) hI)

@[simp] lemma sem_base (q : QI) : base.sem q = q.toC := CNum.val_of (CSeq.to_const q)

/-! ### Combinations of generators, on codes -/

section Codes

variable {α : Type} (O : COps α)

/-- `Σ mⱼ zⱼ` over the generators. -/
def dotCode : List ℤ → List (α × α) → α
  | m :: ms, g :: gs =>
    if m = 0 then dotCode ms gs else O.add (O.mul (intCode O m) g.1) (dotCode ms gs)
  | _, _ => O.zero

/-- `∏ (exp zⱼ) ^ mⱼ` over the generators. -/
def prodCode : List ℤ → List (α × α) → α
  | m :: ms, g :: gs => if m = 0 then prodCode ms gs else O.mul (CodeEval.zpowC O g.2 m) (prodCode ms gs)
  | _, _ => O.one

/-- `Xⁿ - b`, for `n > 0`. -/
def binom (n : ℕ) (b : α) : GPoly α := O.neg b :: GPoly.monomial O (n - 1) O.one

end Codes

section Sem

variable {L : CLevel}

lemma sem_powC (a : L.α) (n : ℕ) : L.sem (CodeEval.powC L.O a n) = L.sem a ^ n :=
  CodeEval.sem_powC L.O L.M a n

lemma sem_zpowC (a : L.α) (m : ℤ) : L.sem (CodeEval.zpowC L.O a m) = L.sem a ^ m :=
  CodeEval.sem_zpowC L.O L.M a m

lemma sem_dotCode (ms : List ℤ) (gs : List (L.α × L.α)) :
    L.sem (dotCode L.O ms gs) = zdot ms (gs.map fun g ↦ L.sem g.1) := by
  induction ms generalizing gs with
  | nil => simp [dotCode, zdot]
  | cons m ms ih =>
    cases gs with
    | nil => simp [dotCode, zdot]
    | cons g gs =>
      have hi : L.sem (intCode L.O m) = m := sem_intCode L.M m
      rw [dotCode, List.map_cons, zdot_cons]
      split_ifs with h
      · simp [ih, h]
      · simp [ih, hi]

lemma sem_prodCode (ms : List ℤ) {gs : List (L.α × L.α)} (h : ∀ g ∈ gs, g ∈ L.gs) :
    L.sem (prodCode L.O ms gs) = Complex.exp (zdot ms (gs.map fun g ↦ L.sem g.1)) := by
  induction ms generalizing gs with
  | nil => simp [prodCode, zdot]
  | cons m ms ih =>
    cases gs with
    | nil => simp [prodCode, zdot]
    | cons g gs =>
      have h1 := CLevel.exp_sem (h g List.mem_cons_self)
      have h2 := ih fun g hg ↦ h g (List.mem_cons_of_mem _ hg)
      rw [prodCode, List.map_cons, zdot_cons]
      split_ifs with h
      · simp [h2, h]
      · simp [h2, sem_zpowC, ← h1, Complex.exp_add, Complex.exp_int_mul]

lemma toPoly_binom {n : ℕ} (hn : 0 < n) (b : L.α) :
    GPoly.toPoly L.M (binom L.O n b) = X ^ n - C (L.sem b) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  simp [binom, pow_succ']; ring

lemma squarefree_X_pow_sub {b : ℂ} (hb : b ≠ 0) {n : ℕ} (hn : 0 < n) :
    Squarefree (X ^ n - C b : ℂ[X]) :=
  (separable_X_pow_sub_C b (by exact_mod_cast hn.ne') hb).squarefree

end Sem

/-! ### The search -/

/-- Suggestions for relations between the exponents, given their values: for step `i` vectors
`(n, m)` that may satisfy `n z = Σ mⱼ zⱼ`. -/
abbrev Guess := CSeq → List CSeq → ℕ → List (ℕ × List ℤ)

/-- The numbers below `4 ^ i` that are not below `4 ^ (i - 1)`. -/
def window (i : ℕ) : List ℕ := List.range' (4 ^ i / 4) (4 ^ i - 4 ^ i / 4)

lemma exists_window (j : ℕ) : ∃ i, j ∈ window i := by
  have h : ∃ i, j < 4 ^ i := ⟨j, Nat.lt_pow_self (by norm_num)⟩
  refine ⟨Nat.find h, List.mem_range'_1.2 ⟨?_, by have := Nat.find_spec h; omega⟩⟩
  rcases hi : Nat.find h with _ | i
  · simp
  · have := Nat.find_min h (m := i) (by omega)
    rw [pow_succ, Nat.mul_div_cancel _ (by norm_num)]; omega

/-- Step `i` of a search: the suggestions, then the candidates whose numbers lie in `window i`. -/
def searchStep {γ β : Type} [Encodable γ] (guess : ℕ → List γ) (test : γ → Option β) (i : ℕ) :
    Option β :=
  (guess i).findSome? test <|> (window i).findSome? fun j ↦ (Encodable.decode (α := γ) j).bind test

lemma test_of_searchStep {γ β : Type} [Encodable γ] {guess : ℕ → List γ} {test : γ → Option β}
    {i : ℕ} {b : β} (h : searchStep guess test i = some b) : ∃ r, test r = some b := by
  rcases (Option.orElse_eq_some _ _ _).1 h with h | ⟨-, h⟩
  · obtain ⟨r, -, h⟩ := List.exists_of_findSome?_eq_some h
    exact ⟨r, h⟩
  · obtain ⟨j, -, h⟩ := List.exists_of_findSome?_eq_some h
    obtain ⟨r, -, h⟩ := Option.bind_eq_some_iff.1 h
    exact ⟨r, h⟩

lemma exists_searchStep {γ β : Type} [Encodable γ] (guess : ℕ → List γ) {test : γ → Option β}
    {r : γ} (h : (test r).isSome = true) : ∃ i, (searchStep guess test i).isSome = true := by
  obtain ⟨i, hi⟩ := exists_window (Encodable.encode r)
  refine ⟨i, ?_⟩
  have h2 : ((window i).findSome? fun j ↦ (Encodable.decode (α := γ) j).bind test).isSome = true :=
    List.findSome?_isSome_iff.2 ⟨_, hi, by rw [Encodable.encodek]; exact h⟩
  rw [searchStep]
  cases h3 : (guess i).findSome? test with
  | none => simpa using h2
  | some b => simp

/-! ### Roots -/

section Root

variable (L : CLevel) (a : L.α) (q : ℚ) (x : CNum)

/-- `Xⁿ - aᵖ`, for `q = p / n`. -/
def rootPoly : GPoly L.α := binom L.O q.den (CodeEval.zpowC L.O a q.num)

lemma isRel_rootPoly (hx : x.val ^ q.den = L.sem a ^ q.num) (ha : L.sem a ≠ 0) :
    IsRel L x (rootPoly L a q) := by
  rw [IsRel, CLevel.ev, rootPoly, toPoly_binom q.den_pos, sem_zpowC]
  refine ⟨squarefree_X_pow_sub (zpow_ne_zero _ ha) q.den_pos, ?_⟩
  rw [eval_sub, eval_pow, eval_X, eval_C, hx, sub_self]

/-- **A level with a code for a root `x` of `Xⁿ = aᵖ`**, `q = p / n`, `a ≠ 0`. There is no search, and
Schanuel's conjecture is not used. -/
def adjoinRoot (hx : x.val ^ q.den = L.sem a ^ q.num) (ha : L.sem a ≠ 0) : Ext L x.val :=
  Rel.adjoinAlg (rootPoly L a q) (isRel_rootPoly L a q x hx ha)

end Root

/-! ### Exponentials -/

section Exp

variable (L : CLevel) (z : L.α)

/-- `exp z`, computed. -/
def expNum : CNum := .mk' (L.num z).f.exp.round ⟨_, (L.num z).to_val.exp.round⟩

lemma val_expNum : (expNum L z).val = Complex.exp (L.sem z) := CNum.val_mk' (L.num z).to_val.exp.round

/-- The test of `n z = Σ mⱼ zⱼ`; it gives `Xⁿ - ∏ (exp zⱼ) ^ mⱼ`. -/
def expTest (r : ℕ × List ℤ) : Option (GPoly L.α) :=
  if 0 < r.1 ∧ r.2.length = L.gs.length ∧
      L.O.isZero (L.O.add (L.O.mul (L.O.natCast r.1) z) (L.O.neg (dotCode L.O r.2 L.gs))) = true
  then some (binom L.O r.1 (prodCode L.O r.2 L.gs)) else none

lemma expTest_iff (r : ℕ × List ℤ) :
    (expTest L z r).isSome = true ↔
      0 < r.1 ∧ r.2.length = L.gs.length ∧ (r.1 : ℂ) * L.sem z = zdot r.2 L.zs := by
  have : L.O.isZero (L.O.add (L.O.mul (L.O.natCast r.1) z) (L.O.neg (dotCode L.O r.2 L.gs))) = true ↔
      (r.1 : ℂ) * L.sem z = zdot r.2 L.zs := by
    rw [CLevel.isZero_iff]
    simp [sem_dotCode, CLevel.zs, ← sub_eq_add_neg, sub_eq_zero]
  rw [expTest, ← this]
  split_ifs with h <;> simp [h]

/-- The search for `exp z`. -/
def expRel (hS : Statement) (G : Guess) : Rel L (expNum L z) where
  rel := searchStep (G (L.num z).f (L.gs.map fun g ↦ (L.num g.1).f)) (expTest L z)
  root i P h := by
    obtain ⟨r, h⟩ := test_of_searchStep h
    obtain ⟨hn, -, hr⟩ := (expTest_iff L z r).1 (by simp [h])
    rw [expTest] at h
    split_ifs at h
    cases h
    have hb := sem_prodCode r.2 (gs := L.gs) fun _ h ↦ h
    rw [IsRel, CLevel.ev, toPoly_binom hn, hb]
    refine ⟨squarefree_X_pow_sub (Complex.exp_ne_zero _) hn, ?_⟩
    rw [val_expNum, eval_sub, eval_pow, eval_X, eval_C, ← Complex.exp_nat_mul, hr]
    exact sub_self _
  ex c h0 hc := by
    have hx := CLevel.mem_of_root L.sem_mem c h0 hc
    rw [val_expNum] at hx
    obtain ⟨n, ms, hn, hl, h⟩ := exists_relation hS L.tower_zs (L.sem_mem z) hx
    exact exists_searchStep _ (r := (n, ms))
      ((expTest_iff L z _).2 ⟨hn, by simpa [CLevel.zs] using hl, h⟩)

/-- **A level with a code for `exp z`.** -/
def adjoinExp (hS : Statement) (G : Guess) : Ext L (expNum L z).val :=
  (expRel L z hS G).adjoin (.up z, .gen) (by simp [val_expNum]) (.inl (by simpa using L.sem_mem z)) (by
    rw [val_expNum]; exact subset_AC _ ⟨_, List.mem_cons_self, .inr (by simp)⟩)

end Exp

/-! ### Logarithms -/

lemma _root_.VerifiedRisch.CSeq.To.exists_small {f : CSeq} {x : ℂ} (hf : f.To x) :
    ∃ i, (f (prec i)).any (fun b ↦ b.2 < 1) = true := by
  obtain ⟨i, b, hb, h, -⟩ := (tendsto_prec.eventually (hf.eventually one_pos)).exists
  exact ⟨i, (Option.any_eq_true _ _).2 ⟨b, hb, decide_eq_true (by exact_mod_cast h)⟩⟩

/-- Tells `0` from the other multiples of `2 π i`. -/
def _root_.VerifiedRisch.CNum.small (a : CNum) : Bool :=
  (a.f (prec (Nat.find a.to_val.exists_small))).any fun b ↦ QI.nrm b.1 < 3

lemma small_iff {a : CNum} (h : Complex.exp a.val = 1) : a.small = true ↔ a.val = 0 := by
  obtain ⟨b, hb, h1⟩ := (Option.any_eq_true _ _).1 (Nat.find_spec a.to_val.exists_small)
  have h1' : (b.2 : ℝ) < 1 := by exact_mod_cast of_decide_eq_true h1
  have hm := a.to_val.1 _ b hb
  have hn := QI.norm_le b.1
  have e : a.small = decide (QI.nrm b.1 < 3) := by rw [CNum.small, hb]; rfl
  rw [e, decide_eq_true_eq]
  constructor
  · intro h3
    have h3' : (QI.nrm b.1 : ℝ) < 3 := by exact_mod_cast h3
    refine eq_zero_of_exp_eq_one h ?_
    have := norm_le_norm_add_norm_sub (QI.toC b.1) a.val
    linarith
  · intro h0
    rw [h0, sub_zero] at hm
    have := QI.nrm_le b.1
    have : (QI.nrm b.1 : ℝ) < 3 := by linarith
    exact_mod_cast this

section Log

variable (L : CLevel) (w : L.α) (l : CNum) (hl : Complex.exp l.val = L.sem w)

/-- `n l - Σ mⱼ zⱼ`, computed. -/
def logDiff (r : ℕ × List ℤ) : CNum :=
  .of (((CSeq.const (r.1, 0)).mul l.f).add (L.num (dotCode L.O r.2 L.gs)).f.neg)
    ⟨_, ((CSeq.to_const _).mul l.to_val).add (L.num _).to_val.neg⟩

lemma val_logDiff (r : ℕ × List ℤ) : (logDiff L l r).val = r.1 * l.val - zdot r.2 L.zs := by
  refine (CNum.val_of (((CSeq.to_const _).mul l.to_val).add (L.num _).to_val.neg)).trans ?_
  have := sem_dotCode r.2 L.gs
  rw [CLevel.sem] at this
  rw [this, CLevel.zs, sub_eq_add_neg]; simp

/-- The test of `n l = Σ mⱼ zⱼ`: exactly for the exponentials and roughly for the numbers. The powers are
only computed if the balls leave it open. It gives `X - (Σ mⱼ zⱼ) / n`. -/
def logTest (r : ℕ × List ℤ) : Option (GPoly L.α) :=
  if 0 < r.1 ∧ r.2.length = L.gs.length then
    if (logDiff L l r).f.sep (prec 1) = true then none else
    if L.O.isZero (L.O.add (CodeEval.powC L.O w r.1) (L.O.neg (prodCode L.O r.2 L.gs))) = true ∧
      (logDiff L l r).small = true
    then some (binom L.O 1 (L.O.mul (dotCode L.O r.2 L.gs) (L.O.inv (L.O.natCast r.1)))) else none
  else none

include hl in
lemma logTest_iff (r : ℕ × List ℤ) :
    (logTest L w l r).isSome = true ↔
      0 < r.1 ∧ r.2.length = L.gs.length ∧ (r.1 : ℂ) * l.val = zdot r.2 L.zs := by
  have h1 : L.O.isZero (L.O.add (CodeEval.powC L.O w r.1) (L.O.neg (prodCode L.O r.2 L.gs))) = true ↔
      Complex.exp (logDiff L l r).val = 1 := by
    rw [CLevel.isZero_iff, val_logDiff, Complex.exp_sub, div_eq_one_iff_eq (Complex.exp_ne_zero _),
      Complex.exp_nat_mul, hl]
    simp [sem_powC, sem_prodCode r.2 (gs := L.gs) fun _ h ↦ h, CLevel.zs, ← sub_eq_add_neg,
      sub_eq_zero]
  have h2 : (r.1 : ℂ) * l.val = zdot r.2 L.zs ↔ Complex.exp (logDiff L l r).val = 1 ∧
      (logDiff L l r).small = true := by
    rw [← sub_eq_zero, ← val_logDiff]
    exact ⟨fun h ↦ ⟨by simp [h], (small_iff (by simp [h])).2 h⟩, fun h ↦ (small_iff h.1).1 h.2⟩
  have h3 : (logDiff L l r).f.sep (prec 1) = true → ¬(r.1 : ℂ) * l.val = zdot r.2 L.zs := fun h h' ↦
    (logDiff L l r).to_val.ne_of_sep h (by rw [val_logDiff, h', sub_self])
  rw [logTest]
  split_ifs with g1 g2 g3
  · simp [h3 g2]
  · simp [g1, h2, ← h1, g3]
  · simp only [h2, ← h1, g3, and_false, Option.isSome_none, Bool.false_eq_true]
  · simp only [← and_assoc, g1, false_and, Option.isSome_none, Bool.false_eq_true]

/-- The search for `l`. -/
def logRel (hS : Statement) (G : Guess) : Rel L l where
  rel := searchStep (G l.f (L.gs.map fun g ↦ (L.num g.1).f)) (logTest L w l)
  root i P h := by
    obtain ⟨r, h⟩ := test_of_searchStep h
    obtain ⟨hn, -, hr⟩ := (logTest_iff L w l hl r).1 (by simp [h])
    rw [logTest] at h
    split_ifs at h
    cases h
    have hn' : (r.1 : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
    rw [IsRel, CLevel.ev, toPoly_binom one_pos, pow_one]
    refine ⟨(irreducible_X_sub_C _).squarefree, ?_⟩
    have := sem_dotCode r.2 L.gs
    rw [← CLevel.zs, ← hr] at this
    simp only [eval_sub, eval_X, eval_C, CLevel.sem_mul, CLevel.sem_inv, CLevel.sem_natCast, this]
    field_simp
    ring
  ex c h0 hc := by
    have hx := CLevel.mem_of_root L.sem_mem c h0 hc
    obtain ⟨n, ms, hn, hlen, h⟩ := exists_relation hS L.tower_zs hx (hl ▸ L.sem_mem w)
    exact exists_searchStep _ (r := (n, ms))
      ((logTest_iff L w l hl _).2 ⟨hn, by simpa [CLevel.zs] using hlen, h⟩)

/-- **A level with a code for the logarithm `l` of `w`.** -/
def adjoinLog (hS : Statement) (G : Guess) : Ext L l.val :=
  (logRel L w l hl hS G).adjoin (.gen, .up w) (by simp [hl])
    (.inr (by simpa [hl] using L.sem_mem w))
    (subset_AC _ ⟨_, List.mem_cons_self, .inl (by simp)⟩)

end Log

end VerifiedRisch.ExpLog
