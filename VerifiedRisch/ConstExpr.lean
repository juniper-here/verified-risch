import VerifiedRisch.ConstLog

/-!
# A zero test for expressions with exponentials and logarithms

`CExpr` are expressions in Gaussian rationals, `+`, `-`, `·`, `⁻¹`, `exp` and `log` (the principal
logarithm, with `log 0 = 0` and `0⁻¹ = 0` as in Mathlib). That covers `π`, roots of rational and other
constants, and the trigonometric functions and their inverses at constants.

`CExpr.isZero hS G e` decides whether the value of `e` is `0` (`CExpr.isZero_iff`). `hS` is Schanuel's
conjecture; it is needed for termination only, since a Lean function has to be total. `G` suggests
relations and only affects the speed.

`compile` builds a level with a code for the value and one for its complex conjugate. The second
decides whether the argument of a logarithm is real.
-/

open RTB.Schanuel ComplexConjugate

namespace VerifiedRisch

open ExpLog

/-- Constants built from Gaussian rationals with the field operations, `exp` and `log`. -/
inductive CExpr where
  | num (q : QI)
  | add (a b : CExpr)
  | neg (a : CExpr)
  | mul (a b : CExpr)
  | inv (a : CExpr)
  | exp (a : CExpr)
  | log (a : CExpr)

namespace CExpr

/-- The value. -/
noncomputable def val : CExpr → ℂ
  | num q => q.toC
  | add a b => a.val + b.val
  | neg a => -a.val
  | mul a b => a.val * b.val
  | inv a => a.val⁻¹
  | exp a => Complex.exp a.val
  | log a => Complex.log a.val

end CExpr

namespace ExpLog

lemma _root_.VerifiedRisch.QI.toC_conj (q : QI) : QI.toC (q.1, -q.2) = conj (QI.toC q) := by
  apply Complex.ext <;> simp [QI.toC]

lemma _root_.VerifiedRisch.CSeq.To.conj {f : CSeq} {x : ℂ} (h : f.To x) :
    CSeq.To (fun k ↦ (f k).map fun b ↦ ((b.1.1, -b.1.2), b.2)) (conj x) := by
  obtain ⟨g, hg, hb⟩ := h.2
  refine ⟨fun k c hc ↦ ?_, g, hg, ?_⟩
  · obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.1 hc
    rw [QI.toC_conj, ← map_sub, Complex.norm_conj]
    exact h.1 k b hb
  · filter_upwards [hb] with k ⟨b, hb, hr⟩
    exact ⟨((b.1.1, -b.1.2), b.2), by rw [hb]; rfl, hr⟩

/-- The complex conjugate, computed. -/
def _root_.VerifiedRisch.CNum.conj (a : CNum) : CNum :=
  .mk' (fun k ↦ (a.f k).map fun b ↦ ((b.1.1, -b.1.2), b.2)) ⟨_, a.to_val.conj⟩

lemma val_conj (a : CNum) : a.conj.val = conj a.val := CNum.val_mk' a.to_val.conj

/-- A level over `L` with codes for a number and its conjugate. -/
structure Out (L : CLevel) where
  lvl : CLevel
  up : L.α → lvl.α
  sem_up : ∀ a, lvl.sem (up a) = L.sem a
  c : lvl.α
  c' : lvl.α
  conj_c : lvl.sem c' = conj (lvl.sem c)

namespace Out

variable {L : CLevel}

/-- The number. -/
noncomputable def val (o : Out L) : ℂ := o.lvl.sem o.c

/-- Adjoin `exp` of a number and of its conjugate. -/
def exp (hS : Statement) (G : Guess) (o : Out L) : Out L :=
  let E := adjoinExp o.lvl o.c hS G
  let E' := adjoinExp E.lvl (E.up o.c') hS G
  { lvl := E'.lvl
    up := fun a ↦ E'.up (E.up (o.up a))
    sem_up := fun a ↦ by rw [E'.sem_up, E.sem_up, o.sem_up]
    c := E'.up E.c
    c' := E'.c
    conj_c := by
      refine Eq.trans ?_ (congrArg conj ((E'.sem_up _).trans E.sem_c)).symm
      refine E'.sem_c.trans ?_
      rw [val_expNum, E.sem_up, o.conj_c, val_expNum, Complex.exp_conj] }

lemma val_exp (hS : Statement) (G : Guess) (o : Out L) : (o.exp hS G).val = Complex.exp o.val := by
  simp only [val, exp]
  rw [Ext.sem_up, Ext.sem_c, val_expNum]

/-- The logarithm of a nonzero number of a level, computed. -/
def logC (o : Out L) (h0 : o.lvl.sem o.c ≠ 0) : CNum :=
  logNum (o.lvl.num o.c) (o.lvl.O.isZero (o.lvl.O.add o.c (o.lvl.O.neg o.c'))) h0 (by
    rw [CLevel.isZero_iff, CLevel.sem_add, CLevel.sem_neg, o.conj_c, ← sub_eq_add_neg, sub_eq_zero,
      eq_comm, Complex.conj_eq_iff_im]; rfl)

lemma val_logC (o : Out L) (h0 : o.lvl.sem o.c ≠ 0) : (o.logC h0).val = Complex.log o.val :=
  val_logNum _ _ _ _

lemma exp_logC (o : Out L) (h0 : o.lvl.sem o.c ≠ 0) :
    Complex.exp (o.logC h0).val = o.lvl.sem o.c := by rw [val_logC, val, Complex.exp_log h0]

/-- Adjoin the principal logarithm of a number and its conjugate. -/
def log (hS : Statement) (G : Guess) (o : Out L) : Out L :=
  if h : o.lvl.O.isZero o.c = true then
    { o with
      c' := o.c
      conj_c := by rw [(o.lvl.isZero_iff _).1 h, map_zero] }
  else
    have h0 : o.lvl.sem o.c ≠ 0 := fun h' ↦ h ((o.lvl.isZero_iff _).2 h')
    let E := adjoinLog o.lvl o.c (o.logC h0) (o.exp_logC h0) hS G
    let E' := adjoinLog E.lvl (E.up o.c') (o.logC h0).conj (by
      rw [val_conj, Complex.exp_conj, exp_logC, E.sem_up, o.conj_c]) hS G
    { lvl := E'.lvl
      up := fun a ↦ E'.up (E.up (o.up a))
      sem_up := fun a ↦ by rw [E'.sem_up, E.sem_up, o.sem_up]
      c := E'.up E.c
      c' := E'.c
      conj_c := by
        refine Eq.trans ?_ (congrArg conj ((E'.sem_up _).trans E.sem_c)).symm
        exact E'.sem_c.trans (val_conj _) }

lemma val_log (hS : Statement) (G : Guess) (o : Out L) : (o.log hS G).val = Complex.log o.val := by
  unfold log
  split_ifs with h
  · have h0 : o.val = 0 := (o.lvl.isZero_iff _).1 h
    rw [h0, Complex.log_zero]; exact h0
  · simp only [val]
    rw [Ext.sem_up, Ext.sem_c, val_logC, val]

end Out

/-- A level over `L` with codes for the value of `e` and its conjugate; `emb` gives the codes of
Gaussian rationals in `L`. -/
def compile (hS : Statement) (G : Guess) : CExpr → (L : CLevel) → (emb : QI → L.α) →
    (∀ q, L.sem (emb q) = q.toC) → Out L
  | .num q, L, emb, h =>
    ⟨L, id, fun _ ↦ rfl, emb q, emb (q.1, -q.2), by rw [h, h, QI.toC_conj]⟩
  | .add a b, L, emb, h =>
    let A := compile hS G a L emb h
    let B := compile hS G b A.lvl (fun q ↦ A.up (emb q)) fun q ↦ by rw [A.sem_up, h]
    { lvl := B.lvl
      up := fun a ↦ B.up (A.up a)
      sem_up := fun a ↦ by rw [B.sem_up, A.sem_up]
      c := B.lvl.O.add (B.up A.c) B.c
      c' := B.lvl.O.add (B.up A.c') B.c'
      conj_c := by simp only [CLevel.sem_add, B.sem_up, A.conj_c, B.conj_c, map_add] }
  | .neg a, L, emb, h =>
    let A := compile hS G a L emb h
    { A with
      c := A.lvl.O.neg A.c
      c' := A.lvl.O.neg A.c'
      conj_c := by simp only [CLevel.sem_neg, A.conj_c, map_neg] }
  | .mul a b, L, emb, h =>
    let A := compile hS G a L emb h
    let B := compile hS G b A.lvl (fun q ↦ A.up (emb q)) fun q ↦ by rw [A.sem_up, h]
    { lvl := B.lvl
      up := fun a ↦ B.up (A.up a)
      sem_up := fun a ↦ by rw [B.sem_up, A.sem_up]
      c := B.lvl.O.mul (B.up A.c) B.c
      c' := B.lvl.O.mul (B.up A.c') B.c'
      conj_c := by simp only [CLevel.sem_mul, B.sem_up, A.conj_c, B.conj_c, map_mul] }
  | .inv a, L, emb, h =>
    let A := compile hS G a L emb h
    { A with
      c := A.lvl.O.inv A.c
      c' := A.lvl.O.inv A.c'
      conj_c := by simp only [CLevel.sem_inv, A.conj_c, map_inv₀] }
  | .exp a, L, emb, h => (compile hS G a L emb h).exp hS G
  | .log a, L, emb, h => (compile hS G a L emb h).log hS G

theorem val_compile (hS : Statement) (G : Guess) (e : CExpr) : ∀ (L : CLevel) (emb : QI → L.α)
    (h : ∀ q, L.sem (emb q) = q.toC), (compile hS G e L emb h).val = e.val := by
  induction e with
  | num q => exact fun L emb h ↦ h q
  | add a b iha ihb =>
    intro L emb h
    refine (CLevel.sem_add _ _).trans (congrArg₂ _ ?_ (ihb _ _ _))
    exact (Out.sem_up _ _).trans (iha L emb h)
  | neg a ih => exact fun L emb h ↦ (CLevel.sem_neg _).trans (congrArg _ (ih L emb h))
  | mul a b iha ihb =>
    intro L emb h
    refine (CLevel.sem_mul _ _).trans (congrArg₂ _ ?_ (ihb _ _ _))
    exact (Out.sem_up _ _).trans (iha L emb h)
  | inv a ih => exact fun L emb h ↦ (CLevel.sem_inv _).trans (congrArg _ (ih L emb h))
  | exp a ih => exact fun L emb h ↦ (Out.val_exp hS G _).trans (congrArg _ (ih L emb h))
  | log a ih => exact fun L emb h ↦ (Out.val_log hS G _).trans (congrArg _ (ih L emb h))

end ExpLog

namespace CExpr

/-- **The zero test**: is the value of `e` equal to `0`? -/
def isZero (hS : Statement) (G : Guess) (e : CExpr) : Bool :=
  let o := compile hS G e base id sem_base
  o.lvl.O.isZero o.c

/-- **The zero test is correct.** -/
theorem isZero_iff (hS : Statement) (G : Guess) (e : CExpr) : e.isZero hS G = true ↔ e.val = 0 := by
  rw [isZero, CLevel.isZero_iff, ← val_compile hS G e base id sem_base]; rfl

end CExpr

end VerifiedRisch
