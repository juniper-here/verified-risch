import VerifiedRisch.ConstLog

/-!
# A zero test for expressions with exponentials and logarithms

`CExpr` are expressions in Gaussian rationals, `+`, `-`, `·`, `⁻¹`, `exp` and `log` (the principal
logarithm, with `log 0 = 0` and `0⁻¹ = 0` as in Mathlib). That covers `π`, roots of rational and other
constants, and the trigonometric functions and their inverses at constants.

`CExpr.isZero hS G e` decides whether the value of `e` is `0` (`CExpr.isZero_iff`). `hS` is Schanuel's
conjecture; it is needed for termination only, since a Lean function has to be total. `G` suggests
relations and only affects the speed. `CExpr.isZeroRoots` decides the same for expressions whose
exponentials and logarithms are only roots, `exp (log a · q)` with rational `q`, without any conjecture
(`CExpr.isZeroRoots_iff`).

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

/-- A root adjoined earlier: codes `x`, `x'` for `exp (log a · q)` and its conjugate. -/
structure RootEntry (L : CLevel) where
  a : L.α
  q : ℚ
  x : L.α
  x' : L.α
  sem_x : L.sem x = Complex.exp (Complex.log (L.sem a) * q)
  sem_x' : L.sem x' = conj (L.sem x)

/-- The same entry in a larger level. -/
def RootEntry.map {L M : CLevel} (up : L.α → M.α) (h : ∀ a, M.sem (up a) = L.sem a)
    (r : RootEntry L) : RootEntry M :=
  ⟨up r.a, r.q, up r.x, up r.x', by rw [h, h, r.sem_x], by rw [h, h, r.sem_x']⟩

/-- A level over `L` with codes for a number and its conjugate, and the roots adjoined so far, so
that a root that occurs twice is adjoined once. -/
structure Out (L : CLevel) where
  lvl : CLevel
  up : L.α → lvl.α
  sem_up : ∀ a, lvl.sem (up a) = L.sem a
  c : lvl.α
  c' : lvl.α
  conj_c : lvl.sem c' = conj (lvl.sem c)
  roots : List (RootEntry lvl)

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
      rw [val_expNum, E.sem_up, o.conj_c, val_expNum, Complex.exp_conj]
    roots := o.roots.map (RootEntry.map (fun a ↦ E'.up (E.up a)) fun a ↦ by rw [E'.sem_up, E.sem_up]) }

lemma val_exp (hS : Statement) (G : Guess) (o : Out L) : (o.exp hS G).val = Complex.exp o.val := by
  simp only [val, exp]
  rw [Ext.sem_up, Ext.sem_c, val_expNum]

/-- Is the number real? -/
def cut (o : Out L) : Bool := o.lvl.O.isZero (o.lvl.O.add o.c (o.lvl.O.neg o.c'))

lemma cut_iff (o : Out L) : o.cut = true ↔ (o.lvl.num o.c).val.im = 0 := by
  rw [cut, CLevel.isZero_iff, CLevel.sem_add, CLevel.sem_neg, o.conj_c, ← sub_eq_add_neg, sub_eq_zero,
    eq_comm, Complex.conj_eq_iff_im]; rfl

/-- The logarithm of a nonzero number of a level, computed. -/
def logC (o : Out L) (h0 : o.lvl.sem o.c ≠ 0) : CNum := logNum (o.lvl.num o.c) o.cut h0 o.cut_iff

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
        exact E'.sem_c.trans (val_conj _)
      roots := o.roots.map (RootEntry.map (fun a ↦ E'.up (E.up a)) fun a ↦ by rw [E'.sem_up, E.sem_up]) }

lemma val_log (hS : Statement) (G : Guess) (o : Out L) : (o.log hS G).val = Complex.log o.val := by
  unfold log
  split_ifs with h
  · have h0 : o.val = 0 := (o.lvl.isZero_iff _).1 h
    rw [h0, Complex.log_zero]; exact h0
  · simp only [val]
    rw [Ext.sem_up, Ext.sem_c, val_logC, val]

/-- `exp (q l)`, computed. -/
def rootNum (l : CNum) (q : ℚ) : CNum :=
  .mk' ((CSeq.const (q, 0)).mul l.f).exp.round ⟨_, ((CSeq.to_const _).mul l.to_val).exp.round⟩

lemma val_rootNum (l : CNum) (q : ℚ) : (rootNum l q).val = Complex.exp (q * l.val) :=
  (CNum.val_mk' ((CSeq.to_const _).mul l.to_val).exp.round).trans (by rw [QI.toC_rat])

lemma exp_mul_pow (l : ℂ) (q : ℚ) : Complex.exp (q * l) ^ q.den = Complex.exp l ^ q.num := by
  rw [← Complex.exp_nat_mul, ← Complex.exp_int_mul, ← mul_assoc]
  congr 2
  exact_mod_cast (mul_comm (q.den : ℚ) q).trans (Rat.mul_den_eq_num q)

/-- A new root of `Xⁿ = wᵖ` for the nonzero number `w` of `o`. For `w > 0` the root is real and is its
own conjugate. -/
def rpowNew (o : Out L) (q : ℚ) (h0 : o.lvl.sem o.c ≠ 0) : Out o.lvl :=
    let x := rootNum (o.logC h0) q
    have hx : x.val ^ q.den = o.lvl.sem o.c ^ q.num := by
      rw [val_rootNum, exp_mul_pow, exp_logC]
    let E := adjoinRoot o.lvl o.c q x hx h0
    if hp : o.cut = true ∧ dir (o.lvl.num o.c) o.cut h0 o.cut_iff = (1, 0) then
      { lvl := E.lvl
        up := E.up
        sem_up := E.sem_up
        c := E.c
        c' := E.c
        conj_c := by
          have hs := (dir_spec (o.lvl.num o.c) o.cut h0 o.cut_iff).2.1
          rw [hp.2] at hs
          have him := (o.cut_iff).1 hp.1
          have hre : 0 < (o.lvl.sem o.c).re := by
            simp only [QI.inv, QI.toC] at hs; norm_num at hs; exact hs
          have harg : (o.lvl.sem o.c).arg ≠ Real.pi := fun h' ↦ by
            rw [Complex.arg_eq_pi_iff] at h'; linarith [h'.1]
          have hc : conj (o.lvl.sem o.c) = o.lvl.sem o.c := Complex.conj_eq_iff_im.2 him
          rw [E.sem_c, val_rootNum, val_logC, ← Complex.exp_conj, map_mul, map_ratCast]
          change _ = Complex.exp (_ * conj (Complex.log (o.lvl.sem o.c)))
          rw [← Complex.log_conj _ harg, hc]; rfl
        roots := [] }
    else
      let E' := adjoinRoot E.lvl (E.up o.c') q x.conj (by
        rw [val_conj, ← map_pow, hx, E.sem_up, o.conj_c, map_zpow₀]) (by
        rw [E.sem_up, o.conj_c]; exact (map_ne_zero _).2 h0)
      { lvl := E'.lvl
        up := fun a ↦ E'.up (E.up a)
        sem_up := fun a ↦ by rw [E'.sem_up, E.sem_up]
        c := E'.up E.c
        c' := E'.c
        conj_c := by rw [E'.sem_up, E.sem_c, E'.sem_c, val_conj]
        roots := [] }

lemma val_rpowNew (o : Out L) (q : ℚ) (h0 : o.lvl.sem o.c ≠ 0) :
    (o.rpowNew q h0).val = Complex.exp (Complex.log o.val * q) := by
  unfold rpowNew
  rw [apply_dite Out.val]
  split_ifs
  · simp only [val]; rw [Ext.sem_c, val_rootNum, val_logC, mul_comm]; rfl
  · simp only [val]; rw [Ext.sem_up, Ext.sem_c, val_rootNum, val_logC, mul_comm]; rfl

/-- Is `r` a root `exp (log w · q)` of the number `w` of `o`? -/
def isEntry (o : Out L) (q : ℚ) (r : RootEntry o.lvl) : Bool :=
  r.q == q && o.lvl.O.isZero (o.lvl.O.add r.a (o.lvl.O.neg o.c))

/-- `exp (log w · q)` for the number `w` of `o`: a root adjoined before, or a new root of `Xⁿ = wᵖ`
(`q = p / n`); `1` if `w = 0`. -/
def rpow (o : Out L) (q : ℚ) : Out L :=
  match hr : o.roots.find? (o.isEntry q) with
  | some r => { o with c := r.x, c' := r.x', conj_c := r.sem_x' }
  | none =>
    if h : o.lvl.O.isZero o.c = true then
      { o with
        c := o.lvl.O.one
        c' := o.lvl.O.one
        conj_c := by rw [CLevel.sem_one, map_one] }
    else
      have h0 : o.lvl.sem o.c ≠ 0 := fun h' ↦ h ((o.lvl.isZero_iff _).2 h')
      let n := o.rpowNew q h0
      { lvl := n.lvl
        up := fun a ↦ n.up (o.up a)
        sem_up := fun a ↦ by rw [n.sem_up, o.sem_up]
        c := n.c
        c' := n.c'
        conj_c := n.conj_c
        roots := ⟨n.up o.c, q, n.c, n.c', by rw [n.sem_up]; exact val_rpowNew o q h0, n.conj_c⟩ ::
          o.roots.map (RootEntry.map n.up n.sem_up) }

/-- `q` times the number, for a code `k` of the rational `q`. -/
def smulQ (o : Out L) (q : ℚ) (k : L.α) (hk : L.sem k = q) : Out L :=
  { o with
    c := o.lvl.O.mul (o.up k) o.c
    c' := o.lvl.O.mul (o.up k) o.c'
    conj_c := by rw [CLevel.sem_mul, CLevel.sem_mul, o.sem_up, o.conj_c, hk, map_mul, map_ratCast] }

lemma val_smulQ (o : Out L) (q : ℚ) (k : L.α) (hk : L.sem k = q) :
    (o.smulQ q k hk).val = q * o.val := by
  simp only [smulQ, val]; rw [CLevel.sem_mul, o.sem_up, hk]

/-- The degree of the roots adjoined so far, roughly. -/
def rootDeg (o : Out L) : ℕ := (o.roots.map fun r ↦ r.q.den).prod

lemma val_rpow (o : Out L) (q : ℚ) : (o.rpow q).val = Complex.exp (Complex.log o.val * q) := by
  unfold rpow
  split
  · rename_i r hr
    have h := List.find?_some hr
    simp only [isEntry, Bool.and_eq_true, beq_iff_eq, CLevel.isZero_iff, CLevel.sem_add,
      CLevel.sem_neg, ← sub_eq_add_neg, sub_eq_zero] at h
    simp only [val]; rw [r.sem_x, h.2, h.1]
  · split_ifs with h
    · have h0 : o.lvl.sem o.c = 0 := (o.lvl.isZero_iff _).1 h
      simp only [val]
      rw [CLevel.sem_one, h0, Complex.log_zero, zero_mul, Complex.exp_zero]
    · exact val_rpowNew o q _

end Out

/-- Expressions built from Gaussian rationals with the field operations and the powers `a ^ q =
exp (log a · q)` with rational `q`: algebraic numbers, for which no exponential or logarithm is adjoined. -/
def _root_.VerifiedRisch.CExpr.RootsOnly : CExpr → Prop
  | .num _ => True
  | .add a b => a.RootsOnly ∧ b.RootsOnly
  | .neg a => a.RootsOnly
  | .mul a b => a.RootsOnly ∧ b.RootsOnly
  | .inv a => a.RootsOnly
  | .exp (.mul (.log a) (.num q)) => q.2 = 0 ∧ a.RootsOnly
  | .exp _ => False
  | .log _ => False

instance _root_.VerifiedRisch.CExpr.decRootsOnly : (e : CExpr) → Decidable e.RootsOnly
  | .num _ => .isTrue trivial
  | .add a b | .mul a b => @instDecidableAnd _ _ (decRootsOnly a) (decRootsOnly b)
  | .neg a | .inv a => decRootsOnly a
  | .exp (.mul (.log a) (.num q)) =>
    @instDecidableAnd _ _ (inferInstanceAs (Decidable (q.2 = 0))) (decRootsOnly a)
  | .log _
  | .exp (.num _) | .exp (.add _ _) | .exp (.neg _) | .exp (.inv _) | .exp (.exp _) | .exp (.log _)
  | .exp (.mul (.num _) _) | .exp (.mul (.add _ _) _) | .exp (.mul (.neg _) _)
  | .exp (.mul (.mul _ _) _) | .exp (.mul (.inv _) _) | .exp (.mul (.exp _) _)
  | .exp (.mul (.log _) (.add _ _)) | .exp (.mul (.log _) (.neg _)) | .exp (.mul (.log _) (.mul _ _))
  | .exp (.mul (.log _) (.inv _)) | .exp (.mul (.log _) (.exp _)) | .exp (.mul (.log _) (.log _)) =>
    .isFalse id

/-- A level over `L` with codes for the value of `e` and its conjugate; `emb` gives the codes of
Gaussian rationals in `L`. `exp (log a · q)` with rational `q` is adjoined as a root of `Xⁿ = aᵖ`. Schanuel's
conjecture is needed only for the other exponentials and logarithms. -/
def compile (G : Guess) : (e : CExpr) → Statement ∨ e.RootsOnly → (L : CLevel) → (emb : QI → L.α) →
    (∀ q, L.sem (emb q) = q.toC) → List (RootEntry L) → Option (PLift Statement) → Out L
  | .num q, _, L, emb, h, R, S =>
    ⟨L, id, fun _ ↦ rfl, emb q, emb (q.1, -q.2), by rw [h, h, QI.toC_conj], R⟩
  | .add a b, hS, L, emb, h, R, S =>
    let A := compile G a (hS.imp_right And.left) L emb h R S
    let B := compile G b (hS.imp_right And.right) A.lvl (fun q ↦ A.up (emb q)) (fun q ↦ by
      rw [A.sem_up, h]) A.roots S
    { lvl := B.lvl
      up := fun a ↦ B.up (A.up a)
      sem_up := fun a ↦ by rw [B.sem_up, A.sem_up]
      c := B.lvl.O.add (B.up A.c) B.c
      c' := B.lvl.O.add (B.up A.c') B.c'
      conj_c := by simp only [CLevel.sem_add, B.sem_up, A.conj_c, B.conj_c, map_add]
      roots := B.roots }
  | .neg a, hS, L, emb, h, R, S =>
    let A := compile G a hS L emb h R S
    { A with
      c := A.lvl.O.neg A.c
      c' := A.lvl.O.neg A.c'
      conj_c := by simp only [CLevel.sem_neg, A.conj_c, map_neg] }
  | .mul a b, hS, L, emb, h, R, S =>
    let A := compile G a (hS.imp_right And.left) L emb h R S
    let B := compile G b (hS.imp_right And.right) A.lvl (fun q ↦ A.up (emb q)) (fun q ↦ by
      rw [A.sem_up, h]) A.roots S
    { lvl := B.lvl
      up := fun a ↦ B.up (A.up a)
      sem_up := fun a ↦ by rw [B.sem_up, A.sem_up]
      c := B.lvl.O.mul (B.up A.c) B.c
      c' := B.lvl.O.mul (B.up A.c') B.c'
      conj_c := by simp only [CLevel.sem_mul, B.sem_up, A.conj_c, B.conj_c, map_mul]
      roots := B.roots }
  | .inv a, hS, L, emb, h, R, S =>
    let A := compile G a hS L emb h R S
    { A with
      c := A.lvl.O.inv A.c
      c' := A.lvl.O.inv A.c'
      conj_c := by simp only [CLevel.sem_inv, A.conj_c, map_inv₀] }
  | .exp (.mul (.log a) (.num q)), hS, L, emb, h, R, S =>
    if hq : q.2 = 0 then
      let o := compile G a (hS.imp_right And.right) L emb h R S
      match S with
      | some ⟨hS'⟩ =>
        -- given the conjecture, only a first square root is adjoined directly: through its logarithm
        -- the search finds relations between roots (`∛20 = ∛4 ∛5`), which root levels do not
        -- (one that was adjoined before is used again)
        if 2 < o.rootDeg * q.1.den ∧ ¬o.roots.any (o.isEntry q.1) then
          ((o.log hS' G).smulQ q.1 (emb (q.1, 0)) (by rw [h, QI.toC_rat])).exp hS' G
        else o.rpow q.1
      | none => o.rpow q.1
    else
      have hS' : Statement := hS.resolve_right fun h' ↦ hq h'.1
      (compile G (.mul (.log a) (.num q)) (.inl hS') L emb h R S).exp hS' G
  | .exp (a@(.num _)), hS, L, emb, h, R, S
  | .exp (a@(.add _ _)), hS, L, emb, h, R, S
  | .exp (a@(.neg _)), hS, L, emb, h, R, S
  | .exp (a@(.inv _)), hS, L, emb, h, R, S
  | .exp (a@(.exp _)), hS, L, emb, h, R, S
  | .exp (a@(.log _)), hS, L, emb, h, R, S
  | .exp (a@(.mul (.num _) _)), hS, L, emb, h, R, S
  | .exp (a@(.mul (.add _ _) _)), hS, L, emb, h, R, S
  | .exp (a@(.mul (.neg _) _)), hS, L, emb, h, R, S
  | .exp (a@(.mul (.mul _ _) _)), hS, L, emb, h, R, S
  | .exp (a@(.mul (.inv _) _)), hS, L, emb, h, R, S
  | .exp (a@(.mul (.exp _) _)), hS, L, emb, h, R, S
  | .exp (a@(.mul (.log _) (.add _ _))), hS, L, emb, h, R, S
  | .exp (a@(.mul (.log _) (.neg _))), hS, L, emb, h, R, S
  | .exp (a@(.mul (.log _) (.mul _ _))), hS, L, emb, h, R, S
  | .exp (a@(.mul (.log _) (.inv _))), hS, L, emb, h, R, S
  | .exp (a@(.mul (.log _) (.exp _))), hS, L, emb, h, R, S
  | .exp (a@(.mul (.log _) (.log _))), hS, L, emb, h, R, S =>
    (compile G a (.inl (hS.resolve_right id)) L emb h R S).exp (hS.resolve_right id) G
  | .log a, hS, L, emb, h, R, S =>
    (compile G a (.inl (hS.resolve_right id)) L emb h R S).log (hS.resolve_right id) G

theorem val_compile (G : Guess) : (e : CExpr) → (hS : Statement ∨ e.RootsOnly) → (L : CLevel) →
    (emb : QI → L.α) → (h : ∀ q, L.sem (emb q) = q.toC) → (R : List (RootEntry L)) →
    (S : Option (PLift Statement)) → (compile G e hS L emb h R S).val = e.val
  | .num q, _, L, emb, h, R, S => by rw [compile]; exact h q
  | .add a b, hS, L, emb, h, R, S => by
    rw [compile]
    refine (CLevel.sem_add _ _).trans (congrArg₂ _ ?_ (val_compile G b _ _ _ _ _ _))
    exact (Out.sem_up _ _).trans (val_compile G a _ L emb h R S)
  | .neg a, hS, L, emb, h, R, S => by
    rw [compile]; exact (CLevel.sem_neg _).trans (congrArg _ (val_compile G a hS L emb h R S))
  | .mul a b, hS, L, emb, h, R, S => by
    rw [compile]
    refine (CLevel.sem_mul _ _).trans (congrArg₂ _ ?_ (val_compile G b _ _ _ _ _ _))
    exact (Out.sem_up _ _).trans (val_compile G a _ L emb h R S)
  | .inv a, hS, L, emb, h, R, S => by
    rw [compile]; exact (CLevel.sem_inv _).trans (congrArg _ (val_compile G a hS L emb h R S))
  | .exp (.mul (.log a) (.num q)), hS, L, emb, h, R, S => by
    rw [compile]
    split_ifs with hq
    · obtain ⟨q1, q2⟩ := q
      simp only at hq; subst hq
      have hv := val_compile G a (hS.imp_right And.right) L emb h R S
      have hq1 : QI.toC (q1, 0) = q1 := QI.toC_rat q1
      simp only [CExpr.val, hq1]
      split
      · split_ifs
        · rw [Out.val_exp, Out.val_smulQ, Out.val_log, hv, mul_comm]
        · rw [Out.val_rpow, hv]
      · rw [Out.val_rpow, hv]
    · exact (Out.val_exp _ G _).trans (congrArg _ (val_compile G _ _ L emb h R S))
  | .exp (a@(.num _)), hS, L, emb, h, R, S
  | .exp (a@(.add _ _)), hS, L, emb, h, R, S
  | .exp (a@(.neg _)), hS, L, emb, h, R, S
  | .exp (a@(.inv _)), hS, L, emb, h, R, S
  | .exp (a@(.exp _)), hS, L, emb, h, R, S
  | .exp (a@(.log _)), hS, L, emb, h, R, S
  | .exp (a@(.mul (.num _) _)), hS, L, emb, h, R, S
  | .exp (a@(.mul (.add _ _) _)), hS, L, emb, h, R, S
  | .exp (a@(.mul (.neg _) _)), hS, L, emb, h, R, S
  | .exp (a@(.mul (.mul _ _) _)), hS, L, emb, h, R, S
  | .exp (a@(.mul (.inv _) _)), hS, L, emb, h, R, S
  | .exp (a@(.mul (.exp _) _)), hS, L, emb, h, R, S
  | .exp (a@(.mul (.log _) (.add _ _))), hS, L, emb, h, R, S
  | .exp (a@(.mul (.log _) (.neg _))), hS, L, emb, h, R, S
  | .exp (a@(.mul (.log _) (.mul _ _))), hS, L, emb, h, R, S
  | .exp (a@(.mul (.log _) (.inv _))), hS, L, emb, h, R, S
  | .exp (a@(.mul (.log _) (.exp _))), hS, L, emb, h, R, S
  | .exp (a@(.mul (.log _) (.log _))), hS, L, emb, h, R, S => by
    rw [compile]; exact (Out.val_exp _ G _).trans (congrArg _ (val_compile G _ _ L emb h R S))
  | .log a, hS, L, emb, h, R, S => by
    rw [compile]; exact (Out.val_log _ G _).trans (congrArg _ (val_compile G a _ L emb h R S))

end ExpLog

namespace CExpr

/-- The zero test, given Schanuel's conjecture or an expression made of roots only. -/
def isZeroWith (G : Guess) (e : CExpr) (hS : Statement ∨ e.RootsOnly) (S : Option (PLift Statement)) :
    Bool :=
  let o := compile G e hS base id sem_base [] S
  o.lvl.O.isZero o.c

theorem isZeroWith_iff (G : Guess) (e : CExpr) (hS : Statement ∨ e.RootsOnly)
    (S : Option (PLift Statement)) : e.isZeroWith G hS S = true ↔ e.val = 0 := by
  rw [isZeroWith, CLevel.isZero_iff, ← val_compile G e hS base id sem_base [] S]; rfl

/-- **The zero test**: is the value of `e` equal to `0`? -/
def isZero (hS : Statement) (G : Guess) (e : CExpr) : Bool := e.isZeroWith G (.inl hS) (some ⟨hS⟩)

/-- **The zero test is correct.** -/
theorem isZero_iff (hS : Statement) (G : Guess) (e : CExpr) : e.isZero hS G = true ↔ e.val = 0 :=
  isZeroWith_iff G e _ _

/-- **The zero test for algebraic numbers**, without any conjecture and without a search. -/
def isZeroRoots (e : CExpr) (h : e.RootsOnly) : Bool := e.isZeroWith (fun _ _ _ ↦ []) (.inr h) none

theorem isZeroRoots_iff (e : CExpr) (h : e.RootsOnly) : e.isZeroRoots h = true ↔ e.val = 0 :=
  isZeroWith_iff _ e _ _

end CExpr

end VerifiedRisch
