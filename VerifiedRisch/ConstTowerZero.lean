import VerifiedRisch.ConstTowerSem

/-!
# A zero test on the tower of constants, assuming Schanuel's conjecture

`Tower.zeroVerdict T e` reads the constant `e` into the tower `T` and tests its code for `0` in the
tower's field: `none` when the tower fails its check or has no code for `e`. Assuming Schanuel's
conjecture, the tower embeds into `ℂ` with each parameter sent to its value, the code of `e` is sent to
`e` (`Tower.code_val`), and an embedding of fields is injective. So a verdict is right both ways:
`true` means `e = 0` and `false` means `e ≠ 0`.

Every verdict theorem here takes the conjecture as an explicit hypothesis `hS : RTB.Schanuel.Statement`,
so that the dependence is visible. The standalone zero test `CExpr.isZero` proves `≠ 0` by digits instead,
with no such hypothesis on its verdicts.
-/

namespace VerifiedRisch.CTower

open RTB.Schanuel

namespace Tower

variable {β : Type}

/-- **The tower's verdict on a constant**: whether its code is `0`, if the tower passes its check and
has a code for it. -/
def zeroVerdict (T : Tower β) (e : CExpr) : Option Bool :=
  if T.check then (T.code e).map (ops T.P T.r).O.isZero else none

variable {T : Tower β} {ω : ℕ → ℂ} {M0 : Model T.P}

/-- The embedding is injective: a code is sent to `0` only if it is `0`. -/
lemma V_eq_zero_iff (hS : Statement) (hs : T.Sound ω M0) (c : PT β T.r) :
    V hS hs c = 0 ↔ (ops T.P T.r).O.isZero c = true := by
  rw [V, Model.val, map_eq_zero_iff _ (RingHom.injective _)]
  exact (CField.isZero_iff _ c).symm

/-- **The code of a constant is `0` exactly when the constant is**, assuming Schanuel's conjecture. -/
theorem code_isZero_iff (hS : Statement) (hs : T.Sound ω M0) {e : CExpr} {c : PT β T.r}
    (h : T.code e = some c) : (ops T.P T.r).O.isZero c = true ↔ e.val = 0 := by
  rw [← V_eq_zero_iff hS hs, code_val hS hs e h]

/-- **The verdict is right**, assuming Schanuel's conjecture: `true` means `e = 0`, `false` means
`e ≠ 0`. The tower's soundness may use its check. -/
theorem zeroVerdict_spec (hS : Statement) (hs : T.check = true → T.Sound ω M0) {e : CExpr} {b : Bool}
    (h : T.zeroVerdict e = some b) : b = true ↔ e.val = 0 := by
  unfold zeroVerdict at h
  split_ifs at h with hc
  obtain ⟨c, hce, rfl⟩ := Option.map_eq_some_iff.1 h
  exact code_isZero_iff hS (hs hc) hce

end Tower

/-- **The zero test on the tower over `ℚ`**: `some true` for `0`, `some false` for not `0`. -/
def zeroQ (e : CExpr) : Option Bool := (towerQ [e]).zeroVerdict e

/-- **The zero test on the tower over `ℚ` is right**, assuming Schanuel's conjecture. -/
theorem zeroQ_spec (hS : Statement) {e : CExpr} {b : Bool} (h : zeroQ e = some b) :
    b = true ↔ e.val = 0 :=
  Tower.zeroVerdict_spec hS (soundQ [e]) h

theorem zeroQ_eq_zero (hS : Statement) {e : CExpr} (h : zeroQ e = some true) : e.val = 0 :=
  (zeroQ_spec hS h).1 rfl

theorem zeroQ_ne_zero (hS : Statement) {e : CExpr} (h : zeroQ e = some false) : e.val ≠ 0 :=
  fun h0 ↦ Bool.false_ne_true ((zeroQ_spec hS h).2 h0)

section Nf

open CPoly Polynomial
open scoped VerifiedRisch.Nf

variable (f : CPoly ℚ) [Fact (Irreducible (toPoly f))]

/-- **The zero test on the tower over `ℚ(θ)`**, `θ` the class of `X` modulo `f`, of degree `d`, with
`θ = a^(1/n)`, and `im` the code of `i` if `i` lies in `ℚ(θ)`. -/
def zeroNf (d : ℕ) (a : ℚ) (n : ℕ) (im : Option (NFK.NF f)) (e : CExpr) : Option Bool :=
  (mkTower (Nf.nfOps f) (fun b ↦ b.1) (NFK.mk f) d [(a, n, Nf.theta f)] im [e]).zeroVerdict e

/-- **The zero test on the tower over `ℚ(θ)` is right**, assuming Schanuel's conjecture, for `θ` a root of
`f` in `ℂ` equal to `exp (log a / n)`. -/
theorem zeroNf_spec (hS : Statement) (θ : ℂ) (hθ : aeval θ (toPoly f) = 0) {a : ℚ} {n d : ℕ}
    (hn : 0 < n) (hθ' : θ = Complex.exp (Complex.log a / n)) (hd : (toPoly f).natDegree = d)
    (im : Option (NFK.NF f)) (him : ∀ ι, im = some ι → (modelNf f θ hθ).val ι = Complex.I)
    {e : CExpr} {b : Bool} (h : zeroNf f d a n im e = some b) : b = true ↔ e.val = 0 :=
  Tower.zeroVerdict_spec hS (soundNf f θ hθ hn hθ' hd im him [e]) h

end Nf

/-! ### Over `ℚ(i)` -/

/-- `X² + 1`. -/
def fI : CPoly ℚ := [1, 0, 1]

open CPoly Polynomial in
instance : Fact (Irreducible (toPoly fI)) := ⟨Kron.irredQ_sound fI (by decide +kernel)⟩

/-- The tower over `ℚ(i)`, with `i = exp (log(−1) / 2)`. -/
def towerI (es : List CExpr) : Tower (NFK.NF fI) :=
  mkTower (Nf.nfOps fI) (fun b ↦ b.1) (NFK.mk fI) 2 [(-1, 2, Nf.theta fI)] (some (Nf.theta fI)) es

open CPoly Polynomial in
lemma toPoly_fI : toPoly fI = X ^ 2 + C 1 := by
  simp [fI]; ring

open CPoly Polynomial in
lemma aeval_fI : aeval Complex.I (toPoly fI) = 0 := by
  rw [toPoly_fI]; simp

lemma I_eq_exp : Complex.I = Complex.exp (Complex.log ((-1 : ℚ) : ℂ) / ((2 : ℕ) : ℂ)) := by
  push_cast
  rw [Complex.log_neg_one, show (Real.pi : ℂ) * Complex.I / 2 = Real.pi / 2 * Complex.I by ring,
    Complex.exp_pi_div_two_mul_I]

open CPoly in
/-- **The tower over `ℚ(i)` means what it says** when it passes its computed checks. -/
theorem soundI (es : List CExpr) (h : (towerI es).check = true) :
    (towerI es).Sound (fun i ↦ Complex.I ^ i) (modelNf fI Complex.I aeval_fI) :=
  soundNf fI Complex.I aeval_fI (by norm_num) I_eq_exp
    (by rw [toPoly_fI]; exact Polynomial.natDegree_X_pow_add_C) _
    (fun ι hι ↦ by cases hι; rw [Nf.theta, modelNf_val_mk]; simp) es h

/-- **The zero test on the tower over `ℚ(i)`**, which knows `π = −i log(−1)`. -/
def zeroI (e : CExpr) : Option Bool := (towerI [e]).zeroVerdict e

/-- **The zero test on the tower over `ℚ(i)` is right**, assuming Schanuel's conjecture. -/
theorem zeroI_spec (hS : Statement) {e : CExpr} {b : Bool} (h : zeroI e = some b) :
    b = true ↔ e.val = 0 :=
  Tower.zeroVerdict_spec hS (soundI [e]) h

theorem zeroI_eq_zero (hS : Statement) {e : CExpr} (h : zeroI e = some true) : e.val = 0 :=
  (zeroI_spec hS h).1 rfl

theorem zeroI_ne_zero (hS : Statement) {e : CExpr} (h : zeroI e = some false) : e.val ≠ 0 :=
  fun h0 ↦ Bool.false_ne_true ((zeroI_spec hS h).2 h0)

/-! ### Over `ℚ(a^(1/n))`, with `a` and `n` read off the expression -/

/-- `Xⁿ − a`. -/
def xnSub (a : ℚ) (n : ℕ) : CPoly ℚ := -a :: CPoly.monomial (n - 1) 1

open CPoly Polynomial in
lemma toPoly_xnSub (a : ℚ) {n : ℕ} (hn : 0 < n) : toPoly (xnSub a n) = X ^ n - C a := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp [xnSub, pow_succ']; ring

open CPoly Polynomial in
/-- **The zero test on the tower over `ℚ(a^(1/n))`**, for the root `a^(1/n)` in the expression (one
rational `a`, integral, and `n` the least common denominator of its exponents), when `Xⁿ − a` is
irreducible (Kronecker's test); over `ℚ`, or else over `ℚ(i)`, when there is no root. -/
def zeroAuto (e : CExpr) : Option Bool :=
  match rootFor [e] with
  | none => (zeroQ e).orElse fun _ ↦ zeroI e
  | some (a, n) =>
    if h : a ≠ 0 ∧ 0 < n ∧ Kron.irredQ (xnSub a n) = true then
      haveI : Fact (Irreducible (toPoly (xnSub a n))) := ⟨Kron.irredQ_sound _ h.2.2⟩
      zeroNf (xnSub a n) n a n none e
    else none

open CPoly Polynomial in
/-- **The zero test with the base field read off the expression is right**, assuming Schanuel's
conjecture. -/
theorem zeroAuto_spec (hS : Statement) {e : CExpr} {b : Bool} (h : zeroAuto e = some b) :
    b = true ↔ e.val = 0 := by
  unfold zeroAuto at h
  split at h
  · cases hq : zeroQ e with
    | some b' =>
      rw [hq, Option.orElse_some, Option.some.injEq] at h
      subst h
      exact zeroQ_spec hS hq
    | none =>
      rw [hq, Option.orElse_none] at h
      exact zeroI_spec hS h
  · rename_i a n _
    split_ifs at h with hc
    haveI : Fact (Irreducible (toPoly (xnSub a n))) := ⟨Kron.irredQ_sound _ hc.2.2⟩
    have ha : ((a : ℚ) : ℂ) ≠ 0 := by exact_mod_cast hc.1
    have hn : ((n : ℕ) : ℂ) ≠ 0 := by exact_mod_cast hc.2.1.ne'
    refine zeroNf_spec (xnSub a n) hS (Complex.exp (Complex.log a / n)) ?_ hc.2.1 rfl ?_ none
      (fun ι hι ↦ by cases hι) h
    · rw [toPoly_xnSub a hc.2.1]
      simp only [map_sub, map_pow, aeval_X, aeval_C, eq_ratCast]
      rw [← Complex.exp_nat_mul, mul_div_cancel₀ _ hn, Complex.exp_log ha, sub_self]
    · rw [toPoly_xnSub a hc.2.1]; exact natDegree_X_pow_sub_C

theorem zeroAuto_eq_zero (hS : Statement) {e : CExpr} (h : zeroAuto e = some true) : e.val = 0 :=
  (zeroAuto_spec hS h).1 rfl

theorem zeroAuto_ne_zero (hS : Statement) {e : CExpr} (h : zeroAuto e = some false) : e.val ≠ 0 :=
  fun h0 ↦ Bool.false_ne_true ((zeroAuto_spec hS h).2 h0)

end VerifiedRisch.CTower
