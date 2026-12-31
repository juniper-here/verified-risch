import VerifiedRisch.FlatCode
import VerifiedRisch.ParProj

/-!
# Constants that are worked out when they are asked for

`Lz R N` is a fraction in the atoms (`Fl R N`) that is computed only when its value is needed, together with its value at one point: the parameters are replaced by
integers, the roots stay. A value `≠ 0` at the point shows that the fraction is not `0` (`Lz.model`). So Euclid's algorithm for two polynomials without a common factor
(`gcdM`) never works out its remainders, whose coefficients are as large as resultants.
-/

open Polynomial Differential

namespace VerifiedRisch.Flat

open AntiderivCheck

/-! ### The point -/

/-- The integer for the atom `j`. -/
def ptVal (j : ℕ) : ℚ := 17 + 7 * j + 3 * j ^ 2

/-- The product of the integers with the exponents in `m`, whose first one belongs to the atom `j`. -/
def ptMono : ℕ → Mono → ℚ
  | _, [] => 1
  | j, e :: m => ptVal j ^ e * ptMono (j + 1) m

/-- `p` with integers for the atoms from `n` on. -/
def atPt (n : ℕ) (p : Poly) : Poly := p.map fun t ↦ (t.1 * ptMono n (t.2.drop n), t.2.take n)

section

variable {K : Type*} [Field K]

/-- The values `g` of the atoms before `n`, and integers for those before `N`. -/
def ptG (n N : ℕ) (g : ℕ → K) (j : ℕ) : K := if j < n then g j else if j < N then (ptVal j : K) else 0

variable {R : Rels} {n N : ℕ} {g g' : ℕ → K}

lemma RelVal.congr : ∀ {R : Rels}, (∀ j < R.length, g j = g' j) → RelVal R g → RelVal R g'
  | [], _, _ => trivial
  | r :: R, hg, h => ⟨h.1, h.2.1, by
      rw [← hg R.length (by simp), h.2.2.1]
      exact eval_congr (N := R.length + 1) (fun s hs ↦ (h.2.1 s hs).1) hg, RelVal.congr (fun j hj ↦ hg j (by simp; omega)) h.2.2.2⟩

lemma mono_append [CharZero K] : ∀ (a b : Mono) (g : ℕ → K), Mono.eval g (a ++ b) = Mono.eval g a * Mono.eval (fun j ↦ g (j + a.length)) b
  | [], b, g => by simp [Mono.eval]
  | e :: a, b, g => by
    rw [List.cons_append, Mono.eval, Mono.eval, mono_append a b, mul_assoc]
    congr 3

lemma ptMono_eval [CharZero K] : ∀ (m : Mono) (j : ℕ) (h : ℕ → K), (∀ i < m.length, h i = (ptVal (j + i) : K)) → Mono.eval h m = (ptMono j m : K)
  | [], _, _, _ => by simp [Mono.eval, ptMono]
  | e :: m, j, h, hh => by
    rw [Mono.eval, ptMono, ptMono_eval m (j + 1) _ fun i hi ↦ (hh (i + 1) (by simpa using hi)).trans (by congr 2; omega), hh 0 (by simp), Rat.cast_mul, Rat.cast_pow]
    rfl

/-- **The value at the point.** -/
lemma eval_atPt [CharZero K] {p : Poly} (hp : ∀ t ∈ p, t.2.length ≤ N) : Poly.eval (trunc n g) (atPt n p) = Poly.eval (ptG n N g) p := by
  unfold Poly.eval atPt
  rw [List.map_map]
  refine congrArg List.sum (List.map_congr_left fun t ht ↦ ?_)
  have h1 : Mono.eval (ptG n N g) t.2 = Mono.eval (trunc n g) (t.2.take n) * (ptMono n (t.2.drop n) : K) := by
    conv_lhs => rw [← List.take_append_drop n t.2, mono_append]
    refine congrArg₂ (· * ·) (mono_eval_congr n _ (by simp) fun j hj ↦ by rw [ptG, trunc, ite_eq_left hj, ite_eq_left hj]) ?_
    by_cases hn : t.2.length ≤ n
    · rw [List.drop_eq_nil_of_le hn]; simp [Mono.eval, ptMono]
    · refine ptMono_eval _ n _ fun i hi ↦ ?_
      rw [List.length_drop] at hi
      have := hp t ht
      rw [List.length_take, Nat.min_eq_left (by omega), ptG, ite_eq_right (by omega), ite_eq_left (by omega), add_comm]
  dsimp only [Function.comp]
  rw [h1]
  push_cast
  ring

variable [CharZero K]

omit [CharZero K] in
lemma Vals.cut (V : Vals R N g) (h : R.length ≤ N) : Vals R R.length (trunc R.length g) where
  rels := V.rels.congr fun j hj ↦ by rw [trunc, ite_eq_left hj]
  zero j hj := ite_eq_right (not_lt.2 hj)
  ne p hp hne := by
    rw [eval_congr (g' := g) (N := R.length) (fun t ht ↦ (hp.mono t ht).2.1) fun j hj ↦ by rw [trunc, ite_eq_left hj]]
    exact V.ne p (hp.imp fun m hm ↦ ⟨hm.1, hm.2.1.trans h, hm.2.2⟩) hne

/-- A polynomial with a value `≠ 0` at the point is not `0`. -/
lemma eval_ne_of_pt (V : Vals R N g) (h : R.length ≤ N) {q : Poly} (hq : Poly.eval (ptG R.length N g) q ≠ 0) : Poly.eval g q ≠ 0 := by
  have h1 : RelVal R (ptG R.length N g) := V.rels.congr fun j hj ↦ by rw [ptG, ite_eq_left hj]
  have h2 : ∀ j, N ≤ j → ptG R.length N g j = 0 := fun j hj ↦ by rw [ptG, ite_eq_right (by omega), ite_eq_right (by omega)]
  rw [← eval_fix h1 h2] at hq
  rw [← eval_fix V.rels V.zero]
  exact V.ne _ (fix_ok R N q) fun h ↦ hq (by rw [h]; rfl)

end

/-! ### The codes -/

/-- `x` is a fraction `p / q` with the value `y` at the point. -/
def Near {K : Type} [Field K] (n N : ℕ) (g : ℕ → K) (x y : K) : Prop :=
  ∃ p q, Poly.eval (ptG n N g) q ≠ 0 ∧ Poly.eval g q ≠ 0 ∧ x = Poly.eval g p / Poly.eval g q ∧ y = Poly.eval (ptG n N g) p / Poly.eval (ptG n N g) q

/-- A fraction, and its value at the point if it has one. -/
structure Lz (R : Rels) (N : ℕ) where
  x : Thunk (Fl R N)
  v : Option (Fl R R.length)
  near : ∀ r ∈ v, ∀ {K : Type} [Field K] [CharZero K] {g : ℕ → K}, Vals R N g → R.length ≤ N ∧ Near R.length N g (ev g x.get.1) (ev (trunc R.length g) r.1)

section

variable {K : Type} [Field K] [CharZero K] {n N : ℕ} {g : ℕ → K} {x y x' y' : K}

lemma Near.add : Near n N g x y → Near n N g x' y' → Near n N g (x + x') (y + y')
  | ⟨p, q, h1, h2, hx, hy⟩, ⟨p', q', h1', h2', hx', hy'⟩ => ⟨PP.add (PP.mul p q') (PP.mul p' q), PP.mul q q', by rw [PP.eval_mul]; exact mul_ne_zero h1 h1',
      by rw [PP.eval_mul]; exact mul_ne_zero h2 h2', by rw [hx, hx', PP.eval_add, PP.eval_mul, PP.eval_mul, PP.eval_mul]; field_simp,
      by rw [hy, hy', PP.eval_add, PP.eval_mul, PP.eval_mul, PP.eval_mul]; field_simp⟩

lemma Near.mul : Near n N g x y → Near n N g x' y' → Near n N g (x * x') (y * y')
  | ⟨p, q, h1, h2, hx, hy⟩, ⟨p', q', h1', h2', hx', hy'⟩ => ⟨PP.mul p p', PP.mul q q', by rw [PP.eval_mul]; exact mul_ne_zero h1 h1',
      by rw [PP.eval_mul]; exact mul_ne_zero h2 h2', by rw [hx, hx', PP.eval_mul, PP.eval_mul]; field_simp,
      by rw [hy, hy', PP.eval_mul, PP.eval_mul]; field_simp⟩

omit [CharZero K] in
lemma Near.neg : Near n N g x y → Near n N g (-x) (-y)
  | ⟨p, q, h1, h2, hx, hy⟩ => ⟨PP.neg p, q, h1, h2, by rw [hx, PP.eval_neg, neg_div], by rw [hy, PP.eval_neg, neg_div]⟩

lemma Near.ne_zero {R : Rels} (V : Vals R N g) (h : R.length ≤ N) (hy : y ≠ 0) : Near R.length N g x y → x ≠ 0
  | ⟨p, q, _, h2, hx, hy'⟩ => by
    rw [hx]
    refine div_ne_zero (eval_ne_of_pt V h fun h0 ↦ hy ?_) h2
    rw [hy', h0, zero_div]

lemma Near.inv {R : Rels} (V : Vals R N g) (h : R.length ≤ N) (hy : y ≠ 0) : Near R.length N g x y → Near R.length N g x⁻¹ y⁻¹
  | ⟨p, q, h1, h2, hx, hy'⟩ => by
    have h3 : Poly.eval (ptG R.length N g) p ≠ 0 := fun h0 ↦ hy (by rw [hy', h0, zero_div])
    exact ⟨q, p, h3, eval_ne_of_pt V h h3, by rw [hx, inv_div], by rw [hy', inv_div]⟩

end

namespace Lz

variable {R : Rels} {N : ℕ}

def get (a : Lz R N) : Fl R N := a.x.get

/-- The value of a fraction at the point. -/
def value (a : Fl R N) : Option (Fl R R.length) :=
  let d : Fl R R.length := .ofPoly (atPt R.length a.1.2)
  if N ≤ R.length then none else if a.1.1 = [] then some (ops R R.length).zero else if (ops R R.length).isZero d = true then none else some ((ops R R.length).mul (.ofPoly (atPt R.length a.1.1)) ((ops R R.length).inv d))

lemma isZero_iff {K : Type*} [Field K] [CharZero K] {g : ℕ → K} (V : Vals R N g) (a : Fl R N) : (ops R N).isZero a = true ↔ ev g a.1 = 0 := by
  let _ : Differential K := ⟨0⟩
  exact (Fl.model V fun _ ↦ rfl).isZero_iff a

lemma ev_ofPoly {K : Type*} [Field K] [CharZero K] {g : ℕ → K} (V : Vals R N g) (p : Poly) : ev g (Fl.ofPoly (R := R) (N := N) p).1 = Poly.eval g p :=
  (ev_pack V _).trans (ev_one_right rfl)

lemma value_near (a : Fl R N) : ∀ r ∈ value a, ∀ {K : Type} [Field K] [CharZero K] {g : ℕ → K}, Vals R N g →
    R.length ≤ N ∧ Near R.length N g (ev g a.1) (ev (trunc R.length g) r.1) := by
  intro r hr K _ _ g V
  unfold value at hr
  dsimp only at hr
  split_ifs at hr with h1 h0 h2
  · cases hr
  · cases hr
    refine ⟨(not_le.1 h1).le, [], PP.one, by rw [PP.eval_one]; exact one_ne_zero, by rw [PP.eval_one]; exact one_ne_zero, ?_, ?_⟩
    · rw [ev, h0]; simp
    · simp [ops, ev]
  · cases hr
  replace h1 := not_le.1 h1
  have V' := V.cut h1.le
  have e (p : Poly) (hp : Ok (Low R N) p) : ev (trunc R.length g) (Fl.ofPoly (R := R) (N := R.length) (atPt R.length p)).1 = Poly.eval (ptG R.length N g) p :=
    (ev_ofPoly V' _).trans (eval_atPt fun t ht ↦ (hp.mono t ht).2.1)
  have h3 : Poly.eval (ptG R.length N g) a.1.2 ≠ 0 := by
    rw [← e _ a.2.2]
    exact fun h ↦ h2 ((isZero_iff V' _).2 h)
  cases hr
  refine ⟨h1.le, a.1.1, a.1.2, h3, eval_ne_of_pt V h1.le h3, rfl, ?_⟩
  refine (ev_pack V' _).trans ((ev_mulF V' _ _).trans ?_)
  rw [e _ a.2.1, div_eq_mul_inv]
  exact congrArg _ ((ev_pack V' _).trans ((ev_invF V' _).trans (by rw [e _ a.2.2])))

/-- A fraction that is known. -/
def of (a : Fl R N) : Lz R N := ⟨.pure a, value a, value_near a⟩

/-- **The field operations.** Only `isZero` works out a fraction, if its value at the point is `0` or not known. -/
def lzOps (R : Rels) (N : ℕ) : COps (Lz R N) where
  zero := .of (ops R N).zero
  one := .of (ops R N).one
  add a b := ⟨.mk fun _ ↦ (ops R N).add a.get b.get, do return (ops R R.length).add (← a.v) (← b.v), fun r hr K _ _ g V ↦ by
    obtain ⟨u, hu, w, hw, rfl⟩ : ∃ u, a.v = some u ∧ ∃ w, b.v = some w ∧ (ops R R.length).add u w = r := by simpa [Option.bind_eq_some_iff] using hr
    obtain ⟨h, h1⟩ := a.near u hu V
    have := h1.add (b.near w hw V).2
    exact ⟨h, by convert this using 1; exacts [(ev_pack V _).trans (ev_addF V _ _), (ev_pack (V.cut h) _).trans (ev_addF (V.cut h) _ _)]⟩⟩
  neg a := ⟨.mk fun _ ↦ (ops R N).neg a.get, a.v.map (ops R R.length).neg, fun r hr K _ _ g V ↦ by
    obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.1 hr
    obtain ⟨h, h1⟩ := a.near u hu V
    exact ⟨h, by convert h1.neg using 1; exacts [(ev_pack V _).trans (ev_neg _), (ev_pack (V.cut h) _).trans (ev_neg _)]⟩⟩
  mul a b := ⟨.mk fun _ ↦ (ops R N).mul a.get b.get, do return (ops R R.length).mul (← a.v) (← b.v), fun r hr K _ _ g V ↦ by
    obtain ⟨u, hu, w, hw, rfl⟩ : ∃ u, a.v = some u ∧ ∃ w, b.v = some w ∧ (ops R R.length).mul u w = r := by simpa [Option.bind_eq_some_iff] using hr
    obtain ⟨h, h1⟩ := a.near u hu V
    have := h1.mul (b.near w hw V).2
    exact ⟨h, by convert this using 1; exacts [(ev_pack V _).trans (ev_mulF V _ _), (ev_pack (V.cut h) _).trans (ev_mulF (V.cut h) _ _)]⟩⟩
  inv a := ⟨.mk fun _ ↦ (ops R N).inv a.get, a.v.bind fun r ↦ if (ops R R.length).isZero r then none else some ((ops R R.length).inv r), fun r hr K _ _ g V ↦ by
    obtain ⟨u, hu, hr⟩ := Option.bind_eq_some_iff.1 hr
    obtain ⟨h, h1⟩ := a.near u hu V
    split_ifs at hr with h0
    cases hr
    have h2 := h1.inv V h fun h' ↦ h0 ((isZero_iff (V.cut h) _).2 h')
    exact ⟨h, by convert h2 using 1; exacts [(ev_pack V _).trans (ev_invF V _), (ev_pack (V.cut h) _).trans (ev_invF (V.cut h) _)]⟩⟩
  deriv _ := .of (ops R N).zero
  isZero a := !(a.v.elim false fun r ↦ !(ops R R.length).isZero r) && (ops R N).isZero a.get
  natCast n := .of ((ops R N).natCast n)

/-- **The operations are right.** -/
noncomputable def model {K : Type} [Field K] [CharZero K] [Differential K] {g : ℕ → K} (V : Vals R N g) (hK : ∀ a : K, a′ = 0) :
    CField (Lz R N) K (lzOps R N) where
  sem a := ev g a.get.1
  sem_zero := (Fl.model V hK).sem_zero
  sem_one := (Fl.model V hK).sem_one
  sem_add a b := (Fl.model V hK).sem_add a.get b.get
  sem_neg a := (Fl.model V hK).sem_neg a.get
  sem_mul a b := (Fl.model V hK).sem_mul a.get b.get
  sem_inv a := (Fl.model V hK).sem_inv a.get
  sem_deriv a := (Fl.model V hK).sem_deriv a.get
  sem_natCast n := (Fl.model V hK).sem_natCast n
  isZero_iff a := by
    show (!(a.v.elim false fun r ↦ !(ops R R.length).isZero r) && (ops R N).isZero a.get) = true ↔ ev g a.get.1 = 0
    rw [Bool.and_eq_true, isZero_iff V, and_iff_right_iff_imp]
    intro h
    cases hv : a.v with
    | none => rfl
    | some r =>
      obtain ⟨h1, h2⟩ := a.near r hv V
      have h3 : ev (trunc R.length g) r.1 = 0 := by_contra fun h' ↦ h2.ne_zero V h1 h' h
      simp [(isZero_iff (V.cut h1) r).2 h3]

end Lz

end VerifiedRisch.Flat
