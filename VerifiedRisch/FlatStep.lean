import VerifiedRisch.FlatCode
import VerifiedRisch.FactorKt
import VerifiedRisch.ParamField

/-!
# One more parameter, and one more root

* `split` and `join` turn a fraction in the atoms before `N + 1` into a fraction of polynomials in atom `N`, with fractions in the other atoms as coefficients, and back.
  So the procedures over `K(t)` are procedures for the fractions in all atoms (`Flat.param`).
* `Vals.param`, `Vals.root`: the values of the atoms in `K(t)`, and in `K` with a root.
-/

open Polynomial Differential

namespace VerifiedRisch.Flat

open AntiderivCheck

/-! ### Polynomials in one atom -/

/-- The coefficients of the powers of atom `N`. -/
def coefs {R : Rels} {N : ℕ} (p : Poly) : GPoly (Fl R N) := (List.range (PP.degree N p + 1)).map fun k ↦ .ofPoly (coef N k p)

/-- The fraction as one of polynomials in atom `N`. -/
def split {R : Rels} {N : ℕ} (a : Fl R (N + 1)) : GFrac (Fl R N) := (coefs a.1.1, coefs a.1.2)

/-- `Σ cₖ aᵏ` for atom `a` with number `N`. -/
def horner {R : Rels} {N : ℕ} (p : GPoly (Fl R N)) : Fl R (N + 1) :=
  p.foldr (fun c s ↦ (ops R (N + 1)).add c.up ((ops R (N + 1)).mul (.ofPoly (Poly.atom N)) s)) (ops R (N + 1)).zero

def join {R : Rels} {N : ℕ} (q : GFrac (Fl R N)) : Fl R (N + 1) := (ops R (N + 1)).mul (horner q.1) ((ops R (N + 1)).inv (horner q.2))

/-- **The procedures with one more parameter**, from those for the atoms before `N`. -/
def param {R : Rels} {N : ℕ} (P : RischOps (Fl R N)) : RischOps (Fl R (N + 1)) := (paramOps P).recode (ops R (N + 1)) split join

/-! ### Values -/

section

variable {K : Type*} [Field K] {R : Rels} {N : ℕ} {g : ℕ → K}

/-- The values of the atoms before `N` in a larger field, and `x` for atom `N`. -/
def ext {L : Type*} [Field L] (φ : K →+* L) (x : L) (N : ℕ) (g : ℕ → K) (j : ℕ) : L := if j < N then φ (g j) else if j = N then x else 0

variable {L : Type*} [Field L] {φ : K →+* L} {x : L}

lemma ext_self : ext φ x N g N = x := by simp [ext]

lemma ext_zero {j : ℕ} (h : N + 1 ≤ j) : ext φ x N g j = 0 := by
  rw [ext, ite_eq_right (by omega), ite_eq_right (by omega)]

lemma eval_ext {p : Poly} (hp : ∀ t ∈ p, t.2.length ≤ N) : Poly.eval (ext φ x N g) p = φ (Poly.eval g p) :=
  (eval_congr hp fun j hj ↦ by rw [ext, ite_eq_left hj]).trans (eval_map φ g p)

lemma RelVal.ext : ∀ {R : Rels}, RelVal R g → R.length ≤ N → RelVal R (Flat.ext φ x N g)
  | [], _, _ => trivial
  | r :: R, h, hN => by
    rw [List.length_cons] at hN
    refine ⟨h.1, h.2.1, ?_, RelVal.ext h.2.2.2 (by omega)⟩
    rw [eval_ext fun s hs ↦ (h.2.1 s hs).1.trans hN, ← h.2.2.1, map_pow, Flat.ext, ite_eq_left (by omega)]

lemma Bd_take {m : Mono} : ∀ {R : Rels}, R.length ≤ N → Bd R (Mono.trim (m.take N)) = Bd R m
  | [], _ => rfl
  | r :: R, h => by
    rw [List.length_cons] at h
    rw [Bd, Bd, Bd_take (by omega), trim_getD]
    congr 2
    rw [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt (by omega), List.getD_eq_getElem?_getD]

variable [CharZero K]

omit [CharZero K] in
/-- `C(a)` for a parameter `a`. -/
lemma Vals.param (V : Vals R N g) (h : R.length ≤ N) : Vals R (N + 1) (Flat.ext (algebraMap K (RatFunc K)) RatFunc.X N g) where
  rels := V.rels.ext h
  zero _ hj := ext_zero hj
  ne p hp hne := by
    refine eval_ne_zero (n := PP.degree N p + 1) (fun c hc hc0 ↦ ?_) (fun m hm ↦ (Bd_take h).trans hm) (fun c hc hs k hk ↦ ?_) hp
      (fun t ht ↦ Nat.lt_succ_of_le (le_degree ht)) hne
    · rw [eval_ext fun t ht ↦ (hc.mono t ht).2.1]
      exact (_root_.map_ne_zero _).2 (V.ne c hc hc0)
    · have e : ∀ k, Poly.eval (Flat.ext (algebraMap K (RatFunc K)) RatFunc.X N g) (c k) = algebraMap K[X] (RatFunc K) (C (Poly.eval g (c k))) := fun k ↦ by
        rw [eval_ext fun t ht ↦ ((hc k).mono t ht).2.1, RatFunc.algebraMap_C]; rfl
      have h1 : algebraMap K[X] (RatFunc K) (∑ k ∈ Finset.range (PP.degree N p + 1), C (Poly.eval g (c k)) * X ^ k) = 0 := by
        rw [map_sum, ← hs]
        exact Finset.sum_congr rfl fun k _ ↦ by rw [map_mul, map_pow, RatFunc.algebraMap_X, e, ext_self]
      have h2 := congrArg (·.coeff k) ((map_eq_zero_iff _ (RatFunc.algebraMap_injective K)).1 h1)
      rw [finsetSum_coeff] at h2
      simp only [coeff_C_mul_X_pow, coeff_zero] at h2
      rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_range.2 hk)] at h2
      rw [e, h2, map_zero, map_zero]

variable [Differential K]

section

variable (V : Vals R N g) (M : CField (Fl R N) K (ops R N)) (hM : ∀ a, M.sem a = ev g a.1)
include V hM

lemma toPoly_coefs (p : Poly) : GPoly.toPoly M (coefs p) = ∑ k ∈ Finset.range (PP.degree N p + 1), C (Poly.eval g (coef N k p)) * X ^ k := by
  have key : ∀ (n : ℕ) (f : ℕ → Fl R N), GPoly.toPoly M ((List.range n).map f) = ∑ k ∈ Finset.range n, C (ev g (f k).1) * X ^ k := by
    intro n
    induction n with
    | zero => intro f; simp
    | succ n ih =>
      intro f
      rw [List.range_succ_eq_map, List.map_cons, List.map_map, GPoly.toPoly_cons, ih, Finset.sum_range_succ', Finset.mul_sum, add_comm]
      congr 1
      · exact Finset.sum_congr rfl fun k _ ↦ by rw [Function.comp_apply, pow_succ]; ring
      · simp [hM]
  rw [coefs, key]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [Fl.ofPoly, ev_pack V, ev_one_right rfl]

local notation "g'" => Flat.ext (algebraMap K (RatFunc K)) RatFunc.X N g

lemma eval_coefs (h : R.length ≤ N) {p : Poly} (hp : Ok (Low R (N + 1)) p) : algebraMap K[X] (RatFunc K) (GPoly.toPoly M (coefs p)) = Poly.eval g' p := by
  rw [eval_split hp fun t ht ↦ Nat.lt_succ_of_le (le_degree ht), toPoly_coefs V M hM, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_mul, map_pow, RatFunc.algebraMap_X, ext_self, RatFunc.algebraMap_C,
    eval_ext fun t ht ↦ ((hp.coef (fun m hm ↦ (Bd_take h).trans hm) k).mono t ht).2.1]
  rfl

/-- **`split` keeps the value.** -/
lemma sem_split (h : R.length ≤ N) (a : Fl R (N + 1)) : GFrac.sem M (split a) = ev g' a.1 := by
  rw [GFrac.sem, split, eval_coefs V M hM h a.2.1, eval_coefs V M hM h a.2.2]; rfl

lemma sem_horner (h : R.length ≤ N) : ∀ p : GPoly (Fl R N), ev g' (horner p).1 = algebraMap K[X] (RatFunc K) (GPoly.toPoly M p)
  | [] => by rw [GPoly.toPoly_nil, map_zero]; exact ev_nil_left
  | c :: p => by
    have V' := V.param h
    refine (ev_pack V' _).trans ((ev_addF V' _ _).trans ?_)
    rw [GPoly.toPoly_cons, map_add, map_mul, RatFunc.algebraMap_X, RatFunc.algebraMap_C]
    refine congrArg₂ (· + ·) ?_ ((ev_pack V' _).trans ((ev_mulF V' _ _).trans (congrArg₂ (· * ·) ?_ (sem_horner h p))))
    · rw [hM, ev, Fl.up, eval_ext fun t ht ↦ (c.2.1.mono t ht).2.1, eval_ext fun t ht ↦ (c.2.2.mono t ht).2.1, ← map_div₀]; rfl
    · rw [Fl.ofPoly, ev_pack V', ev_one_right rfl, Poly.eval_atom, ext_self]

/-- **`join` keeps the value.** -/
lemma sem_join (h : R.length ≤ N) (q : GFrac (Fl R N)) : ev g' (join q).1 = GFrac.sem M q := by
  have V' := V.param h
  refine (ev_pack V' _).trans ((ev_mulF V' _ _).trans ?_)
  rw [sem_horner V M hM h, show ev g' ((ops R (N + 1)).inv (horner q.2)).1 = _ from (ev_pack V' _).trans (ev_invF V' _), sem_horner V M hM h, GFrac.sem,
    div_eq_mul_inv]

end

/-- **The procedures with one more parameter are right.** -/
lemma param_spec (V : Vals R N g) (h : R.length ≤ N) (hK : ∀ a : K, a′ = 0) {P : RischOps (Fl R N)} (hO : P.O = ops R N) (R₀ : RischField K P)
    (hM : ∀ a, R₀.M.sem a = ev g a.1) :
    letI := ratFuncOfDeriv (GPoly.toPoly R₀.M ([] : GPoly (Fl R N)))
    ∃ R₁ : RischField (RatFunc K) (Flat.param P), (∀ a, R₁.M.sem a = ev (Flat.ext (algebraMap K (RatFunc K)) RatFunc.X N g) a.1) ∧ (∀ a, R₁.ldrOk a) ∧
      (∀ q, R₁.M.sem (join q) = GFrac.sem R₀.M q) ∧ ∀ {fac : GPoly (Fl R N) → List (GPoly (Fl R N))}, FacCl R₀.M fac →
        FacCl R₁.M fun p ↦ (FKt.facKt (ops R N) fac (p.map split)).map (·.map join) := by
  obtain ⟨O, _, _, _, _, _, _, _⟩ := P
  subst hO
  let := ratFuncOfDeriv (GPoly.toPoly R₀.M ([] : GPoly (Fl R N)))
  let M' := Fl.model (V.param h) (param_deriv R₀.M hK)
  have h1 : ∀ a, (paramField R₀ hK).M.sem (split a) = M'.sem a := fun a ↦ sem_split V R₀.M hM h a
  have h2 : ∀ b, M'.sem (join b) = (paramField R₀ hK).M.sem b := fun b ↦ sem_join V R₀.M hM h b
  exact ⟨(paramField R₀ hK).recode M' h1 h2, fun _ ↦ rfl, fun _ ↦ trivial, h2, fun hf ↦ FacCl.recode (FKt.facKt_spec R₀.M hf []) h1 h2⟩

end

end VerifiedRisch.Flat
