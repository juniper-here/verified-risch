import AntiderivCheck.Quo
import AntiderivCheck.Canon

/-!
# A test for equal expressions

`eqv a b` writes `a - b` over its atoms, reduces the numerator with the relations of the atoms and compares with zero.
`eqv_sound`: two good expressions that pass are equal. `okFrom` decides that an expression built from parts of a good
one is good.
-/

namespace AntiderivCheck

set_option linter.unusedSectionVars false
variable [ParVal]

namespace Expr

/-- Equal, as far as the zero test sees; `lim` bounds the size of the polynomials (`0`: no bound). -/
def eqv (a b : Expr) (fuel : ℕ := 12) (lim : ℕ := 0) : Bool :=
  let A := (var :: (atoms a ++ atoms b)).dedup
  let rs := rels A
  match toQ A (mrels rs) lim (add a (neg b)) with
  | some r => PP.nz (reduce rs fuel r.1) = []
  | none => false

theorem eqv_sound {a b : Expr} {fuel lim : ℕ} (h : eqv a b fuel lim = true) {x : ℝ} (ha : Good a x) (hb : Good b x) :
    eval a x = eval b x := by
  have hA : ∀ c ∈ (var :: (atoms a ++ atoms b)).dedup, Good c x := by
    intro c hc
    simp only [List.mem_dedup, List.mem_cons, List.mem_append] at hc
    rcases hc with rfl | hc | hc
    · trivial
    · exact good_of_mem_atoms ha hc
    · exact good_of_mem_atoms hb hc
  have hrs := fun r (hr : r ∈ rels _) => relOK_of_mem_rels hA hr
  unfold eqv at h
  simp only at h
  split at h
  · next r hr =>
    obtain ⟨_, he⟩ := toQ_is (mrelOK_of_mem hrs) (add a (neg b)) (x := x) ⟨ha, hb⟩ hr
    rw [eval_eq_zero_of_reduce hrs fuel (by rw [← PP.eval_nz, of_decide_eq_true h]; rfl), zero_mul] at he
    simp only [eval] at he
    linarith
  · simp at h

/-- Factors of a product. -/
def parts : Expr → List Expr
  | mul a b => mul a b :: (parts a ++ parts b)
  | pow a (n + 1) => pow a (n + 1) :: parts a
  | neg a => neg a :: parts a
  | a => [a]

/-- Expressions that are not zero where `e` is good: the divisors and their factors. -/
def nzs : Expr → List Expr
  | add a b | mul a b => nzs a ++ nzs b
  | neg a | pow a _ => nzs a
  | div a b => parts b ++ (nzs a ++ nzs b)
  | _ => []

theorem ne_of_mem_parts {e p : Expr} {x : ℝ} (h : eval e x ≠ 0) (hp : p ∈ parts e) : eval p x ≠ 0 := by
  fun_induction parts e with
  | case1 a b iha ihb =>
    simp only [List.mem_cons, List.mem_append] at hp
    simp only [eval, ne_eq, mul_eq_zero, not_or] at h
    rcases hp with rfl | hp | hp
    · simpa [eval] using h
    · exact iha h.1 hp
    · exact ihb h.2 hp
  | case2 a n iha =>
    simp only [List.mem_cons] at hp
    rcases hp with rfl | hp
    · exact h
    · exact iha (fun h0 => h (by simp [eval, h0])) hp
  | case3 a iha =>
    simp only [List.mem_cons] at hp
    rcases hp with rfl | hp
    · exact h
    · exact iha (fun h0 => h (by simp [eval, h0])) hp
  | case4 a => simp only [List.mem_singleton] at hp; rwa [hp]

theorem ne_of_mem_nzs {e p : Expr} {x : ℝ} (h : Good e x) (hp : p ∈ nzs e) : eval p x ≠ 0 := by
  induction e with
  | add a b iha ihb | mul a b iha ihb =>
    simp only [nzs, List.mem_append] at hp
    exact hp.elim (iha h.1) (ihb h.2)
  | neg a iha | pow a _ iha => exact iha h hp
  | div a b iha ihb =>
    simp only [nzs, List.mem_append] at hp
    rcases hp with hp | hp | hp
    · exact ne_of_mem_parts h.2.2 hp
    · exact iha h.1 hp
    · exact ihb h.2.1 hp
  | _ => simp [nzs] at hp

/-- Is `e` non-zero, given that the members of `N` are? -/
def nzOK (N : List Expr) : Expr → Bool
  | const c => c ≠ 0
  | pi => true
  | exp _ => true
  | root _ _ => true
  | mul a b => mul a b ∈ N || (nzOK N a && nzOK N b)
  | pow a n => pow a n ∈ N || nzOK N a
  | neg a => neg a ∈ N || nzOK N a
  | e => e ∈ N

theorem nzOK_sound {N : List Expr} {x : ℝ} (hN : ∀ p ∈ N, eval p x ≠ 0) (e : Expr) (he : Good e x)
    (h : nzOK N e = true) : eval e x ≠ 0 := by
  induction e with
  | const c => simpa [nzOK, eval] using h
  | pi => simp [eval, Real.pi_ne_zero]
  | exp a _ => simp [eval, Real.exp_ne_zero]
  | root a q _ => exact (Real.rpow_pos_of_pos he.2.1 _).ne'
  | mul a b iha ihb =>
    simp only [nzOK, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with h | h
    · exact hN _ h
    · exact mul_ne_zero (iha he.1 h.1) (ihb he.2 h.2)
  | pow a n iha =>
    simp only [nzOK, Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h with h | h
    · exact hN _ h
    · exact pow_ne_zero _ (iha he h)
  | neg a iha =>
    simp only [nzOK, Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h with h | h
    · exact hN _ h
    · exact neg_ne_zero.2 (iha he h)
  | _ => exact hN _ (by simpa [nzOK] using h)

/-- Is `e` built from atoms in `A`, dividing only by expressions that `N` shows to be non-zero? -/
def okFrom (A N : List Expr) : Expr → Bool
  | const _ | var | pi => true
  | add a b | mul a b => okFrom A N a && okFrom A N b
  | neg a | pow a _ => okFrom A N a
  | div a b => okFrom A N a && okFrom A N b && nzOK N b
  | fn (.par _) a => okFrom A N a
  | e => e ∈ A

theorem okFrom_sound {A N : List Expr} {x : ℝ} (hA : ∀ a ∈ A, Good a x) (hN : ∀ p ∈ N, eval p x ≠ 0) (e : Expr)
    (h : okFrom A N e = true) : Good e x := by
  induction e with
  | const _ | var | pi => trivial
  | add a b iha ihb | mul a b iha ihb =>
    simp only [okFrom, Bool.and_eq_true] at h
    exact ⟨iha h.1, ihb h.2⟩
  | neg a iha | pow a _ iha => exact iha h
  | div a b iha ihb =>
    simp only [okFrom, Bool.and_eq_true] at h
    exact ⟨iha h.1.1, ihb h.1.2, nzOK_sound hN b (ihb h.1.2) h.2⟩
  | fn f a iha =>
    cases f with
    | par i => exact ⟨iha (by simpa only [okFrom] using h), trivial⟩
    | _ => exact hA _ (by simpa [okFrom] using h)
  | _ => exact hA _ (by simpa [okFrom] using h)

/-- Is `e` good wherever `a` is? -/
def okIn (a e : Expr) : Bool := okFrom (atoms a) (nzs a) e

theorem okIn_sound {a e : Expr} {x : ℝ} (ha : Good a x) (h : okIn a e = true) : Good e x :=
  okFrom_sound (fun _ => good_of_mem_atoms ha) (fun _ => ne_of_mem_nzs ha) e h

end Expr

end AntiderivCheck
