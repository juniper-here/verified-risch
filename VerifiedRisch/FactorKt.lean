import VerifiedRisch.FinExt
import VerifiedRisch.KtRoots
import VerifiedRisch.LdrRows
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.Algebra.Polynomial.Bivariate

/-!
# Factors over `K(t)` from factors over `K`

Monic divisors of a monic `P ∈ K[t][Y]` over `K(t)` have coefficients in `K[t]` (Gauss) and degree in `t` at most
that of `P`. So they are determined by their values at `t = 0, …, B`, which are monic divisors of `P(a, Y)` over `K`.
This file proves the part about the degree in `t`; the procedure follows.
-/

open Polynomial Polynomial.Bivariate Differential

set_option linter.unusedSectionVars false

namespace VerifiedRisch.FKt

section Math

variable {K : Type*} [Field K]

/-- The degree of a bivariate polynomial in `t`, the outer variable of `K[t][Y]` being `Y`. -/
noncomputable def tdeg (F : K[X][X]) : ℕ := (swap F).natDegree

lemma coeff_swap_coeff (F : K[X][X]) (i j : ℕ) : ((swap F).coeff i).coeff j = (F.coeff j).coeff i := by
  induction F using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial n a =>
    induction a using Polynomial.induction_on' with
    | add p q hp hq => simp [hp, hq]
    | monomial m r =>
      rw [swap_monomial_monomial, coeff_monomial, coeff_monomial]
      by_cases h1 : n = j <;> by_cases h2 : m = i <;> simp [h1, h2, coeff_monomial]

lemma natDegree_coeff_le_tdeg (F : K[X][X]) (j : ℕ) : (F.coeff j).natDegree ≤ tdeg F := by
  refine natDegree_le_iff_coeff_eq_zero.2 fun i hi ↦ ?_
  rw [← coeff_swap_coeff]
  simp [coeff_eq_zero_of_natDegree_lt (show (swap F).natDegree < i from hi)]

lemma tdeg_le_of_coeff {F : K[X][X]} {B : ℕ} (h : ∀ j, (F.coeff j).natDegree ≤ B) : tdeg F ≤ B := by
  refine natDegree_le_iff_coeff_eq_zero.2 fun i hi ↦ ?_
  ext j
  rw [coeff_swap_coeff, coeff_zero]
  exact coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (h j) hi)

lemma tdeg_mul {F G : K[X][X]} (hF : F ≠ 0) (hG : G ≠ 0) : tdeg (F * G) = tdeg F + tdeg G := by
  unfold tdeg
  rw [map_mul, natDegree_mul]
  · exact (swap.injective.ne_iff' (map_zero _)).2 hF
  · exact (swap.injective.ne_iff' (map_zero _)).2 hG

/-- **A monic divisor of a monic polynomial over `K[t]`** has coefficients in `K[t]`, and its degree in `t` is at most that of the
polynomial. -/
theorem exists_integral_divisor (P : K[X][X]) (hP : P.Monic) (G : (RatFunc K)[X]) (hG : G.Monic)
    (hd : G ∣ P.map (algebraMap K[X] (RatFunc K))) :
    ∃ G0 H0 : K[X][X], G0.Monic ∧ G0.map (algebraMap K[X] (RatFunc K)) = G ∧ P = G0 * H0 ∧
      tdeg G0 ≤ tdeg P := by
  obtain ⟨H, hH⟩ := hd
  have hPm : (P.map (algebraMap K[X] (RatFunc K))).Monic := hP.map _
  have hHm : H.Monic := by
    have := hPm
    rw [hH] at this
    exact (Monic.of_mul_monic_left hG this)
  obtain ⟨g', hg'⟩ := IsIntegrallyClosed.eq_map_mul_C_of_dvd (RatFunc K) hP (g := G) ⟨H, hH⟩
  obtain ⟨h', hh'⟩ := IsIntegrallyClosed.eq_map_mul_C_of_dvd (RatFunc K) hP (g := H) ⟨G, by rw [hH, mul_comm]⟩
  rw [hG.leadingCoeff, C_1, mul_one] at hg'
  rw [hHm.leadingCoeff, C_1, mul_one] at hh'
  have hinj : Function.Injective (algebraMap K[X] (RatFunc K)) := IsFractionRing.injective _ _
  have hprod : P = g' * h' := by
    refine Polynomial.map_injective _ hinj ?_
    rw [Polynomial.map_mul, hg', hh', hH]
  have hgm : g'.Monic := by
    refine Monic.def.2 ?_
    have := hG.leadingCoeff
    rw [← hg', leadingCoeff_map_of_injective hinj] at this
    exact hinj (by simpa using this)
  have hhm : h'.Monic := by
    refine Monic.def.2 ?_
    have := hHm.leadingCoeff
    rw [← hh', leadingCoeff_map_of_injective hinj] at this
    exact hinj (by simpa using this)
  refine ⟨g', h', hgm, hg', hprod, ?_⟩
  rw [hprod, tdeg_mul hgm.ne_zero hhm.ne_zero]
  exact Nat.le_add_right _ _

variable [CharZero K]

/-- **A polynomial of degree at most `B` in `t` is determined by its values at `0, …, B`.** -/
theorem eq_of_eval_eq {F G : K[X][X]} {B : ℕ} (hF : tdeg F ≤ B) (hG : tdeg G ≤ B)
    (h : ∀ a ≤ B, F.map (evalRingHom (a : K)) = G.map (evalRingHom (a : K))) : F = G := by
  classical
  ext j i
  have hz : (F.coeff j - G.coeff j) = 0 := by
    refine eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _ ((Finset.range (B + 1)).image fun a : ℕ ↦ (a : K)) ?_ ?_
    · intro x hx
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hx
      have := congrArg (fun q : K[X] ↦ q.coeff j) (h a (Nat.lt_succ_iff.1 (Finset.mem_range.1 ha)))
      simp only [coeff_map, coe_evalRingHom] at this
      rw [eval_sub, this, sub_self]
    · rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
      exact Nat.lt_succ_of_le ((natDegree_sub_le _ _).trans
        (max_le ((natDegree_coeff_le_tdeg F j).trans hF) ((natDegree_coeff_le_tdeg G j).trans hG)))
  have := congrArg (fun q : K[X] ↦ q.coeff i) hz
  simpa [sub_eq_zero] using this

omit [CharZero K] in
/-- The value at `a` of a monic divisor is a monic divisor of the value. -/
lemma map_eval_dvd {P G H : K[X][X]} (hG : G.Monic) (hP : P = G * H) (a : K) :
    (G.map (evalRingHom a)).Monic ∧ G.map (evalRingHom a) ∣ P.map (evalRingHom a) :=
  ⟨hG.map _, ⟨H.map (evalRingHom a), by rw [hP, Polynomial.map_mul]⟩⟩

end Math


/-! ## Scaling the variable -/

section Scale

variable {F : Type*} [Field F]

/-- `p(a X)`. -/
noncomputable def sc (a : F) (p : F[X]) : F[X] := p.comp (C a * X)

lemma sc_coeff (a : F) (p : F[X]) (j : ℕ) : (sc a p).coeff j = p.coeff j * a ^ j := comp_C_mul_X_coeff

lemma sc_sc (a b : F) (p : F[X]) : sc b (sc a p) = sc (a * b) p := by
  simp only [sc, comp_assoc, mul_comp, C_comp, X_comp, ← mul_assoc, ← C_mul]

lemma sc_one (p : F[X]) : sc 1 p = p := by simp [sc]

lemma sc_mul (a : F) (p q : F[X]) : sc a (p * q) = sc a p * sc a q := mul_comp _ _ _

lemma sc_C_mul (a b : F) (p : F[X]) : sc a (C b * p) = C b * sc a p := by simp [sc, mul_comp]

lemma sc_dvd (a : F) {p q : F[X]} (h : p ∣ q) : sc a p ∣ sc a q := by
  obtain ⟨r, rfl⟩ := h
  exact ⟨sc a r, sc_mul _ _ _⟩

lemma natDegree_sc {a : F} (ha : a ≠ 0) (p : F[X]) : (sc a p).natDegree = p.natDegree := by
  rw [sc, natDegree_comp, natDegree_C_mul_X a ha, mul_one]

lemma leadingCoeff_sc {a : F} (ha : a ≠ 0) (p : F[X]) :
    (sc a p).leadingCoeff = p.leadingCoeff * a ^ p.natDegree := by
  rw [leadingCoeff, natDegree_sc ha, sc_coeff]; rfl

/-- A monic divisor of the scaled polynomial, scaled back. -/
lemma sc_inv {a : F} (ha : a ≠ 0) (p : F[X]) : sc a⁻¹ (sc a p) = p := by
  rw [sc_sc, mul_inv_cancel₀ ha, sc_one]

/-- **Monic divisors correspond** under `p ↦ a^e p(X / a)` when `sc a P = C(a^m) A`. -/
theorem monic_dvd_big {c : F} (hc : c ≠ 0) {A P : F[X]} {u : F} (hu : u ≠ 0) (hrel : sc c P = C u * A)
    {g : F[X]} (hg : g.Monic) (hd : g ∣ A) :
    (C (c ^ g.natDegree) * sc c⁻¹ g).Monic ∧ C (c ^ g.natDegree) * sc c⁻¹ g ∣ P := by
  have hc' : c⁻¹ ≠ 0 := inv_ne_zero hc
  refine ⟨?_, ?_⟩
  · rw [Monic, leadingCoeff_mul, leadingCoeff_C, leadingCoeff_sc hc', hg.leadingCoeff, one_mul,
      ← mul_pow, mul_inv_cancel₀ hc, one_pow]
  · have h1 : sc c⁻¹ g ∣ sc c⁻¹ A := sc_dvd _ hd
    have h2 : sc c⁻¹ (sc c P) = P := sc_inv hc P
    have h3 : sc c⁻¹ A = C u⁻¹ * P := by
      have := congrArg (sc c⁻¹) hrel
      rw [h2, sc_C_mul] at this
      rw [this, ← mul_assoc, ← C_mul, inv_mul_cancel₀ hu, C_1, one_mul]
    rw [h3] at h1
    have hCC : C u⁻¹ * C u = 1 := by
      rw [← C_mul, inv_mul_cancel₀ hu, C_1]
    have h4 : C u⁻¹ * P ∣ P := ⟨C u, by linear_combination (-P) * hCC⟩
    exact (isUnit_C.2 (pow_ne_zero _ hc).isUnit).mul_left_dvd.2 (h1.trans h4)

end Scale

/-! ## Polynomials over `K[t]` from codes -/

section Setup

variable {α : Type*} {O : COps α} {K : Type*} [Field K] [Differential K] [CharZero K] (M : CField α K O)

local notation "tp" => GPoly.toPoly M
local notation "φ" => algebraMap K[X] (RatFunc K)

lemma degree_toPP_lt (q : List (GPoly α)) : (toPP M q).degree < q.length := by
  induction q with
  | nil => simp [toPP]
  | cons N q ih =>
    rw [toPP, List.length_cons]
    refine (degree_add_le _ _).trans_lt (max_lt ?_ ?_)
    · exact degree_C_le.trans_lt (by exact_mod_cast Nat.succ_pos _)
    · refine (degree_mul_le _ _).trans_lt ?_
      rw [degree_X]
      by_cases h0 : toPP M q = 0
      · rw [h0, degree_zero]; simp
      · calc 1 + (toPP M q).degree < 1 + (q.length : WithBot ℕ) := WithBot.add_lt_add_left (by simp) ih
          _ = ((q.length + 1 : ℕ) : WithBot ℕ) := by push_cast; ring

lemma monic_toPP_concat_one (q : List (GPoly α)) : (toPP M (q ++ [[O.one]])).Monic := by
  rw [toPP_concat]
  have h1 : tp [O.one] = 1 := by simp [M.sem_one]
  rw [h1, C_1, one_mul]
  exact (monic_X_pow _).add_of_right (by
    rw [degree_X_pow]; exact degree_toPP_lt M q)

lemma natDegree_toPP_concat_le (r : List (GPoly α)) (l : GPoly α) :
    (toPP M (r ++ [l])).natDegree ≤ r.length := by
  have := degree_toPP_lt M (r ++ [l])
  rw [List.length_append, List.length_singleton] at this
  by_cases h0 : toPP M (r ++ [l]) = 0
  · rw [h0]; simp
  · exact Nat.lt_succ_iff.1 ((natDegree_lt_iff_degree_lt h0).2 (by exact_mod_cast this))

/-- **The scaled monic polynomial is the original one with the variable scaled.** -/
lemma sc_rel (r : List (GPoly α)) {l : GPoly α} (hl : tp l ≠ 0) {d : RatFunc K} (hd : d ≠ 0)
    {ph : (RatFunc K)[X]} (hA : (toPP M (r ++ [l])).map φ = C d * ph) :
    ∃ u : RatFunc K, u ≠ 0 ∧
      sc (φ (tp l)) ((toPP M ((scaleLow O l r).1 ++ [[O.one]])).map φ) = C u * ph := by
  have hc : φ (tp l) ≠ 0 := RatFunc.algebraMap_ne_zero hl
  have _ : Infinite (RatFunc K) := .of_injective (fun n : ℕ ↦ algebraMap K (RatFunc K) n)
    ((algebraMap K (RatFunc K)).injective.comp Nat.cast_injective)
  have key : C (φ (tp l)) * sc (φ (tp l)) ((toPP M ((scaleLow O l r).1 ++ [[O.one]])).map φ) =
      C (φ (tp l) ^ r.length) * ((toPP M (r ++ [l])).map φ) := by
    refine Polynomial.funext fun y ↦ ?_
    simp only [eval_mul, eval_C, sc, eval_comp, eval_X, eval_map]
    exact eval_scaled M r y
  refine ⟨(φ (tp l))⁻¹ * φ (tp l) ^ r.length * d, by simp [hc, hd], ?_⟩
  have this := congrArg (fun z ↦ C (φ (tp l))⁻¹ * z) key
  rw [← mul_assoc, ← C_mul, inv_mul_cancel₀ hc, C_1, one_mul, hA] at this
  rw [this]
  simp only [← mul_assoc, ← C_mul]

end Setup


/-! ## The program -/

section Code

variable {α : Type*} (O : COps α)

/-- The value at the natural number `a` of a polynomial in `t`. -/
def evalAt (a : ℕ) (c : GPoly α) : α :=
  c.foldr (fun x acc ↦ O.add x (O.mul (O.natCast a) acc)) O.zero

/-- The monic divisors of `q` with at most `n` factors, from the factorization `fac`. -/
def divsK (fac : GPoly α → List (GPoly α)) : ℕ → GPoly α → List (GPoly α)
  | 0, _ => [[O.one]]
  | n + 1, q => [O.one] :: (fac q).flatMap fun f ↦
      (divsK fac n (GPoly.div O q f)).map fun g ↦ GPoly.trim O (GPoly.mul O f g)

/-- One element from each of `f 0, …, f (n-1)`. -/
def choices {β : Type*} (f : ℕ → List β) : ℕ → List (List β)
  | 0 => [[]]
  | n + 1 => (f 0).flatMap fun x ↦ (choices (fun i ↦ f (i + 1)) n).map (x :: ·)

/-- Newton interpolation at the nodes `s, s + 1, …` of the values `vs`. -/
def newton : ℕ → ℕ → List α → GPoly α
  | 0, _, _ => []
  | _ + 1, _, [] => []
  | n + 1, s, v :: vs =>
    GPoly.add O [v] (GPoly.mul O [O.neg (O.natCast s), O.one]
      (newton n (s + 1) (vs.mapIdx fun i x ↦ O.mul (O.add x (O.neg v)) (O.inv (O.natCast (i + 1))))))

/-- The polynomial over `K[t]` interpolating one divisor of degree `e` at each of the points `0, …, B`. -/
def interpG (B e : ℕ) (ds : List (GPoly α)) : List (GPoly α) :=
  (List.range e).map (fun j ↦ newton O (B + 1) 0 (ds.map fun d ↦ d.getD j O.zero)) ++ [[O.one]]

/-- A divisor over `K(t)` from the interpolated one: `G(l y) / lᵉ`. -/
def candCode (l : GPoly α) (B e : ℕ) (ds : List (GPoly α)) : GPoly (GFrac α) :=
  (List.range e).map (fun j ↦ ((interpG O B e ds).getD j [], gpow O l (e - j))) ++ [([O.one], [O.one])]

/-- **The candidates**: the monic divisors of positive degree, up to the choice of code. For each degree `e`
and each choice of one monic divisor of degree `e` of `P(a, Y)` at `a = 0, …, B`, the interpolated divisor of
`P`, scaled back. -/
def candList (fac : GPoly α → List (GPoly α)) (r : List (GPoly α)) (l : GPoly α) : List (GPoly (GFrac α)) :=
  let q := (scaleLow O l r).1
  let B := (q.map List.length).foldr max 0
  let Pa : ℕ → GPoly α := fun a ↦ q.map (evalAt O a) ++ [O.one]
  (List.range q.length).flatMap fun e' ↦
    (choices (fun a ↦ (divsK O fac (Pa a).length (Pa a)).filter
      fun d ↦ (GPoly.trim O d).length == e' + 2) (B + 1)).map
      fun ds ↦ candCode O l B (e' + 1) ds

/-- **Factors over `K(t)`**, with the arithmetic of `K(t)` given by `Q`. -/
def facKtG (Q : COps (GFrac α)) (fac : GPoly α → List (GPoly α)) (p : GPoly (GFrac α)) :
    List (GPoly (GFrac α)) :=
  match splitLead O (comDen O (p.map (normFrac O))).2 with
  | none => []
  | some (r, l) =>
    let cands := (candList O fac r l).filter fun g ↦ GPoly.isZero Q (GPoly.divMod Q p g).2
    cands.filter fun g ↦ cands.all fun h ↦
      !(h.length < g.length && GPoly.isZero Q (GPoly.divMod Q g h).2)

/-- **Factors over `K(t)`, from factors over `K`.** -/
def facKt (fac : GPoly α → List (GPoly α)) (p : GPoly (GFrac α)) : List (GPoly (GFrac α)) :=
  facKtG O (O.nmonomial []) fac p

end Code

section KSpec

variable {α : Type*} {O : COps α} {K : Type*} [Field K] [Differential K] [CharZero K] (M : CField α K O)

local notation "tp" => GPoly.toPoly M

lemma sem_evalAt (a : ℕ) (c : GPoly α) : M.sem (evalAt O a c) = (tp c).eval (a : K) := by
  induction c with
  | nil => simp [evalAt, M.sem_zero]
  | cons x c ih =>
    rw [evalAt, List.foldr_cons, M.sem_add, M.sem_mul, M.sem_natCast, ← evalAt, ih, GPoly.toPoly_cons]
    simp

/-- A polynomial code is zero in the remainder exactly when the divisor divides. -/
lemma rem_zero_iff (p d : GPoly α) (hd : tp d ≠ 0) :
    tp (GPoly.divMod O p d).2 = 0 ↔ tp d ∣ tp p := by
  have h := GPoly.divMod_spec M p d
  have hlt := GPoly.divMod_degree_lt M p d hd
  constructor
  · intro h0
    exact ⟨tp (GPoly.divMod O p d).1, by rw [h, h0, add_zero, mul_comm]⟩
  · intro hdvd
    have : tp d ∣ tp (GPoly.divMod O p d).2 := by
      have h2 : tp (GPoly.divMod O p d).2 = tp p - tp (GPoly.divMod O p d).1 * tp d := by
        rw [h]; ring
      rw [h2]
      exact dvd_sub hdvd (dvd_mul_left _ _)
    exact eq_zero_of_dvd_of_degree_lt this hlt

/-- The quotient of `divMod` is exact when the divisor divides. -/
lemma divMod_exact (p d : GPoly α) (hd : tp d ≠ 0) (hdvd : tp d ∣ tp p) :
    tp p = tp d * tp (GPoly.div O p d) := by
  have h := GPoly.divMod_spec M p d
  rw [(rem_zero_iff M p d hd).2 hdvd, add_zero] at h
  rw [h, mul_comm]; rfl

/-- **Every monic divisor is listed.** -/
theorem divsK_complete {fac : GPoly α → List (GPoly α)} (hfac : FacCl M fac) :
    ∀ (n : ℕ) (q : GPoly α), tp q ≠ 0 → ∀ g : K[X], g.Monic → g ∣ tp q → g.natDegree ≤ n →
      ∃ d ∈ divsK O fac n q, tp d = g
  | 0, q, _, g, hg, _, hn => by
    have h1 : g = 1 := eq_one_of_monic_natDegree_zero hg (by omega)
    exact ⟨[O.one], by simp [divsK], by rw [h1]; simp [M.sem_one]⟩
  | n + 1, q, hq, g, hg, hgq, hn => by
    by_cases h1 : g = 1
    · exact ⟨[O.one], by simp [divsK], by rw [h1]; simp [M.sem_one]⟩
    have hu : ¬ IsUnit g := fun hu ↦ h1 (by
      rw [Polynomial.isUnit_iff] at hu
      obtain ⟨c, hc, rfl⟩ := hu
      have := hg.leadingCoeff
      rw [leadingCoeff_C] at this
      rw [this, C_1])
    obtain ⟨i, hi, k, hk⟩ := WfDvdMonoid.exists_irreducible_factor hu hg.ne_zero
    have hi0 : i ≠ 0 := hi.ne_zero
    have hlc : i.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 hi0
    set f0 : K[X] := i * C i.leadingCoeff⁻¹ with hf0
    have hf0m : f0.Monic := monic_mul_leadingCoeff_inv hi0
    have hf0i : Irreducible f0 :=
      (irreducible_mul_isUnit (isUnit_C.2 (inv_ne_zero hlc).isUnit)).2 hi
    have hg1 : g = f0 * (C i.leadingCoeff * k) := by
      have : C i.leadingCoeff⁻¹ * C i.leadingCoeff = 1 := by
        rw [← C_mul, inv_mul_cancel₀ hlc, C_1]
      rw [hk, hf0]
      linear_combination (-(i * k)) * this
    obtain ⟨f, hfmem, hfeq⟩ := hfac.complete q hq f0 hf0m hf0i
      ((Dvd.intro _ hg1.symm).trans hgq)
    have hf0z : f0 ≠ 0 := hf0m.ne_zero
    have hg1m : (C i.leadingCoeff * k).Monic := Monic.of_mul_monic_left hf0m (hg1 ▸ hg)
    have hqf := divMod_exact M q f (by rw [hfeq]; exact hf0z) (by
      rw [hfeq]; exact (Dvd.intro _ hg1.symm).trans hgq)
    rw [hfeq] at hqf
    have hqz : tp (GPoly.div O q f) ≠ 0 := fun h0 ↦ hq (by rw [hqf, h0, mul_zero])
    have hdvd : (C i.leadingCoeff * k) ∣ tp (GPoly.div O q f) := by
      have : f0 * (C i.leadingCoeff * k) ∣ f0 * tp (GPoly.div O q f) := by
        rw [← hg1, ← hqf]; exact hgq
      exact (mul_dvd_mul_iff_left hf0z).1 this
    have hf0d : 1 ≤ f0.natDegree := by
      by_contra h0
      have : f0 = 1 := eq_one_of_monic_natDegree_zero hf0m (by omega)
      exact hf0i.not_isUnit (this ▸ isUnit_one)
    have hdeg : (C i.leadingCoeff * k).natDegree ≤ n := by
      have := congrArg natDegree hg1
      rw [natDegree_mul hf0z hg1m.ne_zero] at this
      omega
    obtain ⟨d, hd, hdeq⟩ := divsK_complete hfac n _ hqz _ hg1m hdvd hdeg
    refine ⟨GPoly.trim O (GPoly.mul O f d), ?_, ?_⟩
    · rw [divsK]
      exact List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨f, hfmem, List.mem_map.2 ⟨d, hd, rfl⟩⟩)
    · rw [GPoly.toPoly_trim, GPoly.toPoly_mul, hfeq, hdeq, hg1]

omit [Differential K] [CharZero K] in
/-- **`choices` lists every choice.** -/
lemma mem_choices {β : Type*} : ∀ (n : ℕ) (f : ℕ → List β) (g : ℕ → β), (∀ i < n, g i ∈ f i) →
    (List.range n).map g ∈ choices f n
  | 0, f, g, _ => by simp [choices]
  | n + 1, f, g, h => by
    rw [choices, List.mem_flatMap]
    refine ⟨g 0, h 0 (Nat.succ_pos _), List.mem_map.2 ⟨(List.range n).map fun i ↦ g (i + 1),
      mem_choices n (fun i ↦ f (i + 1)) (fun i ↦ g (i + 1)) fun i hi ↦ h (i + 1) (by omega), ?_⟩⟩
    rw [List.range_succ_eq_map, List.map_cons, List.map_map]
    rfl

/-- **Newton interpolation.** -/
theorem newton_spec : ∀ (n s : ℕ) (vs : List α), vs.length = n →
    (tp (newton O n s vs)).degree < n ∧
      ∀ i < n, (tp (newton O n s vs)).eval ((s + i : ℕ) : K) = M.sem (vs.getD i O.zero)
  | 0, s, vs, h => by
    simp [newton, M.sem_zero]
  | n + 1, s, [], h => by simp at h
  | n + 1, s, v :: vs, h => by
    have hl : (vs.mapIdx fun i x ↦ O.mul (O.add x (O.neg v)) (O.inv (O.natCast (i + 1)))).length = n := by
      simpa using h
    obtain ⟨hd, hev⟩ := newton_spec n (s + 1)
      (vs.mapIdx fun i x ↦ O.mul (O.add x (O.neg v)) (O.inv (O.natCast (i + 1)))) hl
    rw [newton]
    set f := newton O n (s + 1)
      (vs.mapIdx fun i x ↦ O.mul (O.add x (O.neg v)) (O.inv (O.natCast (i + 1)))) with hf
    have hpoly : tp (GPoly.add O [v] (GPoly.mul O [O.neg (O.natCast s), O.one] f)) =
        C (M.sem v) + (X - C (s : K)) * tp f := by
      rw [GPoly.toPoly_add, GPoly.toPoly_mul]
      simp [GPoly.toPoly_cons, M.sem_neg, M.sem_natCast, M.sem_one, sub_eq_add_neg, add_comm]
    rw [hpoly]
    refine ⟨?_, fun i hi ↦ ?_⟩
    · refine (degree_add_le _ _).trans_lt (max_lt ?_ ?_)
      · exact (degree_C_le).trans_lt (by exact_mod_cast Nat.succ_pos n)
      · refine (degree_mul_le _ _).trans_lt ?_
        have h1 : (X - C (s : K)).degree = 1 := degree_X_sub_C _
        rw [h1]
        calc 1 + (tp f).degree < 1 + (n : WithBot ℕ) := WithBot.add_lt_add_left (by simp) hd
          _ = ((n + 1 : ℕ) : WithBot ℕ) := by push_cast; ring
    · rcases i with _ | j
      · simp
      · have hj : j < n := by omega
        have := hev j hj
        have hcast : ((s + 1 + j : ℕ) : K) = ((s + (j + 1) : ℕ) : K) := by congr 1; omega
        rw [hcast] at this
        simp only [eval_add, eval_C, eval_mul, eval_sub, eval_X, this, List.getD_cons_succ]
        have hne : ((j + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero j)
        rw [List.getD_eq_getElem?_getD, List.getElem?_mapIdx]
        have hjl : j < vs.length := by simp at h; omega
        rw [List.getElem?_eq_getElem hjl, List.getD_eq_getElem _ _ hjl]
        simp only [Option.map_some, Option.getD_some, M.sem_mul, M.sem_add, M.sem_neg, M.sem_inv,
          M.sem_natCast]
        push_cast
        field_simp
        ring

lemma coeff_toPP_interpG (B e : ℕ) (ds : List (GPoly α)) (j : ℕ) :
    (toPP M (interpG O B e ds)).coeff j =
      if j < e then tp (newton O (B + 1) 0 (ds.map fun d ↦ d.getD j O.zero))
      else if j = e then 1 else 0 := by
  rw [coeff_toPP]
  unfold interpG
  by_cases hj : j < e
  · rw [if_pos hj, List.getD_append _ _ _ _ (by simpa using hj),
      List.getD_eq_getElem _ _ (by simpa using hj)]
    simp
  · rw [if_neg hj]
    by_cases he : j = e
    · subst he
      rw [if_pos rfl, List.getD_append_right _ _ _ _ (by simp)]
      simp [M.sem_one]
    · rw [if_neg he, List.getD_append_right _ _ _ _ (by simp; omega)]
      have : j - (List.map (fun j ↦ newton O (B + 1) 0 (List.map (fun d ↦ d.getD j O.zero) ds))
          (List.range e)).length ≥ 1 := by simp; omega
      rw [List.getD_eq_default _ _ (by simp; omega)]
      simp

/-- **The interpolated polynomial** has degree at most `B` in `t`, and its value at `a ≤ B` is the chosen divisor. -/
theorem interpG_spec {B e : ℕ} {ds : List (GPoly α)} (hds : ds.length = B + 1)
    (hmon : ∀ a ≤ B, (tp (ds.getD a [])).Monic ∧ (tp (ds.getD a [])).natDegree = e) :
    tdeg (toPP M (interpG O B e ds)) ≤ B ∧
      ∀ a ≤ B, (toPP M (interpG O B e ds)).map (evalRingHom (a : K)) = tp (ds.getD a []) := by
  refine ⟨tdeg_le_of_coeff fun j ↦ ?_, fun a ha ↦ ?_⟩
  · rw [coeff_toPP_interpG]
    split_ifs
    · have := (newton_spec M (B + 1) 0 (ds.map fun d ↦ d.getD j O.zero) (by simp [hds])).1
      rcases eq_or_ne (tp (newton O (B + 1) 0 (ds.map fun d ↦ d.getD j O.zero))) 0 with h0 | h0
      · rw [h0]; simp
      · exact Nat.lt_succ_iff.1 ((natDegree_lt_iff_degree_lt h0).2 (by exact_mod_cast this))
    · simp
    · simp
  · ext j
    rw [coeff_map, coe_evalRingHom, coeff_toPP_interpG]
    obtain ⟨hm, hn⟩ := hmon a ha
    split_ifs with h1 h2
    · have := (newton_spec M (B + 1) 0 (ds.map fun d ↦ d.getD j O.zero) (by simp [hds])).2 a
        (Nat.lt_succ_of_le ha)
      rw [zero_add] at this
      rw [this, getD_map_lt ds _ [] O.zero (by omega), coeff_toPoly_sem]
    · rw [eval_one, h2, ← hn]; exact hm.coeff_natDegree.symm
    · rw [eval_zero]; exact (coeff_eq_zero_of_natDegree_lt (by omega)).symm

section NSpec

variable {Q : COps (GFrac α)} [Differential (RatFunc K)] (N : CField (GFrac α) (RatFunc K) Q)
  (hN : ∀ a, N.sem a = GFrac.sem M a)

local notation "φ" => algebraMap K[X] (RatFunc K)

include hN in
/-- **The candidate over `K(t)`** is the interpolated polynomial with the variable scaled. -/
theorem toPoly_candCode (l : GPoly α) (hl : tp l ≠ 0) (B e : ℕ) (ds : List (GPoly α)) :
    GPoly.toPoly N (candCode O l B e ds) =
      sc (φ (tp l)) (C ((φ (tp l))⁻¹ ^ e) * (toPP M (interpG O B e ds)).map φ) := by
  have hc : φ (tp l) ≠ 0 := RatFunc.algebraMap_ne_zero hl
  ext j
  rw [coeff_toPoly_sem, sc_coeff, coeff_C_mul, coeff_map, coeff_toPP]
  unfold candCode
  by_cases hj : j < e
  · rw [List.getD_append _ _ _ _ (by simpa using hj), List.getD_eq_getElem _ _ (by simpa using hj)]
    simp only [List.getElem_map, List.getElem_range, hN, GFrac.sem, toPoly_gpow]
    rw [map_pow]
    have : (φ (tp l)) ^ e = φ (tp l) ^ j * φ (tp l) ^ (e - j) := by rw [← pow_add]; congr 1; omega
    rw [inv_pow, this]
    field_simp
  · by_cases he : j = e
    · subst he
      rw [List.getD_append_right _ _ _ _ (by simp)]
      have h1 : (interpG O B j ds).getD j [] = [O.one] := by
        unfold interpG
        rw [List.getD_append_right _ _ _ _ (by simp)]
        simp
      rw [h1]
      simp [hN, GFrac.sem, M.sem_one, hc]
    · rw [List.getD_append_right _ _ _ _ (by simp; omega),
        List.getD_eq_default _ _ (by simp; omega)]
      have h2 : (interpG O B e ds).getD j [] = [] := by
        unfold interpG
        rw [List.getD_append_right _ _ _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)]
      rw [h2]
      simp [N.sem_zero]

end NSpec

section Eval

local notation "φ" => algebraMap K[X] (RatFunc K)

/-- The polynomial `P(a, Y)` over `K`, as a code. -/
lemma toPoly_evalAt_map (a : ℕ) : ∀ q : List (GPoly α),
    tp (q.map (evalAt O a) ++ [O.one]) = (toPP M (q ++ [[O.one]])).map (evalRingHom (a : K))
  | [] => by simp [GPoly.toPoly_cons, toPP, M.sem_one, M.sem_zero]
  | N :: q => by
    rw [List.map_cons, List.cons_append, List.cons_append, GPoly.toPoly_cons, toPP,
      toPoly_evalAt_map a q, sem_evalAt]
    simp

/-- A coefficient of a monic polynomial over `K[t]` has degree at most the longest length. -/
lemma tdeg_toPP_le (q : List (GPoly α)) : tdeg (toPP M (q ++ [[O.one]])) ≤ (q.map List.length).foldr max 0 := by
  refine tdeg_le_of_coeff fun j ↦ ?_
  rw [coeff_toPP]
  by_cases hj : j < q.length
  · rw [List.getD_append _ _ _ _ hj]
    have h1 := GPoly.degree_toPoly_lt M (q.getD j [])
    have h2 : (q.getD j []).length ≤ (q.map List.length).foldr max 0 :=
      le_foldr_max' _ 0 _ (List.mem_map.2 ⟨q.getD j [], by
        rw [List.getD_eq_getElem _ _ hj]; exact List.getElem_mem hj, rfl⟩)
    rcases eq_or_ne (tp (q.getD j [])) 0 with h0 | h0
    · rw [h0]; simp
    · have := (natDegree_lt_iff_degree_lt h0).2 (h1.trans_le (by exact_mod_cast h2))
      omega
  · rw [List.getD_append_right _ _ _ _ (by omega)]
    rcases Nat.eq_zero_or_pos (j - q.length) with h0 | h0
    · rw [h0]; simp [M.sem_one]
    · rw [List.getD_eq_default _ _ (by simp; omega)]; simp

/-- **The common denominator of `p`** clears it. -/
lemma comDen_toPoly {Q : COps (GFrac α)} [Differential (RatFunc K)] (N : CField (GFrac α) (RatFunc K) Q)
    (hN : ∀ a, N.sem a = GFrac.sem M a) (p : GPoly (GFrac α)) :
    tp (comDen O (p.map (normFrac O))).1 ≠ 0 ∧
      (toPP M (comDen O (p.map (normFrac O))).2).map φ =
        C (φ (tp (comDen O (p.map (normFrac O))).1)) * GPoly.toPoly N p := by
  have hd : ∀ b ∈ p.map (normFrac O), tp b.2 ≠ 0 := fun b hb ↦ by
    obtain ⟨b0, _, rfl⟩ := List.mem_map.mp hb
    exact (normFrac_spec M b0).2.1.ne_zero
  obtain ⟨h0, hl, hm⟩ := comDen_spec M _ hd
  refine ⟨h0, ?_⟩
  have hD := RatFunc.algebraMap_ne_zero (K := K) h0
  ext j
  rw [coeff_map, coeff_toPP, coeff_C_mul, coeff_toPoly_sem]
  have hlen : (comDen O (p.map (normFrac O))).2.length = p.length := by simpa using hl
  by_cases hj : j < p.length
  · have e1 := congrArg (fun L ↦ L.getD j 0) hm
    rw [getD_map_lt (p.map (normFrac O)) _ (normFrac O Q.zero) 0 (by simpa using hj),
      getD_map_lt p _ Q.zero _ hj, getD_map_lt _ _ [] 0 (by omega)] at e1
    rw [← hN] at e1
    have e2 : N.sem (normFrac O (p.getD j Q.zero)) = N.sem (p.getD j Q.zero) := by
      rw [hN, hN]; exact (normFrac_spec M _).1
    rw [e2] at e1
    rw [e1]
    field_simp
  · rw [List.getD_eq_default _ _ (by omega), List.getD_eq_default _ _ (by omega), N.sem_zero]
    simp

/-- **Every monic divisor of positive degree is among the candidates.** -/
theorem cand_mem {fac : GPoly α → List (GPoly α)} (hfac : FacCl M fac) {Q : COps (GFrac α)}
    [Differential (RatFunc K)] (N : CField (GFrac α) (RatFunc K) Q) (hN : ∀ a, N.sem a = GFrac.sem M a)
    (p : GPoly (GFrac α)) {r : List (GPoly α)} {l : GPoly α}
    (hs : splitLead O (comDen O (p.map (normFrac O))).2 = some (r, l))
    (hp : GPoly.toPoly N p ≠ 0) (g : (RatFunc K)[X]) (hg : g.Monic) (hgd : g ∣ GPoly.toPoly N p)
    (h1 : 1 ≤ g.natDegree) : ∃ c ∈ candList O fac r l, GPoly.toPoly N c = g := by
  classical
  obtain ⟨hD, hcl⟩ := comDen_toPoly M N hN p
  obtain ⟨hl, hsp⟩ := splitLead_some M hs
  have hd : φ (tp (comDen O (p.map (normFrac O))).1) ≠ 0 := RatFunc.algebraMap_ne_zero hD
  have hA : (toPP M (r ++ [l])).map φ =
      C (φ (tp (comDen O (p.map (normFrac O))).1)) * GPoly.toPoly N p := by
    rw [← hsp]; exact hcl
  have hc : φ (tp l) ≠ 0 := RatFunc.algebraMap_ne_zero hl
  obtain ⟨u, hu, hrel⟩ := sc_rel M r hl hd hA
  set q := (scaleLow O l r).1 with hq
  have hqlen : q.length = r.length := length_scaleLow (O := O) l r
  set e := g.natDegree with he
  obtain ⟨hGm, hGd⟩ := monic_dvd_big hc hu hrel hg hgd
  set G := C (φ (tp l) ^ e) * sc (φ (tp l))⁻¹ g with hG
  have hP0 : (toPP M (q ++ [[O.one]])).Monic := monic_toPP_concat_one M q
  obtain ⟨G0, H0, hG0m, hG0, hP0eq, htd⟩ := exists_integral_divisor _ hP0 G hGm hGd
  have hinj : Function.Injective φ := IsFractionRing.injective _ _
  have hnp : (GPoly.toPoly N p).natDegree ≤ r.length := by
    have h1 : (C (φ (tp (comDen O (p.map (normFrac O))).1)) * GPoly.toPoly N p).natDegree =
        (GPoly.toPoly N p).natDegree := natDegree_C_mul hd
    rw [← h1, ← hA]
    exact natDegree_map_le.trans (natDegree_toPP_concat_le M r l)
  have heN : e ≤ r.length := (natDegree_le_of_dvd hgd hp).trans hnp
  have hGe : G.natDegree = e := by
    rw [hG, natDegree_C_mul (pow_ne_zero _ hc), natDegree_sc (inv_ne_zero hc)]
  have hG0e : G0.natDegree = e := by
    rw [← hGe, ← hG0, natDegree_map_eq_of_injective hinj]
  set B := (q.map List.length).foldr max 0 with hB
  have hP0B : tdeg (toPP M (q ++ [[O.one]])) ≤ B := tdeg_toPP_le M q
  have hG0B : tdeg G0 ≤ B := htd.trans hP0B
  -- the values at `a ≤ B`
  have hval : ∀ a : ℕ, a ≤ B → ∃ d : GPoly α, d ∈ (divsK O fac (q.map (evalAt O a) ++ [O.one]).length
      (q.map (evalAt O a) ++ [O.one])).filter (fun d ↦ (GPoly.trim O d).length == e + 1) ∧
      tp d = G0.map (evalRingHom (a : K)) := by
    intro a _
    have hPa := toPoly_evalAt_map M a q
    have hmon : (G0.map (evalRingHom (a : K))).Monic := hG0m.map _
    have hnd : (G0.map (evalRingHom (a : K))).natDegree = e := by
      rw [hG0m.natDegree_map, hG0e]
    have hP0m : (tp (q.map (evalAt O a) ++ [O.one])).Monic := by
      rw [hPa]; exact hP0.map _
    have hdvd : G0.map (evalRingHom (a : K)) ∣ tp (q.map (evalAt O a) ++ [O.one]) := by
      rw [hPa, hP0eq, Polynomial.map_mul]; exact dvd_mul_right _ _
    have hlt : (tp (q.map (evalAt O a) ++ [O.one])).natDegree <
        (q.map (evalAt O a) ++ [O.one]).length :=
      (natDegree_lt_iff_degree_lt hP0m.ne_zero).2 (GPoly.degree_toPoly_lt M _)
    obtain ⟨d, hd, hdeq⟩ := divsK_complete M hfac _ _ hP0m.ne_zero _ hmon hdvd
      ((natDegree_le_of_dvd hdvd hP0m.ne_zero).trans hlt.le)
    refine ⟨d, List.mem_filter.2 ⟨hd, ?_⟩, hdeq⟩
    have hd0 : tp d ≠ 0 := by rw [hdeq]; exact hmon.ne_zero
    have hne : GPoly.trim O d ≠ [] := fun h ↦ hd0 ((GPoly.trim_eq_nil_iff M d).1 h)
    rw [beq_iff_eq, GPoly.length_trim M hne, hdeq, hnd]
  choose! dfun hdf using hval
  set ds : List (GPoly α) := (List.range (B + 1)).map dfun with hds
  have hdsl : ds.length = B + 1 := by simp [hds]
  have hdsa : ∀ a ≤ B, ds.getD a [] = dfun a := fun a ha ↦ by
    rw [hds, getD_map_lt _ _ 0 [] (by simpa using Nat.lt_succ_of_le ha), List.getD_eq_getElem _ _
      (by simpa using Nat.lt_succ_of_le ha), List.getElem_range]
  have hmem : ds ∈ choices (fun a ↦ (divsK O fac (q.map (evalAt O a) ++ [O.one]).length
      (q.map (evalAt O a) ++ [O.one])).filter (fun d ↦ (GPoly.trim O d).length == e + 1)) (B + 1) :=
    mem_choices (B + 1) _ dfun fun a ha ↦ (hdf a (Nat.lt_succ_iff.1 ha)).1
  have hmon : ∀ a ≤ B, (tp (ds.getD a [])).Monic ∧ (tp (ds.getD a [])).natDegree = e := fun a ha ↦ by
    rw [hdsa a ha, (hdf a ha).2]
    exact ⟨hG0m.map _, by rw [hG0m.natDegree_map, hG0e]⟩
  obtain ⟨hdeg, hev⟩ := interpG_spec M hdsl hmon
  have hint : toPP M (interpG O B e ds) = G0 := by
    refine eq_of_eval_eq hdeg hG0B fun a ha ↦ ?_
    rw [hev a ha, hdsa a ha, (hdf a ha).2]
  obtain ⟨e', he'⟩ : ∃ e', e = e' + 1 := ⟨e - 1, by omega⟩
  refine ⟨candCode O l B e ds, ?_, ?_⟩
  · unfold candList
    rw [List.mem_flatMap]
    have hq' : (scaleLow O l r).1.length = r.length := length_scaleLow (O := O) l r
    refine ⟨e', List.mem_range.2 (by omega), List.mem_map.2 ⟨ds, ?_, by rw [he']⟩⟩
    rw [he'] at hmem
    exact hmem
  · rw [toPoly_candCode M N hN l hl, hint, hG0, hG, ← mul_assoc, ← C_mul, ← mul_pow,
      inv_mul_cancel₀ hc, one_pow, C_1, one_mul, sc_sc, inv_mul_cancel₀ hc, sc_one]

end Eval

section Final

variable {Q : COps (GFrac α)} [Differential (RatFunc K)] (N : CField (GFrac α) (RatFunc K) Q)
  (hN : ∀ a, N.sem a = GFrac.sem M a)

omit [Differential K] [CharZero K] in
lemma monic_append_one {β K' : Type*} [Field K'] [Differential K'] {Q' : COps β} (N' : CField β K' Q')
    (L : GPoly β) (x : β) (hx : N'.sem x = 1) :
    (GPoly.toPoly N' (L ++ [x])).Monic ∧ (GPoly.toPoly N' (L ++ [x])).natDegree = L.length := by
  have h : GPoly.toPoly N' (L ++ [x]) = GPoly.toPoly N' L + X ^ L.length := by
    rw [GPoly.toPoly_append, GPoly.toPoly_cons, hx, GPoly.toPoly_nil]; simp
  have hdeg : (GPoly.toPoly N' L).degree < (X ^ L.length : K'[X]).degree := by
    rw [degree_X_pow]; exact GPoly.degree_toPoly_lt N' L
  rw [h]
  exact ⟨(monic_X_pow _).add_of_right hdeg, by rw [natDegree_add_eq_right_of_degree_lt hdeg, natDegree_X_pow]⟩

include hN in
/-- **A candidate is monic**, of the degree its length says, and of positive degree. -/
lemma candList_props {fac : GPoly α → List (GPoly α)} {r : List (GPoly α)} {l : GPoly α}
    {c : GPoly (GFrac α)} (hc : c ∈ candList O fac r l) :
    (GPoly.toPoly N c).Monic ∧ c.length = (GPoly.toPoly N c).natDegree + 1 ∧
      1 ≤ (GPoly.toPoly N c).natDegree := by
  unfold candList at hc
  obtain ⟨e', -, hc⟩ := List.mem_flatMap.1 hc
  obtain ⟨ds, -, rfl⟩ := List.mem_map.1 hc
  unfold candCode
  have h1 : tp ([O.one] : GPoly α) = 1 := by simp [M.sem_one]
  have hx : N.sem (([O.one], [O.one]) : GFrac α) = 1 := by
    rw [hN]; simp [GFrac.sem, h1]
  obtain ⟨hm, hd⟩ := monic_append_one N _ _ hx
  refine ⟨hm, ?_, ?_⟩
  · rw [hd]; simp
  · rw [hd]; simp

/-- The division test is divisibility. -/
lemma dvd_test (p g : GPoly (GFrac α)) (hg : GPoly.toPoly N g ≠ 0) :
    GPoly.isZero Q (GPoly.divMod Q p g).2 = true ↔ GPoly.toPoly N g ∣ GPoly.toPoly N p := by
  rw [GPoly.isZero_iff N]
  exact rem_zero_iff N p g hg

include hN in
/-- With a leading coefficient found, the polynomial is not zero. -/
lemma ne_zero_of_splitLead (p : GPoly (GFrac α)) {r : List (GPoly α)} {l : GPoly α}
    (hs : splitLead O (comDen O (p.map (normFrac O))).2 = some (r, l)) : GPoly.toPoly N p ≠ 0 := by
  obtain ⟨hD, hcl⟩ := comDen_toPoly M N hN p
  obtain ⟨hl, hsp⟩ := splitLead_some M hs
  intro h0
  rw [h0, mul_zero] at hcl
  have h1 : toPP M (comDen O (p.map (normFrac O))).2 = 0 :=
    Polynomial.map_injective _ (IsFractionRing.injective _ _) (by rw [hcl, Polynomial.map_zero])
  rw [hsp] at h1
  have := congrArg (fun q : K[X][X] ↦ q.coeff r.length) h1
  simp only [coeff_toPP, coeff_zero] at this
  rw [List.getD_append_right _ _ _ _ (le_refl _)] at this
  simp at this
  exact hl this

include hN in
/-- **`facKtG` is a factorization procedure over `K(t)`.** -/
theorem facKtG_spec {fac : GPoly α → List (GPoly α)} (hfac : FacCl M fac) :
    FacCl N (facKtG O Q fac) := by
  classical
  have key : ∀ p : GPoly (GFrac α), ∀ g ∈ facKtG O Q fac p, ∃ r l,
      splitLead O (comDen O (p.map (normFrac O))).2 = some (r, l) ∧ g ∈ candList O fac r l ∧
      GPoly.toPoly N g ∣ GPoly.toPoly N p ∧
      ∀ h ∈ candList O fac r l, GPoly.toPoly N h ∣ GPoly.toPoly N p →
        ¬ (h.length < g.length ∧ GPoly.toPoly N h ∣ GPoly.toPoly N g) := by
    intro p g hg
    unfold facKtG at hg
    split at hg
    · simp at hg
    · rename_i r l hs
      obtain ⟨hgc', hall⟩ := List.mem_filter.1 hg
      obtain ⟨hgc, hgt⟩ := List.mem_filter.1 hgc'
      have hgm := (candList_props M N hN hgc).1
      refine ⟨r, l, hs, hgc, (dvd_test N p g hgm.ne_zero).1 hgt, fun h hh hhp ⟨hlt, hdv⟩ ↦ ?_⟩
      have hhm := (candList_props M N hN hh).1
      have := List.all_eq_true.1 hall h (List.mem_filter.2 ⟨hh,
        (dvd_test N p h hhm.ne_zero).2 hhp⟩)
      have ht : GPoly.isZero Q (GPoly.divMod Q g h).2 = true := (dvd_test N g h hhm.ne_zero).2 hdv
      simp [hlt, ht] at this
  refine ⟨fun p q hq ↦ ?_, fun p q hq ↦ ?_, fun p q hq ↦ ?_, fun p hp g hgm hgi hgd ↦ ?_⟩
  · obtain ⟨r, l, hs, hqc, -⟩ := key p q hq
    exact (candList_props M N hN hqc).1
  · obtain ⟨r, l, hs, hqc, hqp, hmin⟩ := key p q hq
    obtain ⟨hqm, hqlen, hq1⟩ := candList_props M N hN hqc
    have hp0 := ne_zero_of_splitLead M N hN p hs
    rw [hqm.irreducible_iff_natDegree]
    refine ⟨fun h1 ↦ by rw [h1] at hq1; simp at hq1, fun f g hf hg hfg ↦ ?_⟩
    by_contra hcon
    push_neg at hcon
    obtain ⟨hf0, hg0⟩ := hcon
    have hdeg := hf.natDegree_mul hg
    rw [hfg] at hdeg
    have hfd : f ∣ GPoly.toPoly N p := (Dvd.intro _ hfg).trans hqp
    obtain ⟨h, hhc, hheq⟩ := cand_mem M hfac N hN p hs hp0 f hf hfd (by omega)
    obtain ⟨hhm, hhlen, -⟩ := candList_props M N hN hhc
    refine hmin h hhc (hheq ▸ hfd) ⟨?_, hheq ▸ Dvd.intro _ hfg⟩
    rw [hhlen, hqlen, hheq]
    omega
  · obtain ⟨r, l, hs, hqc, hqp, -⟩ := key p q hq
    exact hqp
  · rcases hs : splitLead O (comDen O (p.map (normFrac O))).2 with _ | ⟨r, l⟩
    · exfalso
      obtain ⟨hD, hcl⟩ := comDen_toPoly M N hN p
      have h1 := splitLead_none M hs
      rw [h1, Polynomial.map_zero] at hcl
      have hd : algebraMap K[X] (RatFunc K) (tp (comDen O (p.map (normFrac O))).1) ≠ 0 :=
        RatFunc.algebraMap_ne_zero hD
      exact hp ((mul_eq_zero.1 hcl.symm).resolve_left (by simpa using hd))
    · have hg1 : 1 ≤ g.natDegree := by
        by_contra h0
        exact hgi.not_isUnit (by rw [eq_one_of_monic_natDegree_zero hgm (by omega)]; exact isUnit_one)
      obtain ⟨c, hcc, hceq⟩ := cand_mem M hfac N hN p hs hp g hgm hgd hg1
      obtain ⟨hcm, hclen, hc1⟩ := candList_props M N hN hcc
      refine ⟨c, ?_, hceq⟩
      unfold facKtG
      rw [hs]
      simp only
      refine List.mem_filter.2 ⟨List.mem_filter.2 ⟨hcc, (dvd_test N p c hcm.ne_zero).2 (hceq ▸ hgd)⟩, ?_⟩
      refine List.all_eq_true.2 fun h hh ↦ ?_
      obtain ⟨hhc, hht⟩ := List.mem_filter.1 hh
      obtain ⟨hhm, hhlen, hh1⟩ := candList_props M N hN hhc
      by_contra hbad
      have hb : h.length < c.length ∧ GPoly.isZero Q (GPoly.divMod Q c h).2 = true := by
        simpa using hbad
      have hdv : GPoly.toPoly N h ∣ g := hceq ▸ (dvd_test N c h hhm.ne_zero).1 hb.2
      obtain ⟨k, hk⟩ := hdv
      rcases hgi.isUnit_or_isUnit hk with hu | hu
      · exact absurd (natDegree_eq_zero_of_isUnit hu) (by omega)
      · have := natDegree_eq_zero_of_isUnit hu
        have hkz : k ≠ 0 := fun h0 ↦ hgm.ne_zero (by rw [hk, h0, mul_zero])
        have hgd : g.natDegree = (GPoly.toPoly N h).natDegree := by
          rw [hk, natDegree_mul hhm.ne_zero hkz, this, add_zero]
        have hcd : (GPoly.toPoly N c).natDegree = g.natDegree := by rw [hceq]
        have := hb.1
        omega

end Final

end KSpec

section Transfer

variable {β K' : Type*} [Field K'] {Q1 Q2 : COps β}
set_option linter.style.haveILetI false

/-- `FacCl` depends on the semantics only, not on the derivation or the operations. -/
lemma facCl_of_sem (d1 d2 : Differential K') (N1 : @CField β K' _ d1 Q1) (N2 : @CField β K' _ d2 Q2)
    (h : @CField.sem β K' _ d1 Q1 N1 = @CField.sem β K' _ d2 Q2 N2) {f : GPoly β → List (GPoly β)} (hf : @FacCl β Q1 K' _ d1 N1 f) :
    @FacCl β Q2 K' _ d2 N2 f := by
  have hq : ∀ p : GPoly β, @GPoly.toPoly β K' _ d1 Q1 N1 p = @GPoly.toPoly β K' _ d2 Q2 N2 p := by
    intro p
    induction p with
    | nil => rfl
    | cons a p ih => simp only [GPoly.toPoly]; rw [ih, h]
  obtain ⟨h1, h2, h3, h4⟩ := hf
  simp only [hq] at h1 h2 h3 h4
  exact ⟨h1, h2, h3, h4⟩

end Transfer

/-- **Factoring passes from `K` to `K(t)`.** The derivation plays no role. -/
theorem facKt_spec {α : Type*} {O : COps α} {K : Type*} [Field K] [Differential K] [CharZero K]
    (M : CField α K O) {fac : GPoly α → List (GPoly α)} (hfac : FacCl M fac) (w : GPoly α) :
    letI := ratFuncOfDeriv (GPoly.toPoly M w)
    FacCl (CField.nmonomial M w) (facKt O fac) := by
  have h0 := @facKtG_spec α O K _ _ _ M (O.nmonomial []) (ratFuncOfDeriv (GPoly.toPoly M ([] : GPoly α)))
    (CField.nmonomial M []) (fun _ ↦ rfl) fac hfac
  exact facCl_of_sem (ratFuncOfDeriv (GPoly.toPoly M ([] : GPoly α)))
    (ratFuncOfDeriv (GPoly.toPoly M w)) (CField.nmonomial M []) (CField.nmonomial M w) rfl h0

end VerifiedRisch.FKt
