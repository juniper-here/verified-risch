import VerifiedRisch.FinExt
import VerifiedRisch.FactorAlgNorm
import VerifiedRisch.FactorAlg
import VerifiedRisch.FactorLift
import VerifiedRisch.R2CurvePres
import VerifiedRisch.KtRoots
import VerifiedRisch.LdrRows
import VerifiedRisch.R2LinAlgSpec
import VerifiedRisch.R2StepCode
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.Algebra.Polynomial.Bivariate

/-!
# Factors over `K(t)` from factors over `K`

Monic divisors of a monic `P ∈ K[t][Y]` over `K(t)` have coefficients in `K[t]` (Gauss) and degree in `t` at most
that of `P`. So they are determined by their values at `t = 0, …, B`, which are monic divisors of `P(a, Y)` over `K`.

`facKt` takes the squarefree part of `P`. At a point `a` where `P(a, Y)` is squarefree too, each divisor of `P(a, Y)` gives at most one divisor of `P`,
found by lifting (`liftVals`, `FactorLift`), so there is one candidate for each. A candidate is kept if it divides `P` and no smaller one divides it.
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

/-- The monic divisors of `q` built from the factors `fs`, each once if the `fs` are distinct. `n` bounds the depth. -/
def divsF : ℕ → List (GPoly α) → GPoly α → List (GPoly α)
  | 0, _, _ => [[O.one]]
  | _ + 1, [], _ => [[O.one]]
  | n + 1, f :: fs, q =>
    let r := GPoly.divMod O q f
    divsF n fs q ++ if GPoly.isZero O r.2 then (divsF n (f :: fs) r.1).map fun g ↦ GPoly.trim O (GPoly.mul O f g) else []

/-- The monic divisors of `q` of degree at most `n`, from the factorization `fac`. -/
def divsK (fac : GPoly α → List (GPoly α)) (n : ℕ) (q : GPoly α) : List (GPoly α) :=
  let fs := fac q
  divsF O (n + fs.length) fs q

/-- The lower coefficients of the monic polynomial over `K[t]` interpolating one divisor of degree `e` at each of the points `0, …, B`. -/
def interpL (e : ℕ) (ds : List (GPoly α)) : List (GPoly α) := (List.range e).map fun j ↦ R2.interp O (ds.map fun d ↦ d.getD j O.zero)

/-- The interpolating polynomial. -/
abbrev interpG (e : ℕ) (ds : List (GPoly α)) : List (GPoly α) := interpL O e ds ++ [[O.one]]

/-- The polynomial `G(l y) / lᵉ` over `K(t)` for a monic `G` of degree `e`, given by its lower coefficients `g`. -/
def candCode (l : GPoly α) (g : List (GPoly α)) : GPoly (GFrac α) :=
  (List.range g.length).map (fun j ↦ (g.getD j [], gpow O l (g.length - j))) ++ [([O.one], [O.one])]

/-- The value of `P = Σ qⱼ(t) Yʲ + Yⁿ` at `t = a`. -/
def valueAt (q : List (GPoly α)) (a : ℕ) : GPoly α := q.map (fun c ↦ horner O id (O.natCast a) c) ++ [O.one]

/-- A point `a` where `P(a, Y)` is squarefree, `P = Σ qⱼ(t) Yʲ + Yⁿ`. There is one among those tried if `P` is squarefree. -/
def sqfreePt (q : List (GPoly α)) : Option ℕ :=
  (List.range (2 * q.length * ((q.map List.length).foldr max 0 + 1) + 1)).find? fun a ↦ R2.sqfreeP O (valueAt O q a)

/-- What `valueLists` needs for all degrees, computed once: a point `a` where `P(a, Y)` is squarefree, for `P = Σ qⱼ(t) Yʲ + Yⁿ`, with the monic divisors there; or, if none is
found, the divisors of `P(a, Y)` for `a = 0, …, B`. -/
def pointDivs (fac : GPoly α → List (GPoly α)) (q : List (GPoly α)) (B : ℕ) : ℕ × List (GPoly α) ⊕ List (List (GPoly α)) :=
  let divs (a : ℕ) : List (GPoly α) := let v := valueAt O q a; divsK O fac v.length v
  match sqfreePt O q with
  | some a => .inl (a, divs a)
  | none => .inr ((List.range (B + 1)).map divs)

/-- The choices of values at `0, …, B` for a monic divisor of degree `e` of `P`. At a point `a` where `P(a, Y)` is squarefree, the value
there determines the divisor (`liftVals`). If no such point is found, any combination of divisors of `P(a, Y)`, `a = 0, …, B`. -/
def valueLists (q : List (GPoly α)) (B : ℕ) (D : ℕ × List (GPoly α) ⊕ List (List (GPoly α))) (e : ℕ) : List (List (GPoly α)) :=
  match D with
  | .inl (a, ds) => (ds.filter fun d ↦ (GPoly.trim O d).length == e + 1).map (liftVals O q a B (valueAt O q a))
  | .inr l => (l.map fun ds ↦ ds.filter fun d ↦ (GPoly.trim O d).length == e + 1).sections

/-- **The candidates**: the monic divisors of positive degree, up to the choice of code. For each degree `e` below that of `P` and each choice of values at
`a = 0, …, B`, the interpolated divisor of `P`, scaled back; and `P` itself. -/
def candList (fac : GPoly α → List (GPoly α)) (r : List (GPoly α)) (l : GPoly α) : List (GPoly (GFrac α)) :=
  let q := (scaleLow O l r).1
  let B := (q.map List.length).foldr max 0
  let D := pointDivs O fac q B
  ((List.range (q.length - 1)).flatMap fun e' ↦ (valueLists O q B D (e' + 1)).map fun ds ↦ candCode O l (interpL O (e' + 1) ds)) ++
    if q = [] then [] else [candCode O l q]

/-- **Factors over `K(t)`**, with the arithmetic of `K(t)` given by `Q`. -/
def facKtG (Q : COps (GFrac α)) (fac : GPoly α → List (GPoly α)) (p : GPoly (GFrac α)) :
    List (GPoly (GFrac α)) :=
  match splitLead O (comDen O (p.map (normFrac O))).2 with
  | none => []
  | some (r, l) =>
    let cands := (candList O fac r l).filter fun g ↦ GPoly.isZero Q (GPoly.divMod Q p g).2
    cands.filter fun g ↦ cands.all fun h ↦
      !(h.length < g.length && GPoly.isZero Q (GPoly.divMod Q g h).2)

/-- `p` has a value at a point of `K` that shows that `p` is squarefree. -/
def sqfreeAtPt (p : GPoly (GFrac α)) : Bool :=
  match splitLead O (comDen O (p.map (normFrac O))).2 with
  | none => false
  | some (r, l) => (sqfreePt O (scaleLow O l r).1).isSome

/-- **Factors over `K(t)`, from factors over `K`.** The squarefree part is computed only if no value shows that `p` is squarefree: the gcd over `K(t)` is
slow. -/
def facKt (fac : GPoly α → List (GPoly α)) (p : GPoly (GFrac α)) : List (GPoly (GFrac α)) :=
  if sqfreeAtPt O p then facKtG O (O.nmonomial []) fac p else facSqfree (O.nmonomial []) (facKtG O (O.nmonomial []) fac) p

end Code

section KSpec

variable {α : Type*} {O : COps α} {K : Type*} [Field K] [Differential K] [CharZero K] (M : CField α K O)

local notation "tp" => GPoly.toPoly M

/-- The quotient of `divMod` is exact when the divisor divides. -/
lemma eq_mul_div (p d : GPoly α) (hd : tp d ≠ 0) (hdvd : tp d ∣ tp p) :
    tp p = tp d * tp (GPoly.div O p d) := by
  have h := GPoly.divMod_spec M p d
  rw [GPoly.divMod_exact M p d hd hdvd, add_zero] at h
  rw [h, mul_comm]; rfl

/-- **Every monic divisor with its irreducible factors in `fs` is listed.** -/
lemma divsF_complete : ∀ (n : ℕ) (fs : List (GPoly α)) (q : GPoly α), (∀ f ∈ fs, (tp f).Monic ∧ Irreducible (tp f)) → tp q ≠ 0 →
    ∀ g : K[X], g.Monic → g ∣ tp q → (∀ i : K[X], i.Monic → Irreducible i → i ∣ g → ∃ f ∈ fs, tp f = i) →
      g.natDegree + fs.length ≤ n → ∃ d ∈ divsF O n fs q, tp d = g := by
  have one (g : K[X]) (h : g = 1) : tp [O.one] = g := by rw [h]; simp [M.sem_one]
  intro n
  induction n with
  | zero => exact fun fs q _ _ g hg _ _ hn ↦ ⟨_, by simp [divsF], one g (eq_one_of_monic_natDegree_zero hg (by omega))⟩
  | succ n ih =>
    intro fs q hfs hq g hg hgq hi hn
    match fs with
    | [] =>
      refine ⟨_, by simp [divsF], one g (by_contra fun h1 ↦ ?_)⟩
      obtain ⟨i, him, hii, hig⟩ := exists_monic_irreducible_factor g (fun hu ↦ h1 (hg.eq_one_of_isUnit hu))
      simpa using hi i him hii hig
    | f :: fs =>
      obtain ⟨hfm, hfi⟩ := hfs f (by simp)
      simp only [divsF, List.mem_append]
      by_cases hfg : tp f ∣ g
      · obtain ⟨g', rfl⟩ := hfg
        have hg' : g'.Monic := hfm.of_mul_monic_left hg
        have hfq : tp f ∣ tp q := (Dvd.intro _ rfl).trans hgq
        have hqf := eq_mul_div M q f hfm.ne_zero hfq
        have hdeg : 1 ≤ (tp f).natDegree := hfi.natDegree_pos
        rw [hfm.natDegree_mul hg'] at hn
        obtain ⟨d, hd, rfl⟩ := ih (f :: fs) (GPoly.divMod O q f).1 hfs (fun h0 ↦ hq (by rw [hqf, GPoly.div, h0, mul_zero])) g' hg'
          ((mul_dvd_mul_iff_left hfm.ne_zero).1 (by rw [hqf] at hgq; exact hgq)) (fun i h1 h2 h3 ↦ hi i h1 h2 (h3.mul_left _)) (by simp at hn ⊢; omega)
        refine ⟨GPoly.trim O (GPoly.mul O f d), .inr ?_, by rw [GPoly.toPoly_trim, GPoly.toPoly_mul]⟩
        rw [ite_eq_left ((R2.isZero_mod_iff M q f hfm.ne_zero).2 hfq)]
        exact List.mem_map.2 ⟨d, hd, rfl⟩
      · obtain ⟨d, hd, h⟩ := ih fs q (fun f' h ↦ hfs f' (by simp [h])) hq g hg hgq (fun i h1 h2 h3 ↦ by
          obtain ⟨f', h4, h5⟩ := hi i h1 h2 h3
          rcases List.mem_cons.1 h4 with rfl | h4
          · exact absurd (h5 ▸ h3) hfg
          · exact ⟨f', h4, h5⟩) (by simp at hn; omega)
        exact ⟨d, .inl hd, h⟩

/-- **Every monic divisor is listed.** -/
theorem divsK_complete {fac : GPoly α → List (GPoly α)} (hfac : FacCl M fac) (n : ℕ) (q : GPoly α) (hq : tp q ≠ 0) (g : K[X])
    (hg : g.Monic) (hgq : g ∣ tp q) (hn : g.natDegree ≤ n) : ∃ d ∈ divsK O fac n q, tp d = g :=
  divsF_complete M _ _ q (fun f hf ↦ ⟨hfac.monic q f hf, hfac.irr q f hf⟩) hq g hg hgq
    (fun i h1 h2 h3 ↦ hfac.complete q hq i h1 h2 (h3.trans hgq)) (by omega)

lemma coeff_toPP_interpG (e : ℕ) (ds : List (GPoly α)) (j : ℕ) :
    (toPP M (interpG O e ds)).coeff j =
      if j < e then tp (R2.interp O (ds.map fun d ↦ d.getD j O.zero))
      else if j = e then 1 else 0 := by
  rw [coeff_toPP]
  unfold interpG interpL
  by_cases hj : j < e
  · rw [ite_eq_left hj, List.getD_append _ _ _ _ (by simpa using hj),
      List.getD_eq_getElem _ _ (by simpa using hj)]
    simp
  · rw [ite_eq_right hj]
    by_cases he : j = e
    · subst he
      rw [ite_eq_left rfl, List.getD_append_right _ _ _ _ (by simp)]
      simp [M.sem_one]
    · rw [ite_eq_right he, List.getD_append_right _ _ _ _ (by simp; omega)]
      have : j - (List.map (fun j ↦ R2.interp O (List.map (fun d ↦ d.getD j O.zero) ds))
          (List.range e)).length ≥ 1 := by simp; omega
      rw [List.getD_eq_default _ _ (by simp; omega)]
      simp

/-- **The interpolated polynomial** has degree at most `B` in `t`, and its value at `a ≤ B` is the chosen divisor. -/
theorem interpG_spec {B e : ℕ} {ds : List (GPoly α)} (hds : ds.length = B + 1)
    (hmon : ∀ a ≤ B, (tp (ds.getD a [])).Monic ∧ (tp (ds.getD a [])).natDegree = e) :
    tdeg (toPP M (interpG O e ds)) ≤ B ∧
      ∀ a ≤ B, (toPP M (interpG O e ds)).map (evalRingHom (a : K)) = tp (ds.getD a []) := by
  refine ⟨tdeg_le_of_coeff fun j ↦ ?_, fun a ha ↦ ?_⟩
  · rw [coeff_toPP_interpG]
    split_ifs
    · have := R2.degree_interp_lt M (ds.map fun d ↦ d.getD j O.zero)
      rw [List.length_map, hds] at this
      rcases eq_or_ne (tp (R2.interp O (ds.map fun d ↦ d.getD j O.zero))) 0 with h0 | h0
      · rw [h0]; simp
      · exact Nat.lt_succ_iff.1 ((natDegree_lt_iff_degree_lt h0).2 (by exact_mod_cast this))
    · simp
    · simp
  · ext j
    rw [coeff_map, coe_evalRingHom, coeff_toPP_interpG]
    obtain ⟨hm, hn⟩ := hmon a ha
    split_ifs with h1 h2
    · rw [R2.eval_interp M _ a (by simpa [hds] using Nat.lt_succ_of_le ha), getD_map_lt ds _ [] O.zero (by omega), coeff_toPoly_sem]
    · rw [eval_one, h2, ← hn]; exact hm.coeff_natDegree.symm
    · rw [eval_zero]; exact (coeff_eq_zero_of_natDegree_lt (by omega)).symm

section NSpec

variable {Q : COps (GFrac α)} [Differential (RatFunc K)] (N : CField (GFrac α) (RatFunc K) Q)
  (hN : ∀ a, N.sem a = GFrac.sem M a)

local notation "φ" => algebraMap K[X] (RatFunc K)

include hN in
/-- **The candidate over `K(t)`** is the interpolated polynomial with the variable scaled. -/
theorem toPoly_candCode (l : GPoly α) (hl : tp l ≠ 0) (g : List (GPoly α)) :
    GPoly.toPoly N (candCode O l g) =
      sc (φ (tp l)) (C ((φ (tp l))⁻¹ ^ g.length) * (toPP M (g ++ [[O.one]])).map φ) := by
  have hc : φ (tp l) ≠ 0 := RatFunc.algebraMap_ne_zero hl
  ext j
  rw [coeff_toPoly_sem, sc_coeff, coeff_C_mul, coeff_map, coeff_toPP]
  unfold candCode
  rcases lt_trichotomy j g.length with hj | rfl | hj
  · rw [List.getD_append _ _ _ _ (by simpa using hj), List.getD_append _ _ _ _ hj, List.getD_eq_getElem _ _ (by simpa using hj)]
    simp only [List.getElem_map, List.getElem_range, hN, GFrac.sem, toPoly_gpow]
    rw [map_pow]
    have : (φ (tp l)) ^ g.length = φ (tp l) ^ j * φ (tp l) ^ (g.length - j) := by rw [← pow_add]; congr 1; omega
    rw [inv_pow, this]
    field_simp
  · rw [List.getD_append_right _ _ _ _ (by simp), List.getD_append_right _ _ _ _ le_rfl]
    simp [hN, GFrac.sem, M.sem_one, hc]
  · rw [List.getD_append_right _ _ _ _ (by simp; omega), List.getD_append_right _ _ _ _ hj.le,
      List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)]
    simp [N.sem_zero]

end NSpec

section Eval

local notation "φ" => algebraMap K[X] (RatFunc K)

/-- The polynomial `P(a, Y)` over `K`, as a code. -/
lemma toPoly_eval_map (a : ℕ) : ∀ q : List (GPoly α),
    tp (q.map (fun c ↦ horner O id (O.natCast a) c) ++ [O.one]) = (toPP M (q ++ [[O.one]])).map (evalRingHom (a : K))
  | [] => by simp [GPoly.toPoly_cons, toPP, M.sem_one]
  | N :: q => by
    rw [List.map_cons, List.cons_append, List.cons_append, GPoly.toPoly_cons, toPP,
      toPoly_eval_map a q, sem_horner_id M, M.sem_natCast]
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
  have hP0ab : ∀ a : ℕ, tp (valueAt O q a) = (toPP M (q ++ [[O.one]])).map (evalRingHom (a : K)) := fun a ↦
    (toPoly_eval_map M a q).trans rfl
  have hback : sc (φ (tp l)) (C ((φ (tp l))⁻¹ ^ e) * G0.map φ) = g := by
    rw [hG0, hG, ← mul_assoc, ← C_mul, ← mul_pow, inv_mul_cancel₀ hc, one_pow, C_1, one_mul, sc_sc, inv_mul_cancel₀ hc, sc_one]
  have hne : q ≠ [] := by rintro h; rw [h] at hqlen; simp at hqlen; omega
  by_cases hfull : e = q.length
  · have hlenP : (toPP M (q ++ [[O.one]])).natDegree = q.length := by
      have h2 := natDegree_le_of_dvd (Dvd.intro _ hP0eq.symm) hP0.ne_zero
      exact le_antisymm (natDegree_toPP_concat_le M q _) (by omega)
    have hPG : toPP M (q ++ [[O.one]]) = G0 :=
      (eq_of_monic_of_dvd_of_natDegree_le hG0m hP0 (Dvd.intro _ hP0eq.symm) (by omega))
    refine ⟨candCode O l q, ?_, ?_⟩
    · unfold candList
      rw [List.mem_append, ← hq, ite_eq_right hne]
      exact Or.inr (List.mem_singleton_self _)
    · rw [toPoly_candCode M N hN l hl, hPG, ← hfull, hback]
  have hval : ∀ a : ℕ, ∃ d : GPoly α, d ∈ (divsK O fac (valueAt O q a).length
      (valueAt O q a)).filter (fun d ↦ (GPoly.trim O d).length == e + 1) ∧
      tp d = G0.map (evalRingHom (a : K)) := by
    intro a
    have hPa := hP0ab a
    have hmon : (G0.map (evalRingHom (a : K))).Monic := hG0m.map _
    have hnd : (G0.map (evalRingHom (a : K))).natDegree = e := by
      rw [hG0m.natDegree_map, hG0e]
    have hP0m : (tp (valueAt O q a)).Monic := by
      rw [hPa]; exact hP0.map _
    have hdvd : G0.map (evalRingHom (a : K)) ∣ tp (valueAt O q a) := by
      rw [hPa, hP0eq, Polynomial.map_mul]; exact dvd_mul_right _ _
    have hlt : (tp (valueAt O q a)).natDegree <
        (valueAt O q a).length :=
      (natDegree_lt_iff_degree_lt hP0m.ne_zero).2 (GPoly.degree_toPoly_lt M _)
    obtain ⟨d, hd, hdeq⟩ := divsK_complete M hfac _ _ hP0m.ne_zero _ hmon hdvd
      ((natDegree_le_of_dvd hdvd hP0m.ne_zero).trans hlt.le)
    refine ⟨d, List.mem_filter.2 ⟨hd, ?_⟩, hdeq⟩
    have hd0 : tp d ≠ 0 := by rw [hdeq]; exact hmon.ne_zero
    have hne : GPoly.trim O d ≠ [] := fun h ↦ hd0 ((GPoly.trim_eq_nil_iff M d).1 h)
    rw [beq_iff_eq, GPoly.length_trim M hne, hdeq, hnd]
  obtain ⟨ds, hmem, hdsl, hds⟩ : ∃ ds ∈ valueLists O q B (pointDivs O fac q B) e, ds.length = B + 1 ∧ ∀ a ≤ B, tp (ds.getD a []) = G0.map (evalRingHom (a : K)) := by
    unfold valueLists pointDivs
    rcases hfind : sqfreePt O q with _ | a
    · choose dfun hdf using hval
      simp only
      refine ⟨(List.range (B + 1)).map dfun, ?_, by simp, fun a ha ↦ ?_⟩
      · rw [List.map_map, List.mem_sections, List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]
        exact fun a _ ↦ (hdf a).1
      · rw [List.getD_eq_getElem _ _ (by simpa using Nat.lt_succ_of_le ha), List.getElem_map, List.getElem_range]
        exact (hdf a).2
    · obtain ⟨d, hd, hdG⟩ := hval a
      have hsq := List.find?_some hfind
      have hPa0 : tp (valueAt O q a) ≠ 0 := by rw [hP0ab]; exact (hP0.map _).ne_zero
      obtain ⟨h1, h2⟩ := liftVals_spec M (q := q) (G := G0) (H := H0) hP0eq.symm hG0m (fun j ↦ (natDegree_coeff_le_tdeg G0 j).trans hG0B) a (hP0ab a)
        (R2.squarefree_of_sqfreeP M _ hPa0 (by simpa using hsq)) hdG
      simp only
      exact ⟨_, List.mem_map.2 ⟨d, hd, rfl⟩, h1, h2⟩
  have hmon : ∀ a ≤ B, (tp (ds.getD a [])).Monic ∧ (tp (ds.getD a [])).natDegree = e := fun a ha ↦ by
    rw [hds a ha]
    exact ⟨hG0m.map _, by rw [hG0m.natDegree_map, hG0e]⟩
  obtain ⟨hdeg, hev⟩ := interpG_spec M hdsl hmon
  have hint : toPP M (interpG O e ds) = G0 := by
    refine eq_of_eval_eq hdeg hG0B fun a ha ↦ ?_
    rw [hev a ha, hds a ha]
  obtain ⟨e', he'⟩ : ∃ e', e = e' + 1 := ⟨e - 1, by omega⟩
  have hlen : (interpL O e ds).length = e := by simp [interpL]
  refine ⟨candCode O l (interpL O e ds), ?_, ?_⟩
  · unfold candList
    rw [List.mem_append, List.mem_flatMap]
    have hq' : (scaleLow O l r).1.length = r.length := length_scaleLow (O := O) l r
    refine Or.inl ⟨e', List.mem_range.2 (by omega), List.mem_map.2 ⟨ds, ?_, by rw [he']⟩⟩
    rw [he'] at hmem
    exact hmem
  · rw [toPoly_candCode M N hN l hl, hlen, hint, hback]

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
  obtain ⟨g, hg, rfl⟩ : ∃ g : List (GPoly α), 1 ≤ g.length ∧ candCode O l g = c := by
    rcases List.mem_append.1 hc with hc | hc
    · obtain ⟨e', -, hc⟩ := List.mem_flatMap.1 hc
      obtain ⟨ds, -, rfl⟩ := List.mem_map.1 hc
      exact ⟨_, by simp [interpL], rfl⟩
    · split_ifs at hc with h
      · simp at hc
      · exact ⟨_, List.length_pos_iff.2 h, (List.mem_singleton.1 hc).symm⟩
  unfold candCode
  have h1 : tp ([O.one] : GPoly α) = 1 := by simp [M.sem_one]
  have hx : N.sem (([O.one], [O.one]) : GFrac α) = 1 := by
    rw [hN]; simp [GFrac.sem, h1]
  obtain ⟨hm, hd⟩ := monic_append_one N _ _ hx
  refine ⟨hm, ?_, ?_⟩
  · rw [hd]; simp
  · rw [hd]; simpa using hg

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
      refine ⟨r, l, hs, hgc, (R2.isZero_mod_iff N p g hgm.ne_zero).1 hgt, fun h hh hhp ⟨hlt, hdv⟩ ↦ ?_⟩
      have hhm := (candList_props M N hN hh).1
      have := List.all_eq_true.1 hall h (List.mem_filter.2 ⟨hh,
        (R2.isZero_mod_iff N p h hhm.ne_zero).2 hhp⟩)
      have ht : GPoly.isZero Q (GPoly.divMod Q g h).2 = true := (R2.isZero_mod_iff N g h hhm.ne_zero).2 hdv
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
    push Not at hcon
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
      refine List.mem_filter.2 ⟨List.mem_filter.2 ⟨hcc, (R2.isZero_mod_iff N p c hcm.ne_zero).2 (hceq ▸ hgd)⟩, ?_⟩
      refine List.all_eq_true.2 fun h hh ↦ ?_
      obtain ⟨hhc, hht⟩ := List.mem_filter.1 hh
      obtain ⟨hhm, hhlen, hh1⟩ := candList_props M N hN hhc
      by_contra hbad
      have hb : h.length < c.length ∧ GPoly.isZero Q (GPoly.divMod Q c h).2 = true := by
        simpa using hbad
      have hdv : GPoly.toPoly N h ∣ g := hceq ▸ (R2.isZero_mod_iff N c h hhm.ne_zero).1 hb.2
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
    (ratFuncOfDeriv (GPoly.toPoly M w)) (CField.nmonomial M []) (CField.nmonomial M w) rfl
    (letI := ratFuncOfDeriv (GPoly.toPoly M ([] : GPoly α)); h0.ite (facSqfree_spec (CField.nmonomial M []) h0) (sqfreeAtPt O))

end VerifiedRisch.FKt
