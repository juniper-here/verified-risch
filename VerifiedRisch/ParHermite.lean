import VerifiedRisch.ParSpan
import VerifiedRisch.StepComplete
import VerifiedRisch.KtRows

/-!
# Hermite reduction and the residue test for a constant combination of integrands

Step 1.5 (`normalCore`) for several integrands `uⱼ / d` over one denominator `d`. Hermite
reduction leaves the same squarefree `s` for all of them (`hermite_s_eq`), so its output is linear:
for constants `xⱼ`,

`Σ xⱼ uⱼ / d = G′ + Σ xⱼ qⱼ + (Σ xⱼ bⱼ) / s`, with residue polynomial `Σ xⱼ rⱼ` (`par_shape`).

The residue test of the combination, `s ∣ residueTest (Σ xⱼ rⱼ) s`, is linear in `x` as well: it is
the linear system `resRows` over `K`.

`lin l f x = Σⱼ xⱼ f(lⱼ)` is the notation for such combinations, by recursion on the list `l`.
-/

universe u

open Polynomial Differential

namespace VerifiedRisch

variable {α : Type*}

section Lin

variable {β γ : Type*} {K V W : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W]
  [Module K W]

/-- `Σⱼ xⱼ f(lⱼ)`. -/
def lin (f : β → V) : List β → (ℕ → K) → V
  | [], _ => 0
  | b :: l, x => x 0 • f b + lin f l fun j ↦ x (j + 1)

@[simp] lemma lin_nil (f : β → V) (x : ℕ → K) : lin f [] x = 0 := rfl

@[simp] lemma lin_cons (f : β → V) (b : β) (l : List β) (x : ℕ → K) :
    lin f (b :: l) x = x 0 • f b + lin f l fun j ↦ x (j + 1) := rfl

lemma lin_congr {f g : β → V} {l : List β} (h : ∀ b ∈ l, f b = g b) {x y : ℕ → K}
    (hx : ∀ j < l.length, x j = y j) : lin f l x = lin g l y := by
  induction l generalizing x y with
  | nil => rfl
  | cons b l ih =>
    rw [lin_cons, lin_cons, h b List.mem_cons_self, hx 0 (by simp),
      ih (fun c hc ↦ h c (List.mem_cons_of_mem _ hc)) fun j hj ↦ hx (j + 1) (by simpa using hj)]

lemma lin_map (g : γ → β) (f : β → V) (l : List γ) (x : ℕ → K) :
    lin f (l.map g) x = lin (fun c ↦ f (g c)) l x := by
  induction l generalizing x with
  | nil => rfl
  | cons b l ih => rw [List.map_cons, lin_cons, lin_cons, ih]

lemma lin_add (f g : β → V) (l : List β) (x : ℕ → K) :
    lin (fun b ↦ f b + g b) l x = lin f l x + lin g l x := by
  induction l generalizing x with
  | nil => simp
  | cons b l ih => rw [lin_cons, lin_cons, lin_cons, ih, smul_add]; abel

/-- Linear maps commute with `lin`. -/
lemma map_lin (T : V → W) (h0 : T 0 = 0) (l : List β) (f : β → V) :
    ∀ x : ℕ → K, (∀ j a b, T (x j • a + b) = x j • T a + T b) →
      T (lin f l x) = lin (fun b ↦ T (f b)) l x := by
  induction l with
  | nil => intro x _; exact h0
  | cons b l ih =>
    intro x h
    rw [lin_cons, h, lin_cons, ih _ fun j ↦ h (j + 1)]

/-- A property closed under `x • a + b` passes to combinations. -/
lemma lin_induction {p : V → Prop} (h0 : p 0) (h : ∀ (c : K) a b, p a → p b → p (c • a + b))
    {f : β → V} {l : List β} (hf : ∀ b ∈ l, p (f b)) (x : ℕ → K) : p (lin f l x) := by
  induction l generalizing x with
  | nil => exact h0
  | cons b l ih =>
    exact h _ _ _ (hf b List.mem_cons_self) (ih (fun c hc ↦ hf c (List.mem_cons_of_mem _ hc)) _)

end Lin

section Rapp

variable {O : COps α} {K : Type*} [Field K] [Differential K] (M : CField α K O)

lemma rapp_map {β : Type*} (f : β → α) (l : List β) (x : ℕ → K) :
    rapp M l.length (l.map f) x = lin (fun b ↦ M.sem (f b)) l x := by
  induction l generalizing x with
  | nil => simp [rapp]
  | cons b l ih =>
    rw [List.length_cons, rapp_succ, List.map_cons, List.getD_cons_zero, List.tail_cons, ih,
      lin_cons, smul_eq_mul, mul_comm]

lemma lsum_eq_lin (l : List α) (x : ℕ → K) : lsum M l x = lin M.sem l x := by
  have := rapp_map M id l x
  rw [List.map_id] at this
  rw [← show rapp M l.length l x = lin M.sem l x from this, lsum, rapp]
  exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

/-- The conditions "every coefficient of `Σ xⱼ pⱼ` is zero". -/
def coefRows (O : COps α) (ps : List (GPoly α)) : List (List α) :=
  (List.range ((ps.map List.length).foldr max 0)).map fun i ↦ ps.map fun p ↦ p.getD i O.zero

lemma coeff_lin (ps : List (GPoly α)) (x : ℕ → K) (i : ℕ) :
    (lin (GPoly.toPoly M) ps x).coeff i = lin (fun p ↦ M.sem (p.getD i O.zero)) ps x := by
  rw [map_lin (fun p : K[X] ↦ p.coeff i) (by simp) ps _ x (by simp)]
  refine lin_congr (fun p _ ↦ ?_) fun _ _ ↦ rfl
  rw [GPoly.coeff_toPoly, getD_map_sem]

lemma coefRows_iff (ps : List (GPoly α)) (x : ℕ → K) :
    (∀ ρ ∈ coefRows O ps, rapp M ps.length ρ x = 0) ↔ lin (GPoly.toPoly M) ps x = 0 := by
  simp only [coefRows, List.mem_map, List.mem_range, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂, rapp_map]
  constructor
  · intro h
    ext i
    rw [coeff_lin, coeff_zero]
    by_cases hi : i < (ps.map List.length).foldr max 0
    · exact h i hi
    · rw [lin_congr (g := fun _ ↦ (0 : K)) (fun p hp ↦ ?_) fun _ _ ↦ rfl]
      · exact lin_induction (p := fun v : K ↦ v = 0) rfl (fun c a b ha hb ↦ by rw [ha, hb]; simp)
          (fun _ _ ↦ rfl) x
      · have := le_foldr_max' _ 0 _ (List.mem_map_of_mem (f := List.length) hp)
        rw [List.getD_eq_default _ _ (by omega), M.sem_zero]
  · intro h i _
    rw [← coeff_lin, h, coeff_zero]

end Rapp

section Hermite

variable (O : COps α)

/-- The squarefree denominator Hermite reduction leaves does not depend on the numerator. -/
lemma hermiteLoop_s (w : GPoly α) (n : ℕ) : ∀ gn gd A gn' gd' A' Ds Dm : GPoly α,
    (GPoly.hermiteLoop O w n gn gd A Ds Dm).s = (GPoly.hermiteLoop O w n gn' gd' A' Ds Dm).s := by
  induction n with
  | zero => intros; rfl
  | succ n ih =>
    intros
    simp only [GPoly.hermiteLoop]
    split_ifs
    · rfl
    · exact ih _ _ _ _ _ _ _ _

lemma hermite_s_eq (w A A' D : GPoly α) :
    (GPoly.hermite O w A D).s = (GPoly.hermite O w A' D).s := hermiteLoop_s O w _ _ _ _ _ _ _ _ _

/-- The squarefree denominator of `u / d` after Hermite reduction, for every `u`. -/
def parS (w d : GPoly α) : GPoly α := (GPoly.hermite O w [] d).s

/-- The data of step 1.5 for `u / d`: `(g, q, b, s, r)`. -/
def parCore (w d u : GPoly α) : GFrac α × GPoly α × GPoly α × GPoly α × GPoly α :=
  (normalCore O w u d).getD (([], []), [], [], [], [])

/-- `residueTest r s` modulo `s`. -/
def resRem (s r : GPoly α) : GPoly α :=
  (GPoly.divMod O (GPoly.sub O (GPoly.mul O (GPoly.mapD O r) (GPoly.derivX O s))
    (GPoly.mul O (GPoly.derivX O r) (GPoly.mapD O s))) s).2

/-- **The residue conditions** on the constants `xⱼ`, for the integrands `uⱼ / d`. -/
def resRows (w d : GPoly α) (us : List (GPoly α)) : List (List α) :=
  coefRows O (us.map fun u ↦ resRem O (parS O w d) (parCore O w d u).2.2.2.2)

variable {O} {K : Type u} [Field K] [Differential K] (M : CField α K O)

local notation "tp" => GPoly.toPoly M
local notation "φ" => algebraMap K[X] (RatFunc K)

omit [Differential K] in
lemma smul_ratFunc (c : K) (f : RatFunc K) : c • f = φ (C c) * f := by
  rw [Algebra.smul_def, RatFunc.algebraMap_C, RatFunc.algebraMap_eq_C]

/-- **The data for one integrand.** -/
lemma parCore_spec [CharZero K] (w d u : GPoly α)
    (hn : ∀ p : K[X], Irreducible p → p ∣ tp d → ¬p ∣ implicitDeriv (tp w) p) (hd : tp d ≠ 0) :
    letI := ratFuncOfDeriv (tp w)
    Squarefree (tp (parS O w d)) ∧
      (tp (parCore O w d u).2.2.1).degree < (tp (parS O w d)).degree ∧
      tp (parS O w d) ∣ tp (parCore O w d u).2.2.2.2 * implicitDeriv (tp w) (tp (parS O w d)) -
        tp (parCore O w d u).2.2.1 ∧
      GFrac.sem M (u, d) = (GFrac.sem M (parCore O w d u).1)′ + φ (tp (parCore O w d u).2.1) +
        φ (tp (parCore O w d u).2.2.1) / φ (tp (parS O w d)) := by
  obtain ⟨⟨g, q, b, s, r⟩, h⟩ := Option.isSome_iff_exists.1 (normalCore_isSome M w u d hn hd)
  have hs : s = parS O w d := by
    rw [parS, hermite_s_eq O w [] u d]
    simp only [normalCore] at h
    split_ifs at h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    exact h.2.2.2.1.symm
  obtain ⟨h1, h2, h3, -, h5⟩ := normalCore_spec M w u d h
  subst hs
  simp only [parCore, h, Option.getD_some]
  exact ⟨h1, h2, h3, h5⟩

lemma residueTest_lin {β : Type*} (f : β → K[X]) (s : K[X]) (l : List β) (x : ℕ → K)
    (hx : ∀ j, (x j)′ = 0) :
    residueTest (lin f l x) s = lin (fun b ↦ residueTest (f b) s) l x := by
  refine map_lin (fun r ↦ residueTest r s) (by simp [residueTest]) l f x fun j a b ↦ ?_
  simp only [residueTest, smul_eq_C_mul, map_add, Derivation.leibniz, mapCoeffs_C, hx j, map_zero,
    derivative_mul, derivative_C, zero_mul, zero_add, smul_eq_mul]
  ring

lemma resRem_spec (s r : GPoly α) (hs : tp s ≠ 0) :
    (tp (resRem O s r)).degree < (tp s).degree ∧
      tp s ∣ residueTest (tp r) (tp s) - tp (resRem O s r) := by
  set T := GPoly.sub O (GPoly.mul O (GPoly.mapD O r) (GPoly.derivX O s))
    (GPoly.mul O (GPoly.derivX O r) (GPoly.mapD O s)) with hT
  have hTp : tp T = residueTest (tp r) (tp s) := by
    rw [hT, residueTest, GPoly.toPoly_sub, GPoly.toPoly_mul, GPoly.toPoly_mul, GPoly.toPoly_mapD,
      GPoly.toPoly_mapD, GPoly.toPoly_derivX, GPoly.toPoly_derivX]
  refine ⟨GPoly.divMod_degree_lt M T s hs, ?_⟩
  have := GPoly.divMod_spec M T s
  rw [← hTp, this]
  exact ⟨tp (GPoly.divMod O T s).1, by rw [resRem, ← hT]; ring⟩

/-- **The residue test of a combination is the linear system `resRows`.** -/
theorem resRows_iff (w d : GPoly α) (us : List (GPoly α)) (hs : tp (parS O w d) ≠ 0) (x : ℕ → K)
    (hx : ∀ j, (x j)′ = 0) :
    (∀ ρ ∈ resRows O w d us, rapp M us.length ρ x = 0) ↔
      tp (parS O w d) ∣ residueTest (lin (fun u ↦ tp (parCore O w d u).2.2.2.2) us x)
        (tp (parS O w d)) := by
  have h := coefRows_iff M (us.map fun u ↦ resRem O (parS O w d) (parCore O w d u).2.2.2.2) x
  rw [List.length_map] at h
  rw [resRows, h, lin_map, residueTest_lin _ _ _ _ hx]
  set s := parS O w d
  set R := fun u ↦ tp (resRem O s (parCore O w d u).2.2.2.2)
  set T := fun u ↦ residueTest (tp (parCore O w d u).2.2.2.2) (tp s)
  have hdeg : (lin R us x).degree < (tp s).degree :=
    lin_induction (p := fun v : K[X] ↦ v.degree < (tp s).degree)
      (by rw [degree_zero]; exact bot_lt_iff_ne_bot.2 (degree_ne_bot.2 hs))
      (fun c a b ha hb ↦ (degree_add_le _ _).trans_lt
        (max_lt ((degree_smul_le _ _).trans_lt ha) hb))
      (fun u _ ↦ (resRem_spec M s _ hs).1) x
  have hdvd : tp s ∣ lin (fun u ↦ T u - R u) us x :=
    lin_induction (p := fun v : K[X] ↦ tp s ∣ v) (dvd_zero _)
      (fun c a b ha hb ↦ dvd_add (ha.trans ⟨C c, by rw [smul_eq_C_mul, mul_comm]⟩) hb)
      (fun u _ ↦ (resRem_spec M s _ hs).2) x
  have hsplit : lin T us x = lin R us x + lin (fun u ↦ T u - R u) us x := by
    rw [← lin_add]
    exact lin_congr (fun _ _ ↦ by simp) fun _ _ ↦ rfl
  rw [hsplit, dvd_add_left hdvd]
  constructor
  · intro h0; rw [h0]; exact dvd_zero _
  · intro hdv
    by_contra h0
    exact absurd (degree_le_of_dvd hdv h0) (not_le.2 hdeg)

/-- **Step 1.5 for a constant combination.** -/
theorem par_shape [CharZero K] (w d : GPoly α) (us : List (GPoly α))
    (hn : ∀ p : K[X], Irreducible p → p ∣ tp d → ¬p ∣ implicitDeriv (tp w) p) (hd : tp d ≠ 0)
    (x : ℕ → K) (hx : ∀ j, (x j)′ = 0) :
    letI := ratFuncOfDeriv (tp w)
    ∃ (G : RatFunc K) (b r : K[X]), Squarefree (tp (parS O w d)) ∧
      b.degree < (tp (parS O w d)).degree ∧
      tp (parS O w d) ∣ r * implicitDeriv (tp w) (tp (parS O w d)) - b ∧
      ((∀ ρ ∈ resRows O w d us, rapp M us.length ρ x = 0) ↔
        tp (parS O w d) ∣ residueTest r (tp (parS O w d))) ∧
      lin (fun u ↦ GFrac.sem M (u, d)) us x =
        G′ + φ (lin (fun u ↦ tp (parCore O w d u).2.1) us x) + φ b / φ (tp (parS O w d)) := by
  let _ := ratFuncOfDeriv (tp w)
  have _ := differentialAlgebra_ratFuncOfDeriv (tp w)
  have hsq := (parCore_spec M w d [] hn hd).1
  have hs0 := hsq.ne_zero
  set s := parS O w d
  have hx' : ∀ j, (algebraMap K (RatFunc K) (x j))′ = 0 := fun j ↦ by
    rw [deriv_algebraMap, hx j, map_zero]
  refine ⟨lin (fun u ↦ GFrac.sem M (parCore O w d u).1) us x,
    lin (fun u ↦ tp (parCore O w d u).2.2.1) us x,
    lin (fun u ↦ tp (parCore O w d u).2.2.2.2) us x, hsq, ?_, ?_, resRows_iff M w d us hs0 x hx, ?_⟩
  · exact lin_induction (p := fun v : K[X] ↦ v.degree < (tp s).degree)
      (by rw [degree_zero]; exact bot_lt_iff_ne_bot.2 (degree_ne_bot.2 hs0))
      (fun c a b ha hb ↦ (degree_add_le _ _).trans_lt
        (max_lt ((degree_smul_le _ _).trans_lt ha) hb))
      (fun u _ ↦ (parCore_spec M w d u hn hd).2.1) x
  · set E := implicitDeriv (tp w) (tp s)
    have h1 : lin (fun u ↦ tp (parCore O w d u).2.2.2.2) us x * E =
        lin (fun u ↦ tp (parCore O w d u).2.2.2.2 * E) us x :=
      map_lin (fun p ↦ p * E) (zero_mul _) us _ x fun j a b ↦ by
        rw [add_mul, smul_mul_assoc]
    have h2 : lin (fun u ↦ tp (parCore O w d u).2.2.2.2 * E) us x =
        lin (fun u ↦ tp (parCore O w d u).2.2.1) us x +
          lin (fun u ↦ tp (parCore O w d u).2.2.2.2 * E - tp (parCore O w d u).2.2.1) us x := by
      rw [← lin_add]
      exact lin_congr (fun _ _ ↦ by simp) fun _ _ ↦ rfl
    rw [h1, h2, add_sub_cancel_left]
    exact lin_induction (p := fun v : K[X] ↦ tp s ∣ v) (dvd_zero _)
      (fun c a b ha hb ↦ dvd_add (ha.trans ⟨C c, by rw [smul_eq_C_mul, mul_comm]⟩) hb)
      (fun u _ ↦ (parCore_spec M w d u hn hd).2.2.1) x
  · have hG : (lin (fun u ↦ GFrac.sem M (parCore O w d u).1) us x)′ =
        lin (fun u ↦ (GFrac.sem M (parCore O w d u).1)′) us x :=
      map_lin (fun f : RatFunc K ↦ f′) (map_zero _) us _ x fun j a b ↦ by
        rw [map_add, Algebra.smul_def, Algebra.smul_def, deriv_const_mul (hx' j)]
    have hq : ∀ f : GPoly α → K[X], φ (lin f us x) = lin (fun u ↦ φ (f u)) us x := fun f ↦
      map_lin (fun p : K[X] ↦ φ p) (map_zero _) us _ x fun j a b ↦ by
        rw [map_add, smul_eq_C_mul, map_mul, smul_ratFunc]
    have hb : lin (fun u ↦ φ (tp (parCore O w d u).2.2.1)) us x / φ (tp s) =
        lin (fun u ↦ φ (tp (parCore O w d u).2.2.1) / φ (tp s)) us x :=
      map_lin (fun f : RatFunc K ↦ f / φ (tp s)) (zero_div _) us _ x fun j a b ↦ by
        rw [add_div, smul_div_assoc]
    rw [hG, hq, hq, hb, ← lin_add, ← lin_add]
    exact lin_congr (fun u _ ↦ (parCore_spec M w d u hn hd).2.2.2) fun _ _ ↦ rfl

end Hermite

end VerifiedRisch
