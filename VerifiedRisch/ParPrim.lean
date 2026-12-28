import VerifiedRisch.ParProj
import VerifiedRisch.PrimNonElem
import VerifiedRisch.PrimIntegrate
import VerifiedRisch.KtDen
import VerifiedRisch.NewConst

/-!
# Parametric elementary integration at a primitive level

`K(t)`, `t′ = η`, integrands `f₀, …, f_{m-1} ∈ K(t)`: all constants `x` for which `Σ xⱼ fⱼ − g` has
an elementary integral for some `g ∈ K`. After step 1.5 (`par_shape`) only the polynomial part
`A_x(t)` matters, and it is the derivative of a polynomial up to an element of `K` exactly when
there is a chain `pⱼ′ + (j + 1) η pⱼ₊₁ = (A_x)ⱼ` (`j ≥ 1`) with constant top (`PChain`,
`exists_pchain_of_elem`).

`primProj` builds the chain from the top down for a whole space of constants at once. Each basis
vector `β` carries its `p_{j+1}`, which is unique up to a constant (`PChain.unique`); step `j` is
one parametric Risch equation `y′ = Σ xⱼ bⱼ` over `K` that also fixes that constant. The element of
`K` left for `β` is `(A_β)₀ − η p₁`. `primProj_spec`: this is the one-step projection from `K(t)` to
`K`, for any primitive `t` that adds no new constants.
-/

universe u

open Polynomial Differential

namespace VerifiedRisch

variable {α : Type*}

section Chain

variable {K : Type u} [Field K] [Differential K]

/-- A chain for `A`, at the indices `i < j ≤ n`, with `p_{n+1}` constant. -/
def PChain (η : K) (A : K[X]) (n i : ℕ) (p : ℕ → K) : Prop :=
  (p (n + 1))′ = 0 ∧
    ∀ j, i < j → j ≤ n → (p j)′ + ((j + 1 : ℕ) : K) * η * p (j + 1) = A.coeff j

variable [CharZero K]

omit [CharZero K] in
/-- **The last entry of a chain is unique up to a constant**, if `η` is not a derivative. -/
lemma PChain.unique {η : K} (hη : ∀ y : K, y′ ≠ η) {A : K[X]} {n i : ℕ} {p q : ℕ → K}
    (hp : PChain η A n i p) (hq : PChain η A n i q) (hi : i ≤ n) :
    (p (i + 1) - q (i + 1))′ = 0 := by
  induction hk : n - i generalizing i with
  | zero =>
    obtain rfl : i = n := by omega
    rw [map_sub, hp.1, hq.1, sub_zero]
  | succ k ih =>
    have h1 : (p (i + 1 + 1) - q (i + 1 + 1))′ = 0 :=
      ih ⟨hp.1, fun j h1 h2 ↦ hp.2 j (by omega) h2⟩ ⟨hq.1, fun j h1 h2 ↦ hq.2 j (by omega) h2⟩
        (by omega) (by omega)
    set c := p (i + 1 + 1) - q (i + 1 + 1) with hc
    set z := p (i + 1) - q (i + 1) with hz
    have h2 : z′ = -(((i + 1 + 1 : ℕ) : K) * c) * η := by
      have e1 := hp.2 (i + 1) (by omega) (by omega)
      have e2 := hq.2 (i + 1) (by omega) (by omega)
      rw [hz, map_sub, hc]
      linear_combination e1 - e2
    by_contra hne
    set e := -(((i + 1 + 1 : ℕ) : K) * c) with he
    have he' : e′ = 0 := by
      rw [he, map_neg, deriv_mul_const (Derivation.map_natCast _ _) h1, neg_zero]
    have he0 : e ≠ 0 := fun h0 ↦ hne (by rw [h2, h0, zero_mul])
    refine hη (e⁻¹ * z) ?_
    rw [deriv_const_mul (deriv_inv_eq_zero he'), h2, inv_mul_cancel_left₀ he0]

omit [CharZero K] in
/-- The polynomial part minus the element of `K` left by a chain is a derivative. -/
lemma PChain.deriv {η : K} (W : K[X]) (hW : W = C η) {A : K[X]} {n : ℕ} {p : ℕ → K}
    (hp : PChain η A n 0 p) (hA : A.degree < (n + 1 : ℕ)) :
    letI := ratFuncOfDeriv W
    ∃ G : RatFunc K,
      algebraMap K[X] (RatFunc K) A - algebraMap K (RatFunc K) (A.coeff 0 - η * p 1) = G′ := by
  let _ := ratFuncOfDeriv W
  set G : K[X] := ∑ j ∈ Finset.range (n + 1), C (p (j + 1)) * X ^ (j + 1) with hG
  have hco : ∀ i, G.coeff i = if 1 ≤ i ∧ i ≤ n + 1 then p i else 0 := fun i ↦ by
    rw [hG, finsetSum_coeff]
    simp only [coeff_C_mul_X_pow]
    split_ifs with h
    · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
      rw [Finset.sum_eq_single j (fun b _ hb ↦ ite_eq_right (by omega))
        fun hj ↦ absurd (Finset.mem_range.2 (by omega)) hj, ite_eq_left rfl]
    · exact Finset.sum_eq_zero fun j hj ↦ ite_eq_right (by
        have := Finset.mem_range.1 hj; omega)
  have hdeg : G.degree < (n + 2 : ℕ) := by
    refine (degree_lt_iff_coeff_zero _ _).2 fun i hi ↦ ?_
    rw [hco, ite_eq_right (by omega)]
  have h := prim_poly_eq η W hW A G n hA hdeg (by rw [hco, ite_eq_right (by omega)])
    (by rw [hco, ite_eq_left (by omega)]; exact hp.1) fun i h1 h2 ↦ by
      rw [hco, hco, ite_eq_left (by omega), ite_eq_left (by omega)]
      exact hp.2 i h1 h2
  rw [hco, ite_eq_left (by omega)] at h
  exact ⟨_, by rw [h, add_sub_cancel_right]⟩

omit [CharZero K] in
/-- One more entry at the bottom of a chain; the entry above it may be shifted by a constant. -/
lemma PChain.extend {η : K} {A : K[X]} {n i : ℕ} {q : ℕ → K} (hq : PChain η A n (i + 1) q)
    {y e : K} (he : e′ = 0)
    (hy : y′ + ((i + 1 + 1 : ℕ) : K) * η * (q (i + 1 + 1) - e) = A.coeff (i + 1)) (hi : i < n) :
    ∃ r : ℕ → K, PChain η A n i r ∧ r (i + 1) = y := by
  refine ⟨fun j ↦ if j = i + 1 then y else if j = i + 1 + 1 then q j - e else q j,
    ⟨?_, fun j h2 h3 ↦ ?_⟩, ite_eq_left rfl⟩
  · dsimp only
    rw [ite_eq_right (by omega)]
    split_ifs
    · rw [map_sub, hq.1, he, sub_zero]
    · exact hq.1
  · dsimp only
    rcases Nat.lt_trichotomy j (i + 1) with h | h | h
    · omega
    · subst h
      rw [ite_eq_left rfl, ite_eq_right (by omega), ite_eq_left rfl, hy]
    · have := hq.2 j h h3
      simp only [show j ≠ i + 1 by omega, show j + 1 ≠ i + 1 by omega,
        show j + 1 ≠ i + 1 + 1 by omega, ite_false]
      split_ifs
      · rw [map_sub, he, sub_zero]; exact this
      · exact this

/-- **An elementary integral of a polynomial forces a chain over `K`.** -/
theorem exists_pchain_of_elem (η : K) (W : K[X]) (hW : W = C η)
    (hconst : letI := ratFuncOfDeriv W
      ∀ a : RatFunc K, a′ = 0 → a ∈ Set.range (algebraMap K (RatFunc K)))
    (A : K[X]) (n : ℕ) (hA : A.natDegree ≤ n)
    (h : letI := ratFuncOfDeriv W
      HasElementaryIntegral (algebraMap K[X] (RatFunc K) A)) : ∃ p : ℕ → K, PChain η A n 0 p := by
  subst hW
  let _ := ratFuncOfDeriv (C η)
  have _ := differentialAlgebra_ratFuncOfDeriv (C η)
  obtain ⟨E, _, _, _, _, hE, g, hg⟩ := h
  obtain ⟨F₁, hcl, hF₀, htr, -, hdesc⟩ :=
    exists_lift hconst RatFunc.X RatFunc.transcendental_X E
  have hX : (RatFunc.X : RatFunc K)′ = algebraMap K (RatFunc K) η := by
    rw [ratFuncOfDeriv_X, RatFunc.algebraMap_C, RatFunc.algebraMap_eq_C]
  have haev : ∀ P : K[X], aeval (RatFunc.X : RatFunc K) P = algebraMap K[X] (RatFunc K) P :=
    fun P ↦ by rw [← RatFunc.algebraMap_X, aeval_algebraMap_apply, aeval_X_left_apply]
  obtain ⟨p, hp, hchain, htop, -⟩ := Curves.poly_of_lift_prim (F₀ := K) RatFunc.X
    RatFunc.adjoin_X η hX A n hA E hE g (by rw [hg, haev]) F₁ hcl hF₀ htr
  have hη : ∀ z ∈ F₁, z′ ≠ algebraMap (RatFunc K) E (algebraMap K (RatFunc K) η) := by
    intro z hz hz'
    have hc : (algebraMap (RatFunc K) E RatFunc.X - z)′ = 0 := by
      rw [map_sub, deriv_algebraMap, hX, hz']; exact sub_self _
    have hmem : algebraMap (RatFunc K) E RatFunc.X ∈ F₁ := by
      have := add_mem (F₁.algebraMap_mem (⟨_, hc⟩ : constants E)) hz
      exact (sub_add_cancel (algebraMap (RatFunc K) E RatFunc.X) z) ▸ this
    exact htr (isAlgebraic_algebraMap (⟨_, hmem⟩ : F₁))
  set j₀ : K →+* E := (algebraMap (RatFunc K) E).comp (algebraMap K (RatFunc K)) with hj₀
  have hj : ∀ a : K, (j₀ a)′ = j₀ a′ := fun a ↦ by
    simp only [hj₀, RingHom.comp_apply, deriv_algebraMap]
  -- from the top down, a chain over `K` whose last entry differs from `p` by a constant
  have key : ∀ k i, n = i + k → ∃ q : ℕ → K,
      PChain η A n i q ∧ (p (i + 1) - j₀ (q (i + 1)))′ = 0 := by
    intro k
    induction k with
    | zero =>
      rintro i rfl
      refine ⟨0, ⟨map_zero _, fun j h1 h2 ↦ by omega⟩, ?_⟩
      simpa using htop
    | succ k ih =>
      intro i hn
      obtain ⟨q, hq, hκ⟩ := ih (i + 1) (by omega)
      set κ := p (i + 1 + 1) - j₀ (q (i + 1 + 1)) with hκd
      have hpκ : p (i + 1 + 1) = κ + j₀ (q (i + 1 + 1)) := by rw [hκd]; ring
      have h1 := hchain (i + 1) (by omega)
      set w : K := ((i + 1 + 1 : ℕ) : K) * η with hw
      have hw' : j₀ w =
          ((i + 1 + 1 : ℕ) : E) * algebraMap (RatFunc K) E (algebraMap K (RatFunc K) η) := by
        rw [hw, map_mul, map_natCast]; rfl
      obtain ⟨y₀, e, he, hy₀⟩ := hdesc (p (i + 1)) (hp _) (-κ) (by rw [map_neg, hκ, neg_zero]) 0
        (A.coeff (i + 1) - w * q (i + 1 + 1)) w (by
          change _ + j₀ 0 * _ = j₀ _ + _ * j₀ w
          rw [map_zero, zero_mul, add_zero, map_sub, map_mul]
          change _ = j₀ _ at h1
          rw [← hw'] at h1
          linear_combination h1 - j₀ w * hpκ)
      rw [zero_mul, add_zero] at hy₀
      -- the constants agree
      have hee : -κ = j₀ e := by
        by_contra hne
        set c := -κ - j₀ e with hc
        have hc0 : c ≠ 0 := sub_ne_zero.2 hne
        have hc' : c′ = 0 := by rw [hc, map_sub, map_neg, hκ, hj, he, map_zero, neg_zero, sub_zero]
        have hz : (p (i + 1) - j₀ y₀)′ = c * j₀ w := by
          rw [map_sub, hj, hy₀, map_add, map_sub, map_mul j₀ w, map_mul j₀ e, hc]
          change _ = j₀ _ at h1
          rw [← hw'] at h1
          linear_combination h1 - j₀ w * hpκ
        have hN : ((i + 1 + 1 : ℕ) : E) ≠ 0 := by
          have : CharZero E := charZero_of_injective_algebraMap (algebraMap (RatFunc K) E).injective
          exact Nat.cast_ne_zero.2 (by omega)
        have hd : (c * ((i + 1 + 1 : ℕ) : E))′ = 0 :=
          deriv_mul_const hc' (Derivation.map_natCast _ _)
        refine hη ((c * ((i + 1 + 1 : ℕ) : E))⁻¹ * (p (i + 1) - j₀ y₀)) (mul_mem ?_ (sub_mem (hp _)
          (hF₀ _))) ?_
        · exact inv_mem (F₁.algebraMap_mem (⟨_, hd⟩ : constants E))
        · rw [deriv_const_mul (deriv_inv_eq_zero hd), hz, hw', ← mul_assoc c,
            inv_mul_cancel_left₀ (mul_ne_zero hc0 hN)]
      obtain ⟨r, hr, hr1⟩ := hq.extend he (y := y₀) (by rw [hy₀, hw]; ring) (by omega)
      refine ⟨r, hr, ?_⟩
      rw [hr1, map_sub, hj, hy₀, map_add, map_sub, map_mul j₀ w, map_mul j₀ e, ← hee]
      change _ = j₀ _ at h1
      rw [← hw'] at h1
      linear_combination h1 - j₀ w * hpκ
  obtain ⟨q, hq, -⟩ := key n 0 (by omega)
  exact ⟨q, hq⟩

end Chain

section Prim

variable (P : RischOps α)

/-- Residue conditions and polynomial parts left by step 1.5 over a common denominator. -/
def primData (η : α) (fs : List (GFrac α)) : List (List α) × List (GPoly α) :=
  let cd := comDen P.O (fs.map (normFrac P.O))
  (resRows P.O [η] cd.1 cd.2, cd.2.map fun G ↦ (parCore P.O [η] cd.1 G).2.1)

/-- One step of the chain, at index `j`, for all combinations of the basis `st` of pairs
`(β, p_{j+1})`: solve `y′ = e w + Σₗ zₗ ((A_{βₗ})ⱼ − w p_{j+1,l})` for `y` and the constants
`e, z` (`w = (j + 1) η`). -/
def primStep (η : α) (m : ℕ) (Λs : List (GPoly α)) (j : ℕ) (st : List (List α × α)) :
    List (List α × α) :=
  let O := P.O
  let w := O.mul (O.natCast (j + 1)) η
  let bs := w :: st.map fun s ↦ O.add (coefAt O Λs j s.1) (O.neg (O.mul w s.2))
  let hr := P.prde O.zero bs
  (constNull O (bs.length + hr.1.length) hr.2).map fun v ↦
    (vcomb O m (st.map Prod.fst) ((v.drop 1).take st.length),
      dotC O hr.1.length (v.drop bs.length) (hr.1.map id))

/-- The chain from index `j` down to `1`. -/
def primLoop (η : α) (m : ℕ) (Λs : List (GPoly α)) : ℕ → List (List α × α) → List (List α × α)
  | 0, st => st
  | j + 1, st => primLoop η m Λs j (primStep P η m Λs (j + 1) st)

/-- **The projection from `K(t)` to `K`**, `t′ = η`: a basis of the constants `x` for which
`Σ xⱼ fⱼ` is elementary up to an element of `K`, and for each basis vector that element. -/
def primProj (η : α) (fs : List (GFrac α)) : List (List α × α) :=
  let r := primData P η fs
  let n := (r.2.map List.length).foldr max 0
  (primLoop P η fs.length r.2 n
    ((constNull P.O fs.length r.1).map fun β ↦ (β, P.O.zero))).map fun s ↦
      (s.1, P.O.add (coefAt P.O r.2 0 s.1) (P.O.neg (P.O.mul η s.2)))

variable {P} {K : Type u} [Field K] [Differential K] [CharZero K] (R : RischField K P)

/-- What the chain loop keeps: the basis spans the constants with a chain down to index `i + 1`,
and the second components are the entries `p_{i+1}`. -/
structure PrimInv (η : K) (m : ℕ) (Λs : List (GPoly α)) (adm : (ℕ → K) → Prop) (n i : ℕ)
    (st : List (List α × α)) : Prop where
  span : SpanSpec R.M m (fun x ↦ adm x ∧ ∃ p, PChain η (lin (GPoly.toPoly R.M) Λs x) n i p)
    (st.map Prod.fst)
  last : ∀ z : ℕ → K, (∀ l, (z l)′ = 0) → ∃ p,
    PChain η (lin (GPoly.toPoly R.M) Λs (bval R.M (st.map Prod.fst) z)) n i p ∧
      p (i + 1) = lsum R.M (st.map Prod.snd) z

theorem primStep_spec {η : α} (hη : ∀ y : K, y′ ≠ R.M.sem η) {Λs : List (GPoly α)}
    {adm : (ℕ → K) → Prop} {n i : ℕ} {st : List (List α × α)}
    (h : PrimInv R (R.M.sem η) Λs.length Λs adm n (i + 1) st) (hi : i + 1 ≤ n) :
    PrimInv R (R.M.sem η) Λs.length Λs adm n i (primStep P η Λs.length Λs (i + 1) st) := by
  set m := Λs.length with hm
  set w := P.O.mul (P.O.natCast (i + 1 + 1)) η with hw
  set bs := w :: st.map fun s ↦
    P.O.add (coefAt P.O Λs (i + 1) s.1) (P.O.neg (P.O.mul w s.2)) with hbs
  set nl := constNull P.O (bs.length + (P.prde P.O.zero bs).1.length)
    (P.prde P.O.zero bs).2 with hnl
  set Bs := st.map Prod.fst with hBs
  have hwK : R.M.sem w = ((i + 1 + 1 : ℕ) : K) * R.M.sem η := by
    rw [hw, R.M.sem_mul, R.M.sem_natCast]
  have hlen : bs.length = st.length + 1 := by simp [hbs]
  have hBl : Bs.length = st.length := by simp [hBs]
  have hnull := constNull_spec R.M (bs.length + (P.prde P.O.zero bs).1.length)
    (P.prde P.O.zero bs).2
  rw [← hnl] at hnull
  have hnspan := spanSpec_null (M := R.M) (bs.length + (P.prde P.O.zero bs).1.length)
    (P.prde P.O.zero bs).2
  rw [← hnl] at hnspan
  have hcongr : ∀ x y : ℕ → K, (∀ j < m, x j = y j) →
      lin (GPoly.toPoly R.M) Λs x = lin (GPoly.toPoly R.M) Λs y := fun x y h ↦
    lin_congr (fun _ _ ↦ rfl) h
  -- the right-hand side
  have hrhs : ∀ X : ℕ → K, lsum R.M bs X = X 0 * R.M.sem w +
      ((lin (GPoly.toPoly R.M) Λs (bval R.M Bs fun l ↦ X (l + 1))).coeff (i + 1) -
        R.M.sem w * lsum R.M (st.map Prod.snd) fun l ↦ X (l + 1)) := fun X ↦ by
    rw [hbs, lsum_eq_lin, lin_cons, smul_eq_mul, lin_map, ← lsum_coefAt, hBs, List.map_map,
      lsum_eq_lin, lsum_eq_lin, lin_map, lin_map,
      map_lin (fun a : K ↦ R.M.sem w * a) (mul_zero _) st _ _ fun j a b ↦ by
        simp only [smul_eq_mul]; ring]
    congr 1
    rw [eq_sub_iff_add_eq, ← lin_add]
    exact lin_congr (fun s _ ↦ by simp [R.M.sem_add, R.M.sem_neg, R.M.sem_mul]) fun _ _ ↦ rfl
  -- the new basis, in terms of the solutions `nl`
  have hfst : ∀ (ζ : ℕ → K) j, j < m → bval R.M ((primStep P η m Λs (i + 1) st).map Prod.fst) ζ j =
      bval R.M Bs (fun l ↦ bval R.M nl ζ (l + 1)) j := fun ζ j hj ↦ by
    have e : (primStep P η m Λs (i + 1) st).map Prod.fst =
        (nl.map fun v ↦ (v.drop 1).take st.length).map (vcomb P.O m Bs) := by
      rw [List.map_map, primStep, List.map_map]; rfl
    rw [e, bval_vcomb _ _ _ _ _ hj]
    refine bval_congr _ _ _ (fun l hl ↦ ?_) j
    simp only [bval, List.length_map]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [getD_map_nil _ _ _ (Finset.mem_range.1 hk), vec_take, ite_eq_left (hBl ▸ hl), vec_drop,
      add_comm 1 l]
  have hsnd : ∀ ζ : ℕ → K, lsum R.M ((primStep P η m Λs (i + 1) st).map Prod.snd) ζ =
      lsum R.M (P.prde P.O.zero bs).1 fun r ↦ bval R.M nl ζ (bs.length + r) := fun ζ ↦ by
    have e : (primStep P η m Λs (i + 1) st).map Prod.snd = nl.map fun v ↦
        dotC P.O (P.prde P.O.zero bs).1.length (v.drop bs.length)
          ((P.prde P.O.zero bs).1.map id) := by
      rw [primStep, List.map_map]; rfl
    rw [e, lsum_eq_lin, lin_map, lsum_eq_lin]
    have : (fun r ↦ bval R.M nl ζ (bs.length + r)) =
        bval R.M (nl.map (List.drop bs.length)) ζ := funext fun r ↦ by
      simp only [bval, List.length_map]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [getD_map_nil _ _ _ (Finset.mem_range.1 hk), vec_drop]
    rw [this, lin_bval, lin_map]
    exact lin_congr (fun v _ ↦ lin_dotC R.M id _ _) fun _ _ ↦ rfl
  -- every combination of the new basis has a chain with the recorded last entry
  have hlast : ∀ ζ : ℕ → K, (∀ l, (ζ l)′ = 0) → ∃ p, PChain (R.M.sem η)
      (lin (GPoly.toPoly R.M) Λs (bval R.M ((primStep P η m Λs (i + 1) st).map Prod.fst) ζ)) n i p ∧
        p (i + 1) = lsum R.M ((primStep P η m Λs (i + 1) st).map Prod.snd) ζ := by
    intro ζ hζ
    have hX := deriv_bval hnull.1 hζ
    set X := bval R.M nl ζ with hXd
    obtain ⟨q, hq, hq1⟩ := h.last (fun l ↦ X (l + 1)) fun l ↦ hX _
    have hrows := (hnspan.2 X fun j _ ↦ hX j).2 ⟨ζ, hζ, fun _ _ ↦ rfl⟩
    have hy := (prde_iff R P.O.zero bs (lsum R.M (P.prde P.O.zero bs).1 fun r ↦ X (bs.length + r))
      X fun j _ ↦ hX j).2 ⟨fun r ↦ X (bs.length + r), fun r ↦ hX _, rfl, fun ρ hρ ↦ by
        rw [← hrows ρ hρ]
        exact rapp_congr R.M _ _ _ _ fun j _ ↦ by
          split_ifs with hj
          · rfl
          · change X (bs.length + (j - bs.length)) = X j
            rw [Nat.add_sub_cancel' (not_lt.1 hj)]⟩
    rw [hrhs, R.M.sem_zero, zero_mul, add_zero, ← hq1] at hy
    rw [hcongr _ _ (hfst ζ), hsnd]
    exact hq.extend (hX 0) (by rw [hy, ← hwK]; ring) hi
  refine ⟨⟨fun v hv j ↦ ?_, fun x hx ↦ ⟨?_, ?_⟩⟩, hlast⟩
  · obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hv
    obtain ⟨v, hv', rfl⟩ := List.mem_map.1 hs
    dsimp only
    rw [vec_vcomb]
    split_ifs
    · refine deriv_bval h.span.1 (fun l ↦ ?_) j
      rw [vec_take]
      split_ifs
      · rw [vec_drop]; exact hnull.1 v hv' _
      · exact map_zero _
    · exact map_zero _
  · rintro ⟨ha, p, hp⟩
    obtain ⟨z, hz, hzx⟩ := (h.span.2 x hx).1
      ⟨ha, p, hp.1, fun j h1 h2 ↦ hp.2 j (by omega) h2⟩
    obtain ⟨q, hq, hq1⟩ := h.last z hz
    rw [← hcongr _ _ hzx] at hq
    have hc := PChain.unique hη (i := i + 1) ⟨hp.1, fun j h1 h2 ↦ hp.2 j (by omega) h2⟩ hq hi
    set c := p (i + 1 + 1) - q (i + 1 + 1) with hcd
    set X : ℕ → K := fun j ↦ Nat.casesOn j (-c) z with hXd
    have hX : ∀ j, (X j)′ = 0 := fun j ↦ by
      cases j with
      | zero => change (-c)′ = 0; rw [map_neg, hc, neg_zero]
      | succ j => exact hz j
    obtain ⟨d, hd, -, hrows⟩ := (prde_iff R P.O.zero bs (p (i + 1)) X fun j _ ↦ hX j).1 (by
      rw [hrhs, R.M.sem_zero, zero_mul, add_zero]
      change _ = -c * _ + ((lin (GPoly.toPoly R.M) Λs (bval R.M Bs z)).coeff (i + 1) -
        _ * lsum R.M (st.map Prod.snd) z)
      rw [← hcongr _ _ hzx, ← hq1, hwK, ← hp.2 (i + 1) (by omega) hi, hcd]
      ring)
    obtain ⟨ζ, hζ, hζX⟩ := (hnspan.2 _ fun j _ ↦ by
      split_ifs
      · exact hX j
      · exact hd _).1 hrows
    refine ⟨ζ, hζ, fun j hj ↦ ?_⟩
    rw [hfst ζ j hj, hzx j hj]
    refine bval_congr _ _ _ (fun l hl ↦ ?_) j
    have hl' : l < st.length := hBl ▸ hl
    have := hζX (l + 1) (by omega)
    rw [ite_eq_left (by omega)] at this
    exact this
  · rintro ⟨ζ, hζ, hζx⟩
    obtain ⟨p, hp, -⟩ := hlast ζ hζ
    have hxx : ∀ j < m, x j = bval R.M Bs (fun l ↦ bval R.M nl ζ (l + 1)) j := fun j hj ↦ by
      rw [hζx j hj, hfst ζ j hj]
    refine ⟨((h.span.2 x hx).2 ⟨_, fun l ↦ deriv_bval hnull.1 hζ _, hxx⟩).1, p, ?_⟩
    rwa [hcongr _ _ hζx]

theorem primLoop_spec {η : α} (hη : ∀ y : K, y′ ≠ R.M.sem η) {Λs : List (GPoly α)}
    {adm : (ℕ → K) → Prop} {n : ℕ}
    (hadm : ∀ x y : ℕ → K, (∀ j < Λs.length, x j = y j) → (adm x ↔ adm y)) :
    ∀ (i : ℕ) (st : List (List α × α)), i ≤ n → PrimInv R (R.M.sem η) Λs.length Λs adm n i st →
      PrimInv R (R.M.sem η) Λs.length Λs adm n 0 (primLoop P η Λs.length Λs i st)
  | 0, _, _, h => h
  | i + 1, st, hi, h =>
    primLoop_spec hη hadm i _ (by omega) (primStep_spec R hη h hi)

/-- **One primitive level, for a constant combination**: residue conditions, and the polynomial
part. -/
theorem primData_iff (η : α)
    (hconst : letI := ratFuncOfDeriv (GPoly.toPoly R.M [η])
      ∀ a : RatFunc K, a′ = 0 → a ∈ Set.range (algebraMap K (RatFunc K)))
    (fs : List (GFrac α)) (x : ℕ → K) (hx : ∀ j, (x j)′ = 0) (g : K) :
    letI := ratFuncOfDeriv (GPoly.toPoly R.M [η])
    HasElementaryIntegral (lin (GFrac.sem R.M) fs x - algebraMap K (RatFunc K) g) ↔
      (∀ ρ ∈ (primData P η fs).1, rapp R.M fs.length ρ x = 0) ∧
        HasElementaryIntegral (algebraMap K[X] (RatFunc K)
          (lin (GPoly.toPoly R.M) (primData P η fs).2 x - C g)) := by
  obtain ⟨hH, hlen, hsem⟩ := comDen_normFrac_spec R fs
  simp only [primData]
  set cd := comDen P.O (fs.map (normFrac P.O))
  have hw : GPoly.toPoly R.M [η] = C (R.M.sem η) := by simp
  have hn : ∀ p : K[X], Irreducible p → p ∣ GPoly.toPoly R.M cd.1 →
      ¬p ∣ implicitDeriv (GPoly.toPoly R.M [η]) p := fun p hp _ ↦ by
    rw [hw] at hconst ⊢
    exact normal_prim _ hconst hp
  obtain ⟨G, b, r, hsq, hdeg, hbez, hres, hf⟩ := par_shape R.M [η] cd.1 cd.2 hn hH x hx
  rw [hlen] at hres
  rw [hres, lin_map]
  have hcomb : lin (GFrac.sem R.M) fs x = lin (fun G ↦ GFrac.sem R.M (G, cd.1)) cd.2 x := by
    have h1 : lin (GFrac.sem R.M) fs x = lin id (fs.map (GFrac.sem R.M)) x := by rw [lin_map]; rfl
    rw [h1, hsem, lin_map]
    rfl
  rw [hcomb, hf]
  clear hf hres hn hcomb
  revert hconst hbez
  generalize GPoly.toPoly R.M (parS P.O [η] cd.1) = s at *
  generalize lin (fun G ↦ GPoly.toPoly R.M (parCore P.O [η] cd.1 G).2.1) cd.2 x = A at *
  generalize GPoly.toPoly R.M [η] = W at *
  subst hw
  intro hconst hbez
  let _ := ratFuncOfDeriv (C (R.M.sem η))
  have hCg : algebraMap K (RatFunc K) g = algebraMap K[X] (RatFunc K) (C g) := by
    rw [RatFunc.algebraMap_C, RatFunc.algebraMap_eq_C]
  have e : G′ + algebraMap K[X] (RatFunc K) A + algebraMap K[X] (RatFunc K) b /
      algebraMap K[X] (RatFunc K) s - algebraMap K (RatFunc K) g =
      G′ + algebraMap K[X] (RatFunc K) (A - C g) + algebraMap K[X] (RatFunc K) b /
      algebraMap K[X] (RatFunc K) s := by
    rw [hCg, map_sub]; ring
  rw [e]
  constructor
  · intro h
    have hT : s ∣ residueTest r s := by
      by_contra hT
      exact not_hasElementaryIntegral_prim _ hconst (A - C g) b s r hsq
        (by simpa [implicitDeriv] using hbez) hT G h
    refine ⟨hT, ?_⟩
    have h1 := (h.sub_in (prim_logPart_elem _ s b r hsq hdeg hbez hT)).sub
      (hasElementaryIntegral_of_deriv G)
    rwa [add_sub_cancel_right, add_sub_cancel_left] at h1
  · rintro ⟨hT, h⟩
    exact ((hasElementaryIntegral_of_deriv G).add h).add_in
      (prim_logPart_elem _ s b r hsq hdeg hbez hT)

/-- **`primProj` is correct**, for any primitive `t` without new constants. -/
theorem primProj_spec (η : α)
    (hconst : letI := ratFuncOfDeriv (GPoly.toPoly R.M [η])
      ∀ a : RatFunc K, a′ = 0 → a ∈ Set.range (algebraMap K (RatFunc K)))
    (fs : List (GFrac α)) :
    letI := ratFuncOfDeriv (GPoly.toPoly R.M [η])
    ProjSpec R.M fs (primProj P η fs) := by
  let _ := ratFuncOfDeriv (GPoly.toPoly R.M [η])
  have hw : GPoly.toPoly R.M [η] = C (R.M.sem η) := by simp
  have hη : ∀ y : K, y′ ≠ R.M.sem η := by
    rw [← noNewConst_prim_iff, ← hw]; exact hconst
  have hiff := primData_iff R η hconst fs
  have hlen : (primData P η fs).2.length = fs.length := by
    simp only [primData, List.length_map]
    exact (comDen_normFrac_spec R fs).2.1
  simp only [primProj]
  set Λs := (primData P η fs).2
  set rows := (primData P η fs).1
  set n := (Λs.map List.length).foldr max 0 with hn
  rw [← hlen] at hiff ⊢
  have hcongr : ∀ x y : ℕ → K, (∀ i < Λs.length, x i = y i) →
      lin (GPoly.toPoly R.M) Λs x = lin (GPoly.toPoly R.M) Λs y := fun x y h ↦
    lin_congr (fun _ _ ↦ rfl) h
  have hdeg : ∀ x, (lin (GPoly.toPoly R.M) Λs x).degree < (n + 1 : ℕ) := fun x ↦ by
    refine (degree_lt_iff_coeff_zero _ _).2 fun i hi ↦ ?_
    rw [coeff_lin]
    refine lin_induction (p := fun v : K ↦ v = 0) rfl
      (fun c a b ha hb ↦ by rw [ha, hb]; simp) (fun Λ hΛ ↦ ?_) x
    rw [List.getD_eq_default _ _ ((le_foldr_max' _ 0 _ (List.mem_map_of_mem hΛ)).trans
      (by omega)), R.M.sem_zero]
  set adm : (ℕ → K) → Prop := fun x ↦ ∀ ρ ∈ rows, rapp R.M Λs.length ρ x = 0 with hadmd
  have hadm : ∀ x y : ℕ → K, (∀ j < Λs.length, x j = y j) → (adm x ↔ adm y) := fun x y h ↦
    forall₂_congr fun ρ _ ↦ by rw [rapp_congr R.M _ ρ x y h]
  set st₀ := (constNull P.O Λs.length rows).map fun β ↦ (β, P.O.zero) with hst₀
  have hfst₀ : st₀.map Prod.fst = constNull P.O Λs.length rows := by
    rw [hst₀, List.map_map]; exact List.map_id _
  have hinit : PrimInv R (R.M.sem η) Λs.length Λs adm n n st₀ := by
    have hz : ∀ A : K[X], PChain (R.M.sem η) A n n 0 := fun A ↦
      ⟨map_zero _, fun j h1 h2 ↦ absurd h2 (by omega)⟩
    refine ⟨?_, fun z _ ↦ ⟨0, hz _, ?_⟩⟩
    · rw [hfst₀]
      exact (spanSpec_null _ _).congr fun x _ ↦ and_iff_left ⟨0, hz _⟩
    · rw [lsum_eq_lin, hst₀, List.map_map, lin_map]
      exact (lin_induction (p := fun v : K ↦ v = 0) rfl
        (fun c a b ha hb ↦ by rw [ha, hb]; simp) (fun β _ ↦ R.M.sem_zero) z).symm
  have hloop := primLoop_spec R hη hadm n st₀ le_rfl hinit
  set st := primLoop P η Λs.length Λs n st₀
  have hfst : (st.map fun s ↦ (s.1, P.O.add (coefAt P.O Λs 0 s.1)
      (P.O.neg (P.O.mul η s.2)))).map Prod.fst = st.map Prod.fst := by
    rw [List.map_map]; rfl
  -- a chain makes the combination elementary up to `A₀ − η p₁`
  have hback : ∀ x : ℕ → K, (∀ j, (x j)′ = 0) → adm x → ∀ p : ℕ → K,
      PChain (R.M.sem η) (lin (GPoly.toPoly R.M) Λs x) n 0 p →
      HasElementaryIntegral (lin (GFrac.sem R.M) fs x - algebraMap K (RatFunc K)
        ((lin (GPoly.toPoly R.M) Λs x).coeff 0 - R.M.sem η * p 1)) := fun x hx ha p hp ↦ by
    refine (hiff x hx _).2 ⟨ha, ?_⟩
    obtain ⟨G, hG⟩ := hp.deriv _ hw (hdeg x)
    rw [map_sub, RatFunc.algebraMap_C, ← RatFunc.algebraMap_eq_C, hG]
    exact hasElementaryIntegral_of_deriv G
  refine ⟨?_, fun z hz ↦ ?_⟩
  · rw [hfst, ← hlen]
    refine hloop.span.congr fun x hx ↦ ?_
    set x' := trunc Λs.length x
    have hxx : ∀ i < Λs.length, x i = x' i := fun i hi ↦ by
      simp only [x', trunc]; rw [ite_eq_left hi]
    rw [lin_congr (g := GFrac.sem R.M) (fun _ _ ↦ rfl) (hlen ▸ hxx), hadm x x' hxx,
      hcongr x x' hxx]
    have hx' := trunc_const hx
    constructor
    · rintro ⟨g, hg⟩
      obtain ⟨h1, h2⟩ := (hiff x' hx' g).1 hg
      have hle : (lin (GPoly.toPoly R.M) Λs x' - C g).degree < (n + 1 : ℕ) :=
        (degree_sub_le _ _).trans_lt (max_lt (hdeg x') (degree_C_le.trans_lt (by
          exact_mod_cast Nat.succ_pos n)))
      obtain ⟨p, hp⟩ := exists_pchain_of_elem _ _ hw hconst _ n
        (natDegree_le_iff_coeff_eq_zero.2 fun N hN ↦
          coeff_eq_zero_of_degree_lt (hle.trans_le (by exact_mod_cast hN))) h2
      exact ⟨h1, p, hp.1, fun j h3 h4 ↦ by
        rw [hp.2 j h3 h4, coeff_sub, coeff_C, ite_eq_right (by omega), sub_zero]⟩
    · rintro ⟨h1, p, hp⟩
      exact ⟨_, hback x' hx' h1 p hp⟩
  · obtain ⟨p, hp, hp1⟩ := hloop.last z hz
    have hx := deriv_bval hloop.span.1 hz
    have ha := ((hloop.span.2 _ fun j _ ↦ hx j).2 ⟨z, hz, fun _ _ ↦ rfl⟩).1
    have := hback _ hx ha p hp
    rw [zero_add] at hp1
    rw [hfst]
    convert this using 3
    rw [hp1, ← lsum_coefAt, List.map_map, List.map_map, lsum_eq_lin, lsum_eq_lin, lsum_eq_lin,
      lin_map, lin_map, lin_map,
        map_lin (fun a : K ↦ R.M.sem η * a) (mul_zero _) st _ _ fun j a b ↦ by
        simp only [smul_eq_mul]; ring, eq_sub_iff_add_eq, ← lin_add]
    exact lin_congr (fun s _ ↦ by simp [R.M.sem_add, R.M.sem_neg, R.M.sem_mul]) fun _ _ ↦ rfl

end Prim

end VerifiedRisch
