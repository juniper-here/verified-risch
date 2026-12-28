import VerifiedRisch.KtRat
import VerifiedRisch.KtDen

/-!
# Roots in `K(t)` of a polynomial over `K(t)`

`ktRoots O cr p` lists the roots in `K(t)` of `p ∈ K(t)[z]`, given a procedure `cr` for the roots
in `K` of a polynomial over `K`. No factorization and no derivation are used.

* Clearing denominators, `p` becomes `Σ_{i<n} Nᵢ zⁱ + l zⁿ` with coefficients in `K[t]`, `l ≠ 0`
  (`splitLead`). For a root `y` the element `l y` is a root of a monic polynomial over `K[t]`
  (`scaleLow`), so it lies in `K[t]`, and its degree is less than the length of the longest
  coefficient (`degree_lt_of_root`).
* `polyRoots`: the roots in `K[t]` of a polynomial `P ≠ 0` over `K[t]`, up to a given degree, one
  coefficient at a time. After dividing `P` by a power of `t`, `P(0, z) ≠ 0`, and the constant term
  `c` of a root is a root of `P(0, z)` in `K`. The rest is a root of `P(t, c + t z)`.
* The candidates `v / l` are kept when `v` is a root of the monic polynomial.

`ktRoots_spec`: the list is exact.
-/

universe u

open Polynomial Differential

namespace VerifiedRisch

variable {α : Type*}

section Code

variable (O : COps α)

/-- The sum of two polynomials in `z` over `K[t]`. -/
def addPP : List (GPoly α) → List (GPoly α) → List (GPoly α)
  | [], q => q
  | N :: p, [] => N :: p
  | N :: p, N' :: q => GPoly.add O N N' :: addPP p q

/-- `P(t, c + t z)`. -/
def compLin (c : α) : List (GPoly α) → List (GPoly α)
  | [] => []
  | N :: Ns =>
    let q := compLin c Ns
    addPP O [N] (addPP O (q.map (GPoly.smul O c)) ([] :: q.map (O.zero :: ·)))

/-- Candidates for the roots in `K[t]` of degree `< D`. -/
def polyRoots (cr : List α → List α) : ℕ → List (GPoly α) → List (GPoly α)
  | 0, _ => [[]]
  | D + 1, Ns =>
    let rows := expandRows O Ns.length Ns
    let k := rows.findIdx fun Q ↦ !GPoly.isZero O Q
    (cr (rows.getD k [])).flatMap fun c ↦
      (polyRoots cr D (compLin O c (Ns.map (List.drop k)))).map (c :: ·)

/-- `Σ Nᵢ zⁱ = Σ_{i<n} Nᵢ zⁱ + l zⁿ` with `l ≠ 0`. -/
def splitLead : List (GPoly α) → Option (List (GPoly α) × GPoly α)
  | [] => none
  | N :: Ns => match splitLead Ns with
    | some (r, l) => some (N :: r, l)
    | none => if GPoly.isZero O N then none else some ([], N)

/-- The lower coefficients `Nᵢ l^(n-1-i)` of the monic polynomial with the roots `l y`, and `lⁿ`. -/
def scaleLow (l : GPoly α) : List (GPoly α) → List (GPoly α) × GPoly α
  | [] => ([], [O.one])
  | N :: Ns =>
    let r := scaleLow l Ns
    (GPoly.trim O (GPoly.mul O N r.2) :: r.1, GPoly.trim O (GPoly.mul O r.2 l))

/-- The value at `v` of a polynomial over `K[t]`. -/
def evalP (v : GPoly α) (Ns : List (GPoly α)) : GPoly α :=
  Ns.foldr (fun N acc ↦ GPoly.trim O (GPoly.add O N (GPoly.mul O v acc))) []

/-- **The roots in `K(t)`** of a polynomial over `K(t)`, from the roots in `K` of polynomials over
`K`. -/
def ktRoots (cr : List α → List α) (p : List (GFrac α)) : List (GFrac α) :=
  match splitLead O (comDen O (p.map (normFrac O))).2 with
  | none => []
  | some (r, l) =>
    let q := (scaleLow O l r).1
    let m := q ++ [[O.one]]
    ((polyRoots O cr ((q.map List.length).foldr max 0) m).filter
      fun v ↦ GPoly.isZero O (evalP O v m)).map fun v ↦ (v, l)

end Code

section Semantics

variable {O : COps α} {K : Type u} [Field K] [Differential K] (M : CField α K O)

local notation "tp" => GPoly.toPoly M
local notation "φ" => algebraMap K[X] (RatFunc K)

/-- `Σ Nᵢ zⁱ` as a polynomial in `z` over `K[t]`. -/
noncomputable def toPP : List (GPoly α) → K[X][X]
  | [] => 0
  | N :: Ns => C (tp N) + X * toPP Ns

lemma toPP_smul (c : α) : ∀ q : List (GPoly α),
    toPP M (q.map (GPoly.smul O c)) = C (C (M.sem c)) * toPP M q
  | [] => by simp [toPP]
  | N :: q => by
    rw [List.map_cons, toPP, toPP_smul c q, toPP, GPoly.toPoly_smul, C_mul]; ring

lemma toPP_shift : ∀ q : List (GPoly α),
    toPP M (q.map (O.zero :: ·)) = C X * toPP M q
  | [] => by simp [toPP]
  | N :: q => by
    rw [List.map_cons, toPP, toPP_shift q, toPP, GPoly.toPoly_cons, M.sem_zero, C_0, zero_add,
      C_mul]
    ring

lemma toPP_addPP : ∀ p q : List (GPoly α), toPP M (addPP O p q) = toPP M p + toPP M q
  | [], q => by rw [addPP, toPP, zero_add]
  | N :: p, [] => by rw [addPP, toPP.eq_1, add_zero]
  | N :: p, N' :: q => by
    rw [addPP, toPP, toPP_addPP p q, toPP, toPP, GPoly.toPoly_add, C_add]; ring

/-- `compLin` substitutes `c + t z` for `z`. -/
lemma toPP_compLin (c : α) : ∀ Ns : List (GPoly α),
    toPP M (compLin O c Ns) = (toPP M Ns).comp (C (C (M.sem c)) + C X * X)
  | [] => by simp [compLin, toPP]
  | N :: Ns => by
    simp only [compLin, toPP_addPP, toPP_smul, toPP, toPP_shift, toPP_compLin c Ns,
      GPoly.toPoly_nil, C_0, add_comp, mul_comp, C_comp, X_comp]
    ring

lemma coeff_toPP : ∀ (Ns : List (GPoly α)) (j : ℕ), (toPP M Ns).coeff j = tp (Ns.getD j [])
  | [], j => by simp [toPP]
  | N :: Ns, 0 => by simp [toPP]
  | N :: Ns, j + 1 => by simp [toPP, coeff_X_mul, coeff_toPP Ns j]

lemma toPoly_drop {N : GPoly α} {k : ℕ} (h : ∀ m < k, (tp N).coeff m = 0) :
    tp N = X ^ k * tp (N.drop k) := by
  ext m
  rw [coeff_X_pow_mul', coeff_toPoly_sem]
  split_ifs with hm
  · rw [coeff_toPoly_sem, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_drop, Nat.add_sub_cancel' hm]
  · rw [← coeff_toPoly_sem]; exact h m (not_le.1 hm)

/-- **Every root in `K[t]` of degree `< D` is found.** -/
theorem exists_mem_polyRoots {cr : List α → List α}
    (hcr : ∀ p : List α, tp p ≠ 0 → ∀ c : K, (tp p).eval c = 0 → ∃ u ∈ cr p, M.sem u = c) :
    ∀ (D : ℕ) (Ns : List (GPoly α)) (w : K[X]), toPP M Ns ≠ 0 → w.degree < D →
      (toPP M Ns).eval w = 0 → ∃ v ∈ polyRoots O cr D Ns, tp v = w
  | 0, _, w, _, hw, _ => ⟨[], List.mem_singleton.2 rfl, by
      rw [GPoly.toPoly_nil, eq_comm, ← degree_eq_bot]
      exact Nat.WithBot.lt_zero_iff.1 hw⟩
  | D + 1, Ns, w, h0, hw, hev => by
    set rows := expandRows O Ns.length Ns with hrows
    set k := rows.findIdx fun Q ↦ !GPoly.isZero O Q with hk
    have hrow : ∀ m < rows.length, ∀ j,
        (tp (rows.getD m [])).coeff j = (tp (Ns.getD j [])).coeff m := fun m hm j ↦ by
      have hm' : m < (Ns.map List.length).foldr max 0 := by simpa [hrows, expandRows] using hm
      rw [coeff_toPoly_sem, coeff_toPoly_sem, hrows, expandRows, getD_range_map' _ _ _ _ hm']
      by_cases hj : j < Ns.length
      · rw [getD_range_map' _ _ _ _ hj]
      · rw [List.getD_eq_default _ _ (by simpa using hj), List.getD_eq_default Ns _ (not_lt.1 hj),
          List.getD_nil]
    have hlow : ∀ m < k, ∀ j, (tp (Ns.getD j [])).coeff m = 0 := fun m hm j ↦ by
      have hml : m < rows.length := hm.trans_le List.findIdx_le_length
      have := List.not_of_lt_findIdx hm
      rw [← hrow m hml j, List.getD_eq_getElem _ _ hml,
        (GPoly.isZero_iff M _).1 (by simpa using this), coeff_zero]
    have hkl : k < rows.length := by
      by_contra hge
      refine h0 (ext fun j ↦ ?_)
      rw [coeff_toPP, coeff_zero]
      ext m
      by_cases hm : m < k
      · rw [hlow m hm, coeff_zero]
      · have : (Ns.map List.length).foldr max 0 ≤ m := by
          have h1 : rows.length = (Ns.map List.length).foldr max 0 := by simp [hrows, expandRows]
          omega
        rw [coeff_toPoly_sem, List.getD_eq_default _ _ ((length_getD_le Ns j).trans this),
          M.sem_zero, coeff_zero]
    have hQ0 : tp (rows.getD k []) ≠ 0 := fun h ↦ by
      have := List.findIdx_getElem (w := hkl)
      rw [← List.getD_eq_getElem _ [] hkl, (GPoly.isZero_iff M _).2 h] at this
      simp at this
    set Ns' := Ns.map (List.drop k)
    have hget : ∀ j, Ns'.getD j [] = (Ns.getD j []).drop k := fun j ↦ by
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getD_eq_getElem?_getD]
      cases Ns[j]? <;> simp
    have hfac : toPP M Ns = C (X ^ k) * toPP M Ns' := ext fun j ↦ by
      rw [coeff_C_mul, coeff_toPP, coeff_toPP, hget]
      exact toPoly_drop M fun m hm ↦ hlow m hm j
    have h0' : toPP M Ns' ≠ 0 := fun h ↦ h0 (by rw [hfac, h, mul_zero])
    have hev' : (toPP M Ns').eval w = 0 := by
      rw [hfac, eval_mul, eval_C] at hev
      exact (mul_eq_zero.1 hev).resolve_left (pow_ne_zero _ X_ne_zero)
    have hQ : tp (rows.getD k []) = (toPP M Ns').map (evalRingHom 0) := ext fun j ↦ by
      rw [hrow k hkl, coeff_map, coeff_toPP, hget, coe_evalRingHom, ← coeff_zero_eq_eval_zero,
        coeff_toPoly_sem, coeff_toPoly_sem, List.getD_eq_getElem?_getD (l := List.drop _ _),
        List.getElem?_drop, add_zero, List.getD_eq_getElem?_getD]
    obtain ⟨c, hc, hcw⟩ := hcr _ hQ0 (w.eval 0) (by
      rw [hQ, eval_map, ← coe_evalRingHom, eval₂_at_apply, hev', map_zero])
    have hw' : C (M.sem c) + X * w.divX = w := by
      rw [hcw, ← coeff_zero_eq_eval_zero, add_comm, mul_comm]; exact divX_mul_X_add w
    obtain ⟨v, hv, hvw⟩ := exists_mem_polyRoots hcr D (compLin O c Ns') w.divX
      (by
        rw [toPP_compLin, Ne, comp_eq_zero_iff, not_or]
        refine ⟨h0', fun h ↦ ?_⟩
        have := congrArg (fun p ↦ p.coeff 1) h.2
        simp [coeff_C] at this)
      (by
        rw [degree_lt_iff_coeff_zero] at hw ⊢
        intro m hm
        rw [coeff_divX]
        exact hw _ (by omega))
      (by
        rw [toPP_compLin, eval_comp]
        simp only [eval_add, eval_mul, eval_C, eval_X]
        rwa [hw'])
    refine ⟨c :: v, List.mem_flatMap.2 ⟨c, hc, List.mem_map.2 ⟨v, hv, rfl⟩⟩, ?_⟩
    rw [GPoly.toPoly_cons, hvw, hw']

/-- `P = Σ_{i<n} Nᵢ zⁱ + l zⁿ`. -/
lemma toPP_concat (N : GPoly α) : ∀ q : List (GPoly α),
    toPP M (q ++ [N]) = toPP M q + C (tp N) * X ^ q.length
  | [] => by simp [toPP]
  | N' :: q => by
    rw [List.cons_append, toPP, toPP_concat N q, toPP, List.length_cons, pow_succ]; ring

lemma splitLead_none : ∀ {Ns : List (GPoly α)}, splitLead O Ns = none → toPP M Ns = 0
  | [], _ => rfl
  | N :: Ns, h => by
    rw [splitLead] at h
    split at h
    · simp at h
    · rename_i hs
      split_ifs at h with h0
      rw [toPP, splitLead_none hs, (GPoly.isZero_iff M _).1 h0, C_0, mul_zero, add_zero]

lemma splitLead_some : ∀ {Ns r : List (GPoly α)} {l : GPoly α}, splitLead O Ns = some (r, l) →
    tp l ≠ 0 ∧ toPP M Ns = toPP M (r ++ [l])
  | [], _, _, h => by simp [splitLead] at h
  | N :: Ns, r, l, h => by
    rw [splitLead] at h
    split at h
    · rename_i r' l' hs
      obtain ⟨rfl, rfl⟩ : N :: r' = r ∧ l' = l := by simpa using h
      obtain ⟨h1, h2⟩ := splitLead_some hs
      exact ⟨h1, by rw [List.cons_append, toPP, toPP, h2]⟩
    · rename_i hs
      split_ifs at h with h0
      obtain ⟨rfl, rfl⟩ : [] = r ∧ N = l := by simpa using h
      exact ⟨fun hN ↦ h0 ((GPoly.isZero_iff M _).2 hN), by
        rw [List.nil_append, toPP, toPP, splitLead_none M hs, toPP]⟩

lemma length_scaleLow (l : GPoly α) : ∀ r : List (GPoly α), (scaleLow O l r).1.length = r.length
  | [] => rfl
  | N :: r => by rw [scaleLow, List.length_cons, length_scaleLow l r, List.length_cons]

lemma toPoly_scaleLow (l : GPoly α) :
    ∀ r : List (GPoly α), tp (scaleLow O l r).2 = tp l ^ r.length
  | [] => by simp [scaleLow, M.sem_one]
  | N :: r => by
    rw [scaleLow, GPoly.toPoly_trim, GPoly.toPoly_mul, toPoly_scaleLow l r, List.length_cons,
      pow_succ]

/-- The value at `l y` of the lower part of the monic polynomial. -/
lemma eval_scaleLow (l : GPoly α) (y : RatFunc K) : ∀ r : List (GPoly α),
    φ (tp l) * (toPP M (scaleLow O l r).1).eval₂ φ (φ (tp l) * y) =
      φ (tp l) ^ r.length * (toPP M r).eval₂ φ y
  | [] => by simp [scaleLow, toPP]
  | N :: r => by
    have ih := eval_scaleLow l y r
    simp only [scaleLow, toPP, eval₂_add, eval₂_mul, eval₂_C, eval₂_X, eval₂_pow,
      GPoly.toPoly_trim, GPoly.toPoly_mul, toPoly_scaleLow, map_mul, map_pow, List.length_cons,
      pow_succ]
    linear_combination φ (tp l) * y * ih

/-- The monic polynomial with the roots `l y`, at `l y`. -/
lemma eval_scaled {l : GPoly α} (r : List (GPoly α)) (y : RatFunc K) :
    φ (tp l) * (toPP M ((scaleLow O l r).1 ++ [[O.one]])).eval₂ φ (φ (tp l) * y) =
      φ (tp l) ^ r.length * (toPP M (r ++ [l])).eval₂ φ y := by
  have h1 : tp [O.one] = 1 := by simp [M.sem_one]
  rw [toPP_concat, toPP_concat, eval₂_add, eval₂_add, mul_add, mul_add, eval_scaleLow, h1,
    length_scaleLow]
  simp only [eval₂_mul, eval₂_C, eval₂_pow, eval₂_X, map_one, mul_pow, eval₂_one]
  ring

/-- `l y` is a root of the monic polynomial exactly when `y` is a root. -/
lemma eval_monic_iff {l : GPoly α} (hl : tp l ≠ 0) (r : List (GPoly α)) (y : RatFunc K) :
    (toPP M ((scaleLow O l r).1 ++ [[O.one]])).eval₂ φ (φ (tp l) * y) = 0 ↔
      (toPP M (r ++ [l])).eval₂ φ y = 0 := by
  have hφ : φ (tp l) ≠ 0 := RatFunc.algebraMap_ne_zero hl
  rw [← mul_eq_zero_iff_left hφ, eval_scaled, mul_eq_zero, or_iff_right (pow_ne_zero _ hφ)]

/-- A root of a monic polynomial over `K[t]` has a degree below the length of the longest
coefficient. -/
lemma degree_lt_of_root {q : List (GPoly α)} {w : K[X]} (h : (toPP M (q ++ [[O.one]])).eval w = 0) :
    w.degree < ((q.map List.length).foldr max 0 : ℕ) := by
  by_contra hge
  rw [not_lt] at hge
  have hw0 : w ≠ 0 := fun h0 ↦ by
    rw [h0, degree_zero, le_bot_iff] at hge; exact absurd hge (by simp)
  have key : ∀ q' : List (GPoly α), (∀ N ∈ q', (tp N).degree < w.degree) →
      ((toPP M q').eval w).degree < (q'.length * w.natDegree : ℕ) ∨ q' = [] := by
    intro q'
    induction q' with
    | nil => exact fun _ ↦ .inr rfl
    | cons N q' ih =>
      intro hq'
      left
      have hN := hq' N List.mem_cons_self
      rw [degree_eq_natDegree hw0] at hN
      rw [toPP, eval_add, eval_C, eval_mul, eval_X, List.length_cons]
      refine (degree_add_le _ _).trans_lt (max_lt (hN.trans_le ?_) ?_)
      · exact_mod_cast Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
      · rcases ih fun N' h' ↦ hq' N' (List.mem_cons_of_mem _ h') with h1 | rfl
        · rw [degree_mul, degree_eq_natDegree hw0, add_mul, one_mul, add_comm, Nat.cast_add]
          exact WithBot.add_lt_add_right (by simp) h1
        · simp only [toPP, eval_zero, mul_zero, degree_zero]
          exact WithBot.bot_lt_coe _
  have h1 : tp [O.one] = 1 := by simp [M.sem_one]
  rw [toPP_concat, h1, C_1, one_mul, eval_add, eval_pow, eval_X] at h
  rcases key q fun N hN ↦ (GPoly.degree_toPoly_lt M N).trans_le ((Nat.cast_le.2
      (le_foldr_max' _ 0 _ (List.mem_map.2 ⟨N, hN, rfl⟩))).trans hge) with h2 | rfl
  · rw [eq_neg_of_add_eq_zero_left h, degree_neg, degree_pow, degree_eq_natDegree hw0] at h2
    simp at h2
  · simp [toPP] at h

lemma toPoly_evalP (v : GPoly α) : ∀ Ns : List (GPoly α),
    tp (evalP O v Ns) = (toPP M Ns).eval (tp v)
  | [] => by simp [evalP, toPP]
  | N :: Ns => by
    have ih := toPoly_evalP v Ns
    rw [evalP] at ih ⊢
    rw [List.foldr_cons, GPoly.toPoly_trim, GPoly.toPoly_add, GPoly.toPoly_mul, ih, toPP, eval_add,
      eval_C, eval_mul, eval_X]

lemma eval_clear (w : GPoly α) (d y : RatFunc K) (hd : d ≠ 0) :
    letI := ratFuncOfDeriv (tp w)
    ∀ (p : List (GFrac α)) (Ns : List (GPoly α)),
      p.map (GFrac.sem M) = Ns.map (fun G ↦ φ (tp G) / d) →
      d * (GPoly.toPoly (CField.nmonomial M w) p).eval y = (toPP M Ns).eval₂ φ y := by
  let _ := ratFuncOfDeriv (tp w)
  intro p
  induction p with
  | nil =>
    rintro (_ | ⟨N, Ns⟩) h
    · simp [toPP]
    · simp at h
  | cons a p ih =>
    rintro (_ | ⟨N, Ns⟩) h
    · simp at h
    · rw [List.map_cons, List.map_cons, List.cons.injEq] at h
      rw [GPoly.toPoly_cons, toPP, eval₂_add, eval₂_C, eval₂_mul, eval₂_X, ← ih Ns h.2, eval_add,
        eval_C, eval_mul, eval_X, mul_add]
      change d * GFrac.sem M a + _ = _
      rw [h.1, mul_div_cancel₀ _ hd]
      ring

end Semantics

section Spec

variable {K : Type u} [Field K] [Differential K] [CharZero K] {P : RischOps α} (R : RischField K P)

local notation "tp" => GPoly.toPoly R.M
local notation "φ" => algebraMap K[X] (RatFunc K)

/-- **`ktRoots` is exact**: it lists the roots in `K(t)` of a nonzero polynomial over `K(t)`. -/
theorem ktRoots_spec {cr : List α → List α}
    (hcr : ∀ p : List α, tp p ≠ 0 → ∀ c : K, (tp p).eval c = 0 → ∃ u ∈ cr p, R.M.sem u = c)
    (w : GPoly α) (p : List (GFrac α)) :
    letI := ratFuncOfDeriv (tp w)
    GPoly.toPoly (CField.nmonomial R.M w) p ≠ 0 →
      (∀ u ∈ ktRoots P.O cr p,
        (GPoly.toPoly (CField.nmonomial R.M w) p).eval (GFrac.sem R.M u) = 0) ∧
      ∀ y : RatFunc K, (GPoly.toPoly (CField.nmonomial R.M w) p).eval y = 0 →
        ∃ u ∈ ktRoots P.O cr p, GFrac.sem R.M u = y := by
  let _ := ratFuncOfDeriv (tp w)
  intro hp
  obtain ⟨hD, -, hmap⟩ := comDen_normFrac_spec R p
  have hφD := RatFunc.algebraMap_ne_zero hD
  have hclear := fun y ↦ eval_clear R.M w _ y hφD p _ hmap
  have hroot : ∀ y, (GPoly.toPoly (CField.nmonomial R.M w) p).eval y = 0 ↔
      (toPP R.M (comDen P.O (p.map (normFrac P.O))).2).eval₂ φ y = 0 := fun y ↦ by
    rw [← hclear, mul_eq_zero, or_iff_right hφD]
  simp only [hroot]
  unfold ktRoots
  split
  · rename_i hs
    exfalso
    have _ : Infinite (RatFunc K) := .of_injective (fun n : ℕ ↦ algebraMap K (RatFunc K) n)
      ((algebraMap K (RatFunc K)).injective.comp Nat.cast_injective)
    refine hp (Polynomial.funext fun y ↦ ?_)
    rw [eval_zero, hroot, splitLead_none R.M hs, eval₂_zero]
  · rename_i r l hs
    obtain ⟨hl, hr⟩ := splitLead_some R.M hs
    have hφl : φ (tp l) ≠ 0 := RatFunc.algebraMap_ne_zero hl
    rw [hr]
    simp only [← eval_monic_iff R.M hl]
    set q := (scaleLow P.O l r).1
    have h1 : tp [P.O.one] = 1 := by simp [R.M.sem_one]
    have hmonic : (toPP R.M (q ++ [[P.O.one]])).Monic := by
      rw [toPP_concat, h1, C_1, one_mul, add_comm]
      refine monic_X_pow_add ((degree_lt_iff_coeff_zero _ _).2 fun m hm ↦ ?_)
      rw [coeff_toPP, List.getD_eq_default _ _ hm, GPoly.toPoly_nil]
    constructor
    · intro u hu
      obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hu
      have := (GPoly.isZero_iff R.M _).1 (List.mem_filter.1 hv).2
      rw [toPoly_evalP] at this
      rw [GFrac.sem, mul_div_cancel₀ _ hφl, eval₂_at_apply, this, map_zero]
    · intro y hy
      obtain ⟨v₀, hv₀⟩ := isInteger_of_is_root_of_monic (A := K[X]) hmonic
        (r := φ (tp l) * y) (by rwa [aeval_def])
      rw [← hv₀, eval₂_at_apply,
        map_eq_zero_iff _ (IsFractionRing.injective K[X] (RatFunc K))] at hy
      obtain ⟨v, hv, hvw⟩ := exists_mem_polyRoots R.M hcr _ _ v₀ hmonic.ne_zero
        (degree_lt_of_root R.M hy) hy
      refine ⟨(v, l), List.mem_map.2 ⟨v, List.mem_filter.2 ⟨hv, ?_⟩, rfl⟩, ?_⟩
      · exact (GPoly.isZero_iff R.M _).2 (by rw [toPoly_evalP, hvw, hy])
      · rw [GFrac.sem, hvw, hv₀, mul_div_cancel_left₀ _ hφl]

end Spec

end VerifiedRisch
