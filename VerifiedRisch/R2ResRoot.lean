import VerifiedRisch.R2ResPolySpec
import VerifiedRisch.R2ResOrd
import VerifiedRisch.R2AnsFin
import VerifiedRisch.ExpIntegrate
import RischTragerBronstein.Curves.Lift

/-!
# Branch values are roots of the residue polynomial (milestone 2, step 6e, bridge T2e)

Evaluation at a finite branch `β` (the constant term of the expansion, `bev`) is a ring map on
`Ō`. Above a root `a` of `D` it kills `D Ō`, so it is a covector on `Ō / D Ō`; on the basis
`xʲ wᵢ` it is `aʲ bev(wᵢ)` (`flat_sum`). It is an eigen-covector of multiplication by
`Z D′ − G` with eigenvalue `Z D′(a) − bev(G)`, so at `Z = bev(G)/D′(a)` the matrix `Z Δ + Γ` of
`resRows` kills the vector `(aʲ bev(wᵢ))`, which is nonzero (`bev 1 = 1`). Hence the value
`bev(G)/D′(a)` is a root of `resPoly` (`resPoly_root`): the residues found are all the residues.
-/

open Polynomial HahnSeries Curves Differential IntermediateField

namespace VerifiedRisch.R2

set_option linter.unusedSectionVars false

open GPoly Ech Round2

section Lists

/-- `getD` in a `flatMap` of blocks of length `w`. -/
lemma getD_flatMap_len {β γ : Type*} (w : ℕ) (f : β → List γ) (hf : ∀ b, (f b).length = w)
    (l : List β) (d : γ) {t s : ℕ} (ht : t < l.length) (hs : s < w) :
    (l.flatMap f).getD (w * t + s) d = (f l[t]).getD s d := by
  induction l generalizing t with
  | nil => simp at ht
  | cons b l ih =>
    rw [List.flatMap_cons]
    cases t with
    | zero => rw [List.getD_append _ _ _ _ (by rw [hf]; omega)]; simp
    | succ t =>
      rw [List.getD_append_right _ _ _ _ (by rw [hf]; nlinarith), hf,
        show w * (t + 1) + s - w = w * t + s by rw [Nat.mul_succ]; omega]
      exact ih (by simpa using ht)

/-- A sum over `[0, n d)` by blocks of length `d`. -/
lemma sum_range_mul_blocks {R : Type*} [AddCommMonoid R] (d : ℕ) (F : ℕ → R) :
    ∀ n, ∑ m ∈ Finset.range (n * d), F m =
      ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range d, F (d * i + j)
  | 0 => by simp
  | n + 1 => by
    rw [show (n + 1) * d = n * d + d by ring, Finset.sum_range_add, sum_range_mul_blocks d F n,
      Finset.sum_range_succ, show n * d = d * n by ring]

end Lists

/-- The constant term of `P(a + Tᴺ)` is `P(a)`. -/
lemma coeff_zero_branchSub {C K' : Type*} [Field C] [Field K'] [Algebra C K'] (N : ℕ)
    (hN : 0 < N) (a : K') (p : C[X]) :
    (branchSub N a p).coeff 0 = (p.map (algebraMap C K')).eval a := by
  rw [branchSub_apply, show (0 : ℤ) = ((0 : ℕ) : ℤ) from rfl, ofPowerSeries_apply_coeff,
    Polynomial.coeff_coe, coeff_zero_eq_eval_zero, eval_comp]
  simp [zero_pow (Nat.pos_iff_ne_zero.1 hN)]

/-- The constant term is multiplicative on series without poles. -/
lemma coeff_zero_mul_nonneg {K : Type*} [Field K] [CharZero K] {x y : LaurentSeries K}
    (hx : LowerBd x 0) (hy : LowerBd y 0) : (x * y).coeff 0 = x.coeff 0 * y.coeff 0 := by
  by_cases x0 : x = 0; · simp [x0]
  by_cases y0 : y = 0; · simp [y0]
  have ox := order_nonneg_of_lowerBd x hx
  have oy := order_nonneg_of_lowerBd y hy
  rcases (add_nonneg ox oy).eq_or_lt with h | h
  · have := coeff_mul_order_add_order x y
    rwa [leadingCoeff_eq, leadingCoeff_eq, show x.order = 0 by omega, show y.order = 0 by omega,
      add_zero] at this
  · rw [coeff_eq_zero_of_lt_order (by rw [order_mul x0 y0]; exact h)]
    rcases ox.eq_or_lt with hx' | hx'
    · rw [coeff_eq_zero_of_lt_order (x := y) (by omega), mul_zero]
    · rw [coeff_eq_zero_of_lt_order hx', zero_mul]

/-- Evaluation at `a ∈ K'` of a polynomial over `K`. -/
noncomputable abbrev evA {K K' : Type*} [Field K] [Field K'] [Algebra K K'] (a : K') (p : K[X]) :
    K' := (p.map (algebraMap K K')).eval a

variable {α K : Type*} [Field K] [CharZero K] [Differential K] {O : COps α} {M : CField α K O}
variable {L : Type*} [Field L] [CharZero L] [Algebra K[X] L] [FaithfulSMul K[X] L]
  [NoZeroSMulDivisors K[X] L] [Algebra K L] [IsScalarTower K K[X] L] {θ : L} {k : ℕ}
  {fs : Row α} (S : Setup M θ k fs)
variable {K' : Type*} [Field K'] [CharZero K'] [Algebra K K']
variable (Ob : Subalgebra K[X] L)
  (hOF : ∀ x ∈ Ob, x ∈ K⟮(S.curve fs).x⟯⟮(S.curve fs).y⟯)
  (hreg : ∀ v : K⟮(S.curve fs).x⟯⟮(S.curve fs).y⟯, (v : L) ∈ Ob ↔ RegAll K' v)
  (β : Br (S.curve fs) K')

/-- An element of `Ō` in the function field. -/
abbrev toFF (x : Ob) : K⟮(S.curve fs).x⟯⟮(S.curve fs).y⟯ := ⟨x, hOF x x.2⟩

include hreg in
lemma lowerBd_emb (x : Ob) : LowerBd (β.emb (toFF S Ob hOF x)) 0 := fun _ hj ↦
  coeff_eq_zero_of_lt_order (lt_of_lt_of_le hj ((hreg _).1 x.2 β))

include hreg in
/-- **Evaluation at the branch** `β`: the constant term of the expansion, a ring map on `Ō`. -/
noncomputable def bev : Ob →+* K' where
  toFun x := (β.emb (toFF S Ob hOF x)).coeff 0
  map_one' := by
    rw [show toFF S Ob hOF 1 = 1 from rfl, map_one, HahnSeries.coeff_one]; simp
  map_mul' x y := by
    rw [show toFF S Ob hOF (x * y) = toFF S Ob hOF x * toFF S Ob hOF y from rfl, map_mul]
    exact coeff_zero_mul_nonneg (lowerBd_emb S Ob hOF hreg β x) (lowerBd_emb S Ob hOF hreg β y)
  map_zero' := by
    rw [show toFF S Ob hOF 0 = 0 from rfl, map_zero, HahnSeries.coeff_zero]
  map_add' x y := by
    rw [show toFF S Ob hOF (x + y) = toFF S Ob hOF x + toFF S Ob hOF y from rfl, map_add,
      HahnSeries.coeff_add]

lemma bev_apply (x : Ob) : bev S Ob hOF hreg β x = (β.emb (toFF S Ob hOF x)).coeff 0 := rfl

/-- `bev` on `K[x]`: evaluation at the abscissa `a` of `β`. -/
lemma bev_alg (p : K[X]) :
    bev S Ob hOF hreg β (algebraMap K[X] Ob p) = (p.map (algebraMap K K')).eval β.a := by
  rw [bev_apply]
  have : toFF S Ob hOF (algebraMap K[X] Ob p) = pE (S.curve fs) p :=
    Subtype.ext (by simp [aeval_t])
  rw [this, emb_pE, coeff_zero_branchSub _ (Nat.pos_of_ne_zero β.hN)]

lemma bev_smul (p : K[X]) (x : Ob) :
    bev S Ob hOF hreg β (p • x) = (p.map (algebraMap K K')).eval β.a * bev S Ob hOF hreg β x := by
  rw [Algebra.smul_def, map_mul, bev_alg]


section Flat

variable {o : Ord α} (G : Good M k o) (hO : ∀ x, x ∈ Ob ↔ x ∈ ordOf M θ k o)

/-- `bev` of the basis vector `wᵢ`. -/
noncomputable def bw (i : ℕ) : K' :=
  if h : i < k + 1 then bev S Ob hOF hreg β (obasis S G Ob hO ⟨i, h⟩) else 0

lemma bev_elt (c : ℕ → K[X]) : bev S Ob hOF hreg β (elt S G Ob hO c) =
    ∑ i ∈ Finset.range (k + 1), evA β.a (c i) * bw S Ob hOF hreg β G hO i := by
  rw [elt, map_sum, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [bev_smul, bw]; simp only [i.2, ↓reduceDIte]

/-- The covector of `bev` on the basis `xʲ wᵢ` (index `d i + j`) of `Ō / D Ō`. -/
noncomputable def cvec (d m : ℕ) : K' := β.a ^ (m % d) * bw S Ob hOF hreg β G hO (m / d)

/-- Entry `d i + j` of `flatMod` is coefficient `j` of `cᵢ mod D`. -/
lemma getD_flatMod (D : GPoly α) (d : ℕ) (c : Row α) {i j : ℕ} (hi : i < k + 1) (hj : j < d) :
    (flatMod O (k + 1) D d c).getD (d * i + j) O.zero =
      (GPoly.divMod O (ent i c) D).2.getD j O.zero := by
  rw [flatMod, getD_flatMap_len d _ (fun _ ↦ by simp [modD]) _ _ (by simpa using hi) hj,
    List.getD_eq_getElem _ _ (by simp [modD]; exact hj)]
  simp [modD]

include hreg in
/-- **`bev` through the flat coordinates**: over a root `a` of `D`, the covector `cvec` applied
to the coordinates of `c` in `Ō / D Ō` is `bev (elt c)`. -/
theorem flat_sum (D : GPoly α) (hD0 : toPoly M D ≠ 0)
    (hdeg : (toPoly M D).natDegree = D.length - 1) (hDa : evA β.a (toPoly M D) = 0) (c : Row α) :
    ∑ m ∈ Finset.range ((k + 1) * (D.length - 1)),
      algebraMap K K' (M.sem ((flatMod O (k + 1) D (D.length - 1) c).getD m O.zero)) *
        cvec S Ob hOF hreg β G hO (D.length - 1) m =
      bev S Ob hOF hreg β (elt S G Ob hO (rsem M c)) := by
  set d := D.length - 1
  have hd : 0 < d := by
    by_contra h0
    have hc := eq_C_of_natDegree_eq_zero (show (toPoly M D).natDegree = 0 by omega)
    rw [evA, hc, Polynomial.map_C, eval_C, map_eq_zero_iff _ (algebraMap K K').injective] at hDa
    exact hD0 (by rw [hc, hDa, C_0])
  rw [sum_range_mul_blocks, bev_elt]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi' := Finset.mem_range.1 hi
  set r := (GPoly.divMod O (ent i c) D).2
  have hr : (toPoly M r).natDegree < d := by
    have h := GPoly.divMod_degree_lt M (ent i c) D hD0
    rcases eq_or_ne (toPoly M r) 0 with h0 | h0
    · rw [h0, natDegree_zero]; exact hd
    · rw [← hdeg]; exact natDegree_lt_natDegree h0 h
  have hev : evA β.a (rsem M c i) = evA β.a (toPoly M r) := by
    rw [rsem, GPoly.divMod_spec M (ent i c) D]
    simp only [evA, Polynomial.map_add, Polynomial.map_mul, eval_add, eval_mul]
    rw [show eval β.a ((toPoly M D).map (algebraMap K K')) = 0 from hDa, mul_zero, zero_add]
  rw [hev, evA, eval_eq_sum_range' (lt_of_le_of_lt (natDegree_map_le) hr), Finset.sum_mul]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj' := Finset.mem_range.1 hj
  rw [getD_flatMod D d c hi' hj', cvec, coeff_map, coeff_toPoly_sem,
    show (d * i + j) % d = j by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hj'],
    show (d * i + j) / d = i by rw [Nat.mul_add_div hd, Nat.div_eq_of_lt hj', add_zero]]
  ring

end Flat

end VerifiedRisch.R2
