import VerifiedRisch.R2InfSer
import VerifiedRisch.WDeg
import VerifiedRisch.R2InfLoopSound

/-!
# The loop at infinity: the top coefficient of the residual

For a true solution `y` of `a Y′ + b Y = Σ cₘ Gₘ` (coordinates in `w`) and parameters `π`
reproducing it above weighted degree `j`, the residual of the partial solution is `−L(y − Ŷ)`
(`Lop`), and `coefInf` reads its top coefficient: the equation that the step at `j` solves.
-/

open Polynomial Differential

set_option linter.unusedSectionVars false

namespace VerifiedRisch.R2

open GPoly Ech

variable {α K : Type*} [Field K] [Differential K] {O : COps α} (M : CField α K O)

local notation "tp" => GPoly.toPoly M

lemma sem_invSer_zero (E : GPoly α) (S : ℕ) :
    M.sem ((invSer O E S).getD 0 O.zero) = (tp E).leadingCoeff⁻¹ := by
  rw [sem_invSer M E S 0 (Nat.zero_le _), revInv, PowerSeries.coeff_zero_eq_constantCoeff_apply,
    PowerSeries.constantCoeff_inv, Polynomial.constantCoeff_coe, coeff_zero_reverse]

/-- **`coefInf` at the top**: when `P = Σ Rₘ tᵐ` (at `π`) has degree `≤ L − a + deg E`, the
coefficient of `tᴸ` in `P tᵃ / E` is `P`'s top coefficient over `lc E`. -/
theorem ev_coefInf_top (E : GPoly α) (S : ℕ) (R : List (List α)) (a L : ℤ) (π : ℕ → K)
    (hP : DegLe (polyOf M R π) (L - a + (tp E).natDegree)) :
    VerifiedRisch.ev M (coefInf O (invSer O E S) (tp E).natDegree R a L) π =
      cz (polyOf M R π) (L - a + (tp E).natDegree) * (tp E).leadingCoeff⁻¹ := by
  rw [coefInf, ev_fSum, List.map_map, sum_map_range]
  simp only [Function.comp_apply]
  have hterm : ∀ m : ℕ, VerifiedRisch.ev M (if 0 ≤ (m : ℤ) + a - L - (tp E).natDegree then
      fSmul O ((invSer O E S).getD ((m : ℤ) + a - L - (tp E).natDegree).toNat O.zero)
        (R.getD m []) else []) π =
      if (m : ℤ) = L - a + (tp E).natDegree then
        (polyOf M R π).coeff m * (tp E).leadingCoeff⁻¹ else 0 := by
    intro m
    split_ifs with h1 h2 h2
    · rw [ev_fSmul, ← coeff_polyOf, show ((m : ℤ) + a - L - (tp E).natDegree).toNat = 0 by omega,
        sem_invSer_zero, mul_comm]
    · rw [ev_fSmul, ← coeff_polyOf, hP m (by omega), mul_zero]
    · omega
    · exact ev_nil M π
  rw [Finset.sum_congr rfl fun m _ ↦ hterm m]
  set D := L - a + ((tp E).natDegree : ℤ)
  unfold cz
  split_ifs with hD
  · have : ∀ m : ℕ, ((m : ℤ) = D) = (m = D.toNat) := fun m ↦ propext (by omega)
    simp only [this, Finset.sum_ite_eq', Finset.mem_range]
    split_ifs with hl
    · rfl
    · rw [coeff_polyOf, List.getD_eq_default _ _ (by omega), ev_nil, zero_mul]
  · rw [zero_mul]
    exact Finset.sum_eq_zero fun m _ ↦ ite_eq_right (by omega)

lemma sem_intC (z : ℤ) : M.sem (intC O z) = (z : K) := by
  unfold intC
  split_ifs with h
  · rw [M.sem_natCast, ← Int.cast_natCast, Int.toNat_of_nonneg h]
  · rw [M.sem_neg, M.sem_natCast, ← Int.cast_natCast, Int.toNat_of_nonneg (by omega), Int.cast_neg,
      neg_neg]

/-- `E (a Y′ + b Y)` in the basis `w`, coordinate `k` (`E wᵢ′ = Σₖ Mᵢₖ wₖ`). -/
noncomputable def Lop (w0 w1 : K) (A B E : K[X]) (Ms : ℕ → ℕ → K[X]) (n : ℕ) (y : ℕ → K[X])
    (k : ℕ) : K[X] :=
  A * (E * implicitDeriv (C w0 + C w1 * X) (y k) + ∑ i ∈ Finset.range n, Ms i k * y i) +
    E * B * y k

lemma Lop_sub (w0 w1 : K) (A B E : K[X]) (Ms : ℕ → ℕ → K[X]) (n : ℕ) (y z : ℕ → K[X])
    (k : ℕ) : Lop w0 w1 A B E Ms n (fun i ↦ y i - z i) k =
      Lop w0 w1 A B E Ms n y k - Lop w0 w1 A B E Ms n z k := by
  simp only [Lop, map_sub, mul_sub, Finset.sum_sub_distrib]
  ring

variable (n : ℕ)

/-- **The residual of a partial solution**: when `y` solves the equation with constants `c`,
and `π` agrees with `c` on the first `Gs.length` parameters, coordinate `k` of the residual of
`ys` at `π` is `−L(y − Ŷ)ₖ`, `Ŷ` the partial solution. -/
theorem polyOf_resid_true (w0 w1 : α) (EM : GPoly α × List (Row α)) (a b : GPoly α)
    (Gs : List (Row α)) (ys : List (List (List α))) (π : ℕ → K) (hπ : ∀ q, (π q)′ = 0)
    (y : ℕ → K[X]) (c : ℕ → K) (hc : ∀ m < Gs.length, π m = c m)
    (hy : ∀ k < n, Lop (M.sem w0) (M.sem w1) (tp a) (tp b) (tp EM.1)
      (fun i k ↦ tp (mat EM.2 i k)) n y k =
        ∑ m ∈ Finset.range Gs.length, tp EM.1 * tp (Ech.ent k (Gs.getD m [])) * C (c m))
    (k : ℕ) (hk : k < n) :
    polyOf M ((resid O n w0 w1 EM a b Gs ys).getD k []) π =
      -Lop (M.sem w0) (M.sem w1) (tp a) (tp b) (tp EM.1) (fun i k ↦ tp (mat EM.2 i k)) n
        (fun i ↦ y i - polyOf M (ys.getD i []) π) k := by
  have hs : ∑ m ∈ Finset.range Gs.length, tp EM.1 * tp (ent k (Gs.getD m [])) * C (π m) =
      ∑ m ∈ Finset.range Gs.length, tp EM.1 * tp (ent k (Gs.getD m [])) * C (c m) :=
    Finset.sum_congr rfl fun m hm ↦ by rw [hc m (Finset.mem_range.1 hm)]
  rw [polyOf_resid M n w0 w1 EM a b Gs ys π hπ k hk, hs, ← hy k hk, Lop_sub]
  simp only [Lop]
  ring

lemma cz_neg' (p : K[X]) (D : ℤ) : cz (-p) D = -cz p D := by
  unfold cz; split_ifs <;> simp

lemma degLe_tp (A : GPoly α) (D : ℤ) (h : (A.length : ℤ) ≤ D + 1) : DegLe (tp A) D :=
  fun l hl ↦ by rw [coeff_toPoly_sem M, List.getD_eq_default _ _ (by omega), M.sem_zero]

lemma cz_tp (A : GPoly α) (d : ℕ) : cz (tp A) d = M.sem (A.getD d O.zero) := by
  rw [cz, ite_eq_left (by omega), coeff_toPoly_sem M, Int.toNat_natCast]

lemma natDegree_eq_trim (E : GPoly α) (hE : tp E ≠ 0) :
    (GPoly.trim O E).length - 1 = (tp E).natDegree := by
  have hne : GPoly.trim O E ≠ [] := fun h ↦ hE ((GPoly.trim_eq_nil_iff M E).1 h)
  rw [GPoly.length_trim M hne]; rfl

/-- The derivation of the residue algebra at infinity, as a matrix in the basis `w̃`:
`δ(w̃ᵢ) = Σₖ dₖ wᵢₖ w̃ₖ` at the top, from `E wᵢ′ = Σₖ Mᵢₖ wₖ` and `w̃ᵢ = t^(eᵢ) wᵢ`. -/
noncomputable def dTop (w1 : K) (E : K[X]) (Ms : ℕ → ℕ → K[X]) (e : List ℤ) (i k : ℕ) : K :=
  cz (Ms i k) (E.natDegree + e.getD k 0 - e.getD i 0) * E.leadingCoeff⁻¹ +
    if i = k then (e.getD k 0 : K) * w1 else 0

/-- **The equation of the step at `j`**: if `π` reproduces the true solution `y` above weighted
degree `j` (`yᵢ − Ŷᵢ` of degree `≤ j + eᵢ`, with top coefficients `Vᵢ`), then the coefficient
`Rⱼₖ` that the step reads satisfies `−Rⱼₖ = a_δ (Vₖ′ + j w₁ Vₖ + Σᵢ dᵢₖ Vᵢ) + b_δ Vₖ`. -/
theorem ev_Rj (w0 w1 : α) (EM : GPoly α × List (Row α)) (e : List ℤ) (a b : GPoly α)
    (Gs : List (Row α)) (ys : List (List (List α))) (π : ℕ → K) (hπ : ∀ q, (π q)′ = 0)
    (y : ℕ → K[X]) (c : ℕ → K) (hc : ∀ m < Gs.length, π m = c m)
    (hy : ∀ k < n, Lop (M.sem w0) (M.sem w1) (tp a) (tp b) (tp EM.1)
      (fun i k ↦ tp (mat EM.2 i k)) n y k =
        ∑ m ∈ Finset.range Gs.length, tp EM.1 * tp (Ech.ent k (Gs.getD m [])) * C (c m))
    (hE : tp EM.1 ≠ 0)
    (hM : ∀ i < n, ∀ k < n, DegLe (tp (mat EM.2 i k))
      ((tp EM.1).natDegree + e.getD k 0 - e.getD i 0))
    (j : ℤ) (hj : ∀ i < n, DegLe (y i - polyOf M (ys.getD i []) π) (j + e.getD i 0))
    (S k : ℕ) (hk : k < n) :
    -VerifiedRisch.ev M (coefInf O (invSer O EM.1 S) ((GPoly.trim O EM.1).length - 1)
        ((resid O n w0 w1 EM a b Gs ys).getD k []) (-e.getD k 0)
        (j + (max a.length b.length - 1 : ℕ))) π =
      M.sem (a.getD (max a.length b.length - 1) O.zero) *
        ((cz (y k - polyOf M (ys.getD k []) π) (j + e.getD k 0))′ +
          ((j : K) * M.sem w1) * cz (y k - polyOf M (ys.getD k []) π) (j + e.getD k 0) +
          ∑ i ∈ Finset.range n, dTop (M.sem w1) (tp EM.1) (fun i k ↦ tp (mat EM.2 i k)) e i k *
            cz (y i - polyOf M (ys.getD i []) π) (j + e.getD i 0)) +
      M.sem (b.getD (max a.length b.length - 1) O.zero) *
        cz (y k - polyOf M (ys.getD k []) π) (j + e.getD k 0) := by
  set δ := max a.length b.length - 1
  set z : ℕ → K[X] := fun i ↦ y i - polyOf M (ys.getD i []) π
  set dE := (tp EM.1).natDegree
  have hA : DegLe (tp a) δ := degLe_tp M a δ (by omega)
  have hB : DegLe (tp b) δ := degLe_tp M b δ (by omega)
  have hEd : DegLe (tp EM.1) dE := fun l hl ↦ coeff_eq_zero_of_natDegree_lt (by omega)
  obtain ⟨h1, h2⟩ := top_coord (M.sem w0) (M.sem w1) (tp a) (tp b) (tp EM.1)
    (fun i ↦ tp (mat EM.2 i k)) z (fun i ↦ e.getD i 0) n k δ dE j hA hB hEd
    (fun i hi ↦ hj i hi) (fun i hi ↦ hM i hi k hk) hk
  rw [natDegree_eq_trim M EM.1 hE, ev_coefInf_top M EM.1 S _ _ _ π (by
      rw [polyOf_resid_true M n w0 w1 EM a b Gs ys π hπ y c hc hy k hk]
      exact (h1.mono (by omega)).neg),
    polyOf_resid_true M n w0 w1 EM a b Gs ys π hπ y c hc hy k hk]
  have h2' : cz (Lop (M.sem w0) (M.sem w1) (tp a) (tp b) (tp EM.1) (fun i k ↦ tp (mat EM.2 i k))
      n z k) (δ + dE + j + e.getD k 0) = _ := h2
  have hlc : (tp EM.1).leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 hE
  have hcE : cz (tp EM.1) dE = (tp EM.1).leadingCoeff := by
    rw [cz, ite_eq_left (by omega), Int.toNat_natCast]; rfl
  rw [show j + (δ : ℤ) - -e.getD k 0 + dE = δ + dE + j + e.getD k 0 by ring, cz_neg', h2', hcE,
    cz_tp M a δ, cz_tp M b δ]
  have hsum : ∑ i ∈ Finset.range n, dTop (M.sem w1) (tp EM.1) (fun i k ↦ tp (mat EM.2 i k)) e i k *
      cz (z i) (j + e.getD i 0) = (∑ i ∈ Finset.range n, cz (tp (mat EM.2 i k))
        (dE + e.getD k 0 - e.getD i 0) * cz (z i) (j + e.getD i 0)) * (tp EM.1).leadingCoeff⁻¹ +
      (e.getD k 0 : K) * M.sem w1 * cz (z k) (j + e.getD k 0) := by
    simp only [dTop, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_range, hk, ite_true, Finset.sum_mul]
    congr 1
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  change _ = _ * (_ + _ * cz (z k) _ + ∑ i ∈ Finset.range n, _ * cz (z i) _) + _ * cz (z k) _
  rw [hsum]
  field_simp
  ring

end VerifiedRisch.R2
