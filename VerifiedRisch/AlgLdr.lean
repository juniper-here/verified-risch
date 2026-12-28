import VerifiedRisch.FinExt
import VerifiedRisch.LdrBasic
import VerifiedRisch.R2Decide
import VerifiedRisch.AlgRat
import VerifiedRisch.AlgConst
import VerifiedRisch.LdrRows

/-!
# The logarithmic derivative test over `K[y]/(F)` (piece 6)

Unknowns `x = (n, m₁, …, m_r, c₁, …, c_s)` over `ℚ`; the element `E x = n f − Σ mᵢ uᵢ′/uᵢ − Σ cⱼ wⱼ` of `L = K[y]/(F)`.
`E x ∈ K` is a linear condition: the coordinates of `y, …, yⁿ⁻¹` vanish (`ldrRow`, solved by `algRatNull`). On the solutions `E x`
is the element `κ x` of `K` (`constY` of the coefficients), and `x ↦ κ x` is linear. One solution with `n = 1` and a basis of those
with `n = 0` reduce the test over `L` to `K`'s `logDerivRel`.
-/

open Polynomial Differential

namespace VerifiedRisch

variable {α : Type*}

section Defs

variable (O : COps α) (Fc : GPoly α)

/-- The coefficient codes of `E`: `f`, `−uᵢ′/uᵢ`, `−wⱼ`. -/
def ldrCoef (us : List (GPoly α)) (f : GPoly α) (ws : List (GPoly α)) : List (GPoly α) :=
  f :: (us.map fun u ↦ (O.algExt Fc).neg ((O.algExt Fc).mul ((O.algExt Fc).deriv u)
    ((O.algExt Fc).inv u))) ++ ws.map (O.algExt Fc).neg

/-- The row of the condition `E x ∈ K`: the coefficients without their `y⁰` coordinate. -/
def ldrRow (cs : List (GPoly α)) : List (GPoly α) :=
  cs.map fun a ↦ (O.algExt Fc).add a ((O.algExt Fc).neg [constY O Fc a])

/-- The code of `κ x = Σⱼ xⱼ · (y⁰ coordinate of csⱼ)`. -/
def ldrK (cs : List (GPoly α)) (x : List ℚ) : α :=
  (List.range cs.length).foldr (fun j acc ↦
    O.add (O.mul (ratCode O (x.getD j 0)) (constY O Fc (cs.getD j []))) acc) O.zero

end Defs

section Sem

variable {O : COps α} {K : Type*} [Field K] [Differential K] [CharZero K]
  (M : CField α K O) (Fc : GPoly α) [Fact (Irreducible (GPoly.toPoly M Fc))]
  [Fact (GPoly.toPoly M Fc).Monic]

local notation "tp" => GPoly.toPoly M

/-- `κ x`. -/
noncomputable def kappa (cs : List (GPoly α)) (x : ℕ → ℚ) : K :=
  ∑ j ∈ Finset.range cs.length, M.sem (constY O Fc (cs.getD j [])) * (x j : K)

/-- `E x`. -/
noncomputable def evalE (cs : List (GPoly α)) (x : ℕ → ℚ) : AL M Fc :=
  ∑ j ∈ Finset.range cs.length, (algM M Fc).sem (cs.getD j []) * algebraMap K (AL M Fc) (x j : K)

/-- If `E x` is the element `k` of `K`, then `k = κ x`. -/
lemma kappa_eq (cs : List (GPoly α)) (x : ℕ → ℚ) (k : K) (h : evalE M Fc cs x = algebraMap K (AL M Fc) k) :
    kappa M Fc cs x = k := by
  have key := (algRow_iff M Fc ([O.one] :: cs) (cs.length + 1) (fun j ↦ if j = 0 then -k else (x (j - 1) : K))).1 (by
    rw [Finset.sum_range_succ']
    simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.add_one_ne_zero, ite_false, add_tsub_cancel_right,
      ite_true, map_neg, sem_singleton, M.sem_one, map_one, one_mul]
    rw [add_comm]
    have : ∑ j ∈ Finset.range cs.length, (algM M Fc).sem (cs.getD j []) * algebraMap K (AL M Fc) (x j : K) =
        algebraMap K (AL M Fc) k := h
    rw [this]; ring)
  have h0 := congrArg (fun p ↦ p.coeff 0) key
  simp only [finsetSum_coeff, coeff_mul_C, coeff_zero] at h0
  rw [Finset.sum_range_succ'] at h0
  simp only [List.map_cons, List.getD_cons_zero, List.getD_cons_succ, ite_true, Nat.add_one_ne_zero, ite_false,
    add_tsub_cancel_right, GPoly.coeff_toPoly, getD_map_sem] at h0
  have h1 : M.sem ((GPoly.algRed O Fc [O.one]).getD 0 O.zero) = 1 :=
    sem_constY M Fc [O.one] 1 (by rw [sem_singleton, M.sem_one, map_one])
  have h2 : ∀ j ∈ Finset.range cs.length, M.sem (((cs.map (GPoly.algRed O Fc)).getD j []).getD 0 O.zero) *
      (x j : K) = M.sem (constY O Fc (cs.getD j [])) * (x j : K) := fun j hj ↦ by
    rw [getD_map_lt cs _ [] [] (Finset.mem_range.1 hj)]; rfl
  rw [Finset.sum_congr rfl h2, h1] at h0
  rw [kappa]
  linear_combination h0

lemma sem_ldrRow_getD (cs : List (GPoly α)) (j : ℕ) (hj : j < cs.length) :
    ((ldrRow O Fc cs).map (algM M Fc).sem).getD j 0 = (algM M Fc).sem (cs.getD j []) -
      algebraMap K (AL M Fc) (M.sem (constY O Fc (cs.getD j []))) := by
  rw [algM_getD_sem, ldrRow, getD_map_lt cs _ [] [] hj]
  rw [(algM M Fc).sem_add, (algM M Fc).sem_neg, sem_singleton, sub_eq_add_neg]

/-- The row condition is `E x − κ x = 0`. -/
lemma ratApp_ldrRow (cs : List (GPoly α)) (x : ℕ → ℚ) :
    ratApp cs.length ((ldrRow O Fc cs).map (algM M Fc).sem) x =
      evalE M Fc cs x - algebraMap K (AL M Fc) (kappa M Fc cs x) := by
  rw [evalE, kappa, map_sum, ← Finset.sum_sub_distrib, ratApp]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [sem_ldrRow_getD M Fc cs j (Finset.mem_range.1 hj), map_mul, map_ratCast]
  ring

/-- **`ldrRow` expresses `E x ∈ K`.** -/
lemma ratApp_ldrRow_iff (cs : List (GPoly α)) (x : ℕ → ℚ) :
    ratApp cs.length ((ldrRow O Fc cs).map (algM M Fc).sem) x = 0 ↔
      ∃ k, evalE M Fc cs x = algebraMap K (AL M Fc) k := by
  rw [ratApp_ldrRow, sub_eq_zero]
  exact ⟨fun h ↦ ⟨_, h⟩, fun ⟨k, hk⟩ ↦ by rw [hk, kappa_eq M Fc cs x k hk]⟩

/-- `E` and `κ` are linear (finite combinations of vectors). -/
lemma evalE_lc {ι : Type*} (cs : List (GPoly α)) (S : Finset ι) (c : ι → ℚ) (X : ι → ℕ → ℚ) :
    evalE M Fc cs (fun j ↦ ∑ l ∈ S, c l * X l j) =
      ∑ l ∈ S, algebraMap K (AL M Fc) (c l : K) * evalE M Fc cs (X l) := by
  unfold evalE
  simp only [Rat.cast_sum, Rat.cast_mul, map_sum, map_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

lemma kappa_lc {ι : Type*} (cs : List (GPoly α)) (S : Finset ι) (c : ι → ℚ) (X : ι → ℕ → ℚ) :
    kappa M Fc cs (fun j ↦ ∑ l ∈ S, c l * X l j) = ∑ l ∈ S, (c l : K) * kappa M Fc cs (X l) := by
  unfold kappa
  simp only [Rat.cast_sum, Rat.cast_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Only the entries below the length matter. -/
lemma evalE_congr (cs : List (GPoly α)) (x y : ℕ → ℚ) (h : ∀ j < cs.length, x j = y j) :
    evalE M Fc cs x = evalE M Fc cs y :=
  Finset.sum_congr rfl fun j hj ↦ by rw [h j (Finset.mem_range.1 hj)]

lemma kappa_congr (cs : List (GPoly α)) (x y : ℕ → ℚ) (h : ∀ j < cs.length, x j = y j) :
    kappa M Fc cs x = kappa M Fc cs y :=
  Finset.sum_congr rfl fun j hj ↦ by rw [h j (Finset.mem_range.1 hj)]

lemma sem_foldr_add (t : ℕ → α) (n : ℕ) (z : α) :
    M.sem ((List.range n).foldr (fun j acc ↦ O.add (t j) acc) z) = ∑ j ∈ Finset.range n, M.sem (t j) + M.sem z := by
  induction n generalizing z with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.foldr_append, List.foldr_cons, List.foldr_nil, ih, M.sem_add,
      Finset.sum_range_succ]
    ring

/-- The code `ldrK` has the value `κ x`. -/
lemma sem_ldrK (cs : List (GPoly α)) (x : List ℚ) :
    M.sem (ldrK O Fc cs x) = kappa M Fc cs (fun j ↦ x.getD j 0) := by
  rw [ldrK, sem_foldr_add M (fun j ↦ O.mul (ratCode O (x.getD j 0)) (constY O Fc (cs.getD j []))), M.sem_zero,
    add_zero, kappa]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [M.sem_mul, sem_ratCode]
  ring

/-- The entries of the coefficient list. -/
lemma getD_ldrCoef_zero (us : List (GPoly α)) (f : GPoly α) (ws : List (GPoly α)) :
    (ldrCoef O Fc us f ws).getD 0 [] = f := by
  simp [ldrCoef]

lemma getD_ldrCoef_us (us : List (GPoly α)) (f : GPoly α) (ws : List (GPoly α)) (i : ℕ) (hi : i < us.length) :
    (ldrCoef O Fc us f ws).getD (1 + i) [] = (O.algExt Fc).neg ((O.algExt Fc).mul ((O.algExt Fc).deriv (us.getD i []))
      ((O.algExt Fc).inv (us.getD i []))) := by
  rw [ldrCoef, add_comm, List.getD_append _ _ _ _ (by simpa using Nat.succ_lt_succ hi),
    List.getD_cons_succ, getD_map_lt us _ [] [] hi]

lemma getD_ldrCoef_ws (us : List (GPoly α)) (f : GPoly α) (ws : List (GPoly α)) (j : ℕ) (hj : j < ws.length) :
    (ldrCoef O Fc us f ws).getD (1 + us.length + j) [] = (O.algExt Fc).neg (ws.getD j []) := by
  rw [ldrCoef, List.getD_append_right _ _ _ _ (by simp; omega)]
  have : 1 + us.length + j - (f :: us.map fun u ↦ (O.algExt Fc).neg ((O.algExt Fc).mul ((O.algExt Fc).deriv u)
    ((O.algExt Fc).inv u))).length = j := by simp; omega
  rw [this, getD_map_lt ws _ [] [] hj]

lemma length_ldrCoef (us : List (GPoly α)) (f : GPoly α) (ws : List (GPoly α)) :
    (ldrCoef O Fc us f ws).length = 1 + us.length + ws.length := by
  simp [ldrCoef]; omega

/-- **`E x`**, `n f − Σ mᵢ uᵢ′/uᵢ − Σ cⱼ wⱼ`. -/
lemma evalE_ldrCoef (us : List (GPoly α)) (f : GPoly α) (ws : List (GPoly α)) (x : ℕ → ℚ) :
    evalE M Fc (ldrCoef O Fc us f ws) x =
      algebraMap K (AL M Fc) (x 0 : K) * (algM M Fc).sem f -
        ∑ i ∈ Finset.range us.length, algebraMap K (AL M Fc) (x (1 + i) : K) *
          Differential.logDeriv ((algM M Fc).sem (us.getD i [])) -
        ∑ j ∈ Finset.range ws.length, algebraMap K (AL M Fc) (x (1 + us.length + j) : K) *
          (algM M Fc).sem (ws.getD j []) := by
  unfold evalE
  rw [length_ldrCoef, add_assoc, Finset.sum_range_add, Finset.sum_range_add, Finset.sum_range_one,
    getD_ldrCoef_zero]
  have h1 : ∀ i ∈ Finset.range us.length, (algM M Fc).sem ((ldrCoef O Fc us f ws).getD (1 + i) []) *
      algebraMap K (AL M Fc) (x (1 + i) : K) = -(algebraMap K (AL M Fc) (x (1 + i) : K) *
        Differential.logDeriv ((algM M Fc).sem (us.getD i []))) := fun i hi ↦ by
    rw [getD_ldrCoef_us Fc us f ws i (Finset.mem_range.1 hi), (algM M Fc).sem_neg, (algM M Fc).sem_mul,
      (algM M Fc).sem_deriv, (algM M Fc).sem_inv, Differential.logDeriv, div_eq_mul_inv]
    ring
  have h2 : ∀ j ∈ Finset.range ws.length, (algM M Fc).sem ((ldrCoef O Fc us f ws).getD (1 + (us.length + j)) []) *
      algebraMap K (AL M Fc) (x (1 + (us.length + j)) : K) = -(algebraMap K (AL M Fc) (x (1 + us.length + j) : K) *
        (algM M Fc).sem (ws.getD j [])) := fun j hj ↦ by
    rw [← add_assoc, getD_ldrCoef_ws Fc us f ws j (Finset.mem_range.1 hj), (algM M Fc).sem_neg]
    ring
  rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2, Finset.sum_neg_distrib, Finset.sum_neg_distrib]
  ring

end Sem

section Trace

variable {K L : Type*} [Field K] [Differential K] [CharZero K] [Field L] [Differential L] [Algebra K L]
  [DifferentialAlgebra K L] [FiniteDimensional K L]

/-- **The trace takes `IsEC` from `L` down to `K`**: an element of `K` that is `G′ + Σ cⱼ vⱼ′/vⱼ` over `L` (with constants
of `L` in `K`) is of the same form over `K`, through `Tr` and `N` (`trace_deriv`, `trace_logDeriv`). -/
lemma isEC_of_algebraMap (hconst : ∀ a : L, a′ = 0 → a ∈ Set.range (algebraMap K L)) (W : K)
    (h : IsEC L (algebraMap K L W)) : IsEC K W := by
  obtain ⟨G, l, hl, heq⟩ := h
  have hn : ((Module.finrank K L : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.2 Module.finrank_pos.ne'
  have hcst : ∀ x ∈ l, ∃ γ : K, algebraMap K L γ = x.1 ∧ γ′ = 0 := fun x hx ↦ by
    obtain ⟨γ, hγ⟩ := hconst _ (hl x hx).1
    refine ⟨γ, hγ, (algebraMap K L).injective ?_⟩
    rw [← DifferentialAlgebra.deriv_algebraMap, hγ, (hl x hx).1, map_zero]
  choose! γ hγ hγ' using hcst
  have hnorm : ∀ x ∈ l, Algebra.norm K x.2 ≠ 0 := fun x hx ↦
    (Algebra.norm_ne_zero_iff).2 (hl x hx).2
  have key := congrArg (Algebra.trace K L) heq
  rw [Algebra.trace_algebraMap, map_add, Differential.trace_deriv, map_list_sum, List.map_map] at key
  have hterm : ∀ x ∈ l, (Algebra.trace K L ∘ fun x : L × L ↦ x.1 * Differential.logDeriv x.2) x =
      γ x * Differential.logDeriv (Algebra.norm K x.2) := fun x hx ↦ by
    simp only [Function.comp_apply]
    rw [← hγ x hx, ← Algebra.smul_def, map_smul, smul_eq_mul, Differential.logDeriv,
      Differential.trace_logDeriv x.2 (hl x hx).2, Differential.logDeriv]
  rw [List.map_congr_left hterm, nsmul_eq_mul] at key
  set c : K := ((Module.finrank K L : ℕ) : K)⁻¹ with hc
  have hc' : c′ = 0 := by rw [hc, Derivation.leibniz_inv, Derivation.map_natCast, smul_zero]
  have hcn : c * ((Module.finrank K L : ℕ) : K) = 1 := inv_mul_cancel₀ hn
  refine ⟨Algebra.trace K L G * c, l.map fun x ↦ (γ x * c, Algebra.norm K x.2), ?_, ?_⟩
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
    exact ⟨deriv_mul_eq_zero (hγ' x hx) hc', hnorm x hx⟩
  · rw [Derivation.leibniz, hc', smul_zero, zero_add, smul_eq_mul, List.map_map]
    have hsum : (List.map ((fun x : K × K ↦ x.1 * Differential.logDeriv x.2) ∘ fun x ↦ (γ x * c, Algebra.norm K x.2)) l).sum
        = c * (List.map (fun x ↦ γ x * Differential.logDeriv (Algebra.norm K x.2)) l).sum := by
      rw [← List.sum_map_mul_left]
      refine congrArg List.sum (List.map_congr_left fun x hx ↦ ?_)
      simp only [Function.comp_apply]
      ring
    rw [hsum]
    linear_combination c * key - W * hcn

end Trace

section Pow

variable {β : Type*} {O : COps β} {K : Type*} [Field K] [Differential K] [CharZero K] (M : CField β K O)

/-- `a ^ n`. -/
def npowCode (O : COps β) (a : β) : ℕ → β
  | 0 => O.one
  | n + 1 => O.mul a (npowCode O a n)

/-- `a ^ z`. -/
def zpowCode (O : COps β) (a : β) (z : ℤ) : β :=
  if 0 ≤ z then npowCode O a z.toNat else npowCode O (O.inv a) (-z).toNat

lemma sem_npowCode (a : β) (n : ℕ) : M.sem (npowCode O a n) = M.sem a ^ n := by
  induction n with
  | zero => simp [npowCode, M.sem_one]
  | succ n ih => rw [npowCode, M.sem_mul, ih, pow_succ']

lemma sem_zpowCode (a : β) (z : ℤ) : M.sem (zpowCode O a z) = M.sem a ^ z := by
  unfold zpowCode
  split_ifs with h
  · rw [sem_npowCode, ← zpow_natCast, Int.toNat_of_nonneg h]
  · rw [sem_npowCode, M.sem_inv, ← zpow_natCast, Int.toNat_of_nonneg (by omega), inv_zpow', neg_neg]

lemma sem_foldr_mul (t : ℕ → β) (n : ℕ) (z : β) :
    M.sem ((List.range n).foldr (fun j acc ↦ O.mul (t j) acc) z) = (∏ j ∈ Finset.range n, M.sem (t j)) * M.sem z := by
  induction n generalizing z with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.foldr_append, List.foldr_cons, List.foldr_nil, ih, M.sem_mul,
      Finset.prod_range_succ]
    ring

end Pow

section Alg

variable (P : RischOps α) (Fc : GPoly α)

/-- The element `v^D · Π uᵢ^(D mᵢ)` of `L`, with `v ∈ K`; the exponents `D mᵢ` are integers. -/
def ldrV (us : List (GPoly α)) (v : α) (D : ℕ) (m : ℕ → ℚ) : GPoly α :=
  (P.O.algExt Fc).mul (npowCode (P.O.algExt Fc) [v] D)
    ((List.range us.length).foldr (fun i acc ↦
      (P.O.algExt Fc).mul (zpowCode (P.O.algExt Fc) (us.getD i []) ((D : ℚ) * m i).num) acc) (P.O.algExt Fc).one)

/-- The solution with `n = 1`: `v1 / v1₀`, on the first `N` entries. -/
def ldrX1 (N : ℕ) (v1 : List ℚ) : List ℚ := (List.range N).map fun j ↦ v1.getD j 0 / v1.getD 0 0

/-- The solutions with `n = 0`: `w − w₀ · x1`, for the basis vectors `w`. -/
def ldrXs (N : ℕ) (x1 : List ℚ) (vs : List (List ℚ)) : List (List ℚ) :=
  vs.map fun w ↦ (List.range N).map fun j ↦ w.getD j 0 - w.getD 0 0 * x1.getD j 0

/-- The solution `y = n′ x1 − Σ c′ₗ xsₗ`. -/
def ldrY (n' : ℤ) (x1 : List ℚ) (xs : List (List ℚ)) (cs' : List ℚ) (j : ℕ) : ℚ :=
  (n' : ℚ) * x1.getD j 0 - ∑ l ∈ Finset.range xs.length, cs'.getD l 0 * (xs.getD l []).getD j 0

/-- The common denominator of the exponents. -/
def ldrD (r : ℕ) (y : ℕ → ℚ) : ℕ := ∏ i ∈ Finset.range r, (y (1 + i)).den

/-- **The logarithmic derivative test over `K[y]/(F)`.** Unknowns `(n, m, c)` over `ℚ` with `E = n f − Σ mᵢ uᵢ′/uᵢ − Σ cⱼ wⱼ ∈ K`
(`ldrRow`, `algRatNull`); `x1` is a solution with `n = 1`, and `xs` are the solutions with `n = 0` that complete it to the basis. `E` and `κ`
send them to `f̃` and `Wₖ` of `K`, and `K`'s `logDerivRel f̃ [Wₖ]` gives `n′ f̃ = v′/v + Σ c′ₖ Wₖ`. Then `y = n′ x1 − Σ c′ₖ xsₖ` has
`E y = v′/v` and `n′ f = (v′/v) + Σ yᵢ uᵢ′/uᵢ + Σ yⱼ wⱼ`; multiplying by `D`, the common denominator of the `yᵢ`, gives integer exponents. -/
def algLdr (us : List (GPoly α)) (f : GPoly α) (ws : List (GPoly α)) : Option (ℤ × List ℚ × GPoly α) :=
  match (algRatNull P Fc (ldrCoef P.O Fc us f ws).length [ldrRow P.O Fc (ldrCoef P.O Fc us f ws)]).find?
      (fun v ↦ decide (v.getD 0 0 ≠ 0)) with
  | none => none
  | some v1 =>
    match P.logDerivRel
        (ldrK P.O Fc (ldrCoef P.O Fc us f ws) (ldrX1 (ldrCoef P.O Fc us f ws).length v1))
        ((ldrXs (ldrCoef P.O Fc us f ws).length (ldrX1 (ldrCoef P.O Fc us f ws).length v1)
          (algRatNull P Fc (ldrCoef P.O Fc us f ws).length [ldrRow P.O Fc (ldrCoef P.O Fc us f ws)])).map
          (ldrK P.O Fc (ldrCoef P.O Fc us f ws))) with
    | none => none
    | some (n', cs', v') =>
      let y := ldrY n' (ldrX1 (ldrCoef P.O Fc us f ws).length v1)
        (ldrXs (ldrCoef P.O Fc us f ws).length (ldrX1 (ldrCoef P.O Fc us f ws).length v1)
          (algRatNull P Fc (ldrCoef P.O Fc us f ws).length [ldrRow P.O Fc (ldrCoef P.O Fc us f ws)])) cs'
      let D := ldrD us.length y
      some ((D : ℤ) * n', (List.range ws.length).map (fun j ↦ (D : ℚ) * y (1 + us.length + j)),
        ldrV P Fc us v' D fun i ↦ y (1 + i))

end Alg

section ListLemmas

lemma getD_ldrX1 {N j : ℕ} (hj : j < N) (v1 : List ℚ) :
    (ldrX1 N v1).getD j 0 = v1.getD j 0 / v1.getD 0 0 :=
  getD_range_map' N j _ 0 hj

lemma getD_ldrXs {N j : ℕ} (hj : j < N) (x1 : List ℚ) (vs : List (List ℚ)) {k : ℕ} (hk : k < vs.length) :
    ((ldrXs N x1 vs).getD k []).getD j 0 = (vs.getD k []).getD j 0 - (vs.getD k []).getD 0 0 * x1.getD j 0 := by
  rw [ldrXs, getD_map_lt vs _ [] [] hk]
  exact getD_range_map' N j _ 0 hj

lemma length_ldrXs (N : ℕ) (x1 : List ℚ) (vs : List (List ℚ)) : (ldrXs N x1 vs).length = vs.length := by
  simp [ldrXs]

/-- `Σ cⱼ wⱼ` as a sum over the indices. -/
lemma combo_cast_sum {F : Type*} [Field F] [CharZero F] (c : List ℚ) (ws' : List F) (hl : c.length = ws'.length) :
    combo (c.map fun q : ℚ ↦ (q : F)) ws' = ∑ j ∈ Finset.range ws'.length, (c.getD j 0 : F) * ws'.getD j 0 := by
  rw [combo_eq_dotN _ _ ws'.length le_rfl, dotN]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [getD_map_lt c _ (0 : ℚ) (0 : F) (by rw [hl]; exact Finset.mem_range.1 hj)]

lemma combo_map1 {β F : Type*} [Field F] [CharZero F] (L : List β) (g : β → F) (d : β) (c : List ℚ)
    (hl : c.length = L.length) :
    combo (c.map fun q : ℚ ↦ (q : F)) (L.map g) = ∑ j ∈ Finset.range L.length, (c.getD j 0 : F) * g (L.getD j d) := by
  rw [combo_cast_sum c _ (by simp [hl])]
  simp only [List.length_map]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [getD_map_lt L g d 0 (Finset.mem_range.1 hj)]

lemma combo_map2 {β γ F : Type*} [Field F] [CharZero F] (L : List β) (g : β → γ) (h : γ → F) (d : β) (c : List ℚ)
    (hl : c.length = L.length) :
    combo (c.map fun q : ℚ ↦ (q : F)) ((L.map g).map h) =
      ∑ j ∈ Finset.range L.length, (c.getD j 0 : F) * h (g (L.getD j d)) := by
  rw [List.map_map]
  exact combo_map1 L (h ∘ g) d c hl

/-- If `q` has denominator dividing `D`, then `D q` is an integer. -/
lemma num_cast_of_den_dvd (D : ℕ) (q : ℚ) (h : q.den ∣ D) : (((D : ℚ) * q).num : ℚ) = D * q := by
  obtain ⟨k, hk⟩ := h
  have : (D : ℚ) * q = ((k * q.num : ℤ) : ℚ) := by
    rw [hk]; push_cast
    have := Rat.mul_den_eq_num q
    calc ((q.den : ℚ) * k) * q = k * (q * q.den) := by ring
      _ = k * q.num := by rw [this]
  rw [this, Rat.num_intCast]

end ListLemmas

section Sem2

variable {O : COps α} {K : Type*} [Field K] [Differential K] [CharZero K]
  (M : CField α K O) (Fc : GPoly α) [Fact (Irreducible (GPoly.toPoly M Fc))]
  [Fact (GPoly.toPoly M Fc).Monic]

/-- `E (x − q y) = E x − q E y`. -/
lemma evalE_sub_smul (cs : List (GPoly α)) (x y : ℕ → ℚ) (q : ℚ) :
    evalE M Fc cs (fun j ↦ x j - q * y j) = evalE M Fc cs x - algebraMap K (AL M Fc) (q : K) * evalE M Fc cs y := by
  unfold evalE
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Rat.cast_sub, Rat.cast_mul, map_sub, map_mul]
  ring

lemma kappa_sub_smul (cs : List (GPoly α)) (x y : ℕ → ℚ) (q : ℚ) :
    kappa M Fc cs (fun j ↦ x j - q * y j) = kappa M Fc cs x - (q : K) * kappa M Fc cs y := by
  unfold kappa
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Rat.cast_sub, Rat.cast_mul]
  ring

lemma evalE_smul (cs : List (GPoly α)) (x : ℕ → ℚ) (q : ℚ) :
    evalE M Fc cs (fun j ↦ q * x j) = algebraMap K (AL M Fc) (q : K) * evalE M Fc cs x := by
  have := evalE_sub_smul M Fc cs (fun _ ↦ 0) x (-q)
  simp only [neg_mul, zero_sub, Rat.cast_neg, map_neg] at this
  have h0 : evalE M Fc cs (fun _ ↦ (0 : ℚ)) = 0 := by simp [evalE]
  rw [h0, zero_sub] at this
  simpa using this

lemma kappa_smul (cs : List (GPoly α)) (x : ℕ → ℚ) (q : ℚ) :
    kappa M Fc cs (fun j ↦ q * x j) = (q : K) * kappa M Fc cs x := by
  unfold kappa
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Rat.cast_mul]
  ring

lemma kappa_add (cs : List (GPoly α)) (x y : ℕ → ℚ) :
    kappa M Fc cs (fun j ↦ x j + y j) = kappa M Fc cs x + kappa M Fc cs y := by
  unfold kappa
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Rat.cast_add]
  ring

lemma evalE_comb {ι : Type*} (cs : List (GPoly α)) (q : ℚ) (X : ℕ → ℚ) (S : Finset ι) (c : ι → ℚ)
    (Y : ι → ℕ → ℚ) :
    evalE M Fc cs (fun j ↦ q * X j - ∑ l ∈ S, c l * Y l j) =
      algebraMap K (AL M Fc) (q : K) * evalE M Fc cs X -
        ∑ l ∈ S, algebraMap K (AL M Fc) (c l : K) * evalE M Fc cs (Y l) := by
  have h := evalE_sub_smul M Fc cs (fun j ↦ q * X j) (fun j ↦ ∑ l ∈ S, c l * Y l j) 1
  simp only [Rat.cast_one, map_one, one_mul] at h
  rw [h, evalE_smul, evalE_lc]

lemma kappa_comb {ι : Type*} (cs : List (GPoly α)) (q : ℚ) (X : ℕ → ℚ) (S : Finset ι) (c : ι → ℚ)
    (Y : ι → ℕ → ℚ) :
    kappa M Fc cs (fun j ↦ q * X j - ∑ l ∈ S, c l * Y l j) =
      (q : K) * kappa M Fc cs X - ∑ l ∈ S, (c l : K) * kappa M Fc cs (Y l) := by
  have h := kappa_sub_smul M Fc cs (fun j ↦ q * X j) (fun j ↦ ∑ l ∈ S, c l * Y l j) 1
  simp only [Rat.cast_one, one_mul] at h
  rw [h, kappa_smul, kappa_lc]

/-- The value of the code `ldrV`. -/
lemma sem_ldrV (P : RischOps α) (hP : P.O = O) (us : List (GPoly α)) (v : α) (D : ℕ) (m : ℕ → ℚ) :
    (algM M Fc).sem (ldrV P Fc us v D m) = algebraMap K (AL M Fc) (M.sem v) ^ D *
      ∏ i ∈ Finset.range us.length, (algM M Fc).sem (us.getD i []) ^ (((D : ℚ) * m i).num) := by
  subst hP
  rw [ldrV, (algM M Fc).sem_mul, sem_npowCode, sem_singleton, sem_foldr_mul, (algM M Fc).sem_one, mul_one]
  congr 1
  exact Finset.prod_congr rfl fun i _ ↦ sem_zpowCode _ _ _

end Sem2

section Main

variable {P : RischOps α} {K : Type*} [Field K] [Differential K] [CharZero K] (R : RischField K P) (Fc : GPoly α)
  [Fact (Irreducible (GPoly.toPoly R.M Fc))] [Fact (GPoly.toPoly R.M Fc).Monic]
  (hconst : ∀ a : AL R.M Fc, a′ = 0 → a ∈ Set.range (algebraMap K (AL R.M Fc)))
  (us : List (GPoly α)) (f : GPoly α) (ws : List (GPoly α))

include hconst

/-- A solution with `n = 0` sends to an `IsEC` element of `K`. -/
lemma isEC_kappa (hws : ∀ w ∈ ws, IsEC (AL R.M Fc) ((algM R.M Fc).sem w)) (x : ℕ → ℚ) (hx0 : x 0 = 0) (k : K)
    (hk : evalE R.M Fc (ldrCoef P.O Fc us f ws) x = algebraMap K (AL R.M Fc) k) : IsEC K k := by
  have : FiniteDimensional K (AL R.M Fc) :=
    (AdjoinRoot.powerBasis (Fact.out : Irreducible (GPoly.toPoly R.M Fc)).ne_zero).finite
  refine isEC_of_algebraMap hconst k ?_
  rw [← hk, evalE_ldrCoef, hx0, Rat.cast_zero, map_zero, zero_mul, zero_sub]
  have h1 : IsEC (AL R.M Fc) (∑ i ∈ Finset.range us.length, algebraMap K (AL R.M Fc) (x (1 + i) : K) *
      Differential.logDeriv ((algM R.M Fc).sem (us.getD i []))) :=
    isEC_sum _ _ fun i _ ↦ by
      rw [map_ratCast]; exact isEC_qsmul _ (isEC_logDeriv _)
  have h2 : IsEC (AL R.M Fc) (∑ j ∈ Finset.range ws.length, algebraMap K (AL R.M Fc) (x (1 + us.length + j) : K) *
      (algM R.M Fc).sem (ws.getD j [])) :=
    isEC_sum _ _ fun j hj ↦ by
      rw [map_ratCast]
      refine isEC_qsmul _ (hws _ ?_)
      rw [List.getD_eq_getElem _ _ (Finset.mem_range.1 hj)]
      exact List.getElem_mem _
  have := isEC_qsmul (-1) (isEC_add h1 h2)
  rw [Rat.cast_neg, Rat.cast_one, neg_one_mul] at this
  convert this using 1
  ring

/-- **A relation gives a solution `x` of the linear system.** -/
lemma exists_vec (hus0 : ∀ u ∈ us, (algM R.M Fc).sem u ≠ 0) (n : ℤ) (c : List ℚ) (v : AL R.M Fc)
    (hrel : IsLogDerivRel ((algM R.M Fc).sem f) (ws.map (algM R.M Fc).sem) n c v)
    (N : ℕ) (hN : N ≠ 0) (a : K) (ha : a ≠ 0) (m : ℕ → ℤ)
    (hv : v ^ N = algebraMap K (AL R.M Fc) a *
      ∏ i ∈ Finset.range us.length, (algM R.M Fc).sem (us.getD i []) ^ m i) :
    ∃ x : ℕ → ℚ, x 0 = N * n ∧ evalE R.M Fc (ldrCoef P.O Fc us f ws) x =
      algebraMap K (AL R.M Fc) (Differential.logDeriv a) := by
  obtain ⟨hn, hcl, hv0, hrel⟩ := hrel
  have hcl' : c.length = ws.length := by simpa using hcl
  rw [combo_cast_sum c _ hcl] at hrel
  refine ⟨fun j ↦ if j = 0 then (N : ℚ) * n else if j < 1 + us.length then (m (j - 1) : ℚ)
    else (N : ℚ) * c.getD (j - 1 - us.length) 0, by simp, ?_⟩
  rw [evalE_ldrCoef]
  set uv : ℕ → AL R.M Fc := fun i ↦ (algM R.M Fc).sem (us.getD i []) with huv
  have hu0 : ∀ i ∈ Finset.range us.length, uv i ≠ 0 := fun i hi ↦ by
    refine hus0 _ ?_
    rw [List.getD_eq_getElem _ _ (Finset.mem_range.1 hi)]
    exact List.getElem_mem _
  have e1 : ∀ i ∈ Finset.range us.length, algebraMap K (AL R.M Fc) (((if 1 + i = 0 then (N : ℚ) * n
      else if 1 + i < 1 + us.length then (m (1 + i - 1) : ℚ) else (N : ℚ) * c.getD (1 + i - 1 - us.length) 0) : ℚ) : K) *
      Differential.logDeriv (uv i) = (m i : AL R.M Fc) * Differential.logDeriv (uv i) := fun i hi ↦ by
    have := Finset.mem_range.1 hi
    simp [show ¬ (1 + i = 0) by omega, show 1 + i < 1 + us.length by omega]
  have e2 : ∀ j ∈ Finset.range ws.length, algebraMap K (AL R.M Fc) (((if 1 + us.length + j = 0 then (N : ℚ) * n
      else if 1 + us.length + j < 1 + us.length then (m (1 + us.length + j - 1) : ℚ)
        else (N : ℚ) * c.getD (1 + us.length + j - 1 - us.length) 0) : ℚ) : K) * (algM R.M Fc).sem (ws.getD j []) =
      (N : AL R.M Fc) * ((c.getD j 0 : ℚ) : AL R.M Fc) * (algM R.M Fc).sem (ws.getD j []) := fun j hj ↦ by
    simp [show ¬ (1 + us.length + j = 0) by omega, show ¬ (1 + us.length + j < 1 + us.length) by omega,
      show 1 + us.length + j - 1 - us.length = j by omega]
  rw [Finset.sum_congr rfl e1, Finset.sum_congr rfl e2]
  simp only [ite_true]
  have hrel' : (n : AL R.M Fc) * (algM R.M Fc).sem f = Differential.logDeriv v +
      ∑ j ∈ Finset.range ws.length, ((c.getD j 0 : ℚ) : AL R.M Fc) * (algM R.M Fc).sem (ws.getD j []) := by
    have h' := hrel
    rw [List.length_map] at h'
    rw [h']
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [algM_getD_sem]
  have hprod : ∏ i ∈ Finset.range us.length, uv i ^ m i ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun i hi ↦ zpow_ne_zero _ (hu0 i hi)
  have hlogv : (N : AL R.M Fc) * Differential.logDeriv v = algebraMap K (AL R.M Fc) (Differential.logDeriv a) +
      ∑ i ∈ Finset.range us.length, (m i : AL R.M Fc) * Differential.logDeriv (uv i) := by
    have h1 := congrArg Differential.logDeriv hv
    rw [Differential.logDeriv_pow, Differential.logDeriv_mul _ _ ((_root_.map_ne_zero _).2 ha) hprod,
      logDeriv_algebraMap, Differential.logDeriv_prod _ _ _ fun i hi ↦ zpow_ne_zero _ (hu0 i hi)] at h1
    rw [h1]
    congr 1
    exact Finset.sum_congr rfl fun i _ ↦ logDeriv_zpowZ (uv i) (m i)
  have hsum2 : ∑ j ∈ Finset.range ws.length, (N : AL R.M Fc) * ((c.getD j 0 : ℚ) : AL R.M Fc) * (algM R.M Fc).sem (ws.getD j []) =
      (N : AL R.M Fc) * ∑ j ∈ Finset.range ws.length, ((c.getD j 0 : ℚ) : AL R.M Fc) * (algM R.M Fc).sem (ws.getD j []) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hsum2, map_ratCast]
  push_cast
  have hc := logDeriv_algebraMap (K := AL R.M Fc) a
  linear_combination (N : AL R.M Fc) * hrel' + hlogv - hc

omit hconst in
/-- The solutions of the system are the vectors with `E x ∈ K`; `algRatNull` gives a basis. -/
lemma vs_spec (cs : List (GPoly α)) :
    (∀ v ∈ algRatNull P Fc cs.length [ldrRow P.O Fc cs],
      ∃ k, evalE R.M Fc cs (fun j ↦ v.getD j 0) = algebraMap K (AL R.M Fc) k) ∧
    ∀ x : ℕ → ℚ, (∃ k, evalE R.M Fc cs x = algebraMap K (AL R.M Fc) k) →
      ∃ z : ℕ → ℚ, ∀ j < cs.length, x j = ∑ l ∈ Finset.range (algRatNull P Fc cs.length [ldrRow P.O Fc cs]).length,
        z l * ((algRatNull P Fc cs.length [ldrRow P.O Fc cs]).getD l []).getD j 0 := by
  obtain ⟨h1, h2⟩ := algRatNull_spec R Fc cs.length [ldrRow P.O Fc cs]
  refine ⟨fun v hv ↦ ?_, fun x hx ↦ ?_⟩
  · exact (ratApp_ldrRow_iff R.M Fc cs _).1 (h1 v hv _ (by simp))
  · refine h2 x fun ρ hρ ↦ ?_
    obtain rfl : ρ = (ldrRow P.O Fc cs).map (algM R.M Fc).sem := by simpa using hρ
    exact (ratApp_ldrRow_iff R.M Fc cs x).2 hx

omit hconst in
/-- Combinations of solutions are solutions. -/
lemma sol_lc {ι : Type*} (cs : List (GPoly α)) (S : Finset ι) (c : ι → ℚ) (X : ι → ℕ → ℚ)
    (h : ∀ l ∈ S, ∃ k, evalE R.M Fc cs (X l) = algebraMap K (AL R.M Fc) k) :
    ∃ k, evalE R.M Fc cs (fun j ↦ ∑ l ∈ S, c l * X l j) = algebraMap K (AL R.M Fc) k := by
  choose! k hk using h
  refine ⟨∑ l ∈ S, (c l : K) * k l, ?_⟩
  rw [evalE_lc, map_sum]
  exact Finset.sum_congr rfl fun l hl ↦ by rw [hk l hl, map_mul]

omit hconst in
/-- The normalised first solution. -/
lemma sol_x1 (cs : List (GPoly α)) (vs : List (List ℚ))
    (hs : ∀ v ∈ vs, ∃ k, evalE R.M Fc cs (fun j ↦ v.getD j 0) = algebraMap K (AL R.M Fc) k)
    (v1 : List ℚ) (hv1 : v1 ∈ vs) :
    ∃ k, evalE R.M Fc cs (fun j ↦ (ldrX1 cs.length v1).getD j 0) = algebraMap K (AL R.M Fc) k := by
  obtain ⟨k, hk⟩ := hs v1 hv1
  refine ⟨((v1.getD 0 0)⁻¹ : ℚ) * k, ?_⟩
  rw [evalE_congr R.M Fc cs _ (fun j ↦ (v1.getD 0 0)⁻¹ * v1.getD j 0)
    (fun j hj ↦ by rw [getD_ldrX1 hj, div_eq_inv_mul]), evalE_smul, hk, map_mul]

omit hconst in
/-- The `n = 0` solutions. -/
lemma sol_xs (cs : List (GPoly α)) (vs : List (List ℚ))
    (hs : ∀ v ∈ vs, ∃ k, evalE R.M Fc cs (fun j ↦ v.getD j 0) = algebraMap K (AL R.M Fc) k)
    (x1 : List ℚ)
    (h1 : ∃ k, evalE R.M Fc cs (fun j ↦ x1.getD j 0) = algebraMap K (AL R.M Fc) k)
    {l : ℕ} (hl : l < vs.length) :
    ∃ k, evalE R.M Fc cs (fun j ↦ ((ldrXs cs.length x1 vs).getD l []).getD j 0) =
      algebraMap K (AL R.M Fc) k := by
  obtain ⟨k, hk⟩ := hs _ (getD_mem_of_lt vs [] hl)
  obtain ⟨k1, hk1⟩ := h1
  refine ⟨k - ((vs.getD l []).getD 0 0 : ℚ) * k1, ?_⟩
  rw [evalE_congr R.M Fc cs _ (fun j ↦ (vs.getD l []).getD j 0 - (vs.getD l []).getD 0 0 * x1.getD j 0)
    (fun j hj ↦ getD_ldrXs hj x1 vs hl), evalE_sub_smul, hk, hk1, map_sub, map_mul]

omit hconst in
/-- A solution is `x₀ · x1` plus a combination of the `n = 0` solutions. -/
lemma decomp (N : ℕ) (hN : 0 < N) (vs : List (List ℚ)) (v1 : List ℚ) (x : ℕ → ℚ) (z : ℕ → ℚ)
    (hz : ∀ j < N, x j = ∑ l ∈ Finset.range vs.length, z l * (vs.getD l []).getD j 0) {j : ℕ} (hj : j < N) :
    x j = x 0 * (ldrX1 N v1).getD j 0 +
      ∑ l ∈ Finset.range (ldrXs N (ldrX1 N v1) vs).length, z l * ((ldrXs N (ldrX1 N v1) vs).getD l []).getD j 0 := by
  rw [length_ldrXs]
  have : ∀ l ∈ Finset.range vs.length, z l * ((ldrXs N (ldrX1 N v1) vs).getD l []).getD j 0 =
      z l * (vs.getD l []).getD j 0 - z l * (vs.getD l []).getD 0 0 * (ldrX1 N v1).getD j 0 := fun l hl ↦ by
    rw [getD_ldrXs hj _ _ (Finset.mem_range.1 hl)]; ring
  rw [Finset.sum_congr rfl this, Finset.sum_sub_distrib, ← Finset.sum_mul, ← hz j hj, ← hz 0 hN]
  ring

/-- The proof of `algLdr_spec`, with the section's argument order. -/
theorem algLdr_core (hEC : ∀ a : K, IsEC K a → R.ldrOk a) (hws : ∀ w ∈ ws, IsEC (AL R.M Fc) ((algM R.M Fc).sem w))
    (hus0 : ∀ u ∈ us, (algM R.M Fc).sem u ≠ 0)
    (hus : ∀ n c v, IsLogDerivRel ((algM R.M Fc).sem f) (ws.map (algM R.M Fc).sem) n c v →
      ∃ N : ℕ, N ≠ 0 ∧ ∃ a : K, a ≠ 0 ∧ ∃ m : ℕ → ℤ,
        v ^ N = algebraMap K (AL R.M Fc) a *
          ∏ i ∈ Finset.range us.length, (algM R.M Fc).sem (us.getD i []) ^ m i) :
    LogDerivRelSpec ((algM R.M Fc).sem f) (ws.map (algM R.M Fc).sem)
      ((algLdr P Fc us f ws).map fun r ↦ (r.1, r.2.1, (algM R.M Fc).sem r.2.2)) := by
  have hvec : ∀ n c v, IsLogDerivRel ((algM R.M Fc).sem f) (ws.map (algM R.M Fc).sem) n c v →
      ∃ (N : ℕ) (a : K) (x : ℕ → ℚ), N ≠ 0 ∧ a ≠ 0 ∧ x 0 = N * n ∧
        evalE R.M Fc (ldrCoef P.O Fc us f ws) x = algebraMap K (AL R.M Fc) (Differential.logDeriv a) := by
    intro n c v hrel
    obtain ⟨N, hN, a, ha, m, hv⟩ := hus n c v hrel
    obtain ⟨x, hx0, hx⟩ := exists_vec R Fc hconst us f ws hus0 n c v hrel N hN a ha m hv
    exact ⟨N, a, x, hN, ha, hx0, hx⟩
  obtain ⟨hsol, hspan⟩ := vs_spec R Fc (P := P) (ldrCoef P.O Fc us f ws)
  have hlen : 0 < (ldrCoef P.O Fc us f ws).length := by rw [length_ldrCoef]; omega
  unfold algLdr
  set cs := ldrCoef P.O Fc us f ws with hcs
  obtain ⟨hsol, hspan⟩ := vs_spec R Fc (P := P) cs
  have hlen : 0 < cs.length := by rw [hcs, length_ldrCoef]; omega
  generalize algRatNull P Fc cs.length [ldrRow P.O Fc cs] = vs at hsol hspan ⊢
  generalize hf : vs.find? (fun v ↦ decide (v.getD 0 0 ≠ 0)) = r1
  rcases r1 with _ | v1
  · simp only [Option.map_none, LogDerivRelSpec]
    intro n c v hrel
    obtain ⟨N0, a, x, hN0, ha, hx0, hx⟩ := hvec n c v hrel
    obtain ⟨z, hz⟩ := hspan x ⟨_, hx⟩
    have h0 : x 0 = 0 := by
      rw [hz 0 hlen]
      refine Finset.sum_eq_zero fun l hl ↦ ?_
      have := List.find?_eq_none.1 hf _ (getD_mem_of_lt vs [] (Finset.mem_range.1 hl))
      simp only [decide_eq_true_eq, not_not] at this
      rw [this, mul_zero]
    have h1 : (N0 : ℚ) * n = 0 := by rw [← hx0, h0]
    have hn : (n : ℚ) ≠ 0 := by exact_mod_cast hrel.1
    rcases mul_eq_zero.1 h1 with h | h
    · exact hN0 (by exact_mod_cast h)
    · exact hn h
  · dsimp only
    have hv1 := List.mem_of_find?_eq_some hf
    have hv10 : v1.getD 0 0 ≠ 0 := by simpa using List.find?_some hf
    have hx1 := sol_x1 R Fc cs vs hsol v1 hv1
    set x1 := ldrX1 cs.length v1 with hx1def
    set xs := ldrXs cs.length x1 vs with hxsdef
    have hxs : ∀ l < xs.length, ∃ k, evalE R.M Fc cs (fun j ↦ (xs.getD l []).getD j 0) =
        algebraMap K (AL R.M Fc) k := fun l hl ↦
      sol_xs R Fc cs vs hsol x1 hx1 (by rwa [hxsdef, length_ldrXs] at hl)
    have hx10 : x1.getD 0 0 = 1 := by rw [hx1def, getD_ldrX1 hlen]; exact div_self hv10
    have hxs0 : ∀ l < xs.length, (xs.getD l []).getD 0 0 = 0 := by
      intro l hl
      rw [hxsdef, getD_ldrXs hlen _ _ (by rwa [hxsdef, length_ldrXs] at hl), hx10, mul_one, sub_self]
    have hW : ∀ w ∈ xs.map (ldrK P.O Fc cs), R.ldrOk (R.M.sem w) := by
      intro w hw
      obtain ⟨xl, hxl, rfl⟩ := List.mem_map.1 hw
      obtain ⟨l, hl, rfl⟩ := List.mem_iff_getElem.1 hxl
      have hg : xs[l] = xs.getD l [] := (List.getD_eq_getElem _ _ hl).symm
      rw [hg, sem_ldrK]
      obtain ⟨k, hk⟩ := hxs l hl
      exact hEC _ (isEC_kappa R Fc hconst us f ws hws _ (hxs0 l hl) _ (by rw [kappa_eq R.M Fc cs _ k hk]; exact hk))
    have hspec := R.logDerivRel_spec (ldrK P.O Fc cs x1) (xs.map (ldrK P.O Fc cs)) hW
    generalize hr : P.logDerivRel (ldrK P.O Fc cs x1) (xs.map (ldrK P.O Fc cs)) = r2
    rcases r2 with _ | ⟨n', cs', v'⟩
    · rw [hr] at hspec
      simp only [Option.map_none, LogDerivRelSpec] at hspec ⊢
      intro n c v hrel
      obtain ⟨N0, a, x, hN0, ha, hx0, hx⟩ := hvec n c v hrel
      obtain ⟨z, hz⟩ := hspan x ⟨_, hx⟩
      have hd : ∀ j < cs.length, x j = x 0 * x1.getD j 0 +
          ∑ l ∈ Finset.range xs.length, z l * (xs.getD l []).getD j 0 :=
        fun j hj ↦ decomp cs.length hlen vs v1 x z hz hj
      have hk : kappa R.M Fc cs x = x 0 * kappa R.M Fc cs (fun j ↦ x1.getD j 0) +
          ∑ l ∈ Finset.range xs.length, z l * kappa R.M Fc cs (fun j ↦ (xs.getD l []).getD j 0) := by
        rw [kappa_congr R.M Fc cs x _ hd, kappa_add, kappa_smul, kappa_lc]
      rw [kappa_eq R.M Fc cs x _ hx] at hk
      refine hspec ((N0 : ℤ) * n) ((List.range xs.length).map fun l ↦ -z l) a ⟨?_, by simp, ha, ?_⟩
      · exact mul_ne_zero (by exact_mod_cast hN0) hrel.1
      · rw [combo_map2 xs (ldrK P.O Fc cs) R.M.sem [] _ (by simp)]
        simp only [sem_ldrK]
        have e1 : ∀ l ∈ Finset.range xs.length,
            (((List.range xs.length).map fun l ↦ -z l).getD l 0 : K) *
              kappa R.M Fc cs (fun j ↦ (xs.getD l []).getD j 0) =
            -((z l : K) * kappa R.M Fc cs (fun j ↦ (xs.getD l []).getD j 0)) := fun l hl ↦ by
          rw [getD_range_map' _ _ _ _ (Finset.mem_range.1 hl)]; push_cast; ring
        rw [Finset.sum_congr rfl e1, Finset.sum_neg_distrib]
        have h2 := hrel.2.2.2
        have hx0' : (x 0 : K) = (N0 : K) * n := by rw [hx0]; push_cast; ring
        rw [hx0'] at hk
        push_cast
        linear_combination (-1 : K) * hk
    · rw [hr] at hspec
      simp only [Option.map_some] at hspec
      obtain ⟨hn', hcl', hv', hrel⟩ := hspec
      have hcl'' : cs'.length = xs.length := by simpa using hcl'
      rw [combo_map2 xs (ldrK P.O Fc cs) R.M.sem [] _ hcl''] at hrel
      simp only [sem_ldrK] at hrel
      -- the vector `y`
      set y := ldrY n' x1 xs cs' with hy
      have hy0 : y 0 = n' := by
        rw [hy, ldrY, hx10, mul_one,
          Finset.sum_eq_zero (fun l hl ↦ by rw [hxs0 l (Finset.mem_range.1 hl), mul_zero]), sub_zero]
      have hyfun : y = fun j ↦ (n' : ℚ) * x1.getD j 0 -
          ∑ l ∈ Finset.range xs.length, cs'.getD l 0 * (xs.getD l []).getD j 0 := rfl
      have hxs' : ∀ l ∈ Finset.range xs.length, evalE R.M Fc cs (fun j ↦ (xs.getD l []).getD j 0) =
          algebraMap K (AL R.M Fc) (kappa R.M Fc cs (fun j ↦ (xs.getD l []).getD j 0)) := fun l hl ↦ by
        obtain ⟨k, hk⟩ := hxs l (Finset.mem_range.1 hl)
        rw [hk, kappa_eq R.M Fc cs _ k hk]
      have hx1' : evalE R.M Fc cs (fun j ↦ x1.getD j 0) =
          algebraMap K (AL R.M Fc) (kappa R.M Fc cs (fun j ↦ x1.getD j 0)) := by
        obtain ⟨k, hk⟩ := hx1
        rw [hk, kappa_eq R.M Fc cs _ k hk]
      have hκy : kappa R.M Fc cs y = Differential.logDeriv (R.M.sem v') := by
        rw [hyfun, kappa_comb R.M Fc cs (n' : ℚ) (fun j ↦ x1.getD j 0) (Finset.range xs.length)
          (fun l ↦ cs'.getD l 0) (fun l j ↦ (xs.getD l []).getD j 0)]
        push_cast
        linear_combination hrel
      have hEy : evalE R.M Fc cs y = algebraMap K (AL R.M Fc) (Differential.logDeriv (R.M.sem v')) := by
        rw [hyfun, evalE_comb R.M Fc cs (n' : ℚ) (fun j ↦ x1.getD j 0) (Finset.range xs.length)
          (fun l ↦ cs'.getD l 0) (fun l j ↦ (xs.getD l []).getD j 0), hx1',
          Finset.sum_congr rfl fun l hl ↦ by rw [hxs' l hl]]
        rw [← hκy, hyfun, kappa_comb R.M Fc cs (n' : ℚ) (fun j ↦ x1.getD j 0) (Finset.range xs.length)
          (fun l ↦ cs'.getD l 0) (fun l j ↦ (xs.getD l []).getD j 0)]
        simp only [map_sub, map_mul, map_sum]
      have hE := (evalE_ldrCoef R.M Fc us f ws y).symm.trans hEy
      rw [hy0] at hE
      simp only [map_ratCast] at hE
      set D := ldrD us.length y with hD
      have hD0 : D ≠ 0 := by
        rw [hD, ldrD]; exact Finset.prod_ne_zero_iff.2 fun i _ ↦ (y (1 + i)).den_nz
      have hnum : ∀ i < us.length, ((((D : ℚ) * y (1 + i)).num : ℤ) : ℚ) = D * y (1 + i) := fun i hi ↦
        num_cast_of_den_dvd D _ (Finset.dvd_prod_of_mem (fun i ↦ (y (1 + i)).den) (Finset.mem_range.2 hi))
      have hu0 : ∀ i ∈ Finset.range us.length, (algM R.M Fc).sem (us.getD i []) ≠ 0 := fun i hi ↦ by
        refine hus0 _ ?_
        rw [List.getD_eq_getElem _ _ (Finset.mem_range.1 hi)]
        exact List.getElem_mem _
      have hιV : algebraMap K (AL R.M Fc) (R.M.sem v') ≠ 0 := (_root_.map_ne_zero _).2 hv'
      have hprod : ∏ i ∈ Finset.range us.length, (algM R.M Fc).sem (us.getD i []) ^
          (((D : ℚ) * y (1 + i)).num) ≠ 0 :=
        Finset.prod_ne_zero_iff.2 fun i hi ↦ zpow_ne_zero _ (hu0 i hi)
      simp only [Option.map_some, LogDerivRelSpec]
      rw [← hy, ← hD]
      refine ⟨?_, by simp, ?_, ?_⟩
      · exact mul_ne_zero (by exact_mod_cast hD0) hn'
      · rw [sem_ldrV R.M Fc P rfl]
        exact mul_ne_zero (pow_ne_zero _ hιV) hprod
      · rw [sem_ldrV R.M Fc P rfl, combo_map1 ws (algM R.M Fc).sem [] _ (by simp),
          Differential.logDeriv_mul _ _ (pow_ne_zero _ hιV) hprod, Differential.logDeriv_pow,
          Differential.logDeriv_prod _ _ _ fun i hi ↦ zpow_ne_zero _ (hu0 i hi), logDeriv_algebraMap]
        simp only [logDeriv_zpowZ, List.length_map, List.length_range]
        have hS1 : ∑ i ∈ Finset.range us.length, ((((D : ℚ) * y (1 + i)).num : ℤ) : AL R.M Fc) *
            Differential.logDeriv ((algM R.M Fc).sem (us.getD i [])) = (D : AL R.M Fc) *
            ∑ i ∈ Finset.range us.length, ((y (1 + i) : ℚ) : AL R.M Fc) *
              Differential.logDeriv ((algM R.M Fc).sem (us.getD i [])) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          rw [← Rat.cast_intCast (α := AL R.M Fc), hnum i (Finset.mem_range.1 hi)]
          push_cast; ring
        have hS2 : ∑ j ∈ Finset.range ws.length,
            ((((List.range ws.length).map fun j ↦ (D : ℚ) * y (1 + us.length + j)).getD j 0 : ℚ) : AL R.M Fc) *
              (algM R.M Fc).sem (ws.getD j []) = (D : AL R.M Fc) *
            ∑ j ∈ Finset.range ws.length, ((y (1 + us.length + j) : ℚ) : AL R.M Fc) *
              (algM R.M Fc).sem (ws.getD j []) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          rw [getD_range_map' _ _ _ _ (Finset.mem_range.1 hj)]
          push_cast; ring
        rw [hS1, hS2]
        push_cast at hE ⊢
        linear_combination (D : AL R.M Fc) * hE

end Main

section Spec

variable {O : COps α} {K : Type*} [Field K] [Differential K] [CharZero K]

/-- `n f = v′/v + Σ cᵢ wᵢ` over `K[y]/(F)`, for `v` among the products of the `us` and an element of `K`, up to powers. -/
theorem algLdr_spec {P : RischOps α} (R : RischField K P) (hEC : ∀ a : K, IsEC K a → R.ldrOk a) (Fc : GPoly α)
    [Fact (Irreducible (GPoly.toPoly R.M Fc))] [Fact (GPoly.toPoly R.M Fc).Monic]
    (hconst : ∀ a : AL R.M Fc, a′ = 0 → a ∈ Set.range (algebraMap K (AL R.M Fc))) (us : List (GPoly α)) (f : GPoly α)
    (ws : List (GPoly α)) (hws : ∀ w ∈ ws, IsEC (AL R.M Fc) ((algM R.M Fc).sem w))
    (hus0 : ∀ u ∈ us, (algM R.M Fc).sem u ≠ 0)
    (hus : ∀ n c v, IsLogDerivRel ((algM R.M Fc).sem f) (ws.map (algM R.M Fc).sem) n c v →
      ∃ N : ℕ, N ≠ 0 ∧ ∃ a : K, a ≠ 0 ∧ ∃ m : ℕ → ℤ,
        v ^ N = algebraMap K (AL R.M Fc) a * ∏ i ∈ Finset.range us.length, (algM R.M Fc).sem (us.getD i []) ^ m i) :
    LogDerivRelSpec ((algM R.M Fc).sem f) (ws.map (algM R.M Fc).sem)
      ((algLdr P Fc us f ws).map fun r ↦ (r.1, r.2.1, (algM R.M Fc).sem r.2.2)) :=
  algLdr_core R Fc hconst us f ws hEC hws hus0 hus

end Spec

end VerifiedRisch
