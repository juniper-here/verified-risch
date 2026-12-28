import VerifiedRisch.FinExt
import VerifiedRisch.ConstNull
import VerifiedRisch.Base
import RischTragerBronstein.Computable.KronComplete

/-!
# The equation over constants, and the two forms of its answer

* `solOfPrde`, `solOfPrde_spec`: a spanning list over `K` itself (`SolSpan`) from the field's own `prde`.
* `constSol`, `constSol_spec`: when the derivation of `K` is zero, the equation over every `K[y]/(F)` is linear algebra.
* `solRows`, `prdeSpec_of_solSpan`: a spanning list gives an answer in the form `RischField.prde_spec` asks for.
* `facRat`, `facRat_spec`: factors over `ℚ`, from RTB's `Kron.factorQ`.
-/

open Polynomial Differential

namespace VerifiedRisch

set_option linter.unusedSectionVars false

variable {α : Type*} {O : COps α} {K : Type*} [Field K] [Differential K] [CharZero K]

/-! ### A spanning list over `K` -/

/-- The pair `(c, Σ dₗ hₗ)` of a solution `(c, d)` of the rows of `prde`, with `c` the first `m` entries. -/
def solPair (O : COps α) (m : ℕ) (hs : List α) (v : List α) : List α × α :=
  ((List.range m).map fun j ↦ v.getD j O.zero, dotC O hs.length (v.drop m) hs)

/-- A spanning list over `K` itself, from the field's own procedure: the basis of the constant solutions `(c, d)` of the rows of `prde`,
read as `(c, Σ dₗ hₗ)`. -/
def solOfPrde (P : RischOps α) (a : α) (bs : List α) : List (List α × α) :=
  (constNull P.O (bs.length + (P.prde a bs).1.length) (P.prde a bs).2).map
    (solPair P.O bs.length (P.prde a bs).1)

section SolPair

variable (M : CField α K O) (m : ℕ)

lemma getD_map_pair {β : Type*} (F : List α → List α × β) (z0 : β) (vs : List (List α)) (p : ℕ)
    (hp : p < vs.length) : (vs.map F).getD p ([], z0) = F (vs.getD p []) := by
  rw [List.getD_eq_getElem _ _ (by simpa using hp), List.getD_eq_getElem _ _ hp, List.getElem_map]

/-- The `c`-part of a combination of the pairs is the combination of the vectors. -/
lemma sum_pair_fst {β : Type*} (F : List α → List α × β) (z0 : β)
    (hF : ∀ v, ∀ j < m, (F v).1.getD j O.zero = v.getD j O.zero) (vs : List (List α)) (π : ℕ → K)
    (j : ℕ) (hj : j < m) :
    ∑ p ∈ Finset.range (vs.map F).length,
        π p * M.sem (((vs.map F).getD p ([], z0)).1.getD j O.zero) = bval M vs π j := by
  rw [List.length_map, bval]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  rw [getD_map_pair F z0 vs p (Finset.mem_range.1 hp), hF _ _ hj, vec]

/-- The entries of the `c`-part `(range m).map (v.getD · zero)` are constants when those of `v` are. -/
lemma deriv_range_getD (m : ℕ) (v : List α) (hv : ∀ j, (vec M v j)′ = 0) (j : ℕ) :
    (M.sem (((List.range m).map fun j ↦ v.getD j O.zero).getD j O.zero))′ = 0 := by
  by_cases hj : j < m
  · rw [getD_range_map' _ _ _ _ hj]; exact hv j
  · rw [List.getD_eq_default _ _ (by simpa using hj), M.sem_zero]; exact map_zero _

variable (hs : List α) (vs : List (List α)) (π : ℕ → K)

lemma solPair_fst (v : List α) (j : ℕ) (hj : j < m) :
    (solPair O m hs v).1.getD j O.zero = v.getD j O.zero := by
  rw [solPair, getD_range_map' _ _ _ _ hj]

/-- The `z`-part: `Σₚ πₚ Σₗ vₚ,ₘ₊ₗ hₗ = Σₗ (Σₚ πₚ vₚ,ₘ₊ₗ) hₗ`. -/
lemma sum_solPair_snd :
    ∑ p ∈ Finset.range (vs.map (solPair O m hs)).length,
        π p * M.sem ((vs.map (solPair O m hs)).getD p ([], O.zero)).2 =
      ∑ l ∈ Finset.range hs.length, bval M vs π (m + l) * M.sem (hs.getD l O.zero) := by
  rw [List.length_map]
  simp only [bval, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  rw [getD_map_pair _ _ vs p (Finset.mem_range.1 hp), solPair, sem_dotC, dotN, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [getD_map_sem, getD_map_sem, vec]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_drop]
  ring

end SolPair

theorem solOfPrde_spec {P : RischOps α} (R : RischField K P) (a : α) (bs : List α) :
    SolSpan R.M R.M a bs (solOfPrde P a bs) := by
  have hsp := spanSpec_null (M := R.M) (bs.length + (P.prde a bs).1.length) (P.prde a bs).2
  refine ⟨fun s hs j ↦ ?_, fun c z hc ↦ ?_⟩
  · obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hs
    exact deriv_range_getD R.M _ v (hsp.1 v hv) j
  simp only [Algebra.algebraMap_self, RingHom.id_apply]
  rw [show ∑ j ∈ Finset.range bs.length, c j * R.M.sem (bs.getD j P.O.zero) = lsum R.M bs c from rfl,
    prde_iff R a bs z c hc]
  have hsp := spanSpec_null (M := R.M) (bs.length + (P.prde a bs).1.length) (P.prde a bs).2
  constructor
  · rintro ⟨d, hd, hz, hrows⟩
    obtain ⟨π, hπ, hx⟩ := (hsp.2 (fun j ↦ if j < bs.length then c j else d (j - bs.length))
      (fun j _ ↦ by split_ifs with h; exacts [hc j h, hd _])).1 hrows
    refine ⟨π, hπ, fun j hj ↦ ?_, ?_⟩
    · rw [solOfPrde, sum_pair_fst R.M bs.length _ P.O.zero (solPair_fst _ _) _ π j hj, ← hx j (by omega), ite_eq_left hj]
    · rw [solOfPrde, sum_solPair_snd, hz, lsum]
      refine Finset.sum_congr rfl fun l hl ↦ ?_
      rw [← hx (bs.length + l) (by have := Finset.mem_range.1 hl; omega), ite_eq_right (by omega),
        Nat.add_sub_cancel_left]
  · rintro ⟨π, hπ, hcj, hz⟩
    refine ⟨fun l ↦ bval R.M (constNull P.O (bs.length + (P.prde a bs).1.length) (P.prde a bs).2) π (bs.length + l),
      fun l ↦ deriv_bval hsp.1 hπ _, ?_, ?_⟩
    · rw [hz, solOfPrde, sum_solPair_snd, lsum]
    · refine (hsp.2 _ (fun j _ ↦ ?_)).2 ⟨π, hπ, fun j hj ↦ ?_⟩
      · split_ifs
        · exact hc j ‹_›
        · exact deriv_bval hsp.1 hπ _
      · split_ifs with h
        · rw [hcj j h, solOfPrde, sum_pair_fst R.M bs.length _ P.O.zero (solPair_fst _ _) _ π j h]
        · show bval _ _ π (bs.length + (j - bs.length)) = bval _ _ π j
          rw [Nat.add_sub_cancel' (not_lt.1 h)]

/-! ### The equation over constants -/

section Const

/-- The rows over `K[y]/(F)` of the system `a z − Σⱼ cⱼ bⱼ = 0`, in the unknowns `(c₀, …, c_{m-1}, z₀, …, z_{n-1})` with
`z = Σᵢ zᵢ yⁱ`: the entries are `−bⱼ` and `a yⁱ`. -/
def constRowL (O : COps α) (Fc a : GPoly α) (bs : List (GPoly α)) : List (GPoly α) :=
  (List.range (bs.length + Fc.length)).map fun k ↦
    if k < bs.length then GPoly.neg O (bs.getD k [])
    else GPoly.mul O a (GPoly.monomial O (k - bs.length) O.one)

/-- The same system as rows over `K`: coefficientwise in `y`, after reduction modulo `F`. -/
def constRows (O : COps α) (Fc a : GPoly α) (bs : List (GPoly α)) : List (List α) :=
  expandRows O (bs.length + Fc.length) ((constRowL O Fc a bs).map (GPoly.algRed O Fc))

/-- The pair `(c, z)` of a solution vector `v`: `c` its first `m` entries, `z = Σᵢ v_{m+i} yⁱ`. -/
def constPair (O : COps α) (m n : ℕ) (v : List α) : List α × GPoly α :=
  ((List.range m).map fun j ↦ v.getD j O.zero, (List.range n).map fun i ↦ v.getD (m + i) O.zero)

/-- Over a field of constants the equation is linear algebra. -/
def constSol (O : COps α) (Fc a : GPoly α) (bs : List (GPoly α)) : List (List α × GPoly α) :=
  (constNull O (bs.length + Fc.length) (constRows O Fc a bs)).map (constPair O bs.length Fc.length)

variable (M : CField α K O) (Fc : GPoly α) [Fact (Irreducible (GPoly.toPoly M Fc))]
  [Fact (GPoly.toPoly M Fc).Monic]

local notation "tp" => GPoly.toPoly M

/-- With the zero derivation on `K`, every element of `K[y]/(F)` is a constant. -/
lemma alg_deriv_zero (hK : ∀ a : K, a′ = 0) (z : AL M Fc) : z′ = 0 := by
  have hmap : ∀ Q : K[X], Differential.mapCoeffs Q = 0 := fun Q ↦ by
    ext i; rw [coeff_mapCoeffs, hK, coeff_zero]
  have hX : (AdjoinRoot.mk (tp Fc) X)′ = 0 := by
    have h := algDeriv_mk M Fc (tp Fc)
    simp only [AdjoinRoot.mk_self, hmap, map_zero, zero_add] at h
    have hF : (derivative (tp Fc)) ≠ 0 := by
      intro h0
      exact absurd (Polynomial.derivative_eq_zero.mp h0) (algDeg_pos M Fc).ne'
    have hne : AdjoinRoot.mk (tp Fc) (derivative (tp Fc)) ≠ 0 := fun h0 ↦
      hF (alg_min_poly M Fc _ (by
        have := natDegree_derivative_lt (p := tp Fc) (algDeg_pos M Fc).ne'
        exact this) h0)
    exact (mul_eq_zero.1 h.symm).resolve_left hne
  obtain ⟨Q, rfl⟩ := AdjoinRoot.mk_surjective z
  simp only [algDeriv_mk, hmap, map_zero, hX, mul_zero, zero_add]

/-- `Σ_{i<n} zᵢ yⁱ`, the element of `K[y]/(F)` with coefficients `zᵢ` (`n = Fc.length`, at least the degree of `F`). -/
noncomputable def ofC (zf : ℕ → K) : AL M Fc :=
  ∑ i ∈ Finset.range Fc.length, algebraMap K (AL M Fc) (zf i) * AdjoinRoot.root (tp Fc) ^ i

lemma natDegree_lt_length : (tp Fc).natDegree < Fc.length := by
  have hF0 : tp Fc ≠ 0 := (Fact.out : (tp Fc).Monic).ne_zero
  have := GPoly.degree_toPoly_lt M Fc
  exact (natDegree_lt_iff_degree_lt hF0).2 this

/-- Every element is `Σ zᵢ yⁱ`. -/
lemma ofC_surj (z : AL M Fc) : ∃ zf : ℕ → K, z = ofC M Fc zf := by
  have hg : (tp Fc).Monic := Fact.out
  obtain ⟨Q0, rfl⟩ := AdjoinRoot.mk_surjective z
  set Q := Q0 %ₘ tp Fc with hQ
  have hz : AdjoinRoot.mk (tp Fc) Q0 = AdjoinRoot.mk (tp Fc) Q := by
    rw [AdjoinRoot.mk_eq_mk, hQ, modByMonic_eq_sub_mul_div Q0 (tp Fc), sub_sub_cancel]
    exact dvd_mul_right _ _
  have hlt : Q.natDegree < Fc.length := by
    refine lt_of_le_of_lt ?_ (natDegree_lt_length M Fc)
    exact natDegree_le_natDegree (degree_modByMonic_lt _ hg).le
  refine ⟨fun i ↦ Q.coeff i, ?_⟩
  rw [hz, ofC]
  conv_lhs => rw [as_sum_range_C_mul_X_pow' Q hlt]
  simp only [map_sum, map_mul, map_pow, AdjoinRoot.mk_C, AdjoinRoot.mk_X]
  rfl

lemma sem_neg_alg (b : GPoly α) : (algM M Fc).sem (GPoly.neg O b) = -(algM M Fc).sem b := by
  rw [algM_sem, algM_sem, GPoly.toPoly_neg, map_neg]

lemma sem_mul_mono (a : GPoly α) (i : ℕ) :
    (algM M Fc).sem (GPoly.mul O a (GPoly.monomial O i O.one)) =
      (algM M Fc).sem a * AdjoinRoot.root (tp Fc) ^ i := by
  rw [algM_sem, algM_sem, GPoly.toPoly_mul, GPoly.toPoly_monomial, M.sem_one, C_1, one_mul, map_mul,
    map_pow, AdjoinRoot.mk_X]

/-- **The rows over `K` are the equation.** -/
lemma constRows_iff (a : GPoly α) (bs : List (GPoly α)) (x : ℕ → K) :
    (∀ row ∈ constRows O Fc a bs, rapp M (bs.length + Fc.length) row x = 0) ↔
      (algM M Fc).sem a * ofC M Fc (fun i ↦ x (bs.length + i)) =
        ∑ j ∈ Finset.range bs.length,
          algebraMap K (AL M Fc) (x j) * (algM M Fc).sem (bs.getD j []) := by
  have h1 := expandRows_iff M (bs.length + Fc.length)
    ((constRowL O Fc a bs).map (GPoly.algRed O Fc)) x
  have h2 := algRow_iff M Fc (constRowL O Fc a bs) (bs.length + Fc.length) x
  have h3 : (∀ row ∈ constRows O Fc a bs, rapp M (bs.length + Fc.length) row x = 0) ↔
      ∑ j ∈ Finset.range (bs.length + Fc.length),
        (algM M Fc).sem ((constRowL O Fc a bs).getD j []) * algebraMap K (AL M Fc) (x j) = 0 :=
    h1.trans h2.symm
  rw [h3, Finset.sum_range_add]
  have e1 : ∀ j ∈ Finset.range bs.length,
      (algM M Fc).sem ((constRowL O Fc a bs).getD j []) * algebraMap K (AL M Fc) (x j) =
        -(algebraMap K (AL M Fc) (x j) * (algM M Fc).sem (bs.getD j [])) := fun j hj ↦ by
    have hj' := Finset.mem_range.1 hj
    rw [constRowL, getD_range_map' _ _ _ _ (by omega)]
    simp only [hj', ↓reduceIte]
    rw [sem_neg_alg]
    ring
  have e2 : ∀ i ∈ Finset.range Fc.length,
      (algM M Fc).sem ((constRowL O Fc a bs).getD (bs.length + i) []) *
          algebraMap K (AL M Fc) (x (bs.length + i)) =
        (algM M Fc).sem a * (algebraMap K (AL M Fc) (x (bs.length + i)) *
          AdjoinRoot.root (tp Fc) ^ i) := fun i hi ↦ by
    have hi' := Finset.mem_range.1 hi
    rw [constRowL, getD_range_map' _ _ _ _ (by omega)]
    simp only [show ¬ bs.length + i < bs.length by omega, ↓reduceIte]
    rw [Nat.add_sub_cancel_left, sem_mul_mono]
    ring
  rw [Finset.sum_congr rfl e1, Finset.sum_congr rfl e2, ← Finset.mul_sum, Finset.sum_neg_distrib,
    ofC]
  constructor <;> intro h <;> linear_combination h

/-- The element of `K[y]/(F)` that a code `(range n).map g` stands for. -/
lemma sem_codeZ (g : ℕ → α) :
    (algM M Fc).sem ((List.range Fc.length).map g) = ofC M Fc fun i ↦ M.sem (g i) := by
  rw [algM_sem, GPoly.toPoly_eq_sum_range M ((List.range Fc.length).map g) O.zero, ofC]
  simp only [List.length_map, List.length_range, map_sum, map_mul, map_pow, AdjoinRoot.mk_C,
    AdjoinRoot.mk_X]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [getD_range_map' _ _ _ _ (Finset.mem_range.1 hi)]
  rfl

lemma ofC_sum (n : ℕ) (π : ℕ → K) (w : ℕ → ℕ → K) :
    ofC M Fc (fun i ↦ ∑ p ∈ Finset.range n, π p * w p i) =
      ∑ p ∈ Finset.range n, algebraMap K (AL M Fc) (π p) * ofC M Fc (w p) := by
  simp only [ofC, Finset.mul_sum, map_sum, map_mul, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  ring

lemma constPair_fst (m n : ℕ) (v : List α) (j : ℕ) (hj : j < m) :
    (constPair O m n v).1.getD j O.zero = v.getD j O.zero := by
  rw [constPair, getD_range_map' _ _ _ _ hj]

/-- The `z`-part of a combination of the pairs: `Σₚ πₚ zₚ = Σᵢ (Σₚ πₚ vₚ,ₘ₊ᵢ) yⁱ`. -/
lemma sum_constPair_snd (m : ℕ) (vs : List (List α)) (π : ℕ → K) :
    ∑ p ∈ Finset.range (vs.map (constPair O m Fc.length)).length,
        algebraMap K (AL M Fc) (π p) *
          (algM M Fc).sem ((vs.map (constPair O m Fc.length)).getD p ([], (O.algExt Fc).zero)).2 =
      ofC M Fc (fun i ↦ bval M vs π (m + i)) := by
  rw [List.length_map]
  have : ∀ p ∈ Finset.range vs.length,
      algebraMap K (AL M Fc) (π p) *
        (algM M Fc).sem ((vs.map (constPair O m Fc.length)).getD p ([], (O.algExt Fc).zero)).2 =
      algebraMap K (AL M Fc) (π p) * ofC M Fc (fun i ↦ vec M (vs.getD p []) (m + i)) := fun p hp ↦ by
    rw [getD_map_pair _ _ vs p (Finset.mem_range.1 hp), constPair, sem_codeZ]
    rfl
  rw [Finset.sum_congr rfl this, ← ofC_sum]
  refine congrArg _ (funext fun i ↦ ?_)
  rw [bval]

lemma ofC_congr (zf zf' : ℕ → K) (h : ∀ i < Fc.length, zf i = zf' i) : ofC M Fc zf = ofC M Fc zf' :=
  Finset.sum_congr rfl fun i hi ↦ by rw [h i (Finset.mem_range.1 hi)]

theorem constSol_spec (M : CField α K O) (hK : ∀ a : K, a′ = 0) : PrdeCl M (constSol O) := by
  intro Fc _ _ a bs
  have hsp := spanSpec_null (M := M) (O := O) (bs.length + Fc.length) (constRows O Fc a bs)
  refine ⟨fun s hs j ↦ ?_, fun c z hc ↦ ?_⟩
  · obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hs
    exact deriv_range_getD M _ v (hsp.1 v hv) j
  have hz0 := alg_deriv_zero M Fc hK z
  have hxc : ∀ x : ℕ → K, ∀ j < bs.length + Fc.length, (x j)′ = 0 := fun x j _ ↦ hK _
  rw [hz0, zero_add]
  constructor
  · intro heq
    obtain ⟨zf, rfl⟩ := ofC_surj M Fc z
    set x : ℕ → K := fun j ↦ if j < bs.length then c j else zf (j - bs.length) with hx
    have hrows : ∀ row ∈ constRows O Fc a bs, rapp M (bs.length + Fc.length) row x = 0 := by
      rw [constRows_iff]
      have e1 : (fun i ↦ x (bs.length + i)) = zf := funext fun i ↦ by simp [hx]
      rw [e1, heq]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [hx]
      simp only [Finset.mem_range.1 hj, ↓reduceIte]
      rfl
    obtain ⟨π, hπ, hxπ⟩ := (hsp.2 x (hxc x)).1 hrows
    refine ⟨π, hπ, fun j hj ↦ ?_, ?_⟩
    · rw [constSol, sum_pair_fst M bs.length _ (O.algExt Fc).zero (constPair_fst _ _) _ π j hj,
        ← hxπ j (by omega)]
      simp [hx, hj]
    · rw [constSol, sum_constPair_snd]
      refine ofC_congr M Fc _ _ fun i hi ↦ ?_
      rw [← hxπ (bs.length + i) (by omega), hx]
      simp
  · rintro ⟨π, hπ, hcj, hz⟩
    have hz' : z = ofC M Fc (fun i ↦ bval M (constNull O (bs.length + Fc.length)
        (constRows O Fc a bs)) π (bs.length + i)) := by
      rw [hz]; exact sum_constPair_snd M Fc _ _ _
    have hrows := (hsp.2 (bval M (constNull O (bs.length + Fc.length) (constRows O Fc a bs)) π)
      (fun j _ ↦ deriv_bval hsp.1 hπ j)).2 ⟨π, hπ, fun _ _ ↦ rfl⟩
    have hrows' : ∀ row ∈ constRows O Fc a bs, rapp M (bs.length + Fc.length) row
        (bval M (constNull O (bs.length + Fc.length) (constRows O Fc a bs)) π) = 0 := hrows
    rw [constRows_iff] at hrows'
    rw [hz', hrows']
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [hcj j (Finset.mem_range.1 hj), constSol,
      sum_pair_fst M bs.length _ (O.algExt Fc).zero (constPair_fst _ _) _ π j (Finset.mem_range.1 hj)]
    rfl

end Const

/-! ### From a spanning list to `PRDESpec` -/

/-- The condition `cⱼ = Σₚ dₚ cₚⱼ` on `(c, d)` as a row over `K[y]/(F)`: `−1` at `j`, the constant `cₚⱼ` at `m + p`. -/
def solRow (O : COps α) (Fc : GPoly α) (m : ℕ) (S : List (List α × GPoly α)) (j : ℕ) : List (GPoly α) :=
  (List.range (m + S.length)).map fun k ↦
    if k < m then (if k = j then [O.neg O.one] else [])
    else [((S.getD (k - m) ([], (O.algExt Fc).zero)).1.getD j O.zero)]

/-- The conditions `cⱼ = Σₚ dₚ cₚⱼ` on `(c, d)`, as rows over `K[y]/(F)`. -/
def solRows (O : COps α) (Fc : GPoly α) (m : ℕ) (S : List (List α × GPoly α)) : List (List (GPoly α)) :=
  (List.range m).map (solRow O Fc m S)

section FromSpan

variable (M : CField α K O) (Fc : GPoly α) [Fact (Irreducible (GPoly.toPoly M Fc))]
  [Fact (GPoly.toPoly M Fc).Monic]

local notation "tp" => GPoly.toPoly M

/-- A constant of `K[y]/(F)` that comes from `K`, as an element of `K` (`0` otherwise). -/
noncomputable def kOf (e : AL M Fc) : K := by
  classical
  exact if h : ∃ k, algebraMap K (AL M Fc) k = e then h.choose else 0

lemma kOf_spec (hconst : ∀ a : AL M Fc, a′ = 0 → a ∈ Set.range (algebraMap K (AL M Fc)))
    {e : AL M Fc} (he : e′ = 0) :
    algebraMap K (AL M Fc) (kOf M Fc e) = e ∧ (kOf M Fc e)′ = 0 := by
  classical
  have h : ∃ k, algebraMap K (AL M Fc) k = e := hconst e he
  have hk : algebraMap K (AL M Fc) (kOf M Fc e) = e := by
    simp only [kOf, h, ↓reduceDIte]; exact h.choose_spec
  refine ⟨hk, (algebraMap K (AL M Fc)).injective ?_⟩
  rw [← DifferentialAlgebra.deriv_algebraMap, hk, he, map_zero]

lemma sem_nil_alg : (algM M Fc).sem ([] : GPoly α) = 0 := by
  rw [algM_sem, GPoly.toPoly_nil, map_zero]

/-- **The value of a row** on `(cs, ds)`: `−cⱼ + Σₚ cₚⱼ dₚ`. -/
lemma combo_solRow (S : List (List α × GPoly α)) (m j : ℕ) (hj : j < m) (cs ds : List (AL M Fc))
    (hcs : cs.length = m) (hds : ds.length = S.length) :
    combo ((solRow O Fc m S j).map (algM M Fc).sem) (cs ++ ds) =
      -cs.getD j 0 + ∑ p ∈ Finset.range S.length,
        algebraMap K (AL M Fc) (M.sem ((S.getD p ([], (O.algExt Fc).zero)).1.getD j O.zero)) *
          ds.getD p 0 := by
  rw [combo_eq_dotN _ _ (m + S.length) (by simp [hcs, hds]), dotN, Finset.sum_range_add]
  congr 1
  · have : ∀ k ∈ Finset.range m, ((solRow O Fc m S j).map (algM M Fc).sem).getD k 0 *
        (cs ++ ds).getD k 0 = if k = j then -cs.getD j 0 else 0 := fun k hk ↦ by
      have hk' := Finset.mem_range.1 hk
      rw [getD_map_sem, solRow, getD_range_map' _ _ _ _ (by omega), List.getD_append _ _ _ _
        (by omega)]
      simp only [hk', ↓reduceIte]
      split_ifs with h
      · subst h
        rw [sem_singleton, M.sem_neg, M.sem_one, map_neg, map_one]; ring
      · rw [sem_nil_alg]; ring
    rw [Finset.sum_congr rfl this, Finset.sum_ite_eq' (Finset.range m) j]
    simp [hj]
  · refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hp' := Finset.mem_range.1 hp
    rw [getD_map_sem, solRow, getD_range_map' _ _ _ _ (by omega),
      List.getD_append_right _ _ _ _ (by omega)]
    simp only [show ¬ m + p < m by omega, ↓reduceIte, Nat.add_sub_cancel_left, hcs]
    rw [sem_singleton]

lemma getD_snd_map (S : List (List α × GPoly α)) (d : GPoly α) (p : ℕ) (hp : p < S.length) :
    (S.map Prod.snd).getD p d = (S.getD p ([], d)).2 := by
  rw [List.getD_eq_getElem _ _ (by simpa using hp), List.getD_eq_getElem _ _ hp, List.getElem_map]

end FromSpan

/-- **A spanning list gives an answer in the form that `RischField.prde_spec` asks for.** -/
theorem prdeSpec_of_solSpan (M : CField α K O) (Fc : GPoly α) [Fact (Irreducible (GPoly.toPoly M Fc))]
    [Fact (GPoly.toPoly M Fc).Monic]
    (hconst : ∀ a : AL M Fc, a′ = 0 → a ∈ Set.range (algebraMap K (AL M Fc))) (a : GPoly α) (bs : List (GPoly α))
    (S : List (List α × GPoly α)) (h : SolSpan M (algM M Fc) a bs S) :
    PRDESpec ((algM M Fc).sem a) (bs.map (algM M Fc).sem) ((S.map Prod.snd).map (algM M Fc).sem)
      ((solRows O Fc bs.length S).map fun ρ ↦ ρ.map (algM M Fc).sem) := by
  intro y cs hlen hcs
  have hlen' : cs.length = bs.length := by simpa using hlen
  have hcs' : ∀ j < bs.length, (cs.getD j 0)′ = 0 := fun j hj ↦ by
    rw [List.getD_eq_getElem _ _ (by omega)]; exact hcs _ (List.getElem_mem _)
  set c : ℕ → K := fun j ↦ kOf M Fc (cs.getD j 0) with hc
  have hcK : ∀ j < bs.length, algebraMap K (AL M Fc) (c j) = cs.getD j 0 ∧ (c j)′ = 0 :=
    fun j hj ↦ kOf_spec M Fc hconst (hcs' j hj)
  have hcombo : combo cs (bs.map (algM M Fc).sem) = ∑ j ∈ Finset.range bs.length,
      algebraMap K (AL M Fc) (c j) * (algM M Fc).sem (bs.getD j []) := by
    rw [combo_eq_dotN _ _ bs.length (by simp), dotN]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [getD_map_sem, (hcK j (Finset.mem_range.1 hj)).1]
    rfl
  rw [hcombo]
  have hcomboS : ∀ ds : List (AL M Fc), ds.length = S.length →
      combo ds ((S.map Prod.snd).map (algM M Fc).sem) = ∑ p ∈ Finset.range S.length,
        ds.getD p 0 * (algM M Fc).sem (S.getD p ([], (O.algExt Fc).zero)).2 := fun ds hds ↦ by
    rw [combo_eq_dotN _ _ S.length (by simp), dotN]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    rw [getD_map_sem, getD_snd_map S _ p (Finset.mem_range.1 hp)]
  constructor
  · intro heq
    obtain ⟨π, hπ, hcπ, hyπ⟩ := (h.2 c y (fun j hj ↦ (hcK j hj).2)).1 heq
    refine ⟨(List.range S.length).map fun p ↦ algebraMap K (AL M Fc) (π p), by simp, ?_, ?_, ?_⟩
    · intro d hd
      obtain ⟨p, -, rfl⟩ := List.mem_map.1 hd
      rw [DifferentialAlgebra.deriv_algebraMap, hπ, map_zero]
    · rw [hyπ, hcomboS _ (by simp)]
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      rw [getD_range_map' _ _ _ _ (Finset.mem_range.1 hp)]
    · intro ρ hρ
      obtain ⟨ρ0, hρ0, rfl⟩ := List.mem_map.1 hρ
      obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hρ0
      have hj' := Finset.mem_range.1 hj
      rw [combo_solRow M Fc S bs.length j hj' cs _ hlen' (by simp), ← (hcK j hj').1, hcπ j hj']
      have key : ∑ p ∈ Finset.range S.length, algebraMap K (AL M Fc)
          (M.sem ((S.getD p ([], (O.algExt Fc).zero)).1.getD j O.zero)) *
            ((List.range S.length).map fun p ↦ algebraMap K (AL M Fc) (π p)).getD p 0 =
          algebraMap K (AL M Fc) (∑ p ∈ Finset.range S.length, π p *
            M.sem ((S.getD p ([], (O.algExt Fc).zero)).1.getD j O.zero)) := by
        rw [map_sum]
        refine Finset.sum_congr rfl fun p hp ↦ ?_
        rw [getD_range_map' _ _ _ _ (Finset.mem_range.1 hp), map_mul]
        ring
      rw [key]
      exact neg_add_cancel _
  · rintro ⟨ds, hdl, hds, hy, hrows⟩
    have hdl' : ds.length = S.length := by simpa using hdl
    set π : ℕ → K := fun p ↦ kOf M Fc (ds.getD p 0) with hπdef
    have hπ : ∀ p, (π p)′ = 0 := fun p ↦ (kOf_spec M Fc hconst (deriv_getD_eq_zero ds hds p)).2
    have hdπ : ∀ p, algebraMap K (AL M Fc) (π p) = ds.getD p 0 := fun p ↦
      (kOf_spec M Fc hconst (deriv_getD_eq_zero ds hds p)).1
    refine (h.2 c y (fun j hj ↦ (hcK j hj).2)).2 ⟨π, hπ, fun j hj ↦ ?_, ?_⟩
    · have hr := hrows ((solRow O Fc bs.length S j).map (algM M Fc).sem)
        (List.mem_map.2 ⟨solRow O Fc bs.length S j, List.mem_map.2 ⟨j, List.mem_range.2 hj, rfl⟩,
          rfl⟩)
      rw [combo_solRow M Fc S bs.length j hj cs ds hlen' hdl', ← (hcK j hj).1] at hr
      apply (algebraMap K (AL M Fc)).injective
      rw [map_sum]
      have e : ∀ p ∈ Finset.range S.length, algebraMap K (AL M Fc)
          (M.sem ((S.getD p ([], (O.algExt Fc).zero)).1.getD j O.zero)) * ds.getD p 0 =
          algebraMap K (AL M Fc) (π p * M.sem ((S.getD p ([], (O.algExt Fc).zero)).1.getD j O.zero)) :=
        fun p _ ↦ by rw [map_mul, hdπ]; ring
      rw [Finset.sum_congr rfl e] at hr
      linear_combination -hr
    · rw [hy, hcomboS ds hdl']
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [hdπ]

/-! ### Factors over `ℚ` -/

/-- The factor of `f` made monic. -/
def monQ (f : GPoly ℚ) : GPoly ℚ :=
  GPoly.smul (ratOps.O) ((ratOps.O).inv
    (GPoly.lead (ratOps.O) (GPoly.trim (ratOps.O) f))) f

/-- **Factors over `ℚ`**: Kronecker's factors of the trimmed polynomial, made monic; none for a constant. -/
def facRat (p : GPoly ℚ) : List (GPoly ℚ) :=
  if 1 < (GPoly.trim (ratOps.O) p).length then
    (CPoly.Kron.factorQ (GPoly.trim (ratOps.O) p).length
      (GPoly.trim (ratOps.O) p)).map monQ
  else []

lemma toPoly_rat (l : GPoly ℚ) : GPoly.toPoly ratRischField.M l = CPoly.toPoly l :=
  toPoly_ofDecidableField l

lemma toPoly_monQ {f : GPoly ℚ} (hf : CPoly.toPoly f ≠ 0) :
    CPoly.toPoly (monQ f) = C (CPoly.toPoly f).leadingCoeff⁻¹ * CPoly.toPoly f ∧
      (CPoly.toPoly (monQ f)).Monic := by
  have hlc := GPoly.leadingCoeff_toPoly ratRischField.M (q := f) (by rwa [toPoly_rat])
  rw [toPoly_rat] at hlc
  have h1 : CPoly.toPoly (monQ f) = C (CPoly.toPoly f).leadingCoeff⁻¹ * CPoly.toPoly f := by
    rw [← toPoly_rat, ← toPoly_rat, monQ, GPoly.toPoly_smul, ratRischField.M.sem_inv, toPoly_rat,
      ← hlc]
  refine ⟨h1, ?_⟩
  rw [h1]
  exact monic_C_mul_of_mul_leadingCoeff_eq_one (inv_mul_cancel₀ (leadingCoeff_ne_zero.mpr hf))

theorem facRat_spec : FacCl ratRischField.M facRat := by
  classical
  have hfac : ∀ p : GPoly ℚ, 1 < (GPoly.trim (ratOps.O) p).length →
      (∀ f ∈ CPoly.Kron.factorQ (GPoly.trim (ratOps.O) p).length
        (GPoly.trim (ratOps.O) p), Irreducible (CPoly.toPoly f)) ∧
      ∃ k : ℚ, k ≠ 0 ∧ CPoly.toPoly p = C k * ((CPoly.Kron.factorQ
        (GPoly.trim (ratOps.O) p).length
        (GPoly.trim (ratOps.O) p)).map CPoly.toPoly).prod := by
    intro p hp
    set F := GPoly.trim (ratOps.O) p with hF
    have hne : F ≠ [] := fun h ↦ by simp [h] at hp
    have hT : CPoly.toPoly F = CPoly.toPoly p := by
      rw [← toPoly_rat, ← toPoly_rat, hF, GPoly.toPoly_trim]
    obtain ⟨hdeg, -, -⟩ := GPoly.natDegree_toPoly_of_trim_ne_nil ratRischField.M (g := p)
      (by rwa [← hF])
    rw [← hF, toPoly_rat] at hdeg
    obtain ⟨h1, k, hk, h2⟩ := CPoly.Kron.factorQ_spec F.length F
      (by rw [hT]; omega) (by rw [hT]; omega)
    exact ⟨fun f hf ↦ CPoly.Kron.irredQ_sound f (h1 f hf), k, hk, by rw [← hT]; exact h2⟩
  refine ⟨fun p q hq ↦ ?_, fun p q hq ↦ ?_, fun p q hq ↦ ?_, fun p hp0 g hgm hgi hgd ↦ ?_⟩
  · unfold facRat at hq
    split_ifs at hq with hp
    · obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hq
      rw [toPoly_rat]
      exact (toPoly_monQ ((hfac p hp).1 f hf).ne_zero).2
    · simp at hq
  · unfold facRat at hq
    split_ifs at hq with hp
    · obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hq
      have hirr := (hfac p hp).1 f hf
      rw [toPoly_rat, (toPoly_monQ hirr.ne_zero).1]
      exact (irreducible_isUnit_mul (isUnit_C.2
        (inv_ne_zero (leadingCoeff_ne_zero.2 hirr.ne_zero)).isUnit)).2 hirr
    · simp at hq
  · unfold facRat at hq
    split_ifs at hq with hp
    · obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hq
      have hirr := (hfac p hp).1 f hf
      obtain ⟨-, k, -, hprod⟩ := hfac p hp
      rw [toPoly_rat, toPoly_rat, (toPoly_monQ hirr.ne_zero).1, hprod]
      have h1 : CPoly.toPoly f ∣ (((CPoly.Kron.factorQ
          (GPoly.trim ratOps.O p).length (GPoly.trim ratOps.O p)).map CPoly.toPoly).prod) :=
        List.dvd_prod (List.mem_map_of_mem hf)
      exact ((isUnit_C.2 (inv_ne_zero (leadingCoeff_ne_zero.2 hirr.ne_zero)).isUnit).mul_left_dvd).2
        (h1.trans (dvd_mul_left _ _))
    · simp at hq
  · rw [toPoly_rat] at hp0 hgd
    by_cases hlen : 1 < (GPoly.trim ratOps.O p).length
    · obtain ⟨hirrs, k, hk, hprod⟩ := hfac p hlen
      rw [hprod] at hgd
      rcases hgi.prime.dvd_or_dvd hgd with h | h
      · exact absurd (isUnit_of_dvd_unit h (isUnit_C.2 hk.isUnit)) hgi.not_isUnit
      · obtain ⟨a, ha, hga⟩ := hgi.prime.exists_mem_multiset_dvd (s := (((CPoly.Kron.factorQ
          (GPoly.trim ratOps.O p).length (GPoly.trim ratOps.O p)).map CPoly.toPoly : List ℚ[X]) :
            Multiset ℚ[X])) (by rwa [Multiset.prod_coe])
        obtain ⟨f, hf, rfl⟩ := List.mem_map.1 (Multiset.mem_coe.1 ha)
        have hirr := hirrs f hf
        have hmq := toPoly_monQ hirr.ne_zero
        refine ⟨monQ f, ?_, ?_⟩
        · simp only [facRat, hlen, ↓reduceIte]
          exact List.mem_map_of_mem hf
        · rw [toPoly_rat]
          refine eq_of_monic_of_associated hmq.2 hgm ?_
          rw [hmq.1]
          exact (associated_isUnit_mul_left_iff (isUnit_C.2
            (inv_ne_zero (leadingCoeff_ne_zero.2 hirr.ne_zero)).isUnit)).2
              (hgi.associated_of_dvd hirr hga).symm
    · exfalso
      have hne : GPoly.trim ratOps.O p ≠ [] := fun h ↦
        hp0 (by rw [← toPoly_rat]; exact (GPoly.trim_eq_nil_iff ratRischField.M p).1 h)
      obtain ⟨hdeg, -, -⟩ := GPoly.natDegree_toPoly_of_trim_ne_nil ratRischField.M (g := p) hne
      have hlen1 : (GPoly.trim ratOps.O p).length - 1 = 0 := by
        have := List.length_pos_of_ne_nil hne
        omega
      rw [toPoly_rat, hlen1] at hdeg
      have hunit : IsUnit (CPoly.toPoly p) := by
        have hc := Polynomial.eq_C_of_natDegree_eq_zero hdeg
        rw [hc]
        exact isUnit_C.2 (Ne.isUnit fun h0 ↦ hp0 (by rw [hc, h0, map_zero]))
      exact hgi.not_isUnit (isUnit_of_dvd_unit hgd hunit)

end VerifiedRisch
