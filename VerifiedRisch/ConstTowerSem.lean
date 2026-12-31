import VerifiedRisch.ConstTower
import VerifiedRisch.ExpRelation
import VerifiedRisch.LdrBasic
import VerifiedRisch.NfField
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure

/-!
# The tower of constants: independence of the generators and the meaning of the codes

Given Schanuel's conjecture as a hypothesis (`RTB.Schanuel.Statement`, never an axiom):

* `algebraicIndependent_of_AC`: if `z₁, …, z_N` are `ℚ`-linearly independent and every `zᵢ` and
  `exp zᵢ` is algebraic over `ℚ(y₁, …, y_N)`, then the `yᵢ` are algebraically independent.
* `algebraicIndependent_of_logs`: for a multiplicatively independent family of positive integers
  `bⱼ` (and `πi`), `ℚ`-linearly independent algebraic numbers `βₖ` and numbers `uᵢ` of the field
  they generate, independent modulo them, the numbers `log bⱼ`, `exp βₖ` and `exp uᵢ` are
  algebraically independent over `ℚ`, hence over the algebraic numbers.
* `algebraicIndependent_append`: logarithms `vₖ` of numbers of that field, independent modulo the
  exponents, can be added. For the tower this is `Tower.Sound.hrelL`: a relation would make a product
  of powers of the arguments a monomial, which the logarithmic derivatives of `EulerData.rel` and the
  check `logsOk` rule out.
* `towerModel`: so `C(a₁, …, a_r)` embeds into `ℂ` with `aⱼ` sent to its value, for an embedded
  `C` with algebraic image (`Model`: a constant field with its procedures and an embedding). It is
  VR's parameter field, a `RischField`, so the integrator runs over it.
* `Tower.code_val`: in that embedding the code of an expression is sent to its value.
* `soundQ`, `soundNf`: the hypotheses (`Tower.Sound`) hold over `ℚ` and over `ℚ(θ)`,
  `θ = exp (log a / n)` a root of the irreducible `f`, once the computed checks pass: the base is
  coprime, the lattice basis is in echelon form, and the upper exponents and logarithms are
  independent (`upOk`, `logsOk`).
-/

open Cardinal Set RTB.Schanuel Polynomial Differential

namespace VerifiedRisch.CTower

open VerifiedRisch.ExpLog

/-! ### Algebraic independence from Schanuel's conjecture -/

/-- **Independence through a tower**: `ℚ`-linearly independent `zᵢ` with `zᵢ` and `exp zᵢ`
algebraic over `ℚ(y)` make the `N` numbers `yᵢ` algebraically independent. -/
theorem algebraicIndependent_of_AC (hS : Statement) {N : ℕ} (z y : Fin N → ℂ)
    (hz : LinearIndependent ℚ z)
    (h : ∀ i, z i ∈ AC (range y) ∧ Complex.exp (z i) ∈ AC (range y)) :
    AlgebraicIndependent ℚ y := by
  let A := AC (range y)
  let x : Fin N → A := fun i ↦ ⟨y i, subset_AC _ ⟨i, rfl⟩⟩
  have hrange : {w : A | (w : ℂ) ∈ range y} = range x := by
    ext w
    refine ⟨fun ⟨i, hi⟩ ↦ ⟨i, Subtype.ext hi⟩, fun ⟨i, hi⟩ ↦ ⟨i, by rw [← hi]⟩⟩
  have halg : Algebra.IsAlgebraic (Algebra.adjoin ℚ (range x)) A := by
    have := isAlgebraic_AC (range y)
    rwa [hrange] at this
  have hle : IntermediateField.adjoin ℚ (Set.range z ∪ Set.range (Complex.exp ∘ z)) ≤ A := by
    rw [IntermediateField.adjoin_le_iff]
    rintro w (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · exact (h i).1
    · exact (h i).2
  have hN : #(Fin N) ≤ Algebra.trdeg ℚ A := by
    rw [mk_fin]
    exact (hS N z hz).trans (trdeg_le_of_injective _
      (IntermediateField.inclusion_injective hle))
  have hb := Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite ℚ x hN
  exact hb.1.map' (f := A.val) Subtype.val_injective

/-- An algebraic number lies in every `AC T`. -/
lemma mem_AC_of_isAlgebraic {T : Set ℂ} {x : ℂ} (hx : IsAlgebraic ℚ x) : x ∈ AC T :=
  mem_AC.2 (hx.tower_top _)

/-- **Hermite–Lindemann**, from Schanuel: a nonzero algebraic number has a transcendental
exponential. -/
lemma exp_not_algebraic (hS : Statement) {w : ℂ} (hw : w ≠ 0) (ha : IsAlgebraic ℚ w) :
    ¬ IsAlgebraic ℚ (Complex.exp w) := by
  intro he
  have := card_le hS (B := {w}) (T := ∅)
    (by simpa using LinearIndepOn.singleton (R := ℚ) (v := id) hw)
    (fun b hb ↦ by
      rw [Finset.mem_singleton] at hb; subst hb
      exact ⟨mem_AC_of_isAlgebraic ha, mem_AC_of_isAlgebraic he⟩)
  simp at this

lemma isAlgebraic_ratCast (q : ℚ) : IsAlgebraic ℚ (q : ℂ) := by
  have := isAlgebraic_algebraMap (R := ℚ) (A := ℂ) q
  simpa using this

/-- `exp (Σ kⱼ log bⱼ) = ∏ bⱼ^kⱼ`. -/
lemma exp_sum_log {n : ℕ} (b : Fin n → ℕ) (hb : ∀ i, 0 < b i) (k : Fin n → ℤ) :
    Complex.exp (∑ i, (k i : ℂ) * Complex.log (b i)) = ((∏ i, (b i : ℚ) ^ k i : ℚ) : ℂ) := by
  rw [Complex.exp_sum]
  push_cast
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [Complex.exp_int_mul, Complex.exp_log (by exact_mod_cast (hb i).ne')]

/-- **Relations between logarithm-type numbers and algebraic numbers** (assuming Schanuel): for
`ℚ`-linearly independent `ℓᵢ`, a multiple of each rational combination of which has an algebraic
exponential, and `ℚ`-linearly independent algebraic `βₖ`, the only relation `Σ cᵢ ℓᵢ + Σ dₖ βₖ = 0`
is the trivial one. -/
lemma flat_rel (hS : Statement) {n m : ℕ} (ℓ : Fin n → ℂ)
    (hA : ∀ c : Fin n → ℚ, ∃ D : ℕ, D ≠ 0 ∧
      IsAlgebraic ℚ (Complex.exp ((D : ℂ) * ∑ i, (c i : ℂ) * ℓ i)))
    (hB : ∀ c : Fin n → ℚ, ∑ i, (c i : ℂ) * ℓ i = 0 → c = 0)
    (β : Fin m → ℂ) (hβ : LinearIndependent ℚ β) (ha : ∀ k, IsAlgebraic ℚ (β k))
    (c : Fin n → ℚ) (d : Fin m → ℚ) (h : ∑ i, (c i : ℂ) * ℓ i + ∑ k, (d k : ℂ) * β k = 0) :
    c = 0 ∧ d = 0 := by
  set L := ∑ i : Fin n, (c i : ℂ) * ℓ i
  set W := ∑ k : Fin m, (d k : ℂ) * β k
  have hW : IsAlgebraic ℚ W := by
    rw [← mem_algebraicClosure_iff]
    exact IntermediateField.sum_mem _ fun j _ ↦ mul_mem
      (mem_algebraicClosure_iff.2 (isAlgebraic_ratCast _)) (mem_algebraicClosure_iff.2 (ha j))
  have hLW : W = -L := by linear_combination h
  obtain ⟨D, hD, hDL⟩ := hA c
  have hD' : (D : ℂ) ≠ 0 := by exact_mod_cast hD
  have hDW : (D : ℂ) * W = 0 := by
    by_contra hne
    refine exp_not_algebraic hS hne ?_ ?_
    · have : IsAlgebraic ℚ ((D : ℚ) : ℂ) := isAlgebraic_ratCast _
      push_cast at this
      exact this.mul hW
    · rw [hLW, mul_neg, Complex.exp_neg]
      exact hDL.inv
  have hW0 : W = 0 := (mul_eq_zero.1 hDW).resolve_left hD'
  have hL0 : L = 0 := by rw [hLW, neg_eq_zero] at hW0; exact hW0
  exact ⟨hB c hL0, funext ((Fintype.linearIndependent_iff.1 hβ) _ (by simpa [Rat.smul_def] using hW0))⟩

/-- The exponents `ℓᵢ`, `βₖ`, `uᵢ` are linearly independent over `ℚ` (assuming Schanuel), when the
`uᵢ` are independent modulo the span of the `ℓᵢ` and `βₖ`. -/
lemma logs_linIndep (hS : Statement) {n m p : ℕ} (ℓ : Fin n → ℂ)
    (hA : ∀ c : Fin n → ℚ, ∃ D : ℕ, D ≠ 0 ∧
      IsAlgebraic ℚ (Complex.exp ((D : ℂ) * ∑ i, (c i : ℂ) * ℓ i)))
    (hB : ∀ c : Fin n → ℚ, ∑ i, (c i : ℂ) * ℓ i = 0 → c = 0)
    (β : Fin m → ℂ) (hβ : LinearIndependent ℚ β) (ha : ∀ k, IsAlgebraic ℚ (β k))
    (u : Fin p → ℂ)
    (hrel : ∀ (c : Fin n → ℚ) (d : Fin m → ℚ) (e : Fin p → ℚ),
      ∑ i, (c i : ℂ) * ℓ i + ∑ k, (d k : ℂ) * β k + ∑ i, (e i : ℂ) * u i = 0 → e = 0) :
    LinearIndependent ℚ (Fin.append (Fin.append ℓ β) u) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  rw [Fin.sum_univ_add, Fin.sum_univ_add] at hg
  simp only [Fin.append_left, Fin.append_right, Rat.smul_def] at hg
  have he := hrel _ _ _ hg
  have hcd := flat_rel hS ℓ hA hB β hβ ha (fun i ↦ g (Fin.castAdd p (Fin.castAdd m i)))
    (fun k ↦ g (Fin.castAdd p (Fin.natAdd n k))) (by
      have : ∑ i : Fin p, (g (Fin.natAdd (n + m) i) : ℂ) * u i = 0 := by
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        rw [congrFun he i]; simp
      rw [this, add_zero] at hg; exact hg)
  intro j
  refine Fin.addCases (fun j ↦ ?_) (fun i ↦ congrFun he i) j
  refine Fin.addCases (fun i ↦ congrFun hcd.1 i) (fun k ↦ congrFun hcd.2 k) j

lemma logs_mem {n m p : ℕ} (ℓ : Fin n → ℂ) (hC : ∀ i, IsAlgebraic ℚ (Complex.exp (ℓ i)))
    (β : Fin m → ℂ) (ha : ∀ k, IsAlgebraic ℚ (β k))
    (u : Fin p → ℂ) (hu : ∀ i, u i ∈ AC (range (Fin.append ℓ fun k ↦ Complex.exp (β k)))) :
    ∀ j, Fin.append (Fin.append ℓ β) u j ∈ AC (range (Fin.append (Fin.append ℓ fun k ↦
        Complex.exp (β k)) fun i ↦ Complex.exp (u i))) ∧
      Complex.exp (Fin.append (Fin.append ℓ β) u j) ∈ AC (range (Fin.append (Fin.append ℓ fun k ↦
        Complex.exp (β k)) fun i ↦ Complex.exp (u i))) := by
  let y0 : Fin (n + m) → ℂ := Fin.append ℓ fun k ↦ Complex.exp (β k)
  let y : Fin (n + m + p) → ℂ := Fin.append y0 fun i ↦ Complex.exp (u i)
  have hy0 : range y0 ⊆ range y := by
    rintro _ ⟨j, rfl⟩; exact ⟨Fin.castAdd p j, by simp [y]⟩
  intro j
  refine Fin.addCases (fun j ↦ ?_) (fun i ↦ ?_) j
  · refine Fin.addCases (fun i ↦ ?_) (fun k ↦ ?_) j
    · simp only [Fin.append_left]
      exact ⟨subset_AC _ ⟨Fin.castAdd p (Fin.castAdd m i), by simp⟩,
        mem_AC_of_isAlgebraic (hC i)⟩
    · simp only [Fin.append_left, Fin.append_right]
      exact ⟨mem_AC_of_isAlgebraic (ha k),
        subset_AC _ ⟨Fin.castAdd p (Fin.natAdd n k), by simp⟩⟩
  · simp only [Fin.append_right]
    exact ⟨AC_mono hy0 (hu i), subset_AC _ ⟨Fin.natAdd (n + m) i, by simp [y]⟩⟩

/-- **Logarithm-type numbers, exponentials of independent algebraic numbers, and exponentials of
numbers `uᵢ` of the field they generate** are algebraically independent over `ℚ` (assuming
Schanuel), when the `uᵢ` are independent modulo the span of the `ℓᵢ` and `βₖ`. -/
theorem algebraicIndependent_of_logs (hS : Statement) {n m p : ℕ} (ℓ : Fin n → ℂ)
    (hA : ∀ c : Fin n → ℚ, ∃ D : ℕ, D ≠ 0 ∧
      IsAlgebraic ℚ (Complex.exp ((D : ℂ) * ∑ i, (c i : ℂ) * ℓ i)))
    (hB : ∀ c : Fin n → ℚ, ∑ i, (c i : ℂ) * ℓ i = 0 → c = 0)
    (hC : ∀ i, IsAlgebraic ℚ (Complex.exp (ℓ i)))
    (β : Fin m → ℂ) (hβ : LinearIndependent ℚ β) (ha : ∀ k, IsAlgebraic ℚ (β k))
    (u : Fin p → ℂ) (hu : ∀ i, u i ∈ AC (range (Fin.append ℓ fun k ↦ Complex.exp (β k))))
    (hrel : ∀ (c : Fin n → ℚ) (d : Fin m → ℚ) (e : Fin p → ℚ),
      ∑ i, (c i : ℂ) * ℓ i + ∑ k, (d k : ℂ) * β k + ∑ i, (e i : ℂ) * u i = 0 → e = 0) :
    AlgebraicIndependent ℚ
      (Fin.append (Fin.append ℓ fun k ↦ Complex.exp (β k)) fun i ↦ Complex.exp (u i)) :=
  algebraicIndependent_of_AC hS _ _ (logs_linIndep hS ℓ hA hB β hβ ha u hrel)
    (logs_mem ℓ hC β ha u hu)

/-- **Adding logarithms**: `ℚ`-linearly independent `zᵢ` with `zᵢ` and `exp zᵢ` algebraic over
`ℚ(y)`, and numbers `vₖ` with `exp vₖ` algebraic over `ℚ(y)` and independent modulo the span of the
`zᵢ`, make the `yᵢ` and the `vₖ` algebraically independent (assuming Schanuel). -/
theorem algebraicIndependent_append (hS : Statement) {N q : ℕ} (z y : Fin N → ℂ)
    (hz : LinearIndependent ℚ z)
    (h : ∀ i, z i ∈ AC (range y) ∧ Complex.exp (z i) ∈ AC (range y))
    (v : Fin q → ℂ) (hv : ∀ k, Complex.exp (v k) ∈ AC (range y))
    (hrel : ∀ (a : Fin N → ℚ) (g : Fin q → ℚ),
      ∑ i, (a i : ℂ) * z i + ∑ k, (g k : ℂ) * v k = 0 → g = 0) :
    AlgebraicIndependent ℚ (Fin.append y v) := by
  have hy : range y ⊆ range (Fin.append y v) := by
    rintro _ ⟨j, rfl⟩; exact ⟨Fin.castAdd q j, by simp⟩
  refine algebraicIndependent_of_AC hS (Fin.append z v) _ ?_ ?_
  · rw [Fintype.linearIndependent_iff]
    intro g hg
    rw [Fin.sum_univ_add] at hg
    simp only [Fin.append_left, Fin.append_right, Rat.smul_def] at hg
    have hg2 := hrel _ _ hg
    have hg1 : ∑ i, (g (Fin.castAdd q i) : ℂ) * z i = 0 := by
      have : ∑ k : Fin q, (g (Fin.natAdd N k) : ℂ) * v k = 0 := by
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        rw [congrFun hg2 k]; simp
      rw [this, add_zero] at hg; exact hg
    have h1 := (Fintype.linearIndependent_iff.1 hz) (fun i ↦ g (Fin.castAdd q i))
      (by simpa [Rat.smul_def] using hg1)
    intro j
    exact Fin.addCases (fun i ↦ h1 i) (fun k ↦ congrFun hg2 k) j
  · intro j
    refine Fin.addCases (fun i ↦ ?_) (fun k ↦ ?_) j
    · simp only [Fin.append_left]
      exact ⟨AC_mono hy (h i).1, AC_mono hy (h i).2⟩
    · simp only [Fin.append_right]
      exact ⟨subset_AC _ ⟨Fin.natAdd N k, by simp⟩, AC_mono hy (hv k)⟩

/-! ### Logarithms of a coprime base, and `πi` -/

section Logs

variable {n : ℕ} (b : Fin n → ℕ) (hb0 : ∀ i, 0 < b i)

/-- A multiple of a rational combination with integer coefficients. -/
lemma exists_int_multiple (c : Fin n → ℚ) :
    ∃ D : ℕ, D ≠ 0 ∧ ∃ k : Fin n → ℤ, ∀ i, (D : ℚ) * c i = k i := by
  refine ⟨∏ i, (c i).den, ?_, ?_⟩
  · exact Finset.prod_ne_zero_iff.2 fun i _ ↦ (c i).den_nz
  · have hint : ∀ i, ∃ k : ℤ, ((∏ i, (c i).den : ℕ) : ℚ) * c i = k := by
      intro i
      obtain ⟨d, hd⟩ : (c i).den ∣ ∏ i, (c i).den := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
      refine ⟨d * (c i).num, ?_⟩
      rw [hd]; push_cast
      have := Rat.mul_den_eq_num (c i)
      calc ((c i).den * d : ℚ) * c i = d * (c i * (c i).den) := by ring
        _ = d * (c i).num := by rw [this]
    choose k hk using hint
    exact ⟨k, hk⟩

include hb0 in
lemma logs_hA (c : Fin n → ℚ) : ∃ D : ℕ, D ≠ 0 ∧
    IsAlgebraic ℚ (Complex.exp ((D : ℂ) * ∑ i, (c i : ℂ) * Complex.log (b i))) ∧
    ∃ k : Fin n → ℤ, Complex.exp ((D : ℂ) * ∑ i, (c i : ℂ) * Complex.log (b i)) =
      ((∏ i, (b i : ℚ) ^ k i : ℚ) : ℂ) := by
  obtain ⟨D, hD, k, hk⟩ := exists_int_multiple c
  have e : (D : ℂ) * ∑ i, (c i : ℂ) * Complex.log (b i) = ∑ i, (k i : ℂ) * Complex.log (b i) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← mul_assoc]; congr 1
    exact_mod_cast hk i
  have hexp := exp_sum_log b hb0 k
  rw [← e] at hexp
  exact ⟨D, hD, hexp ▸ isAlgebraic_ratCast _, k, hexp⟩

include hb0 in
lemma logs_hB (hb : ∀ k : Fin n → ℤ, ∏ i, (b i : ℚ) ^ k i = 1 → k = 0) (c : Fin n → ℚ)
    (h : ∑ i, (c i : ℂ) * Complex.log (b i) = 0) : c = 0 := by
  obtain ⟨D, hD, k, hk⟩ := exists_int_multiple c
  have e : (D : ℂ) * ∑ i, (c i : ℂ) * Complex.log (b i) = ∑ i, (k i : ℂ) * Complex.log (b i) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← mul_assoc]; congr 1
    exact_mod_cast hk i
  have hexp := exp_sum_log b hb0 k
  rw [← e, h, mul_zero, Complex.exp_zero] at hexp
  have hk0 := hb k (by exact_mod_cast hexp.symm)
  funext i
  have := hk i
  rw [hk0, Pi.zero_apply, Int.cast_zero] at this
  exact (mul_eq_zero.1 this).resolve_left (by exact_mod_cast hD)

include hb0 in
lemma logs_hC (i : Fin n) : IsAlgebraic ℚ (Complex.exp (Complex.log (b i))) := by
  rw [Complex.exp_log (by exact_mod_cast (hb0 i).ne')]
  simpa using isAlgebraic_ratCast (b i : ℚ)

lemma log_natCast_im (k : ℕ) : (Complex.log (k : ℂ)).im = 0 := by
  rw [Complex.log_im]; exact Complex.natCast_arg

/-- The logarithms of the base, then `πi`. -/
noncomputable def logsPi : Fin (n + 1) → ℂ := Fin.snoc (fun i ↦ Complex.log (b i)) (Real.pi * Complex.I)

include hb0 in
lemma logsPi_hA (c : Fin (n + 1) → ℚ) : ∃ D : ℕ, D ≠ 0 ∧
    IsAlgebraic ℚ (Complex.exp ((D : ℂ) * ∑ i, (c i : ℂ) * logsPi b i)) := by
  obtain ⟨D, hD, halg, -⟩ := logs_hA b hb0 (fun i ↦ c (Fin.castSucc i))
  set d := c (Fin.last n)
  refine ⟨2 * D * d.den, by simp [hD, d.den_nz], ?_⟩
  rw [Fin.sum_univ_castSucc]
  simp only [logsPi, Fin.snoc_castSucc, Fin.snoc_last]
  rw [mul_add, Complex.exp_add]
  refine IsAlgebraic.mul ?_ ?_
  · have : ((2 * D * d.den : ℕ) : ℂ) * ∑ i : Fin n, (c (Fin.castSucc i) : ℂ) * Complex.log (b i) =
        ((2 * d.den : ℕ) : ℂ) * ((D : ℂ) * ∑ i : Fin n, (c (Fin.castSucc i) : ℂ) *
          Complex.log (b i)) := by push_cast; ring
    rw [this, Complex.exp_nat_mul]
    exact halg.pow _
  · have hdn : (d.den : ℂ) * d = d.num := by exact_mod_cast Rat.den_mul_eq_num d
    have : ((2 * D * d.den : ℕ) : ℂ) * ((d : ℂ) * (Real.pi * Complex.I)) =
        ((D * d.num : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      push_cast
      rw [← hdn]; ring
    rw [this, Complex.exp_int_mul_two_pi_mul_I]
    exact isAlgebraic_one

include hb0 in
lemma logsPi_hB (hb : ∀ k : Fin n → ℤ, ∏ i, (b i : ℚ) ^ k i = 1 → k = 0) (c : Fin (n + 1) → ℚ)
    (h : ∑ i, (c i : ℂ) * logsPi b i = 0) : c = 0 := by
  rw [Fin.sum_univ_castSucc] at h
  simp only [logsPi, Fin.snoc_castSucc, Fin.snoc_last] at h
  have him := congrArg Complex.im h
  have hre := congrArg Complex.re h
  simp only [Complex.add_im, Complex.add_re, Complex.zero_im, Complex.zero_re] at him hre
  have hre' : (∑ i : Fin n, (c (Fin.castSucc i) : ℂ) * Complex.log (b i)).im = 0 := by
    rw [Complex.im_sum]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    simp [Complex.mul_im, log_natCast_im]
  have hd : c (Fin.last n) = 0 := by
    rw [hre'] at him
    simp only [Complex.mul_im, Complex.ratCast_re, Complex.ratCast_im, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im] at him
    have : (c (Fin.last n) : ℝ) * Real.pi = 0 := by linarith
    exact_mod_cast (mul_eq_zero.1 this).resolve_right Real.pi_ne_zero
  have hL : ∑ i : Fin n, (c (Fin.castSucc i) : ℂ) * Complex.log (b i) = 0 := by
    rw [hd] at h; simpa using h
  have hc := logs_hB b hb0 hb _ hL
  funext i
  refine Fin.lastCases ?_ (fun j ↦ congrFun hc j) i
  exact hd

include hb0 in
lemma logsPi_hC (i : Fin (n + 1)) : IsAlgebraic ℚ (Complex.exp (logsPi b i)) := by
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · simp only [logsPi, Fin.snoc_last]
    rw [Complex.exp_pi_mul_I]
    exact (isAlgebraic_one (R := ℚ) (A := ℂ)).neg
  · simp only [logsPi, Fin.snoc_castSucc]
    exact logs_hC b hb0 j

/-- The logarithms of the base, then `πi` if `pi`. -/
noncomputable def logsP : (pi : Bool) → Fin (n + if pi then 1 else 0) → ℂ
  | false => fun i ↦ Complex.log (b i)
  | true => logsPi b

include hb0 in
lemma logsP_hA (pi : Bool) (c : Fin (n + if pi then 1 else 0) → ℚ) : ∃ D : ℕ, D ≠ 0 ∧
    IsAlgebraic ℚ (Complex.exp ((D : ℂ) * ∑ i, (c i : ℂ) * logsP b pi i)) := by
  cases pi
  · exact (logs_hA b hb0 c).imp fun _ h ↦ ⟨h.1, h.2.1⟩
  · exact logsPi_hA b hb0 c

include hb0 in
lemma logsP_hB (hb : ∀ k : Fin n → ℤ, ∏ i, (b i : ℚ) ^ k i = 1 → k = 0) (pi : Bool)
    (c : Fin (n + if pi then 1 else 0) → ℚ) (h : ∑ i, (c i : ℂ) * logsP b pi i = 0) : c = 0 := by
  cases pi
  · exact logs_hB b hb0 hb c h
  · exact logsPi_hB b hb0 hb c h

include hb0 in
lemma logsP_hC (pi : Bool) (i : Fin (n + if pi then 1 else 0)) :
    IsAlgebraic ℚ (Complex.exp (logsP b pi i)) := by
  cases pi
  · exact logs_hC b hb0 i
  · exact logsPi_hC b hb0 i

lemma logsP_apply (pi : Bool) (i : Fin (n + if pi then 1 else 0)) :
    logsP b pi i = if h : (i : ℕ) < n then Complex.log (b ⟨i, h⟩) else Real.pi * Complex.I := by
  cases pi
  · have h : (i : ℕ) < n := by simpa using i.2
    simp [logsP, h]
  · simp [logsP, logsPi, Fin.snoc]
    rfl

end Logs

/-! ### Constant fields embedded into `ℂ` -/

/-- A field of constants with procedures `P`, embedded into `ℂ`. -/
structure Model {β : Type} (P : RischOps β) where
  K : Type
  [fld : Field K]
  [dif : Differential K]
  [cz : CharZero K]
  R : RischField K P
  hK : ∀ a : K, a′ = 0
  ev : K →+* ℂ

attribute [instance] Model.fld Model.dif Model.cz

variable {β : Type} {P : RischOps β}

/-- The complex value of a code. -/
noncomputable def Model.val (M : Model P) (c : β) : ℂ := M.ev (M.R.M.sem c)

/-- A value transcendental over a field containing the image has no polynomial relation. -/
lemma eval₂_ne_zero {F : Type*} [Field F] [Algebra F ℂ] (M : Model P) (E : IntermediateField F ℂ)
    (hE : ∀ a, M.ev a ∈ E) {v : ℂ} (hv : Transcendental E v) :
    ∀ p : M.K[X], p ≠ 0 → p.eval₂ M.ev v ≠ 0 := by
  intro p hp h
  let φ : M.K →+* E := M.ev.codRestrict E hE
  refine hv ⟨p.map φ, (Polynomial.map_ne_zero_iff φ.injective).2 hp, ?_⟩
  rw [aeval_def, eval₂_map]
  exact h

/-- **The parameter step**: `C(a)` embedded by `a ↦ v`, for `v` without polynomial relation. -/
noncomputable def Model.param (M : Model P) (v : ℂ)
    (hv : ∀ p : M.K[X], p ≠ 0 → p.eval₂ M.ev v ≠ 0) : Model (paramOps P) :=
  letI := ratFuncOfDeriv (GPoly.toPoly M.R.M ([] : GPoly β))
  { K := RatFunc M.K
    R := paramField M.R M.hK
    hK := param_deriv M.R.M M.hK
    ev := RatFunc.liftRingHom (eval₂RingHom M.ev v) (show _ ≤ (nonZeroDivisors ℂ).comap _ from
      fun p hp ↦ mem_nonZeroDivisors_of_ne_zero (hv p (nonZeroDivisors.ne_zero hp))) }

lemma Model.param_val (M : Model P) (v : ℂ) (hv : ∀ p : M.K[X], p ≠ 0 → p.eval₂ M.ev v ≠ 0)
    (c : GFrac β) :
    (M.param v hv).val c =
      (GPoly.toPoly M.R.M c.1).eval₂ M.ev v / (GPoly.toPoly M.R.M c.2).eval₂ M.ev v := by
  show RatFunc.liftRingHom _ _ (GFrac.sem M.R.M c) = _
  rw [GFrac.sem]
  exact RatFunc.liftRingHom_apply_div _ _ _ _

lemma eval₂_mem {F : Type*} [Field F] [Algebra F ℂ] {K : Type*} [Field K] (ev : K →+* ℂ)
    (E : IntermediateField F ℂ) (hE : ∀ a, ev a ∈ E) {v : ℂ} (hv : v ∈ E) (p : K[X]) :
    p.eval₂ ev v ∈ E := by
  induction p using Polynomial.induction_on with
  | C a => rw [eval₂_C]; exact hE a
  | add p q hp hq => rw [eval₂_add]; exact add_mem hp hq
  | monomial n a h => rw [pow_succ, ← mul_assoc, eval₂_mul_X]; exact mul_mem h hv

lemma Model.param_mem {F : Type*} [Field F] [Algebra F ℂ] (M : Model P) (v : ℂ)
    (hv : ∀ p : M.K[X], p ≠ 0 → p.eval₂ M.ev v ≠ 0) (E : IntermediateField F ℂ)
    (hE : ∀ a, M.ev a ∈ E) (hvE : v ∈ E) (f : (M.param v hv).K) : (M.param v hv).ev f ∈ E := by
  change RatFunc.liftRingHom _ _ (f : RatFunc M.K) ∈ E
  rw [← RatFunc.num_div_denom (f : RatFunc M.K), RatFunc.liftRingHom_apply_div]
  exact div_mem (eval₂_mem _ E hE hvE _) (eval₂_mem _ E hE hvE _)


namespace Model

variable (M : Model P)

@[simp] lemma ev_sem_zero : M.ev (M.R.M.sem P.O.zero) = 0 := by simp [M.R.M.sem_zero]
@[simp] lemma ev_sem_one : M.ev (M.R.M.sem P.O.one) = 1 := by simp [M.R.M.sem_one]
@[simp] lemma val_zero : M.val P.O.zero = 0 := by simp [val, M.R.M.sem_zero]
@[simp] lemma val_one : M.val P.O.one = 1 := by simp [val, M.R.M.sem_one]
@[simp] lemma val_add (a b : β) : M.val (P.O.add a b) = M.val a + M.val b := by
  simp [val, M.R.M.sem_add]
@[simp] lemma val_mul (a b : β) : M.val (P.O.mul a b) = M.val a * M.val b := by
  simp [val, M.R.M.sem_mul]
@[simp] lemma val_neg (a : β) : M.val (P.O.neg a) = -M.val a := by simp [val, M.R.M.sem_neg]
@[simp] lemma val_inv (a : β) : M.val (P.O.inv a) = (M.val a)⁻¹ := by simp [val, M.R.M.sem_inv]
@[simp] lemma val_ratCode (q : ℚ) : M.val (ratCode P.O q) = q := by
  simp [val, sem_ratCode M.R.M]
@[simp] lemma val_powC (a : β) (k : ℕ) : M.val (CodeEval.powC P.O a k) = M.val a ^ k := by
  simp [val, CodeEval.sem_powC P.O M.R.M]
@[simp] lemma val_zpowC (a : β) (k : ℤ) : M.val (CodeEval.zpowC P.O a k) = M.val a ^ k := by
  simp [val, CodeEval.sem_zpowC P.O M.R.M]

end Model

/-! ### The tower, embedded -/

/-- The algebraic numbers. -/
noncomputable abbrev Alg : IntermediateField ℚ ℂ := algebraicClosure ℚ ℂ

/-- The field generated by `w₀, …, w_{r−1}` over the algebraic numbers. -/
noncomputable def Ef (w : ℕ → ℂ) (r : ℕ) : IntermediateField Alg ℂ :=
  IntermediateField.adjoin Alg (w '' {j | j < r})

lemma Ef_mono (w : ℕ → ℂ) {r s : ℕ} (h : r ≤ s) : Ef w r ≤ Ef w s :=
  IntermediateField.adjoin.mono _ _ _ (Set.image_mono fun j (hj : j < r) ↦ by
    show j < s; omega)

lemma w_mem_Ef (w : ℕ → ℂ) (r : ℕ) : w r ∈ Ef w (r + 1) :=
  IntermediateField.subset_adjoin _ _ ⟨r, show r < r + 1 by omega, rfl⟩

/-- **The tower of constants embedded into `ℂ`**: `C(a₁, …, a_r)` with `aⱼ ↦ w_{j−1}`, over an
embedded `C` with algebraic image, for values each transcendental over the earlier ones. -/
noncomputable def towerModel (M0 : Model P) (h0 : ∀ a, M0.ev a ∈ Alg) (w : ℕ → ℂ) :
    (r : ℕ) → (∀ j < r, Transcendental (Ef w j) (w j)) →
      {M : Model (ops P r) // ∀ a, M.ev a ∈ Ef w r}
  | 0, _ => ⟨M0, fun a ↦ (Ef w 0).algebraMap_mem ⟨_, h0 a⟩⟩
  | r + 1, h =>
    let M := towerModel M0 h0 w r fun j hj ↦ h j (by omega)
    ⟨M.1.param (w r) (eval₂_ne_zero M.1 (Ef w r) M.2 (h r (by omega))),
      M.1.param_mem _ _ (Ef w (r + 1)) (fun a ↦ Ef_mono w (by omega) (M.2 a)) (w_mem_Ef w r)⟩

section

variable (M0 : Model P) (h0 : ∀ a, M0.ev a ∈ Alg) (w : ℕ → ℂ)

lemma towerModel_lift (r : ℕ) (h : ∀ j < r + 1, Transcendental (Ef w j) (w j)) (c : PT β r) :
    (towerModel M0 h0 w (r + 1) h).1.val (lift P r c) =
      (towerModel M0 h0 w r fun j hj ↦ h j (by omega)).1.val c := by
  have e : (towerModel M0 h0 w (r + 1) h).1 = (towerModel M0 h0 w r fun j hj ↦ h j (by omega)).1.param
      (w r) (eval₂_ne_zero _ _ (towerModel M0 h0 w r _).2 (h r (by omega))) := rfl
  rw [e]
  refine (Model.param_val _ _ _ (lift P r c)).trans ?_
  simp [lift, Model.val]

lemma towerModel_up (r : ℕ) (h : ∀ j < r, Transcendental (Ef w j) (w j)) (b : β) :
    (towerModel M0 h0 w r h).1.val (up P r b) = M0.val b := by
  induction r with
  | zero => rfl
  | succ r ih => rw [up, towerModel_lift, ih]

lemma towerModel_gen (r : ℕ) (h : ∀ j < r, Transcendental (Ef w j) (w j)) {j : ℕ} (hj : j < r) :
    (towerModel M0 h0 w r h).1.val (gen P r j) = w j := by
  induction r with
  | zero => omega
  | succ r ih =>
    by_cases hjr : j = r
    · subst hjr
      have e : (towerModel M0 h0 w (j + 1) h).1 = (towerModel M0 h0 w j fun i hi ↦ h i (by omega)).1.param
          (w j) (eval₂_ne_zero _ _ (towerModel M0 h0 w j _).2 (h j (by omega))) := rfl
      rw [e]
      refine (Model.param_val _ _ _ (gen P (j + 1) j)).trans ?_
      simp [gen]
    · have : gen P (r + 1) j = lift P r (gen P r j) := by simp [gen, hjr]
      rw [this, towerModel_lift, ih _ (by omega)]

lemma towerModel_genPow (r : ℕ) (h : ∀ j < r, Transcendental (Ef w j) (w j)) {j : ℕ} (hj : j < r) (k : ℤ) :
    (towerModel M0 h0 w r h).1.val (genPow P r j k) = w j ^ k := by
  induction r with
  | zero => omega
  | succ r ih =>
    by_cases hjr : j = r
    · subst hjr
      have e : (towerModel M0 h0 w (j + 1) h).1 = (towerModel M0 h0 w j fun i hi ↦ h i (by omega)).1.param
          (w j) (eval₂_ne_zero _ _ (towerModel M0 h0 w j _).2 (h j (by omega))) := rfl
      rw [e]
      refine (Model.param_val _ _ _ (genPow P (j + 1) j k)).trans ?_
      cases k with
      | ofNat n => simp [genPow]
      | negSucc n => simp [genPow, zpow_negSucc]
    · have : genPow P (r + 1) j k = lift P r (genPow P r j k) := by simp [genPow, hjr]
      rw [this, towerModel_lift, ih _ (by omega)]

lemma towerModel_val_succ (r : ℕ) (h : ∀ j < r + 1, Transcendental (Ef w j) (w j))
    (c : PT β (r + 1)) :
    (towerModel M0 h0 w (r + 1) h).1.val c =
      (GPoly.toPoly (towerModel M0 h0 w r fun j hj ↦ h j (by omega)).1.R.M c.1).eval₂
          (towerModel M0 h0 w r fun j hj ↦ h j (by omega)).1.ev (w r) /
        (GPoly.toPoly (towerModel M0 h0 w r fun j hj ↦ h j (by omega)).1.R.M c.2).eval₂
          (towerModel M0 h0 w r fun j hj ↦ h j (by omega)).1.ev (w r) :=
  Model.param_val _ _ (eval₂_ne_zero _ _ (towerModel M0 h0 w r _).2 (h r (by omega))) c

lemma towerModel_down (r : ℕ) (h : ∀ j < r, Transcendental (Ef w j) (w j)) (c : PT β r) (b : β)
    (hd : down P r c = some b) : (towerModel M0 h0 w r h).1.val c = M0.val b := by
  induction r generalizing b with
  | zero => cases hd; rfl
  | succ r ih =>
    obtain ⟨n, d⟩ := c
    refine (towerModel_val_succ M0 h0 w r h (n, d)).trans ?_
    dsimp only
    simp only [down] at hd
    rw [← GPoly.toPoly_trim (O := (ops P r).O) _ n, ← GPoly.toPoly_trim (O := (ops P r).O) _ d]
    split at hd
    · rename_i _ _ h1
      cases hd
      rw [h1]; simp
    · rename_i _ _ a d' h1 h2
      rw [h1, h2]
      have := ih (fun j hj ↦ h j (by omega)) _ _ hd
      simp only [Model.val_mul, Model.val_inv] at this
      simpa [Model.val, div_eq_mul_inv] using this
    · cases hd

end

lemma towerModel_down1 (M0 : Model P) (h0 : ∀ a, M0.ev a ∈ Alg) (w : ℕ → ℂ) (r : ℕ)
    (h : ∀ j < r + 1, Transcendental (Ef w j) (w j)) (c : PT β (r + 1)) (b : PT β r)
    (hd : down1 P r c = some b) :
    (towerModel M0 h0 w (r + 1) h).1.val c =
      (towerModel M0 h0 w r fun j hj ↦ h j (by omega)).1.val b := by
  obtain ⟨n, d⟩ := c
  refine (towerModel_val_succ M0 h0 w r h (n, d)).trans ?_
  dsimp only
  simp only [down1] at hd
  rw [← GPoly.toPoly_trim (O := (ops P r).O) _ n, ← GPoly.toPoly_trim (O := (ops P r).O) _ d]
  split at hd
  · rename_i _ _ h1
    cases hd
    rw [h1]; simp
  · rename_i _ _ a d' h1 h2
    cases hd
    rw [h1, h2]
    have e := (towerModel M0 h0 w r fun j hj ↦ h j (by omega)).1.val_mul a ((ops P r).O.inv d')
    rw [Model.val_inv] at e
    simp only [Model.val] at e
    simp only [GPoly.toPoly_cons, GPoly.toPoly_nil, mul_zero, add_zero, eval₂_C, div_eq_mul_inv]
    rw [Model.val, e]
  · cases hd

lemma towerModel_downTo (M0 : Model P) (h0 : ∀ a, M0.ev a ∈ Alg) (w : ℕ → ℂ) (r : ℕ) :
    ∀ (k : ℕ) (h : ∀ j < r + k, Transcendental (Ef w j) (w j)) (c : PT β (r + k)) (b : PT β r),
      downTo P r k c = some b →
        (towerModel M0 h0 w (r + k) h).1.val c = (towerModel M0 h0 w r fun j hj ↦ h j (by omega)).1.val b
  | 0, h, c, b, hd => by cases hd; rfl
  | k + 1, h, c, b, hd => by
    simp only [downTo, Option.bind_eq_some_iff] at hd
    obtain ⟨c', h1, h2⟩ := hd
    refine (towerModel_down1 M0 h0 w (r + k) h c c' h1).trans ?_
    exact towerModel_downTo M0 h0 w r k _ c' b h2

lemma eval₂_toPoly (M : Model P) (v : ℂ) (p : GPoly β) :
    (GPoly.toPoly M.R.M p).eval₂ M.ev v = polyEval M.val p v := by
  induction p with
  | nil => simp [polyEval]
  | cons a p ih => simp [polyEval, Model.val, ih]

/-- **The value of a code** for given values `w` of the parameters, over an embedded `C`. -/
noncomputable def evalCode (M0 : Model P) (w : ℕ → ℂ) : (r : ℕ) → PT β r → ℂ
  | 0, b => M0.val b
  | r + 1, c => polyEval (evalCode M0 w r) c.1 (w r) / polyEval (evalCode M0 w r) c.2 (w r)

lemma towerModel_val_eq (M0 : Model P) (h0 : ∀ a, M0.ev a ∈ Alg) (w : ℕ → ℂ) :
    ∀ (r : ℕ) (h : ∀ j < r, Transcendental (Ef w j) (w j)) (c : PT β r),
      (towerModel M0 h0 w r h).1.val c = evalCode M0 w r c
  | 0, _, _ => rfl
  | r + 1, h, c => by
    refine (towerModel_val_succ M0 h0 w r h c).trans ?_
    rw [eval₂_toPoly, eval₂_toPoly]
    have := funext (towerModel_val_eq M0 h0 w r fun j hj ↦ h j (by omega))
    rw [this]
    rfl

lemma polyEval_congr {α : Type} {f g : α → ℂ} (hfg : ∀ a, f a = g a) (p : List α) (x : ℂ) :
    polyEval f p x = polyEval g p x := by
  rw [show f = g from funext hfg]

lemma evalCode_congr (M0 : Model P) {w w' : ℕ → ℂ} :
    ∀ (r : ℕ), (∀ j < r, w j = w' j) → ∀ c : PT β r, evalCode M0 w r c = evalCode M0 w' r c
  | 0, _, _ => rfl
  | r + 1, hw, c => by
    have ih := evalCode_congr M0 r fun j hj ↦ hw j (by omega)
    simp only [evalCode]
    rw [polyEval_congr ih, polyEval_congr ih, hw r (by omega)]

/-- Each value is transcendental over the earlier ones and the algebraic numbers, when the first
`N` values are algebraically independent over the algebraic numbers. -/
lemma transcendental_Ef {N : ℕ} (w : ℕ → ℂ) (hw : AlgebraicIndependent Alg fun j : Fin N ↦ w j)
    {r : ℕ} (hr : r < N) : Transcendental (Ef w r) (w r) := by
  let s : Set (Fin N) := {j | (j : ℕ) < r}
  have hi : (⟨r, hr⟩ : Fin N) ∉ s := fun h ↦ lt_irrefl r h
  have h1 := hw.transcendental_adjoin hi
  rw [← IntermediateField.transcendental_adjoin_iff] at h1
  have himg : (fun j : Fin N ↦ w j) '' s = w '' {j | j < r} := by
    ext x
    constructor
    · rintro ⟨j, hj, rfl⟩; exact ⟨j, hj, rfl⟩
    · rintro ⟨j, hj, rfl⟩; exact ⟨⟨j, by simp at hj; omega⟩, hj, rfl⟩
  rw [himg] at h1
  exact h1

/-! ### A coprime base as a family -/

lemma pw_ofFn : ∀ (B : List ℕ) (k : Fin B.length → ℤ),
    pw B (List.ofFn k) = ∏ i, (B.get i : ℚ) ^ k i
  | [], k => by simp [pw]
  | b :: B, k => by
    rw [List.ofFn_succ]
    show _ = ∏ i : Fin (B.length + 1), _
    rw [Fin.prod_univ_succ]
    have := pw_ofFn B (fun i ↦ k i.succ)
    simp only [pw, List.zipWith_cons_cons, List.prod_cons] at this ⊢
    rw [this]
    rfl

lemma okBase_pos {B : List ℕ} (hB : okBase B = true) {b : ℕ} (hb : b ∈ B) : 1 < b := by
  simp only [okBase, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hB
  exact hB.1 b hb

lemma okBase_indep {B : List ℕ} (hB : okBase B = true) (k : Fin B.length → ℤ)
    (h : ∏ i, (B.get i : ℚ) ^ k i = 1) : k = 0 := by
  rw [← pw_ofFn] at h
  have := pw_eq_one hB (by simp) h
  funext i
  exact this _ (List.mem_ofFn.2 ⟨i, rfl⟩)

/-! ### The meaning of the tower's codes -/

lemma adjoin_le_AC (S : Set ℂ) : (IntermediateField.adjoin Alg S).restrictScalars ℚ ≤ AC S := by
  rw [IntermediateField.restrictScalars_adjoin, IntermediateField.adjoin_le_iff]
  rintro x (hx | hx)
  · exact mem_AC_of_isAlgebraic (mem_algebraicClosure_iff.1 hx)
  · exact subset_AC S hx

/-! ### Derivations on the tower, for new logarithms -/

/-- A differential structure, held as data (not as an instance). -/
structure DS (K : Type*) [CommRing K] where
  d : Differential K

structure EulerData {r : ℕ} (M : Model (ops P r)) (wt : ℕ → ℕ) where
  D : DS M.K
  E : @CField (PT β r) M.K _ D.d (OW P wt r)
  sem_eq : ∀ a, @CField.sem _ _ _ D.d _ E a = M.R.M.sem a
  gen_d : ∀ j < r, D.d.deriv (M.R.M.sem (gen P r j)) = (wt j : M.K) * M.R.M.sem (gen P r j)

lemma gfrac_sem_congr {α K : Type*} [Field K] {D1 D2 : DS K} {O1 O2 : COps α}
    (M1 : @CField α K _ D1.d O1) (M2 : @CField α K _ D2.d O2)
    (h : ∀ a, @CField.sem _ _ _ D1.d _ M1 a = @CField.sem _ _ _ D2.d _ M2 a)
    (q : GFrac α) : @GFrac.sem α K _ D1.d O1 M1 q = @GFrac.sem α K _ D2.d O2 M2 q := by
  have hp : ∀ p : GPoly α, @GPoly.toPoly α K _ D1.d O1 M1 p = @GPoly.toPoly α K _ D2.d O2 M2 p := by
    intro p; induction p with
    | nil => rfl
    | cons a p ih => exact congrArg₂ (fun u v ↦ C u + X * v) (h a) ih
  simp only [GFrac.sem, hp]


/-- The Euler data of `C` itself. -/
def EulerData.base (M : Model P) (wt : ℕ → ℕ) : EulerData (r := 0) M wt where
  D := ⟨M.dif⟩
  E := M.R.M
  sem_eq _ := rfl
  gen_d j hj := absurd hj (Nat.not_lt_zero j)

section Euler

variable {r : ℕ} {M : Model (ops P r)} {wt : ℕ → ℕ}

/-- The weight polynomial `wt r · t`. -/
def wpoly (P : RischOps β) (wt : ℕ → ℕ) (r : ℕ) : GPoly (PT β r) :=
  [(ops P r).O.zero, (ops P r).O.natCast (wt r)]

/-- The derivation one level up. -/
noncomputable def EulerData.upD (E : EulerData M wt) : DS (RatFunc M.K) :=
  ⟨@ratFuncOfDeriv M.K _ E.D.d (@GPoly.toPoly _ _ _ E.D.d _ E.E (wpoly P wt r))⟩


lemma param_sem_X (v : ℂ) (hv : ∀ p : M.K[X], p ≠ 0 → p.eval₂ M.ev v ≠ 0) :
    (M.param v hv).R.M.sem (gen P (r + 1) r) = (RatFunc.X : RatFunc M.K) := by
  show GFrac.sem M.R.M _ = _
  simp [gen, GFrac.sem, M.R.M.sem_one, M.R.M.sem_zero]

lemma param_sem_lift (v : ℂ) (hv : ∀ p : M.K[X], p ≠ 0 → p.eval₂ M.ev v ≠ 0) (c : PT β r) :
    (M.param v hv).R.M.sem (lift P r c) = algebraMap M.K (RatFunc M.K) (M.R.M.sem c) := by
  show GFrac.sem M.R.M _ = _
  simp [lift, GFrac.sem, M.R.M.sem_one, RatFunc.algebraMap_C]

lemma EulerData.upD_X (E : EulerData M wt) :
    E.upD.d.deriv (RatFunc.X : RatFunc M.K) = (wt r : RatFunc M.K) * RatFunc.X := by
  let _ : Differential M.K := E.D.d
  refine (ratFuncOfDeriv_X _).trans ?_
  have h0 := @CField.sem_zero _ _ _ E.D.d _ E.E
  have h1 := @CField.sem_natCast _ _ _ E.D.d _ E.E (wt r)
  simp only [wpoly, GPoly.toPoly_cons, GPoly.toPoly_nil, h0, h1, map_zero, zero_add, mul_zero,
    add_zero]
  rw [map_mul, RatFunc.algebraMap_X, C_eq_natCast, map_natCast, mul_comm]

lemma EulerData.upD_C (E : EulerData M wt) (c : M.K) :
    E.upD.d.deriv (algebraMap M.K (RatFunc M.K) c) = algebraMap M.K (RatFunc M.K) (E.D.d.deriv c) := by
  let _ : Differential M.K := E.D.d
  let _ := E.upD.d
  have := (differentialAlgebra_ratFuncOfDeriv (@GPoly.toPoly _ _ _ E.D.d _ E.E (wpoly P wt r))).deriv_algebraMap c
  exact this

/-- **The Euler data one level up.** -/
noncomputable def EulerData.param (E : EulerData M wt) (v : ℂ)
    (hv : ∀ p : M.K[X], p ≠ 0 → p.eval₂ M.ev v ≠ 0) :
    EulerData (r := r + 1) (M.param v hv) wt :=
  let N := @CField.monomial (PT β r) M.K _ E.D.d (OW P wt r) E.E (wpoly P wt r)
  have hs : ∀ q, GFrac.sem M.R.M q = @GFrac.sem _ _ _ E.D.d _ E.E q := fun q ↦
    (gfrac_sem_congr (D1 := ⟨M.dif⟩) M.R.M E.E (fun a ↦ (E.sem_eq a).symm) q)
  { D := E.upD
    E := @CField.mk _ _ _ E.upD.d (OW P wt (r + 1)) (M.param v hv).R.M.sem (M.param v hv).R.M.sem_zero (M.param v hv).R.M.sem_one
      (M.param v hv).R.M.sem_add (M.param v hv).R.M.sem_neg (M.param v hv).R.M.sem_mul (M.param v hv).R.M.sem_inv
      (fun a ↦ (hs _).trans ((@CField.sem_deriv _ _ _ E.upD.d _ N a).trans
        (congrArg E.upD.d.deriv (hs a).symm)))
      (M.param v hv).R.M.sem_natCast (M.param v hv).R.M.isZero_iff
    sem_eq := fun _ ↦ rfl
    gen_d := by
      intro j hj
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
      · have e : gen P (r + 1) j = lift P r (gen P r j) := by simp [gen, hj.ne]
        rw [e, param_sem_lift]
        refine (E.upD_C _).trans ?_
        rw [E.gen_d j hj, map_mul, map_natCast]
        rfl
      · rw [param_sem_X]
        exact E.upD_X }


end Euler

section EulerTower

variable (M0 : Model P) (h0 : ∀ a, M0.ev a ∈ Alg) (w : ℕ → ℂ) (wt : ℕ → ℕ)

/-- The Euler data of the embedded tower. -/
noncomputable def eulerTower : (r : ℕ) → (h : ∀ j < r, Transcendental (Ef w j) (w j)) →
    EulerData (towerModel M0 h0 w r h).1 wt
  | 0, _ => EulerData.base M0 wt
  | r + 1, h => (eulerTower r fun j hj ↦ h j (by omega)).param (w r)
      (eval₂_ne_zero _ (Ef w r) (towerModel M0 h0 w r fun j hj ↦ h j (by omega)).2 (h r (by omega)))

end EulerTower

/-! ### Logarithmic derivatives -/

section LogDeriv

variable {r : ℕ} {M : Model (ops P r)} {wt : ℕ → ℕ}

/-- Logarithmic derivatives of a multiplicative relation `∏ xₖ^Gₖ = ρ ∏ gⱼ^nⱼ`, for `gⱼ′ = wⱼ gⱼ`. -/
lemma logDeriv_rel {K ι κ : Type*} [Field K] [Differential K] [CharZero K] (s : Finset ι) (t : Finset κ)
    (x : ι → K) (G : ι → ℤ) (g : κ → K) (n : κ → ℤ) (w : κ → ℕ) (ρ : ℚ) (hx : ∀ k ∈ s, x k ≠ 0)
    (hg : ∀ j ∈ t, g j ≠ 0) (hρ : (ρ : K) ≠ 0) (hd : ∀ j ∈ t, (g j)′ = w j * g j)
    (h : ∏ k ∈ s, x k ^ G k = (ρ : K) * ∏ j ∈ t, g j ^ n j) :
    ∑ k ∈ s, (G k : K) * Differential.logDeriv (x k) = ((∑ j ∈ t, n j * w j : ℤ) : K) := by
  have hl := congrArg Differential.logDeriv h
  rw [Differential.logDeriv_prod _ _ _ fun k hk ↦ zpow_ne_zero _ (hx k hk),
    Differential.logDeriv_mul _ _ hρ (Finset.prod_ne_zero_iff.2 fun j hj ↦ zpow_ne_zero _ (hg j hj)),
    (Differential.logDeriv_eq_zero _).2 (deriv_ratCast ρ), zero_add,
    Differential.logDeriv_prod _ _ _ fun j hj ↦ zpow_ne_zero _ (hg j hj)] at hl
  simp only [logDeriv_zpowZ] at hl
  rw [hl, Int.cast_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [Differential.logDeriv, hd j hj, mul_div_cancel_right₀ _ (hg j hj)]
  push_cast; rfl

/-- The semantics of `logD`. -/
lemma EulerData.sem_logD (E : EulerData M wt) (y : PT β r) :
    M.R.M.sem (logD P wt r y) = E.D.d.deriv (M.R.M.sem y) / M.R.M.sem y := by
  have h1 := @CField.sem_deriv _ _ _ E.D.d _ E.E
  have h2 := @CField.sem_mul _ _ _ E.D.d _ E.E
  have h3 := @CField.sem_inv _ _ _ E.D.d _ E.E
  rw [← E.sem_eq, logD, div_eq_mul_inv]
  erw [h2, h1, h3, E.sem_eq y]

lemma EulerData.sem_dW (E : EulerData M wt) (y : PT β r) :
    M.R.M.sem (dW P wt r y) = E.D.d.deriv (M.R.M.sem y) := by
  have h1 := @CField.sem_deriv _ _ _ E.D.d _ E.E
  rw [← E.sem_eq]
  erw [h1, E.sem_eq y]

/-- **A multiplicative relation among codes, modulo `C` and monomials, gives a linear relation among
their `logRow`s**, when the first `m` parameters are not in the monomial. -/
lemma EulerData.rel {i m : ℕ} (E : EulerData M (unitWt i)) (hi : i < r) (N : ℕ) (x : ℕ → PT β r)
    (G : ℕ → ℤ) (n : ℕ → ℤ) (ρ : ℚ) (hn : i < m → n i = 0)
    (hx : ∀ k < N, M.R.M.sem (x k) ≠ 0) (hg : ∀ j < r, M.R.M.sem (gen P r j) ≠ 0)
    (hρ : (ρ : M.K) ≠ 0)
    (h : ∏ k ∈ Finset.range N, (M.R.M.sem (x k)) ^ (G k) =
      (ρ : M.K) * ∏ j ∈ Finset.range r, (M.R.M.sem (gen P r j)) ^ (n j)) :
    ∑ k ∈ Finset.range N, (G k : M.K) * M.R.M.sem (logRow P m r i (x k)) = 0 := by
  have hl : ∑ k ∈ Finset.range N, (G k : M.K) * M.R.M.sem (logD P (unitWt i) r (x k)) = (n i : M.K) := by
    simp only [E.sem_logD]
    refine (@logDeriv_rel _ _ _ _ E.D.d _ _ _ _ G _ n (unitWt i) ρ
      (fun k hk ↦ hx k (Finset.mem_range.1 hk)) (fun j hj ↦ hg j (Finset.mem_range.1 hj)) hρ
      (fun j hj ↦ E.gen_d j (Finset.mem_range.1 hj)) h).trans ?_
    congr 1
    rw [Finset.sum_eq_single i (fun j _ hj ↦ by simp [unitWt, hj])
      (fun h ↦ absurd (Finset.mem_range.2 hi) h)]
    simp [unitWt]
  unfold logRow
  split_ifs with him
  · rw [hl, hn him, Int.cast_zero]
  · have hd := congrArg E.D.d.deriv hl
    rw [Derivation.map_intCast, map_sum] at hd
    rw [← hd]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Derivation.leibniz, Derivation.map_intCast, smul_zero, add_zero, smul_eq_mul, E.sem_dW]

end LogDeriv

namespace Tower

variable (T : Tower β) (ω : ℕ → ℂ)

/-- The value `Σᵢ vᵢ ωᵢ` of a vector of coordinates. -/
noncomputable def bval (v : List ℚ) : ℂ := ∑ i ∈ Finset.range T.dim, (v.getD i 0 : ℂ) * ω i

/-- The values of the parameters below the upper exponentials: `log bⱼ`, then `πi` if it is one,
then `exp βₖ`. -/
noncomputable def wv0 (j : ℕ) : ℂ :=
  if j < T.logB.length then Complex.log (T.logB.getD j 0)
  else if T.pi ∧ j = T.logB.length then Real.pi * Complex.I
  else Complex.exp (T.bval ω (T.expB.getD (j - T.np) []))

/-- **What a tower needs to mean what it says**, about its base `C` embedded by `M0` with the
rational coordinates taken in the algebraic numbers `ωᵢ`: a coprime base, a root of the right value,
`ℚ`-linearly independent `βₖ`, and upper exponents independent modulo the others. -/
structure Sound (M0 : Model T.P) : Prop where
  alg : ∀ a, M0.ev a ∈ Alg
  ω_alg : ∀ i, IsAlgebraic ℚ (ω i)
  ofCoords : ∀ v : List ℚ, v.length ≤ T.dim →
    M0.val (T.ofCoords v) = ∑ i ∈ Finset.range T.dim, (v.getD i 0 : ℂ) * ω i
  expLen : ∀ v ∈ T.expB, v.length ≤ T.dim
  root : ∀ t ∈ T.roots, 0 < t.2.1 ∧ M0.val t.2.2 = Complex.exp (Complex.log t.1 / t.2.1)
  /-- the balls of the other generators -/
  xg : ∀ g ∈ T.xg, g.2.2.To (M0.val g.2.1)
  imag : ∀ ι, T.imag = some ι → M0.val ι = Complex.I
  /-- `C` is real when its roots are those of positive rationals -/
  val_real : (∀ t ∈ T.roots, 0 < t.1) → ∀ b, (M0.val b).im = 0
  base : okBase T.logB = true
  indep : LinearIndependent ℚ fun k : Fin T.expB.length ↦ T.bval ω (T.expB.get k)
  up : T.upOk = true
  logs : logsOk T.P T.np T.r1 T.logL = true

variable {T ω} {M0 : Model T.P}

lemma bval_alg (hs : T.Sound ω M0) (v : List ℚ) : IsAlgebraic ℚ (T.bval ω v) := by
  rw [← mem_algebraicClosure_iff]
  exact IntermediateField.sum_mem _ fun i _ ↦ mul_mem
    (mem_algebraicClosure_iff.2 (isAlgebraic_ratCast _)) (mem_algebraicClosure_iff.2 (hs.ω_alg i))

lemma Sound.hb0 (hs : T.Sound ω M0) (i : Fin T.logB.length) : 0 < T.logB.get i := by
  have := okBase_pos hs.base (List.get_mem _ i); omega

/-- The logarithm-type parameters. -/
noncomputable def logsT (T : Tower β) : Fin T.np → ℂ := logsP (fun i ↦ T.logB.get i) T.pi

/-- The parameters below the upper exponentials, as a family. -/
lemma wv0_eq (j : Fin (T.np + T.expB.length)) :
    T.wv0 ω j = Fin.append T.logsT (fun k ↦ Complex.exp (T.bval ω (T.expB.get k))) j := by
  refine Fin.addCases (fun i ↦ ?_) (fun k ↦ ?_) j
  · rw [Fin.append_left, logsT]
    erw [logsP_apply]
    have hi : (i : ℕ) < T.np := i.2
    simp only [Fin.val_castAdd, wv0]
    by_cases h : (i : ℕ) < T.logB.length
    · simp [h, List.getD_eq_getElem]
    · have hpi : T.pi = true := by
        by_contra hp; simp [np, hp] at hi; omega
      have he : (i : ℕ) = T.logB.length := by simp [np, hpi] at hi; omega
      simp [h, hpi, he]
  · rw [Fin.append_right]
    have h1 : ¬ T.np + (k : ℕ) < T.logB.length := by simp [np]; omega
    have h2 : ¬ (T.pi = true ∧ T.np + (k : ℕ) = T.logB.length) := by
      rintro ⟨hp, he⟩; simp [np, hp] at he; omega
    simp [wv0, h1, h2]

/-- **The parameters below the upper exponentials are independent** (assuming Schanuel). -/
theorem Sound.trans0 (hs : T.Sound ω M0) (hS : Statement) :
    ∀ j < T.r0, Transcendental (Ef (T.wv0 ω) j) (T.wv0 ω j) := by
  intro j hj
  refine transcendental_Ef (N := T.np + T.expB.length + 0) _ ?_ hj
  have hQ := algebraicIndependent_of_logs hS T.logsT (logsP_hA _ hs.hb0 _)
    (logsP_hB _ hs.hb0 (okBase_indep hs.base) _) (logsP_hC _ hs.hb0 _) _ hs.indep
    (fun k ↦ bval_alg hs _) Fin.elim0 (fun i ↦ i.elim0) (fun _ _ _ _ ↦ funext fun i ↦ i.elim0)
  convert hQ.extendScalars Alg using 1
  funext i
  refine Fin.addCases (fun i ↦ ?_) (fun k ↦ k.elim0) i
  rw [Fin.append_left]
  exact wv0_eq i

/-- The values of the upper exponents. -/
noncomputable def uval (T : Tower β) (ω : ℕ → ℂ) (M0 : Model T.P) (i : ℕ) : ℂ :=
  evalCode M0 (T.wv0 ω) T.r0 (T.upL.getD i (ops T.P T.r0).O.zero)

/-- The values of the parameters below the upper logarithms. -/
noncomputable def wv1 (T : Tower β) (ω : ℕ → ℂ) (M0 : Model T.P) (j : ℕ) : ℂ :=
  if j < T.r0 then T.wv0 ω j else Complex.exp (T.uval ω M0 (j - T.r0))

lemma upL_length : T.upL.length = T.upB.length := rfl

lemma flatE_length' : T.flatE.length = T.np + T.expB.length + T.upB.length := by
  unfold flatE
  erw [List.length_append, List.length_append]
  simp [upL_length]

lemma flatE_length : T.flatE.length = T.r0 + T.upB.length := flatE_length'

lemma flatE_low_length :
    ((List.range T.np).map (gen T.P T.r0) ++ T.expB.map (fun v ↦ up T.P T.r0 (T.ofCoords v))).length =
      T.r0 := by
  erw [List.length_append]
  simp [r0]

lemma flatE_getD_lt {j : ℕ} (hj : j < T.np) :
    T.flatE.getD j (ops T.P T.r0).O.zero = gen T.P T.r0 j := by
  rw [flatE, List.append_assoc, List.getD_append _ _ _ _ (by simpa using hj),
    List.getD_eq_getElem _ _ (by simpa using hj)]
  simp

lemma flatE_getD_mid {k : ℕ} (hk : k < T.expB.length) :
    T.flatE.getD (T.np + k) (ops T.P T.r0).O.zero =
      up T.P T.r0 (T.ofCoords (T.expB.get ⟨k, hk⟩)) := by
  rw [flatE, List.append_assoc, List.getD_append_right _ _ _ _ (by simp),
    List.getD_append _ _ _ _ (by simpa using hk)]
  simp [List.getElem?_eq_getElem hk]

lemma flatE_getD_up {i : ℕ} (hi : i < T.upB.length) :
    T.flatE.getD (T.r0 + i) (ops T.P T.r0).O.zero = T.upL.getD i (ops T.P T.r0).O.zero := by
  rw [flatE, List.getD_append_right _ _ _ _ (by rw [flatE_low_length]; omega)]
  congr 1
  rw [flatE_low_length]; omega

/-- The field of the parameters below the upper exponentials, embedded. -/
noncomputable def Mr0 (hs : T.Sound ω M0) (hS : Statement) :=
  towerModel M0 hs.alg (T.wv0 ω) T.r0 (hs.trans0 hS)

/-- The exponents, as a family: `log bⱼ`, `πi`, `βₖ`, `uᵢ`. -/
noncomputable def flatFam (T : Tower β) (ω : ℕ → ℂ) (M0 : Model T.P) :
    Fin (T.np + T.expB.length + T.upB.length) → ℂ :=
  Fin.append (Fin.append T.logsT fun k ↦ T.bval ω (T.expB.get k)) fun i ↦ T.uval ω M0 i

lemma flat_val (hs : T.Sound ω M0) (hS : Statement) (j : Fin (T.np + T.expB.length + T.upB.length)) :
    (Mr0 hs hS).1.val (T.flatE.getD j (ops T.P T.r0).O.zero) = T.flatFam ω M0 j := by
  refine Fin.addCases (fun j ↦ ?_) (fun i ↦ ?_) j
  · refine Fin.addCases (fun i ↦ ?_) (fun k ↦ ?_) j
    · simp only [Fin.val_castAdd, flatFam, Fin.append_left]
      rw [flatE_getD_lt i.2, Mr0, towerModel_gen _ _ _ _ _ (by simp [r0]; omega)]
      have := wv0_eq (T := T) (ω := ω) (Fin.castAdd T.expB.length i)
      rw [Fin.append_left] at this
      exact this
    · simp only [Fin.val_castAdd, Fin.val_natAdd, flatFam, Fin.append_left, Fin.append_right]
      rw [flatE_getD_mid k.2, Mr0, towerModel_up, hs.ofCoords _ (hs.expLen _ (List.get_mem _ _))]
      rfl
  · simp only [Fin.val_natAdd, flatFam, Fin.append_right]
    rw [show T.np + T.expB.length + (i : ℕ) = T.r0 + i from rfl, flatE_getD_up i.2, Mr0,
      towerModel_val_eq]
    rfl

lemma Sound.hu (hs : T.Sound ω M0) (hS : Statement) (i : Fin T.upB.length) :
    T.uval ω M0 i ∈ AC (range (Fin.append T.logsT fun k ↦ Complex.exp (T.bval ω (T.expB.get k)))) := by
  have h1 : T.uval ω M0 i ∈ Ef (T.wv0 ω) T.r0 := by
    rw [uval, ← towerModel_val_eq M0 hs.alg _ _ (hs.trans0 hS)]
    exact (towerModel M0 hs.alg (T.wv0 ω) T.r0 (hs.trans0 hS)).2 _
  have h2 := adjoin_le_AC (T.wv0 ω '' {j | j < T.r0}) h1
  refine AC_mono ?_ h2
  rintro _ ⟨j, hj, rfl⟩
  exact ⟨⟨j, hj⟩, (wv0_eq ⟨j, hj⟩).symm⟩

lemma upOk_spec (h : T.upOk = true) :
    ∀ v ∈ (ops T.P T.r0).ratNull T.flatE.length [T.flatE], ∀ i < T.upB.length,
      v.getD (T.r0 + i) 0 = 0 := by
  intro v hv i hi
  have h0 : T.upB.isEmpty = false := by cases h : T.upB <;> simp_all
  simp only [upOk, h0, Bool.false_or, List.all_eq_true, List.mem_range, beq_iff_eq] at h
  exact h v hv i hi

/-- **The upper exponents are independent modulo the others**, as complex numbers. -/
lemma Sound.hrel (hs : T.Sound ω M0) (hS : Statement) (c : Fin T.np → ℚ) (d : Fin T.expB.length → ℚ)
    (e : Fin T.upB.length → ℚ)
    (h : ∑ i, (c i : ℂ) * T.logsT i + ∑ k, (d k : ℂ) * T.bval ω (T.expB.get k) +
      ∑ i, (e i : ℂ) * T.uval ω M0 i = 0) : e = 0 := by
  set N := T.np + T.expB.length + T.upB.length
  let g : Fin N → ℚ := Fin.append (Fin.append c d) e
  have hg : ∑ j : Fin N, (g j : ℂ) * T.flatFam ω M0 j = 0 := by
    rw [Fin.sum_univ_add, Fin.sum_univ_add]
    simpa [g, flatFam] using h
  let x : ℕ → ℚ := fun j ↦ if hj : j < N then g ⟨j, hj⟩ else 0
  have hN : T.flatE.length = N := by rw [flatE_length]; rfl
  let M := (Mr0 hs hS).1
  have spec := M.R.ratNull_spec T.flatE.length [T.flatE]
  obtain ⟨z, hz⟩ := spec.2 x (by
    intro ρ hρ
    simp only [List.map_cons, List.map_nil, List.mem_singleton] at hρ
    subst hρ
    apply M.ev.injective
    rw [map_zero, ratApp, map_sum, hN, Finset.sum_range]
    refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans ((Finset.sum_congr rfl fun j _ ↦ mul_comm _ _).trans hg)
    have e1 : (T.flatE.map M.R.M.sem).getD j 0 = M.R.M.sem (T.flatE.getD j (ops T.P T.r0).O.zero) := by
      rw [← M.R.M.sem_zero, List.getD_map]
    rw [map_mul, e1, map_ratCast]
    have := flat_val hs hS j
    simp only [Model.val] at this
    rw [this]
    simp [x, j.2])
  funext i
  have hi : T.r0 + i < N := by simp [N, r0]
  have := hz (T.r0 + i) (by rw [hN]; exact hi)
  have hx : x (T.r0 + i) = e i := by
    simp only [x, hi, dite_true, g]
    have : (⟨T.r0 + i, hi⟩ : Fin N) = Fin.natAdd (T.np + T.expB.length) i := rfl
    rw [this, Fin.append_right]
  rw [hx] at this
  rw [this, Pi.zero_apply]
  refine Finset.sum_eq_zero fun l hl ↦ ?_
  rw [Finset.mem_range] at hl
  rw [List.getD_eq_getElem _ _ hl,
    upOk_spec hs.up _ (List.getElem_mem _) i i.2, mul_zero]

/-- The parameters below the upper logarithms, as a family. -/
lemma wv1_fam : (fun i : Fin (T.np + T.expB.length + T.upB.length) ↦ T.wv1 ω M0 i) =
    Fin.append (Fin.append T.logsT fun k ↦ Complex.exp (T.bval ω (T.expB.get k)))
      fun i ↦ Complex.exp (T.uval ω M0 i) := by
  funext i
  refine Fin.addCases (fun i ↦ ?_) (fun k ↦ ?_) i
  · rw [Fin.append_left, ← wv0_eq]
    simp [wv1, r0, i.2]
  · rw [Fin.append_right]
    simp [wv1, r0]

/-- **The parameters below the upper logarithms are independent** (assuming Schanuel). -/
theorem Sound.trans1 (hs : T.Sound ω M0) (hS : Statement) :
    ∀ j < T.r1, Transcendental (Ef (T.wv1 ω M0) j) (T.wv1 ω M0 j) := by
  intro j hj
  refine transcendental_Ef (N := T.np + T.expB.length + T.upB.length) _ ?_ hj
  have hQ := algebraicIndependent_of_logs hS T.logsT (logsP_hA _ hs.hb0 _)
    (logsP_hB _ hs.hb0 (okBase_indep hs.base) _) (logsP_hC _ hs.hb0 _) _ hs.indep
    (fun k ↦ bval_alg hs _) (fun i ↦ T.uval ω M0 i) (hs.hu hS) (fun c d e h ↦ hs.hrel hS c d e h)
  convert hQ.extendScalars Alg using 1
  exact wv1_fam

/-- The values of the arguments of the upper logarithms. -/
noncomputable def lval (T : Tower β) (ω : ℕ → ℂ) (M0 : Model T.P) (k : ℕ) : ℂ :=
  evalCode M0 (T.wv1 ω M0) T.r1 (T.logL.getD k (ops T.P T.r1).O.zero)

/-- The values of all the parameters. -/
noncomputable def wv (T : Tower β) (ω : ℕ → ℂ) (M0 : Model T.P) (j : ℕ) : ℂ :=
  if j < T.r1 then T.wv1 ω M0 j else Complex.log (T.lval ω M0 (j - T.r1))

lemma wv_lt {j : ℕ} (hj : j < T.r1) : T.wv ω M0 j = T.wv1 ω M0 j := by simp [wv, hj]

lemma wv_lt0 {j : ℕ} (hj : j < T.r0) : T.wv ω M0 j = T.wv0 ω j := by
  rw [wv_lt (by simp [r1]; omega)]; simp [wv1, hj]

/-- The tower below the upper logarithms, embedded. -/
noncomputable def Mr1 (hs : T.Sound ω M0) (hS : Statement) :=
  towerModel M0 hs.alg (T.wv1 ω M0) T.r1 (hs.trans1 hS)

lemma lval_eq (hs : T.Sound ω M0) (hS : Statement) (k : ℕ) :
    T.lval ω M0 k = (Mr1 hs hS).1.val (T.logL.getD k (ops T.P T.r1).O.zero) := by
  rw [lval, Mr1, towerModel_val_eq]

/-- The relations that the check `logsOk` rules out. -/
lemma logsOk_zero (hs : T.Sound ω M0) (hS : Statement) (x : ℕ → ℚ)
    (hx : ∀ i < T.r1, ∑ j ∈ Finset.range T.logW.length, (x j : (Mr1 hs hS).1.K) *
      (Mr1 hs hS).1.R.M.sem (logRow T.P T.np T.r1 i (T.logL.getD j (ops T.P T.r1).O.zero)) = 0) :
    ∀ j < T.logW.length, x j = 0 := by
  set M := (Mr1 hs hS).1
  set rows := (List.range T.r1).map fun i ↦ T.logL.map (logRow T.P T.np T.r1 i)
  have spec := M.R.ratNull_spec T.logL.length rows
  obtain ⟨z, hz⟩ := spec.2 x (by
    intro ρ hρ
    obtain ⟨row, hrow, rfl⟩ := List.mem_map.1 hρ
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hrow
    rw [ratApp]
    refine (Finset.sum_congr rfl fun j hj ↦ ?_).trans ((Finset.sum_congr rfl fun j _ ↦ mul_comm _ _).trans
      (hx i (List.mem_range.1 hi)))
    have hj' : j < T.logL.length := Finset.mem_range.1 hj
    rw [List.getD_eq_getElem _ _ (by simpa using hj'), List.getD_eq_getElem _ _ hj']
    simp)
  intro j hj
  rw [hz j hj]
  refine Finset.sum_eq_zero fun l hl ↦ ?_
  have hok := hs.logs
  have h0 : T.logL.isEmpty = false := by
    rw [List.isEmpty_eq_false_iff, ← List.length_pos_iff]; exact Nat.zero_lt_of_lt hj
  simp only [logsOk, h0, Bool.false_or, List.all_eq_true, List.mem_range, beq_iff_eq] at hok
  rw [List.getD_eq_getElem _ _ (Finset.mem_range.1 hl), hok _ (List.getElem_mem _) j hj, mul_zero]

lemma lval_ne_zero (hs : T.Sound ω M0) (hS : Statement) {k : ℕ} (hk : k < T.logW.length) :
    T.lval ω M0 k ≠ 0 := by
  intro h0
  rw [lval_eq hs hS, Model.val, map_eq_zero_iff _ (Mr1 hs hS).1.ev.injective] at h0
  have := logsOk_zero hs hS (fun j ↦ if j = k then 1 else 0) (by
    intro i _
    rw [Finset.sum_eq_single k (fun j _ hj ↦ by simp [hj]) (fun h ↦ absurd (Finset.mem_range.2 hk) h)]
    simp only [ite_true, Rat.cast_one, one_mul]
    have E := eulerTower M0 hs.alg (T.wv1 ω M0) (unitWt i) T.r1 (hs.trans1 hS)
    have h1 : (Mr1 hs hS).1.R.M.sem (logD T.P (unitWt i) T.r1 (T.logL.getD k (ops T.P T.r1).O.zero)) = 0 := by
      refine (E.sem_logD _).trans ?_
      erw [h0, div_zero]; rfl
    unfold logRow
    split_ifs
    · exact h1
    · refine (E.sem_dW _).trans ?_
      erw [h1, map_zero]; rfl) k hk
  simp at this

/-- `exp` of the exponents: `bⱼ`, `−1`, or the parameter. -/
noncomputable def qv (T : Tower β) (j : ℕ) : ℚ := if j < T.logB.length then (T.logB.getD j 0 : ℚ) else -1

lemma qv_ne_zero (hs : T.Sound ω M0) (j : ℕ) : T.qv j ≠ 0 := by
  unfold qv
  split_ifs with h
  · have := hs.hb0 ⟨j, h⟩
    simp only [List.get_eq_getElem] at this
    rw [List.getD_eq_getElem _ _ h]
    exact_mod_cast this.ne'
  · norm_num

lemma exp_flatFam (hs : T.Sound ω M0) (j : Fin (T.np + T.expB.length + T.upB.length)) :
    Complex.exp (T.flatFam ω M0 j) = if (j : ℕ) < T.np then ((T.qv j : ℚ) : ℂ) else T.wv1 ω M0 j := by
  obtain ⟨j, hj⟩ := j
  by_cases hnp : j < T.np
  · have : (⟨j, hj⟩ : Fin (T.np + T.expB.length + T.upB.length)) =
        Fin.castAdd _ (Fin.castAdd _ ⟨j, hnp⟩) := rfl
    rw [this, flatFam, Fin.append_left, Fin.append_left, logsT]
    erw [logsP_apply]
    simp only [Fin.val_castAdd, hnp, ite_true, qv]
    by_cases hn : j < T.logB.length
    · simp only [hn, dite_true, ite_true]
      rw [Complex.exp_log (by
        have := hs.hb0 ⟨j, hn⟩
        exact_mod_cast this.ne')]
      simp [List.getElem?_eq_getElem hn]
    · simp [hn, Complex.exp_pi_mul_I]
  · simp only [hnp, ite_false]
    obtain ⟨k, rfl⟩ : ∃ k, j = T.np + k := ⟨j - T.np, by omega⟩
    by_cases hkm : k < T.expB.length
    · have : (⟨T.np + k, hj⟩ : Fin (T.np + T.expB.length + T.upB.length)) =
          Fin.castAdd _ (Fin.natAdd _ ⟨k, hkm⟩) := rfl
      rw [this, flatFam, Fin.append_left, Fin.append_right]
      have h1 : T.np + k < T.r0 := by simp [r0]; omega
      have := wv0_eq (T := T) (ω := ω) (Fin.natAdd _ ⟨k, hkm⟩)
      rw [Fin.append_right] at this
      simp only [wv1, h1, ite_true]
      exact this.symm
    · obtain ⟨i, rfl⟩ : ∃ i, k = T.expB.length + i := ⟨k - T.expB.length, by omega⟩
      have hi : i < T.upB.length := by omega
      have : (⟨T.np + (T.expB.length + i), hj⟩ : Fin (T.np + T.expB.length + T.upB.length)) =
          Fin.natAdd _ ⟨i, hi⟩ := by ext; simp; omega
      rw [this, flatFam, Fin.append_right]
      have h1 : ¬ T.np + (T.expB.length + i) < T.r0 := by simp [r0]
      simp only [wv1, h1, ite_false]
      congr 2
      simp [r0]; omega

/-- **The upper logarithms are independent modulo the exponents** (assuming Schanuel). -/
lemma Sound.hrelL (hs : T.Sound ω M0) (hS : Statement)
    (a : Fin (T.np + T.expB.length + T.upB.length) → ℚ) (g : Fin T.logW.length → ℚ)
    (h : ∑ i, (a i : ℂ) * T.flatFam ω M0 i + ∑ k, (g k : ℂ) * Complex.log (T.lval ω M0 k) = 0) :
    g = 0 := by
  obtain ⟨N1, hN1, A, hA⟩ := exists_int_multiple a
  obtain ⟨N2, hN2, G, hG⟩ := exists_int_multiple g
  let fam : ℕ → ℂ := fun j ↦ if hj : j < (T.np + T.expB.length + T.upB.length) then T.flatFam ω M0 ⟨j, hj⟩ else 0
  let An : ℕ → ℤ := fun j ↦ if hj : j < (T.np + T.expB.length + T.upB.length) then N2 * A ⟨j, hj⟩ else 0
  let Gn : ℕ → ℤ := fun k ↦ if hk : k < T.logW.length then N1 * G ⟨k, hk⟩ else 0
  -- an integer relation
  have hint : ∑ j ∈ Finset.range (T.np + T.expB.length + T.upB.length), (An j : ℂ) * fam j +
      ∑ k ∈ Finset.range T.logW.length, (Gn k : ℂ) * Complex.log (T.lval ω M0 k) = 0 := by
    have h' := congrArg (fun t ↦ ((N1 * N2 : ℕ) : ℂ) * t) h
    simp only [mul_zero, mul_add, Finset.mul_sum] at h'
    rw [← h', Finset.sum_range, Finset.sum_range]
    congr 1 <;> refine Finset.sum_congr rfl fun i _ ↦ ?_
    · simp only [An, fam, i.2, dite_true, Fin.eta]
      have e : ((A i : ℤ) : ℂ) = (N1 : ℂ) * (a i : ℂ) := by exact_mod_cast (hA i).symm
      push_cast; rw [e]; ring
    · simp only [Gn, i.2, dite_true, Fin.eta]
      have e : ((G i : ℤ) : ℂ) = (N2 : ℂ) * (g i : ℂ) := by exact_mod_cast (hG i).symm
      push_cast; rw [e]; ring
  -- exponentiated
  let cq : ℕ → ℚ := fun j ↦ if j < T.np then T.qv j ^ An j else 1
  let en : ℕ → ℤ := fun j ↦ if j < T.np then 0 else An j
  have hexpj : ∀ j ∈ Finset.range (T.np + T.expB.length + T.upB.length), Complex.exp ((An j : ℂ) * fam j) =
      ((cq j : ℚ) : ℂ) * T.wv1 ω M0 j ^ en j := by
    intro j hj
    have hj' : j < (T.np + T.expB.length + T.upB.length) := Finset.mem_range.1 hj
    rw [Complex.exp_int_mul]
    have := exp_flatFam (T := T) (ω := ω) (M0 := M0) hs ⟨j, hj'⟩
    simp only [fam, hj', dite_true]
    rw [this]
    by_cases hnp : j < T.np <;> simp [cq, en, hnp]
  have hexp := congrArg Complex.exp hint
  rw [Complex.exp_zero, Complex.exp_add, Complex.exp_sum, Complex.exp_sum,
    Finset.prod_congr rfl hexpj, Finset.prod_mul_distrib] at hexp
  have hlog : ∀ k ∈ Finset.range T.logW.length, Complex.exp ((Gn k : ℂ) * Complex.log (T.lval ω M0 k)) =
      T.lval ω M0 k ^ Gn k := fun k hk ↦ by
    rw [Complex.exp_int_mul, Complex.exp_log (lval_ne_zero hs hS (Finset.mem_range.1 hk))]
  rw [Finset.prod_congr rfl hlog] at hexp
  have hw0 : ∀ j < T.r1, T.wv1 ω M0 j ≠ 0 := fun j hj h0 ↦
    hs.trans1 hS j hj (h0 ▸ isAlgebraic_zero)
  have hρ0 : (∏ j ∈ Finset.range (T.np + T.expB.length + T.upB.length), cq j) ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ ↦ by
    simp only [cq]; split_ifs
    · exact zpow_ne_zero _ (qv_ne_zero hs j)
    · exact one_ne_zero
  have hP : (∏ j ∈ Finset.range (T.np + T.expB.length + T.upB.length), T.wv1 ω M0 j ^ en j) ≠ 0 := Finset.prod_ne_zero_iff.2
    fun j hj ↦ zpow_ne_zero _ (hw0 j (Finset.mem_range.1 hj))
  set ρ : ℚ := (∏ j ∈ Finset.range (T.np + T.expB.length + T.upB.length), cq j)⁻¹
  have hC : ∏ k ∈ Finset.range T.logW.length, T.lval ω M0 k ^ Gn k =
      (ρ : ℂ) * ∏ j ∈ Finset.range (T.np + T.expB.length + T.upB.length), T.wv1 ω M0 j ^ (-en j) := by
    rw [← Rat.cast_prod] at hexp
    rw [eq_inv_of_mul_eq_one_right hexp, mul_inv]
    simp only [zpow_neg, Finset.prod_inv_distrib, ρ, Rat.cast_inv]
  -- in the field
  set M := (Mr1 hs hS).1
  set x : ℕ → PT β T.r1 := fun k ↦ T.logL.getD k (ops T.P T.r1).O.zero
  have hK : ∏ k ∈ Finset.range T.logW.length, (M.R.M.sem (x k)) ^ (Gn k) =
      (ρ : M.K) * ∏ j ∈ Finset.range T.r1, (M.R.M.sem (gen T.P T.r1 j)) ^ (-en j) := by
    apply M.ev.injective
    rw [map_prod, map_mul, map_ratCast, map_prod]
    simp only [map_zpow₀]
    have e1 : ∀ k, M.ev (M.R.M.sem (x k)) = T.lval ω M0 k := fun k ↦ (lval_eq hs hS k).symm
    have e2 : ∀ j ∈ Finset.range T.r1, M.ev (M.R.M.sem (gen T.P T.r1 j)) = T.wv1 ω M0 j :=
      fun j hj ↦ towerModel_gen M0 hs.alg _ _ _ (Finset.mem_range.1 hj)
    rw [Finset.prod_congr rfl fun k _ ↦ by rw [e1 k]]
    rw [show ∏ j ∈ Finset.range T.r1, M.ev (M.R.M.sem (gen T.P T.r1 j)) ^ (-en j) =
        ∏ j ∈ Finset.range T.r1, T.wv1 ω M0 j ^ (-en j) from
      Finset.prod_congr rfl fun j hj ↦ by rw [e2 j hj]]
    exact hC
  have hx : ∀ k < T.logW.length, M.R.M.sem (x k) ≠ 0 := fun k hk h0 ↦ lval_ne_zero hs hS hk (by
    rw [lval_eq hs hS, Model.val]; erw [h0, map_zero])
  have hg : ∀ j < T.r1, M.R.M.sem (gen T.P T.r1 j) ≠ 0 := fun j hj h0 ↦ hw0 j hj (by
    rw [← towerModel_gen M0 hs.alg _ _ (hs.trans1 hS) hj, Model.val]; erw [h0, map_zero])
  have hρ : (ρ : M.K) ≠ 0 := Rat.cast_ne_zero.2 (inv_ne_zero hρ0)
  have hz := logsOk_zero hs hS (fun k ↦ (Gn k : ℚ)) (by
    intro i hi
    have := (eulerTower M0 hs.alg (T.wv1 ω M0) (unitWt i) T.r1 (hs.trans1 hS)).rel (m := T.np) hi T.logW.length x Gn
      (fun j ↦ -en j) ρ (fun h ↦ by simp [en, h]) hx hg hρ hK
    refine (Finset.sum_congr rfl fun k _ ↦ ?_).trans this
    push_cast; rfl)
  funext k
  have h1 := hz k k.2
  simp only [Gn, k.2, dite_true, Fin.eta, Int.cast_mul, Int.cast_natCast] at h1
  have hGk : (G k : ℚ) = 0 := by
    rcases mul_eq_zero.1 h1 with h1 | h1
    · exact absurd (by exact_mod_cast h1) hN1
    · exact h1
  have := hG k
  rw [hGk] at this
  exact (mul_eq_zero.1 this).resolve_left (by exact_mod_cast hN2)

/-- **All the parameters are independent** (assuming Schanuel). -/
theorem Sound.trans (hs : T.Sound ω M0) (hS : Statement) :
    ∀ j < T.r, Transcendental (Ef (T.wv ω M0) j) (T.wv ω M0 j) := by
  intro j hj
  refine transcendental_Ef (N := T.np + T.expB.length + T.upB.length + T.logW.length) _ ?_ hj
  set y := Fin.append (Fin.append T.logsT fun k ↦ Complex.exp (T.bval ω (T.expB.get k)))
      fun i ↦ Complex.exp (T.uval ω M0 i)
  have hz := logs_linIndep hS T.logsT (logsP_hA _ hs.hb0 _)
    (logsP_hB _ hs.hb0 (okBase_indep hs.base) _) _ hs.indep (fun k ↦ bval_alg hs _)
    (fun i ↦ T.uval ω M0 i) (fun c d e h ↦ hs.hrel hS c d e h)
  have hm := logs_mem T.logsT (logsP_hC _ hs.hb0 _) _ (fun k ↦ bval_alg hs _) _ (hs.hu hS)
  have hv : ∀ k : Fin T.logW.length, Complex.exp (Complex.log (T.lval ω M0 k)) ∈ AC (range y) := by
    intro k
    rw [Complex.exp_log (lval_ne_zero hs hS k.2)]
    have h1 : T.lval ω M0 k ∈ Ef (T.wv1 ω M0) T.r1 := by
      rw [lval, ← towerModel_val_eq M0 hs.alg _ _ (hs.trans1 hS)]
      exact (towerModel M0 hs.alg (T.wv1 ω M0) T.r1 (hs.trans1 hS)).2 _
    refine AC_mono ?_ (adjoin_le_AC _ h1)
    rintro _ ⟨j, hj, rfl⟩
    exact ⟨⟨j, hj⟩, (congrFun (wv1_fam (T := T) (ω := ω) (M0 := M0)) ⟨j, hj⟩).symm⟩
  have hQ := algebraicIndependent_append hS (T.flatFam ω M0) y hz hm
    (fun k ↦ Complex.log (T.lval ω M0 k)) hv (fun a g h ↦ hs.hrelL hS a g h)
  convert hQ.extendScalars Alg using 1
  funext i
  refine Fin.addCases (fun i ↦ ?_) (fun k ↦ ?_) i
  · rw [Fin.append_left]
    show T.wv ω M0 i = y i
    rw [wv_lt i.2]
    exact congrFun (wv1_fam (T := T) (ω := ω) (M0 := M0)) i
  · rw [Fin.append_right]
    show T.wv ω M0 (T.np + T.expB.length + T.upB.length + k) = _
    have e : T.np + T.expB.length + T.upB.length = T.r1 := rfl
    rw [e, wv]
    simp

end Tower

/-- Exchange of the two sums. -/
lemma sum_zipWith_bvalQ (n : ℕ) (ω : ℕ → ℂ) : ∀ (m : List ℚ) (V : List (List ℚ)),
    ∑ i ∈ Finset.range n,
        (((List.zipWith (fun mj v ↦ mj * v.getD i 0) m V).sum : ℚ) : ℂ) * ω i =
      (List.zipWith (fun (mj : ℚ) v ↦ (mj : ℂ) * ∑ i ∈ Finset.range n, (v.getD i 0 : ℂ) * ω i)
        m V).sum
  | [], _ => by simp
  | _ :: _, [] => by simp
  | k :: m, v :: V => by
    simp only [List.zipWith_cons_cons, List.sum_cons, Rat.cast_add, Rat.cast_mul,
      add_mul, Finset.sum_add_distrib, sum_zipWith_bvalQ n ω m V, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring

lemma sum_zipWith_ofFn {X Y : Type*} [AddCommMonoid Y] (f : ℚ → X → Y) :
    ∀ (V : List X) (g : Fin V.length → ℚ),
      (List.zipWith f (List.ofFn g) V).sum = ∑ k, f (g k) (V.get k)
  | [], g => by simp
  | v :: V, g => by
    rw [List.ofFn_succ]
    show _ = ∑ k : Fin (V.length + 1), _
    rw [Fin.sum_univ_succ, List.zipWith_cons_cons, List.sum_cons, sum_zipWith_ofFn f V]
    rfl

/-! ### Rows in echelon form are independent -/

lemma lead_spec {n : ℕ} {v : List ℚ} {l : ℕ} (h : lead n v = some l) :
    l < n ∧ v.getD l 0 ≠ 0 ∧ ∀ i < l, v.getD i 0 = 0 := by
  simp only [lead, List.find?_range_eq_some, bne_iff_ne, ne_eq, List.mem_range, Bool.not_eq_true',
    bne_eq_false_iff_eq] at h
  exact ⟨h.2.1, h.1, h.2.2⟩

lemma echelonFrom_zero {n : ℕ} : ∀ {s : ℕ} {V : List (List ℚ)}, echelonFrom n s V = true →
    ∀ w ∈ V, ∀ i < s, w.getD i 0 = 0
  | _, [], _ => by simp
  | s, v :: vs, h => by
    simp only [echelonFrom] at h
    split at h
    · rename_i l hl
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨_, _, hz⟩ := lead_spec hl
      intro w hw i hi
      rcases List.mem_cons.1 hw with rfl | hw
      · exact hz i (by omega)
      · exact echelonFrom_zero h.2 w hw i (by omega)
    · cases h

lemma sum_zipWith_zero {l : ℕ} : ∀ (c : List ℚ) (V : List (List ℚ)), (∀ w ∈ V, w.getD l 0 = 0) →
    (List.zipWith (fun ck v ↦ ck * v.getD l 0) c V).sum = 0
  | [], _, _ => by simp
  | _ :: _, [], _ => by simp
  | c :: cs, v :: vs, h => by
    simp only [List.zipWith_cons_cons, List.sum_cons, h v List.mem_cons_self, mul_zero, zero_add]
    exact sum_zipWith_zero cs vs fun w hw ↦ h w (List.mem_cons_of_mem _ hw)

lemma echelonFrom_indep {n : ℕ} : ∀ {s : ℕ} (V : List (List ℚ)), echelonFrom n s V = true →
    ∀ c : List ℚ, c.length = V.length →
      (∀ i < n, (List.zipWith (fun ck v ↦ ck * v.getD i 0) c V).sum = 0) → ∀ x ∈ c, x = 0
  | _, [], _, c, hc, _ => by intro x hx; cases c <;> simp_all
  | s, v :: vs, h, c, hc, hz => by
    cases c with
    | nil => simp at hc
    | cons c0 cs =>
      simp only [echelonFrom] at h
      split at h
      · rename_i l hl
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        obtain ⟨hln, hvl, _⟩ := lead_spec hl
        have hrest : ∀ i ≤ l, ∀ w ∈ vs, w.getD i 0 = 0 := fun i hi w hw ↦
          echelonFrom_zero h.2 w hw i (by omega)
        have h0 := hz l hln
        simp only [List.zipWith_cons_cons, List.sum_cons,
          sum_zipWith_zero cs vs (hrest l le_rfl), add_zero] at h0
        have hc0 : c0 = 0 := (mul_eq_zero.1 h0).resolve_right hvl
        subst hc0
        have ih := echelonFrom_indep vs h.2 cs (by simpa using hc) fun i hi ↦ by
          have := hz i hi
          simpa using this
        intro x hx
        rcases List.mem_cons.1 hx with rfl | hx
        · rfl
        · exact ih x hx
      · cases h

/-- `Σ kⱼ log bⱼ` as a real number. -/
noncomputable def rlog (B : List ℕ) (e : List ℤ) : ℝ :=
  (List.zipWith (fun (b : ℕ) (k : ℤ) ↦ (k : ℝ) * Real.log b) B e).sum

lemma exp_rlog : ∀ (B : List ℕ) (e : List ℤ), (∀ b ∈ B, 0 < b) →
    Real.exp (rlog B e) = (pw B e : ℝ)
  | [], _, _ => by simp [rlog, pw]
  | _ :: _, [], _ => by simp [rlog, pw]
  | b :: B, k :: e, hB => by
    have hb : (0 : ℝ) < b := by exact_mod_cast hB b List.mem_cons_self
    have := exp_rlog B e fun c hc ↦ hB c (List.mem_cons_of_mem _ hc)
    simp only [rlog, pw, List.zipWith_cons_cons, List.sum_cons, List.prod_cons] at this ⊢
    rw [Real.exp_add, this, mul_comm (k : ℝ), ← Real.rpow_def_of_pos hb, Real.rpow_intCast]
    push_cast; ring

/-- **Rows in echelon form give independent `βₖ`**, for independent `ωᵢ`. -/
lemma Tower.indep_of_echelon (T : Tower β) (ω : ℕ → ℂ) (hω : LinearIndependent ℚ fun i : Fin T.dim ↦ ω i)
    (h : echelonFrom T.dim 0 T.expB = true) :
    LinearIndependent ℚ fun k : Fin T.expB.length ↦ T.bval ω (T.expB.get k) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hsum := sum_zipWith_bvalQ T.dim ω (List.ofFn g) T.expB
  rw [sum_zipWith_ofFn] at hsum
  have hg' : ∑ k, (g k : ℂ) * T.bval ω (T.expB.get k) = 0 := by
    simpa [Rat.smul_def] using hg
  simp only [bval] at hg'
  rw [hg', Finset.sum_range] at hsum
  have hω0 := (Fintype.linearIndependent_iff.1 hω)
    (fun i : Fin T.dim ↦ (List.zipWith (fun mj v ↦ mj * v.getD i 0) (List.ofFn g) T.expB).sum)
    (by simpa [Rat.smul_def] using hsum)
  have := echelonFrom_indep T.expB h (List.ofFn g) (by simp) fun i hi ↦ hω0 ⟨i, hi⟩
  intro k
  exact this _ (List.mem_ofFn.2 ⟨k, rfl⟩)

lemma toC_of_im {q : QI} (h : q.2 = 0) : QI.toC q = (q.1 : ℂ) := by
  apply Complex.ext <;> simp [QI.toC, h]

/-! ### Relations and products of powers -/

lemma Model.val_prodPow (M : Model P) : ∀ (X : List β) (m : List ℤ),
    M.val (prodPow P.O X m) = (List.zipWith (fun x k ↦ M.val x ^ k) X m).prod
  | x :: X, k :: m => by
    rw [prodPow]; split_ifs with h <;> simp [h, M.val_prodPow X m]
  | [], _ => by simp [prodPow]
  | _ :: _, [] => by simp [prodPow]

lemma exp_zipWith {X : Type*} (f : X → ℂ) : ∀ (m : List ℤ) (E : List X),
    Complex.exp (List.zipWith (fun (k : ℤ) e ↦ (k : ℂ) * f e) m E).sum =
      (List.zipWith (fun e (k : ℤ) ↦ Complex.exp (f e) ^ k) E m).prod
  | k :: m, e :: E => by
    simp [Complex.exp_add, Complex.exp_int_mul, exp_zipWith f m E]
  | [], _ => by simp
  | _ :: _, [] => by simp

lemma zipWith_pow_congr {X Y : Type*} (f : X → ℂ) (g : Y → ℂ) (dx : X) (dy : Y) :
    ∀ (A : List X) (B : List Y), A.length = B.length →
      (∀ j < A.length, f (A.getD j dx) = g (B.getD j dy)) → ∀ m : List ℤ,
      List.zipWith (fun x (k : ℤ) ↦ f x ^ k) A m = List.zipWith (fun y (k : ℤ) ↦ g y ^ k) B m
  | [], [], _, _, _ => rfl
  | [], _ :: _, h, _, _ => by simp at h
  | _ :: _, [], h, _, _ => by simp at h
  | a :: A, b :: B, hl, h, m => by
    cases m with
    | nil => rfl
    | cons k m =>
      simp only [List.zipWith_cons_cons]
      rw [show f a = g b from h 0 (by simp),
        zipWith_pow_congr f g dx dy A B (by simpa using hl) (fun j hj ↦ h (j + 1) (by simp; omega)) m]

lemma sum_zipWith_range {X : Type*} (g : X → ℂ) (d : X) : ∀ (m : List ℤ) (E : List X),
    m.length = E.length →
      (List.zipWith (fun (k : ℤ) e ↦ (k : ℂ) * g e) m E).sum =
        ∑ j ∈ Finset.range E.length, (m.getD j 0 : ℂ) * g (E.getD j d)
  | [], [], _ => by simp
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | k :: m, e :: E, h => by
    rw [List.zipWith_cons_cons, List.sum_cons, sum_zipWith_range g d m E (by simpa using h),
      List.length_cons, Finset.sum_range_succ']
    simp [add_comm]

/-- **An integer relation found by the rational null space holds**, in any embedded field. -/
lemma relZ_spec {r : ℕ} (M : Model (ops P r)) {E : List (PT β r)} {b : PT β r} {m : List ℤ}
    (h : relZ P r E b = some m) :
    m.length = E.length ∧ M.val b = (List.zipWith (fun (k : ℤ) e ↦ (k : ℂ) * M.val e) m E).sum := by
  simp only [relZ, relQ] at h
  split at h
  · simp at h
  · rename_i v hfind
    change (if _ then _ else _) = _ at h
    split_ifs at h with hden
    cases h
    have hv := List.mem_of_find?_eq_some hfind
    have hp := List.find?_some hfind
    simp only [bne_iff_ne, ne_eq] at hp
    set L := E.length
    have spec := (M.R.ratNull_spec (L + 1) [E ++ [b]]).1 v hv _ List.mem_cons_self
    rw [ratApp, Finset.sum_range_succ] at spec
    have e1 : ∀ j < L + 1, ((E ++ [b]).map M.R.M.sem).getD j 0 =
        M.R.M.sem ((E ++ [b]).getD j (ops P r).O.zero) := fun j _ ↦ by
      rw [← M.R.M.sem_zero, List.getD_map]
    have hspec := congrArg M.ev spec
    rw [map_add, map_sum, map_zero, e1 L (by omega), List.getD_append_right _ _ _ _ le_rfl,
      Nat.sub_self] at hspec
    simp only [List.getD_cons_zero, map_mul, map_ratCast] at hspec
    have hsum : ∀ j ∈ Finset.range L, M.ev (((E ++ [b]).map M.R.M.sem).getD j 0) *
        ((v.getD j 0 : ℚ) : ℂ) = (v.getD j 0 : ℂ) * M.val (E.getD j (ops P r).O.zero) := by
      intro j hj
      rw [Finset.mem_range] at hj
      rw [e1 j (by omega), List.getD_append _ _ _ _ hj, mul_comm]
      rfl
    rw [Finset.sum_congr rfl hsum] at hspec
    have hq : ∀ q ∈ (List.range L).map fun j ↦ -(v.getD j 0) / v.getD L 0, ((q.num : ℤ) : ℚ) = q :=
      fun q hq ↦ Rat.coe_int_num_of_den_eq_one (by simpa using (List.all_eq_true.1 hden) q hq)
    refine ⟨by simp [L], ?_⟩
    rw [sum_zipWith_range _ (ops P r).O.zero _ _ (by simp [L])]
    have hvL : (v.getD L 0 : ℂ) ≠ 0 := by exact_mod_cast hp
    have key : M.val b = ∑ j ∈ Finset.range L,
        ((-(v.getD j 0) / v.getD L 0 : ℚ) : ℂ) * M.val (E.getD j (ops P r).O.zero) := by
      have hS' : ∑ j ∈ Finset.range L,
          ((-(v.getD j 0) / v.getD L 0 : ℚ) : ℂ) * M.val (E.getD j (ops P r).O.zero) =
          -(∑ j ∈ Finset.range L, (v.getD j 0 : ℂ) * M.val (E.getD j (ops P r).O.zero)) /
            (v.getD L 0 : ℂ) := by
        rw [neg_div, Finset.sum_div, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        push_cast; field_simp
      rw [hS', eq_div_iff hvL]
      show M.ev (M.R.M.sem b) * _ = _
      linear_combination hspec
    rw [key]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_range] at hj
    congr 1
    set qs := (List.range L).map fun j ↦ -(v.getD j 0) / v.getD L 0
    have hjq : j < qs.length := by simp only [qs, List.length_map, List.length_range]; exact hj
    have e2 : (((qs.map fun x : ℚ ↦ x.num).getD j 0 : ℤ) : ℚ) = qs.getD j 0 := by
      rw [List.getD_eq_getElem _ _ (by simpa using hjq), List.getD_eq_getElem _ _ hjq,
        List.getElem_map]
      exact hq _ (List.getElem_mem hjq)
    have e3 : qs.getD j 0 = -(v.getD j 0) / v.getD L 0 := by
      rw [List.getD_eq_getElem _ _ hjq]; simp [qs]
    rw [← e3, ← e2]
    push_cast; rfl

lemma zipWith_congr_mem {X Y Z : Type*} {f g : X → Y → Z} : ∀ {A : List X} {B : List Y},
    (∀ a, ∀ b ∈ B, f a b = g a b) → List.zipWith f A B = List.zipWith g A B
  | [], _, _ => by simp
  | _ :: _, [], _ => by simp
  | a :: A, b :: B, h => by
    simp only [List.zipWith_cons_cons, h a b List.mem_cons_self,
      zipWith_congr_mem fun a b hb ↦ h a b (List.mem_cons_of_mem _ hb)]

namespace Tower

variable {T : Tower β} {ω : ℕ → ℂ} {M0 : Model T.P} (hS : Statement) (hs : T.Sound ω M0)

/-- The value of a code of the tower in `ℂ`. -/
noncomputable def V (c : PT β T.r) : ℂ :=
  (towerModel M0 hs.alg (T.wv ω M0) T.r (hs.trans hS)).1.val c

lemma V_cst (q : ℚ) : V hS hs (cst T.P T.r q) = q := by
  rw [V, cst, towerModel_up, Model.val_ratCode]

lemma V_up (b : β) : V hS hs (up T.P T.r b) = M0.val b := by
  rw [V, towerModel_up]

lemma V_gen {j : ℕ} (hj : j < T.r) : V hS hs (gen T.P T.r j) = T.wv ω M0 j := by
  rw [V, towerModel_gen _ _ _ _ _ hj]

lemma V_logCodeAt : ∀ (B : List ℕ) (e : List ℤ) (j : ℕ), e.length = B.length →
    j + e.length ≤ T.r → (∀ i < B.length, T.wv ω M0 (j + i) = Complex.log (B.getD i 0)) →
    V hS hs (T.logCodeAt j e) = (rlog B e : ℂ)
  | [], [], _, _, _, _ => by simp [logCodeAt, rlog, V]
  | [], _ :: _, _, h, _, _ => by simp at h
  | _ :: _, [], _, h, _, _ => by simp at h
  | b :: B, k :: e, j, hl, hr, hw => by
    have ih := V_logCodeAt B e (j + 1) (by simpa using hl) (by simp at hr; omega) fun i hi ↦ by
      have := hw (i + 1) (by simp; omega)
      rw [show j + 1 + i = j + (i + 1) by omega, this]; simp
    have hg := V_gen hS hs (T := T) (j := j) (by simp at hr; omega)
    have hw0 := hw 0 (by simp)
    simp only [add_zero, List.getD_cons_zero] at hw0
    rw [logCodeAt]
    split_ifs with hk
    · rw [ih]; simp [rlog, hk]
    simp only [V] at ih hg ⊢
    rw [Model.val_add, Model.val_mul, ih, hg, hw0]
    have hc := V_cst hS hs (T := T) (k : ℚ)
    simp only [V] at hc
    rw [hc]
    simp only [rlog, List.zipWith_cons_cons, List.sum_cons]
    push_cast
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_log (Nat.cast_nonneg _)]

lemma V_powCodeAt : ∀ (Bs : List ℂ) (m : List ℤ) (j : ℕ), m.length = Bs.length →
    j + m.length ≤ T.r → (∀ i < Bs.length, T.wv ω M0 (j + i) = Complex.exp (Bs.getD i 0)) →
    V hS hs (T.powCodeAt j m) = Complex.exp (List.zipWith (fun (k : ℤ) B ↦ (k : ℂ) * B) m Bs).sum
  | [], [], _, _, _, _ => by simp [powCodeAt, V]
  | [], _ :: _, _, h, _, _ => by simp at h
  | _ :: _, [], _, h, _, _ => by simp at h
  | B :: Bs, k :: m, j, hl, hr, hw => by
    have ih := V_powCodeAt Bs m (j + 1) (by simpa using hl) (by simp at hr; omega) fun i hi ↦ by
      have := hw (i + 1) (by simp; omega)
      rw [show j + 1 + i = j + (i + 1) by omega, this]; simp
    have hw0 := hw 0 (by simp)
    simp only [add_zero, List.getD_cons_zero] at hw0
    rw [powCodeAt]
    split_ifs with hk
    · rw [ih]; simp [hk]
    simp only [V] at ih ⊢
    have hgp : V hS hs (genPow T.P T.r j k) = T.wv ω M0 j ^ k := by
      rw [V, towerModel_genPow _ _ _ _ _ (by simp at hr; omega)]
    simp only [V] at hgp
    rw [Model.val_mul, hgp, ih, hw0]
    simp only [List.zipWith_cons_cons, List.sum_cons, Complex.exp_add, Complex.exp_int_mul]

lemma V_add (a b : PT β T.r) : V hS hs ((ops T.P T.r).O.add a b) = V hS hs a + V hS hs b :=
  Model.val_add _ a b
lemma V_mul (a b : PT β T.r) : V hS hs ((ops T.P T.r).O.mul a b) = V hS hs a * V hS hs b :=
  Model.val_mul _ a b
lemma V_neg (a : PT β T.r) : V hS hs ((ops T.P T.r).O.neg a) = -V hS hs a := Model.val_neg _ a
lemma V_inv (a : PT β T.r) : V hS hs ((ops T.P T.r).O.inv a) = (V hS hs a)⁻¹ := Model.val_inv _ a

lemma V_down {c : PT β T.r} {b : β} (h : down T.P T.r c = some b) : V hS hs c = M0.val b :=
  towerModel_down _ _ _ _ _ c b h

omit hS hs in
lemma val_rootProd_aux (q : ℚ) : ∀ (e : List ℤ) (rs : List (ℚ × ℕ × β)),
    (∀ t ∈ rs, 0 < t.2.1 ∧ M0.val t.2.2 = Complex.exp (Complex.log t.1 / t.2.1) ∧ t.1.den = 1 ∧ 0 < t.1) →
    e.length = rs.length →
    ((List.zipWith (fun (ej : ℤ) t ↦ q * ej * t.2.1) e rs).all fun k ↦ k.den = 1) = true →
    M0.val ((List.zipWith (fun (k : ℚ) t ↦ CodeEval.zpowC T.P.O t.2.2 k.num)
        (List.zipWith (fun (ej : ℤ) t ↦ q * ej * t.2.1) e rs) rs).foldr T.P.O.mul T.P.O.one) =
      Complex.exp (q * rlog (rs.map fun t ↦ t.1.num.toNat) e)
  | [], [], _, _, _ => by simp [rlog]
  | ej :: e, (b, n, θ) :: rs, hr, hl, hk => by
    obtain ⟨hn, hθ, hb1, hb0⟩ := hr _ List.mem_cons_self
    simp only [List.zipWith_cons_cons, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hk
    have ih := val_rootProd_aux q e rs (fun t ht ↦ hr t (List.mem_cons_of_mem _ ht)) (by simpa using hl) hk.2
    simp only [List.zipWith_cons_cons, List.foldr_cons, List.map_cons] at ih ⊢
    rw [Model.val_mul, ih, Model.val_zpowC, hθ, ← Complex.exp_int_mul, ← Complex.exp_add]
    congr 1
    have hk' : (((q * ej * n).num : ℤ) : ℂ) = (q : ℂ) * ej * n := by
      exact_mod_cast Rat.coe_int_num_of_den_eq_one hk.1
    have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
    have hbn : ((b.num.toNat : ℕ) : ℝ) = (b : ℝ) := by
      have : (b.num.toNat : ℤ) = b.num := Int.toNat_of_nonneg (Rat.num_nonneg.2 hb0.le)
      have h2 := (Rat.den_eq_one_iff b).1 hb1
      rw [show ((b.num.toNat : ℕ) : ℝ) = ((b.num.toNat : ℤ) : ℝ) by push_cast; rfl, this]
      exact_mod_cast h2
    have hlog : Complex.log (b : ℂ) = ((Real.log b : ℝ) : ℂ) := by
      rw [← Complex.ofReal_ratCast, Complex.ofReal_log (by exact_mod_cast hb0.le)]
    simp only [rlog, List.zipWith_cons_cons, List.sum_cons] at ih ⊢
    rw [hk', hbn, hlog]
    push_cast
    field_simp
  | [], _ :: _, _, hl, _ => by simp at hl
  | _ :: _, [], _, hl, _ => by simp at hl

include hs in
lemma rootProd_val {a q : ℚ} {θ : β} (h : T.rootProd a q = some θ) :
    M0.val θ = Complex.exp (Complex.log a * q) := by
  unfold rootProd at h
  split_ifs at h with hg'
  split at h
  · exact absurd h (by simp)
  rename_i e he
  split_ifs at h with hk'
  rw [Option.some.injEq] at h
  subst h
  obtain ⟨hl, ha, hpw⟩ := ratExps_spec he
  rw [List.length_map] at hl
  rw [val_rootProd_aux q e T.roots (fun t ht ↦ by
    obtain ⟨h1, h2⟩ := hs.root t ht
    have := List.all_eq_true.1 hg' t ht
    simp only [decide_eq_true_eq] at this
    exact ⟨h1, h2, this⟩) hl hk']
  have hB : ∀ b ∈ T.roots.map (fun t ↦ t.1.num.toNat), 0 < b := by
    intro b hb
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hb
    have := List.all_eq_true.1 hg' t ht
    simp only [decide_eq_true_eq] at this
    exact Int.lt_toNat.2 (Rat.num_pos.2 this.2)
  have hr := exp_rlog _ e hB
  rw [hpw] at hr
  have hlog : Complex.log (a : ℂ) = ((rlog (T.roots.map fun t ↦ t.1.num.toNat) e : ℝ) : ℂ) := by
    rw [← Complex.ofReal_ratCast, ← hr, ← Complex.ofReal_log (Real.exp_pos _).le, Real.log_exp]
  rw [hlog, mul_comm]

include hs in
lemma rootCode_val {a q : ℚ} {θ : β} (h : T.rootCode a q = some θ) :
    M0.val θ = Complex.exp (Complex.log a * q) := by
  unfold rootCode at h
  by_cases h1 : q.den = 1 ∧ a ≠ 0
  · rw [if_pos h1, Option.some.injEq] at h
    subst h
    have hq : (q : ℂ) = (q.num : ℂ) := by exact_mod_cast (Rat.coe_int_num_of_den_eq_one h1.1).symm
    rw [Model.val_ratCode, hq, mul_comm, Complex.exp_int_mul, Complex.exp_log (by exact_mod_cast h1.2)]
    push_cast; rfl
  · rw [if_neg h1] at h
    cases hf : T.roots.find? (fun t ↦ t.1 = a ∧ (q * t.2.1).den = 1) with
    | none =>
      rw [hf, Option.map_none, Option.orElse_none] at h
      split_ifs at h with ha
      exact rootProd_val hs h
    | some t =>
      rw [hf, Option.map_some, Option.orElse_some, Option.some.injEq] at h
      subst h
      obtain ⟨a0, n, θ0⟩ := t
      have h2 := List.find?_some hf
      simp only [decide_eq_true_eq] at h2
      obtain ⟨hn, hθ⟩ := hs.root _ (List.mem_of_find?_eq_some hf)
      simp only at hn hθ h2 ⊢
      rw [Model.val_zpowC, hθ, ← Complex.exp_int_mul, h2.1]
      congr 1
      have hk : (((q * n).num : ℤ) : ℚ) = q * n := Rat.coe_int_num_of_den_eq_one h2.2
      have hk' : (((q * n).num : ℤ) : ℂ) = (q : ℂ) * n := by exact_mod_cast hk
      have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
      rw [hk']
      field_simp

lemma V_downTo1 {c : PT β T.r} {b : PT β T.r1} (h : downTo T.P T.r1 T.logW.length c = some b) :
    V hS hs c = (Mr1 hs hS).1.val b := by
  refine (towerModel_downTo M0 hs.alg (T.wv ω M0) T.r1 T.logW.length (hs.trans hS) c b h).trans ?_
  rw [Mr1, towerModel_val_eq, towerModel_val_eq]
  exact evalCode_congr M0 T.r1 (fun j hj ↦ wv_lt hj) b

lemma V_downTo {c : PT β T.r} {b1 : PT β T.r1} {b : PT β T.r0}
    (h1 : downTo T.P T.r1 T.logW.length c = some b1) (h : downTo T.P T.r0 T.upB.length b1 = some b) :
    V hS hs c = (Mr0 hs hS).1.val b := by
  rw [V_downTo1 hS hs h1]
  refine (towerModel_downTo M0 hs.alg (T.wv1 ω M0) T.r0 T.upB.length (hs.trans1 hS) b1 b h).trans ?_
  rw [Mr0, towerModel_val_eq, towerModel_val_eq]
  exact evalCode_congr M0 T.r0 (fun j hj ↦ by simp [wv1, hj]) b

lemma flatX_length : T.flatX.length = T.r0 + T.upB.length := by
  unfold flatX
  erw [List.length_append]
  simp [r0]; omega

lemma flatX_getD_lt {j : ℕ} (hj : j < T.np) :
    T.flatX.getD j (ops T.P T.r).O.one =
      cst T.P T.r (if j < T.logB.length then (T.logB.getD j 0 : ℚ) else -1) := by
  unfold flatX
  rw [List.getD_append _ _ _ _ (by simpa using hj), List.getD_eq_getElem _ _ (by simpa using hj)]
  simp

lemma flatX_getD_ge {k : ℕ} (hk : k < T.expB.length + T.upB.length) :
    T.flatX.getD (T.np + k) (ops T.P T.r).O.one = gen T.P T.r (T.np + k) := by
  unfold flatX
  rw [List.getD_append_right _ _ _ _ (by simp), List.getD_eq_getElem _ _ (by simpa using hk)]
  simp

lemma flatX_val {j : ℕ} (hj : j < T.np + T.expB.length + T.upB.length) :
    V hS hs (T.flatX.getD j (ops T.P T.r).O.one) =
      Complex.exp ((Mr0 hs hS).1.val (T.flatE.getD j (ops T.P T.r0).O.zero)) := by
  have hf := flat_val hs hS ⟨j, hj⟩
  simp only at hf
  rw [hf]
  by_cases hnp : j < T.np
  · rw [flatX_getD_lt hnp, V_cst]
    have : (⟨j, hj⟩ : Fin (T.np + T.expB.length + T.upB.length)) =
        Fin.castAdd _ (Fin.castAdd _ ⟨j, hnp⟩) := rfl
    rw [this, flatFam, Fin.append_left, Fin.append_left, logsT]
    erw [logsP_apply]
    by_cases hn : j < T.logB.length
    · simp only [hn, dite_true, ite_true]
      rw [Complex.exp_log (by
        have := hs.hb0 ⟨j, hn⟩
        exact_mod_cast this.ne')]
      simp [List.getElem?_eq_getElem hn]
    · simp [hn, Complex.exp_pi_mul_I]
  · obtain ⟨k, rfl⟩ : ∃ k, j = T.np + k := ⟨j - T.np, by omega⟩
    have hk : k < T.expB.length + T.upB.length := by omega
    rw [flatX_getD_ge hk, V_gen _ _ (by simp [r, r1, r0]; omega)]
    by_cases hkm : k < T.expB.length
    · have : (⟨T.np + k, hj⟩ : Fin (T.np + T.expB.length + T.upB.length)) =
          Fin.castAdd _ (Fin.natAdd _ ⟨k, hkm⟩) := rfl
      rw [this, flatFam, Fin.append_left, Fin.append_right]
      have h1 : T.np + k < T.r0 := by simp [r0]; omega
      have := wv0_eq (T := T) (ω := ω) (Fin.natAdd _ ⟨k, hkm⟩)
      rw [Fin.append_right] at this
      rw [wv_lt0 h1]
      exact this
    · obtain ⟨i, rfl⟩ : ∃ i, k = T.expB.length + i := ⟨k - T.expB.length, by omega⟩
      have hi : i < T.upB.length := by omega
      have : (⟨T.np + (T.expB.length + i), hj⟩ : Fin (T.np + T.expB.length + T.upB.length)) =
          Fin.natAdd _ ⟨i, hi⟩ := by ext; simp; omega
      rw [this, flatFam, Fin.append_right]
      have h1 : ¬ T.np + (T.expB.length + i) < T.r0 := by simp [r0]
      rw [wv_lt (by simp [r1, r0]; omega)]
      simp only [wv1, h1, ite_false]
      congr 2
      simp [r0]; omega

/-- **The exponential of an integer combination of the exponents** is the product of powers. -/
lemma codeUp_val {c d : PT β T.r} (h : T.codeUp c = some d) :
    V hS hs d = Complex.exp (V hS hs c) := by
  unfold codeUp at h
  cases hb1 : downTo T.P T.r1 T.logW.length c with
  | none => simp [hb1] at h
  | some b1 =>
  cases hb : downTo T.P T.r0 T.upB.length b1 with
  | none => simp [hb1, hb] at h
  | some b =>
    cases hm : relZ T.P T.r0 T.flatE b with
    | none => simp [hb1, hb, hm] at h
    | some m =>
      simp [hb1, hb, hm] at h
      subst h
      rw [V_downTo hS hs hb1 hb]
      obtain ⟨hl, hval⟩ := relZ_spec (Mr0 hs hS).1 hm
      rw [hval, exp_zipWith]
      refine (Model.val_prodPow _ _ _).trans ?_
      congr 1
      exact zipWith_pow_congr _ _ _ _ _ _ (by rw [flatX_length, flatE_length])
        (fun j hj ↦ flatX_val hS hs (by rw [flatX_length] at hj; exact hj)) m

/-- `Σ nⱼ βⱼ`. -/
noncomputable def esum (T : Tower β) (ω : ℕ → ℂ) (ns : List ℤ) (vs : List (List ℚ)) : ℂ :=
  (List.zipWith (fun (k : ℤ) v ↦ (k : ℂ) * T.bval ω v) ns vs).sum

lemma V_expCode {m : List ℤ} (hl : m.length = T.expB.length) :
    V hS hs (T.expCode m) = Complex.exp (T.esum ω m T.expB) := by
  rw [expCode, V_powCodeAt hS hs (T.expB.map (T.bval ω)) m T.np (by simp [hl])
    (by simp [hl, r, r1, r0]; omega), esum, List.zipWith_map_right]
  intro i hi
  simp only [List.length_map] at hi
  have hnp : T.logB.length ≤ T.np := by simp [np]
  have h0 : T.np + i < T.r0 := by simp [r0]; omega
  have h1 : ¬ T.np + i < T.logB.length := by omega
  have h2 : ¬ (T.pi = true ∧ T.np + i = T.logB.length) := by
    rintro ⟨hp, he⟩; simp [np, hp] at he; omega
  rw [wv_lt0 h0]
  simp [wv0, h1, h2, hi]

lemma codeExpGen_val (z : CExpr) {oc : Option (PT β T.r)} (ih : ∀ c, oc = some c → V hS hs c = z.val)
    {c : PT β T.r} (h : T.codeExpGen oc = some c) : V hS hs c = Complex.exp z.val := by
  unfold codeExpGen at h
  cases hz : oc with
  | none => simp [hz] at h
  | some cz =>
    have hup : T.codeUp cz = some c → V hS hs c = Complex.exp z.val := fun h' ↦ by
      rw [codeUp_val hS hs h', ih cz hz]
    cases hb : down T.P T.r cz with
    | none => simp [hz, hb] at h; exact hup h
    | some b =>
      cases hm : relZ T.P 0 (T.expB.map T.ofCoords) b with
      | none => simp [hz, hb, hm] at h; exact hup h
      | some m =>
        simp [hz, hb, hm] at h
        subst h
        obtain ⟨hl, hval⟩ := relZ_spec (r := 0) M0 hm
        replace hl : m.length = T.expB.length := hl.trans (List.length_map _)
        have hzv : z.val = T.esum ω m T.expB := by
          rw [← ih cz hz, V_down hS hs hb]
          refine hval.trans (congrArg List.sum ((List.zipWith_map_right ..).trans ?_))
          exact zipWith_congr_mem fun k v hv ↦ congrArg ((k : ℂ) * ·) (hs.ofCoords v (hs.expLen v hv))
        rw [V_expCode hS hs hl, hzv]

lemma codeExp_val (z : CExpr) {oc : Option (PT β T.r)} (ih : ∀ c, oc = some c → V hS hs c = z.val)
    {c : PT β T.r} (h : T.codeExp z oc = some c) : V hS hs c = Complex.exp z.val := by
  unfold codeExp at h
  split at h
  · rename_i a q
    split_ifs at h with haq
    · obtain ⟨θ, hθ, rfl⟩ := Option.map_eq_some_iff.1 h
      rw [V_up, rootCode_val hs hθ, CExpr.val, CExpr.val, CExpr.val, CExpr.val, toC_of_im haq.1,
        toC_of_im haq.2]
    · exact codeExpGen_val hS hs _ ih h
  · exact codeExpGen_val hS hs _ ih h

/-- **An upper logarithm** is the logarithm of its argument. -/
lemma logParam_val {c d : PT β T.r} (h : T.logParam c = some d) :
    V hS hs d = Complex.log (V hS hs c) := by
  unfold logParam at h
  cases hb : downTo T.P T.r1 T.logW.length c with
  | none => simp [hb] at h
  | some b =>
    cases hk : (List.range T.logW.length).find? (fun k ↦
        (ops T.P T.r1).O.isZero ((ops T.P T.r1).O.add b ((ops T.P T.r1).O.neg (T.logL.getD k b)))) with
    | none => rw [hb] at h; simp only [Option.bind_eq_bind, Option.bind_some] at h; rw [hk] at h; simp at h
    | some k =>
      rw [hb] at h; simp only [Option.bind_eq_bind, Option.bind_some] at h; rw [hk] at h
      simp at h
      subst h
      have hkl : k < T.logW.length := List.mem_range.1 (List.mem_of_find?_eq_some hk)
      have hz := List.find?_some hk
      rw [(Mr1 hs hS).1.R.M.isZero_iff, (Mr1 hs hS).1.R.M.sem_add, (Mr1 hs hS).1.R.M.sem_neg,
        add_neg_eq_zero] at hz
      rw [V_gen hS hs (by simp [r]; omega), wv, if_neg (by omega), Nat.add_sub_cancel_left,
        V_downTo1 hS hs hb, lval, ← towerModel_val_eq M0 hs.alg _ _ (hs.trans1 hS)]
      change _ = Complex.log ((Mr1 hs hS).1.ev _)
      have hkl' : k < T.logL.length := hkl
      rw [hz, List.getD_eq_getElem _ _ hkl', List.getD_eq_getElem _ _ hkl']
      rfl

/-! ### Logarithms of monomials -/

lemma _root_.VerifiedRisch.CTower.Model.val_eq_of_isZero (M : Model P) {a b : β} (h : P.O.isZero (P.O.add a (P.O.neg b)) = true) :
    M.val a = M.val b := by
  rw [M.R.M.isZero_iff] at h
  have h2 : M.val (P.O.add a (P.O.neg b)) = 0 := by simp [Model.val, h]
  rw [Model.val_add, Model.val_neg, ← sub_eq_add_neg, sub_eq_zero] at h2
  exact h2

/-- `∏ (exp (log aᵢ / nᵢ))^kᵢ` over the roots. -/
noncomputable def rootPow : List ℕ → List (ℚ × ℕ × β) → ℂ
  | k :: ks, (a, n, _) :: rs => Complex.exp (Complex.log a / n) ^ k * rootPow ks rs
  | _, _ => 1

/-- `Σ (kᵢ / nᵢ) log |aᵢ|` over the roots. -/
noncomputable def rootLogR : List ℕ → List (ℚ × ℕ × β) → ℝ
  | k :: ks, (a, n, _) :: rs => ((k / n : ℚ) : ℝ) * Real.log |(a : ℝ)| + rootLogR ks rs
  | _, _ => 0

omit hS hs in
lemma rootTry_spec {b : β} {t : β × List ℕ} {ks : List ℕ} {q : ℚ} (h : T.rootTry b t = some (q, ks)) :
    ks = t.2 ∧ q ≠ 0 ∧ M0.val b = q * M0.val t.1 := by
  unfold rootTry at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨v, -, h⟩ := h
  split_ifs at h with hc
  cases h
  refine ⟨rfl, hc.1, ?_⟩
  rw [M0.val_eq_of_isZero hc.2, Model.val_mul, Model.val_ratCode]

omit hS hs in
lemma monos_val : ∀ (rs : List (ℚ × ℕ × β)),
    (∀ t ∈ rs, 0 < t.2.1 ∧ M0.val t.2.2 = Complex.exp (Complex.log t.1 / t.2.1)) →
    ∀ m ∈ monos T.P.O rs, M0.val m.1 = rootPow m.2 rs
  | [], _, m, hm => by
    simp only [monos, List.mem_singleton] at hm
    subst hm; simp [rootPow]
  | (a, n, θ) :: rs, hr, m, hm => by
    simp only [monos, List.mem_flatMap, List.mem_range, List.mem_map] at hm
    obtain ⟨k, -, m', hm', rfl⟩ := hm
    have hθ := (hr _ List.mem_cons_self).2
    have ih := monos_val rs (fun t ht ↦ hr t (List.mem_cons_of_mem _ ht)) m' hm'
    simp only at hθ
    rw [Model.val_mul, Model.val_zpowC, ih, hθ, rootPow, zpow_natCast]

omit hS in
include hs in
lemma rootMono_spec {b : β} {q : ℚ} {ks : List ℕ} (h : T.rootMono b = some (q, ks)) :
    q ≠ 0 ∧ M0.val b = q * rootPow ks T.roots := by
  unfold rootMono at h
  obtain ⟨t, ht, hk⟩ := List.exists_of_findSome?_eq_some h
  obtain ⟨rfl, hq, hv⟩ := rootTry_spec (M0 := M0) hk
  exact ⟨hq, by rw [hv, monos_val T.roots hs.root t ht]⟩

omit hS hs in
lemma esum_neg : ∀ (ns : List ℤ) (vs : List (List ℚ)),
    T.esum ω (ns.map Neg.neg) vs = -T.esum ω ns vs
  | [], _ => by simp [esum]
  | _ :: _, [] => by simp [esum]
  | n :: ns, v :: vs => by
    have := esum_neg ns vs
    simp only [esum, List.map_cons, List.zipWith_cons_cons, List.sum_cons] at this ⊢
    rw [this]; push_cast; ring

lemma monoData_spec {c : PT β T.r} {q : ℚ} {k : List ℕ} {ns : List ℤ}
    (h : T.monoData c = some (q, k, ns)) : ns.length = T.expB.length ∧
      ∃ b, T.rootMono b = some (q, k) ∧ V hS hs c = M0.val b * Complex.exp (T.esum ω ns T.expB) := by
  unfold monoData at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
  obtain ⟨e, -, b, hb, ⟨q', k'⟩, hm, h⟩ := h
  simp only [Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl⟩ := h
  set ns' : List ℤ := (List.range T.expB.length).map fun j ↦ e.getD (T.np + j) 0 with hns'
  have hl : ns'.length = T.expB.length := by simp [hns']
  refine ⟨hl, b, hm, ?_⟩
  have hv := V_down hS hs hb
  rw [V_mul, V_expCode hS hs (by simpa using hl), esum_neg] at hv
  rw [← hv, mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]

omit hS in
include hs in
lemma imPart_spec' {b : β} {y : ℚ} (h : T.imPart b = some y) : (M0.val b).im = y := by
  unfold imPart at h
  cases hi : T.imag with
  | some ι =>
    rw [hi] at h
    cases hr : relQ T.P 0 [T.P.O.one, ι] b with
    | none => simp [hr] at h
    | some w =>
      simp only [hr, Option.bind_eq_bind, Option.bind_some] at h
      split_ifs at h with hz
      cases h
      rw [M0.val_eq_of_isZero hz]
      simp [hs.imag ι hi]
  | none =>
    rw [hi] at h
    split_ifs at h with hp
    cases h
    have hp' : ∀ t ∈ T.roots, 0 < t.1 := fun t ht ↦ by
      simpa using List.all_eq_true.1 hp t ht
    simpa using hs.val_real hp' b

omit hS in
include hs in
lemma imPart_spec {v : List ℚ} (hv : v.length ≤ T.dim) {y : ℚ} (h : T.imPart (T.ofCoords v) = some y) :
    (T.bval ω v).im = y := by
  rw [bval, ← hs.ofCoords v hv]
  exact imPart_spec' hs h

omit hS in
include hs in
lemma imSum_spec : ∀ (ns : List ℤ) (vs : List (List ℚ)), (∀ v ∈ vs, v.length ≤ T.dim) →
    ∀ {y : ℚ}, T.imSum ns vs = some y → (T.esum ω ns vs).im = y
  | n :: ns, v :: vs, hv, y, h => by
    unfold imSum at h
    simp only [Option.bind_eq_bind] at h
    have hv0 := hv v List.mem_cons_self
    have ih : ∀ s, T.imSum ns vs = some s → (T.esum ω ns vs).im = s := fun s hs' ↦
      imSum_spec ns vs (fun u hu ↦ hv u (List.mem_cons_of_mem _ hu)) hs'
    by_cases hn : n = 0
    · subst hn
      simp only [ite_true, Option.bind_some] at h
      cases hs' : T.imSum ns vs with
      | none => simp [hs'] at h
      | some s =>
        simp [hs'] at h
        subst h
        simp only [esum, List.zipWith_cons_cons, List.sum_cons] at ih ⊢
        simp [ih s hs']
    · simp only [hn, ite_false] at h
      cases hp : T.imPart (T.ofCoords v) with
      | none => simp [hp] at h
      | some t =>
        cases hs' : T.imSum ns vs with
        | none => simp [hp, hs'] at h
        | some s =>
          simp [hp, hs'] at h
          subst h
          simp only [esum, List.zipWith_cons_cons, List.sum_cons] at ih ⊢
          rw [Complex.add_im, ih s hs', Complex.mul_im, imPart_spec hs hv0 hp]
          simp
  | [], _, _, y, h => by simp [imSum] at h; subst h; simp [esum]
  | _ :: _, [], _, y, h => by simp [imSum] at h; subst h; simp [esum]

omit hS hs in
lemma branchOk_spec {α y : ℚ} {m : ℤ} (h : branchOk α y m = true) :
    -Real.pi < ((α - 2 * m : ℚ) : ℝ) * Real.pi + y ∧ ((α - 2 * m : ℚ) : ℝ) * Real.pi + y ≤ Real.pi := by
  have p1 := Real.pi_gt_d6
  have p2 := Real.pi_lt_d6
  unfold branchOk at h
  set s : ℚ := α - 2 * m
  split_ifs at h with hy
  · simp only [decide_eq_true_eq] at h
    subst hy
    have a1 : (-1 : ℝ) < s := by exact_mod_cast h.1
    have a2 : (s : ℝ) ≤ 1 := by exact_mod_cast h.2
    constructor <;> push_cast <;> nlinarith
  · simp only [decide_eq_true_eq] at h
    obtain ⟨h1, h2, h3, h4⟩ := h
    have b1 := (Rat.cast_lt (K := ℝ)).2 h1
    have b2 := (Rat.cast_lt (K := ℝ)).2 h2
    have b3 := (Rat.cast_lt (K := ℝ)).2 h3
    have b4 := (Rat.cast_lt (K := ℝ)).2 h4
    push_cast at b1 b2 b3 b4
    constructor
    · rcases le_or_gt 0 ((s : ℝ) + 1) with hs1 | hs1 <;> nlinarith
    · rcases le_or_gt 0 ((s : ℝ) - 1) with hs1 | hs1 <;> nlinarith

omit hS hs in
lemma branchM_spec {α y : ℚ} {m : ℤ} (h : branchM α y = some m) : branchOk α y m = true := by
  unfold branchM at h
  exact List.find?_some h

omit hS in
lemma clog_rat (a : ℚ) :
    Complex.log (a : ℂ) = (Real.log |(a : ℝ)| : ℂ) + (if a < 0 then Real.pi else 0) * Complex.I := by
  rw [← Complex.ofReal_ratCast]
  apply Complex.ext
  · simp [Complex.log_re]
  · rw [Complex.log_im]
    split_ifs with ha
    · rw [Complex.arg_ofReal_of_neg (by exact_mod_cast ha)]; simp
    · rw [Complex.arg_ofReal_of_nonneg (by exact_mod_cast not_lt.1 ha)]; simp

omit hS hs in
lemma rootPow_eq : ∀ (ks : List ℕ) (rs : List (ℚ × ℕ × β)), (∀ t ∈ rs, 0 < t.2.1) →
    rootPow ks rs = Complex.exp ((rootLogR ks rs : ℂ) + (rootSign ks rs : ℂ) * (Real.pi * Complex.I))
  | k :: ks, (a, n, θ) :: rs, hr => by
    have hn : (n : ℂ) ≠ 0 := by exact_mod_cast (hr _ List.mem_cons_self).ne'
    rw [rootPow, rootLogR, rootSign, rootPow_eq ks rs fun t ht ↦ hr t (List.mem_cons_of_mem _ ht),
      ← Complex.exp_nat_mul, ← Complex.exp_add, clog_rat a]
    congr 1
    push_cast
    split_ifs <;> push_cast <;> field_simp <;> ring
  | [], _, _ => by simp [rootPow, rootLogR, rootSign]
  | _ :: _, [], _ => by simp [rootPow, rootLogR, rootSign]

lemma logMonoData_spec {c : PT β T.r} {q σ : ℚ} {ks : List ℕ} {ns : List ℤ}
    (h : T.logMonoData c = some (q, ks, ns, σ)) :
    q ≠ 0 ∧ ns.length = T.expB.length ∧
      V hS hs c = q * rootPow ks T.roots * Complex.exp (T.esum ω ns T.expB) ∧
      (∃ m : ℤ, σ = (if q < 0 then 1 else 0) + rootSign ks T.roots - 2 * m) ∧
      -Real.pi < (σ : ℝ) * Real.pi + (T.esum ω ns T.expB).im ∧
      (σ : ℝ) * Real.pi + (T.esum ω ns T.expB).im ≤ Real.pi := by
  unfold logMonoData at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
  obtain ⟨⟨q', k', ns'⟩, hd, y, hy, m, hm, h⟩ := h
  simp only [Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl, rfl⟩ := h
  obtain ⟨hl, b, hb, hv⟩ := monoData_spec hS hs hd
  obtain ⟨hq, hvb⟩ := rootMono_spec hs hb
  have hsum := imSum_spec hs ns' T.expB hs.expLen hy
  have hb' := branchOk_spec (branchM_spec hm)
  rw [hsum]
  exact ⟨hq, hl, by rw [hv, hvb], ⟨m, rfl⟩, hb'⟩

/-- The code of a positive rational's logarithm. -/
lemma V_logCode_ratExps {x : ℚ} {e : List ℤ} (hx : ratExps T.logB x = some e) :
    V hS hs (T.logCode e) = (Real.log x : ℂ) := by
  have hB : ∀ b ∈ T.logB, 0 < b := fun b hb ↦ by have := okBase_pos hs.base hb; omega
  have hwl : ∀ i < T.logB.length, T.wv ω M0 (0 + i) = Complex.log (T.logB.getD i 0) := by
    intro i hi
    rw [wv_lt0 (by simp [r0, np]; omega)]
    simp [wv0, hi]
  obtain ⟨hl, -, hpw⟩ := ratExps_spec hx
  rw [logCode, V_logCodeAt hS hs T.logB e 0 hl (by simp [hl, r, r1, r0, np]; omega) hwl, ← hpw,
    ← exp_rlog T.logB e hB, Real.log_exp]

lemma V_esumCode : ∀ (ns : List ℤ) (vs : List (List ℚ)), (∀ v ∈ vs, v.length ≤ T.dim) →
    V hS hs (combo T.P T.r (ns.map (Int.cast : ℤ → ℚ)) (vs.map fun v ↦ up T.P T.r (T.ofCoords v))) =
      T.esum ω ns vs
  | [], _, _ => by simp [esum, V, combo]
  | _ :: _, [], _ => by simp [esum, V, combo]
  | n :: ns, v :: vs, hv => by
    have ih := V_esumCode ns vs fun u hu ↦ hv u (List.mem_cons_of_mem _ hu)
    simp only [List.map_cons, combo, esum, List.zipWith_cons_cons, List.sum_cons] at ih ⊢
    rw [V_add, V_mul, V_cst, V_up, ih, hs.ofCoords v (hv v List.mem_cons_self), bval]
    push_cast; rfl

/-- **The logarithm of a monomial**, from its data. -/
lemma logMonoData_log {c : PT β T.r} {q σ : ℚ} {ks : List ℕ} {ns : List ℤ}
    (hd : T.logMonoData c = some (q, ks, ns, σ)) :
    Complex.log (V hS hs c) = (Real.log |(q : ℝ)| : ℂ) + (rootLogR ks T.roots : ℂ) +
      (T.esum ω ns T.expB + (σ : ℂ) * (Real.pi * Complex.I)) := by
  obtain ⟨hq, -, hv, ⟨m, hσ⟩, hlo, hhi⟩ := logMonoData_spec hS hs hd
  set S := T.esum ω ns T.expB
  set W : ℂ := (Real.log |(q : ℝ)| : ℂ) + (rootLogR ks T.roots : ℂ) +
    (S + (σ : ℂ) * (Real.pi * Complex.I)) with hW
  have hW2 : W = Complex.log q + ((rootLogR ks T.roots : ℂ) + (rootSign ks T.roots : ℂ) * (Real.pi * Complex.I)) +
      S + ((-m : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
    rw [hW, clog_rat q, hσ]
    push_cast
    split_ifs <;> push_cast <;> ring
  have hexp : Complex.exp W = V hS hs c := by
    rw [hW2, Complex.exp_add, Complex.exp_add, Complex.exp_add, Complex.exp_log (by exact_mod_cast hq),
      ← rootPow_eq ks T.roots fun t ht ↦ (hs.root t ht).1, Complex.exp_int_mul_two_pi_mul_I, hv, mul_one]
  have him : W.im = (σ : ℝ) * Real.pi + S.im := by
    rw [hW]; simp; ring
  rw [← hexp, Complex.log_exp (by rw [him]; linarith) (by rw [him]; linarith)]

/-- The imaginary part of the logarithm of a monomial. -/
lemma logMonoData_im {c : PT β T.r} {q σ : ℚ} {ks : List ℕ} {ns : List ℤ}
    (hd : T.logMonoData c = some (q, ks, ns, σ)) :
    (Complex.log (V hS hs c)).im = (σ : ℝ) * Real.pi + (T.esum ω ns T.expB).im := by
  rw [logMonoData_log hS hs hd]; simp; ring

/-- The code of `Σ (kᵢ / nᵢ) log |aᵢ|`. -/
lemma V_rootLogs : ∀ (ks : List ℕ) (rs : List (ℚ × ℕ × β)) {d : PT β T.r}, T.rootLogs ks rs = some d →
    V hS hs d = (rootLogR ks rs : ℂ)
  | k :: ks, (a, n, θ) :: rs, d, h => by
    unfold rootLogs at h
    by_cases hk : k = 0
    · simp only [hk, ite_true, Option.bind_eq_bind, Option.bind_some, Option.bind_eq_some_iff,
        Option.pure_def, Option.some.injEq] at h
      obtain ⟨s', hs', rfl⟩ := h
      rw [V_add, V_rootLogs ks rs hs', rootLogR, hk]
      simp [V]
    · simp only [hk, ite_false, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
        Option.some.injEq] at h
      obtain ⟨l, hl, s', hs', rfl⟩ := h
      obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.1 hl
      rw [V_add, V_rootLogs ks rs hs', rootLogR, V_mul, V_cst, V_logCode_ratExps hS hs he]
      push_cast
      rfl
  | [], _, d, h => by simp only [rootLogs, Option.some.injEq] at h; subst h; simp [V, rootLogR]
  | _ :: _, [], d, h => by simp only [rootLogs, Option.some.injEq] at h; subst h; simp [V, rootLogR]

/-- **The code of the logarithm of a monomial** has the logarithm's value, its branch included. -/
lemma logMono_val {c d : PT β T.r} (h : T.logMono c = some d) :
    V hS hs d = Complex.log (V hS hs c) := by
  unfold logMono at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
  obtain ⟨⟨q, ks, ns, σ⟩, hd, eq, heq, ea, hea, Pc, hPc, rfl⟩ := h
  unfold piCode at hPc
  dsimp only at heq hea hPc ⊢
  have hVP : V hS hs Pc = (σ : ℂ) * (Real.pi * Complex.I) := by
    by_cases h0 : σ = 0
    · simp only [h0, ite_true, Option.some.injEq] at hPc
      subst hPc; simp [h0, V]
    · by_cases hpi : T.pi = true
      · simp only [h0, hpi, ite_false, ite_true, Option.some.injEq] at hPc
        subst hPc
        have hlr0 : T.logB.length < T.r0 := by simp [r0, np, hpi]; omega
        have hlr : T.logB.length < T.r := by simp [r, r1]; omega
        rw [V_mul, V_cst, V_gen hS hs hlr, wv_lt0 hlr0]
        simp [wv0, hpi]
      · simp [h0, hpi] at hPc
  rw [V_add, V_add, V_logCode_ratExps hS hs heq, V_rootLogs hS hs ks T.roots hea, V_add,
    V_esumCode hS hs ns T.expB hs.expLen, hVP, logMonoData_log hS hs hd]
  have hqa : ((|q| : ℚ) : ℝ) = |(q : ℝ)| := by push_cast; rfl
  rw [show ((Real.log ((|q| : ℚ) : ℝ) : ℝ) : ℂ) = (Real.log |(q : ℝ)| : ℂ) by rw [hqa]]

/-! ### Balls for the values -/

section Balls

open QI

omit hS hs in
lemma logNatNum_to (b : ℕ) : (logNatNum b).To (Real.log b : ℂ) := by
  unfold logNatNum
  split_ifs with h
  · refine (logPos_to (CSeq.to_const _) _).cast ?_
    rw [QI.toC_rat, Complex.ofReal_log (Nat.cast_nonneg _)]; push_cast; rfl
  · have : b = 0 := by omega
    subst this
    exact (CSeq.to_const _).cast (by simp)

omit hS hs in
lemma piNum_to : piNum.To (Real.pi * Complex.I) :=
  (unitLog_to (Or.inr (Or.inr (Or.inr rfl)))).cast (by
    rw [show QI.toC (-1, 0) = -1 by apply Complex.ext <;> simp [QI.toC], Complex.log_neg_one])

omit hS hs in
lemma logRatNum_to (a : ℚ) : (logRatNum a).To (Complex.log a) := by
  have hl : (((logNatNum a.num.natAbs).add (logNatNum a.den).neg).round).To
      (Real.log |(a : ℝ)| : ℂ) := by
    refine (((logNatNum_to _).add (logNatNum_to _).neg).round).cast ?_
    have hd : (a.den : ℝ) ≠ 0 := by exact_mod_cast a.den_ne_zero
    have ha : |(a : ℝ)| = (a.num.natAbs : ℝ) / a.den := by
      rw [Rat.cast_def, abs_div, Nat.cast_natAbs, Int.cast_abs]
      simp
    by_cases h0 : a.num = 0
    · have : a = 0 := Rat.zero_of_num_zero h0
      subst this; simp
    · rw [ha, Real.log_div (by simpa using h0) hd]; push_cast; ring
  unfold logRatNum
  rw [clog_rat a]
  split_ifs with h
  · exact (hl.add piNum_to).round.cast (by simp [h])
  · exact hl.cast (by simp [h])

omit hS hs in
lemma rootNum_to (a : ℚ) (n : ℕ) : (rootNum a n).To (Complex.exp (Complex.log a / n)) := by
  refine ((((logRatNum_to a).mul (CSeq.to_const _)).round).exp).cast ?_
  rw [QI.toC_rat]; push_cast; ring_nf

omit hS hs in
lemma powN_to {x : CSeq} {X : ℂ} (hx : x.To X) : ∀ i, (powN x i).To (X ^ i)
  | 0 => (CSeq.to_const _).cast (by simp)
  | i + 1 => ((hx.mul (powN_to hx i)).round).cast (by ring)

/-- Balls for a list. -/
def ListTo : List CSeq → List ℂ → Prop
  | [], [] => True
  | f :: fs, x :: xs => f.To x ∧ ListTo fs xs
  | _, _ => False

omit hS hs in
lemma combN_to : ∀ (v : List ℚ) {fs : List CSeq} {xs : List ℂ}, ListTo fs xs →
    (combN v fs).To (List.zipWith (fun (q : ℚ) x ↦ (q : ℂ) * x) v xs).sum
  | [], _, _, _ => by simp [combN]; exact (CSeq.to_const _).cast (by simp)
  | _ :: _, [], [], _ => by simp [combN]; exact (CSeq.to_const _).cast (by simp)
  | _ :: _, [], _ :: _, h => by simp [ListTo] at h
  | _ :: _, _ :: _, [], h => by simp [ListTo] at h
  | q :: v, f :: fs, x :: xs, h => by
    have ih := combN_to v h.2
    simp only [combN, List.zipWith_cons_cons, List.foldr_cons, List.sum_cons] at ih ⊢
    exact ((((CSeq.to_const _).mul h.1).round).add ih).round.cast (by simp)

omit hS hs in
lemma listTo_append : ∀ {fs gs : List CSeq} {xs ys : List ℂ}, ListTo fs xs → ListTo gs ys →
    ListTo (fs ++ gs) (xs ++ ys)
  | [], _, [], _, _, h => h
  | f :: fs, _, x :: xs, _, h1, h2 => ⟨h1.1, listTo_append h1.2 h2⟩
  | [], _, _ :: _, _, h, _ => by simp [ListTo] at h
  | _ :: _, _, [], _, h, _ => by simp [ListTo] at h

omit hS hs in
lemma listTo_flatMap {γ : Type} {f : γ → List CSeq} {g : γ → List ℂ} (h : ∀ c, ListTo (f c) (g c)) :
    ∀ L : List γ, ListTo (L.flatMap f) (L.flatMap g)
  | [] => by simp [ListTo]
  | c :: L => by simpa using listTo_append (h c) (listTo_flatMap h L)

omit hS hs in
lemma listTo_map {γ : Type} {v : γ → ℂ} {F : CSeq → CSeq} {G : γ → ℂ}
    (hFG : ∀ f m, f.To (v m) → (F f).To (G m)) :
    ∀ {fs : List CSeq} {ms : List γ}, ListTo fs (ms.map v) → ListTo (fs.map F) (ms.map G)
  | [], [], _ => by simp [ListTo]
  | f :: fs, m :: ms, h => ⟨hFG f m h.1, listTo_map hFG h.2⟩
  | [], _ :: _, h => by simp [ListTo] at h
  | _ :: _, [], h => by simp [ListTo] at h

omit hS hs in
lemma monosB_to : ∀ (L : List (ℕ × β × CSeq)), (∀ g ∈ L, g.2.2.To (M0.val g.2.1)) →
    ListTo (monosB (L.map fun g ↦ (g.1, g.2.2)))
      ((monos T.P.O (L.map fun g ↦ ((0 : ℚ), g.1, g.2.1))).map fun m ↦ M0.val m.1)
  | [], _ => by
    simp only [List.map_nil, monosB, monos, List.map_cons, Model.val_one]
    exact ⟨(CSeq.to_const _).cast (by simp), trivial⟩
  | (n, θ, x) :: L, hL => by
    have ih := monosB_to L fun g hg ↦ hL g (List.mem_cons_of_mem _ hg)
    have hx := hL _ List.mem_cons_self
    simp only at hx
    simp only [List.map_cons, monosB, monos, List.map_flatMap, List.map_map]
    refine listTo_flatMap (fun k ↦ ?_) _
    exact listTo_map (fun f m hfm ↦ (((powN_to hx k).mul hfm).round).cast
      (by simp only [Function.comp, Model.val_mul, Model.val_zpowC, zpow_natCast])) ih

omit hS in
include hs in
lemma pwNum_to : ListTo T.pwNum (T.pwC.map M0.val) := by
  rw [pwNum, pwC, List.map_map]
  refine monosB_to T.pwL fun g hg ↦ ?_
  rcases List.mem_append.1 hg with hg | hg
  · obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hg
    exact (rootNum_to t.1 t.2.1).cast (hs.root t ht).2.symm
  · exact hs.xg g hg

omit hS hs in
lemma Model.val_combC (v : List ℚ) : ∀ xs : List β,
    M0.val (T.combC v xs) = (List.zipWith (fun (q : ℚ) x ↦ (q : ℂ) * x) v (xs.map M0.val)).sum := by
  induction v with
  | nil => intro xs; simp [combC]
  | cons q v ih =>
    intro xs
    cases xs with
    | nil => simp [combC]
    | cons x xs =>
      have := ih xs
      simp only [combC, List.zipWith_cons_cons, List.foldr_cons, List.map_cons, List.sum_cons,
        Model.val_add, Model.val_mul, Model.val_ratCode] at this ⊢
      rw [this]

omit hS hs in
lemma coordsOf_spec {b : β} {v : List ℚ} (h : T.coordsOf b = some v) :
    M0.val b = (List.zipWith (fun (q : ℚ) x ↦ (q : ℂ) * x) v (T.pwC.map M0.val)).sum := by
  unfold coordsOf at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨v', -, h⟩ := h
  split_ifs at h with hz
  cases h
  rw [M0.val_eq_of_isZero hz, Model.val_combC]

omit hS in
include hs in
lemma cNum_to {b : β} (h : (T.coordsOf b).isSome = true) : (T.cNum b).To (M0.val b) := by
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 h
  unfold cNum
  rw [hv, coordsOf_spec hv]
  exact combN_to v (pwNum_to hs)

omit hS in
include hs in
/-- **Balls for a code** converge to its value, for values each transcendental over the earlier ones. -/
lemma codeNum_to (w : ℕ → CSeq) (W : ℕ → ℂ) :
    ∀ (r : ℕ) (ht : ∀ j < r, Transcendental (Ef W j) (W j)) (c : PT β r), T.codeWf r c = true →
      (∀ j < r, (w j).To (W j)) → (T.codeNum w r c).To (evalCode M0 W r c)
  | 0, _, b, hc, _ => cNum_to hs hc
  | r + 1, ht, c, hc, hw => by
    simp only [codeWf, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true] at hc
    obtain ⟨⟨hd, h1⟩, h2⟩ := hc
    have ht' : ∀ j < r, Transcendental (Ef W j) (W j) := fun j hj ↦ ht j (by omega)
    have ih := codeNum_to w W r ht'
    have hwr := hw r (by omega)
    have hw' : ∀ j < r, (w j).To (W j) := fun j hj ↦ hw j (by omega)
    have e1 := CSeq.horner_to hwr c.1 fun a ha ↦ ih a (h1 a ha) hw'
    have e2 := CSeq.horner_to hwr c.2 fun a ha ↦ ih a (h2 a ha) hw'
    set M := towerModel M0 hs.alg W r ht'
    have hval : ∀ p : GPoly (PT β r), polyEval (evalCode M0 W r) p (W r) =
        (GPoly.toPoly M.1.R.M p).eval₂ M.1.ev (W r) := fun p ↦ by
      rw [eval₂_toPoly]
      congr 1
      funext a
      exact (towerModel_val_eq M0 hs.alg W r ht' a).symm
    have hne : polyEval (evalCode M0 W r) c.2 (W r) ≠ 0 := by
      rw [hval]
      refine eval₂_ne_zero M.1 (Ef W r) M.2 (ht r (by omega)) _ fun h0 ↦ ?_
      rw [← GPoly.isZero_iff M.1.R.M] at h0
      simp [h0] at hd
    exact ((e1.mul (e2.inv hne)).round).cast (by simp [evalCode, div_eq_mul_inv])

end Balls

omit hS in
include hs in
lemma paramNum0_to (hc : ∀ v ∈ T.expB, (T.coordsOf (T.ofCoords v)).isSome = true) {j : ℕ}
    (hj : j < T.r0) : (T.paramNum0 j).To (T.wv0 ω j) := by
  unfold paramNum0 wv0
  split_ifs with h1 h2
  · exact (logNatNum_to _).cast (by rw [Complex.ofReal_log (Nat.cast_nonneg _)]; push_cast; rfl)
  · exact piNum_to
  · have hge : T.np ≤ j := by
      simp only [np]; split_ifs with hp
      · have : j ≠ T.logB.length := fun e ↦ h2 ⟨hp, e⟩
        omega
      · omega
    have hlt : j - T.np < T.expB.length := by simp only [r0] at hj; omega
    have hv : T.expB.getD (j - T.np) [] ∈ T.expB := by
      rw [List.getD_eq_getElem _ _ hlt]; exact List.getElem_mem _
    refine (cNum_to hs (hc _ hv)).exp.cast ?_
    rw [hs.ofCoords _ (hs.expLen _ hv), bval]

include hS hs in
lemma paramNum1_to (hc : ∀ v ∈ T.expB, (T.coordsOf (T.ofCoords v)).isSome = true)
    (hu : ∀ u ∈ T.upL, T.codeWf T.r0 u = true) {j : ℕ} (hj : j < T.r1) :
    (T.paramNum1 j).To (T.wv1 ω M0 j) := by
  unfold paramNum1 wv1
  split_ifs with h1
  · exact paramNum0_to hs hc h1
  · have hlt : j - T.r0 < T.upL.length := by simp only [r1] at hj; rw [upL_length]; omega
    have hm : T.upL.getD (j - T.r0) (ops T.P T.r0).O.zero ∈ T.upL := by
      rw [List.getD_eq_getElem _ _ hlt]; exact List.getElem_mem _
    exact (codeNum_to hs _ _ T.r0 (hs.trans0 hS) _ (hu _ hm) fun i hi ↦ paramNum0_to hs hc hi).exp

omit hS hs in
lemma dirOf_false {b : CBall} {c : QI} (h : dirOf false b = some c) :
    c = (1, 0) ∨ c = (0, 1) ∨ c = (0, -1) := by
  unfold dirOf at h
  split_ifs at h <;> simp_all

omit hS hs in
/-- `logIm` bounds the imaginary part of the principal logarithm. -/
lemma logIm_spec {f : CSeq} {x : ℂ} (hf : f.To x) {k : ℕ} {lo hi s : ℚ}
    (h : logIm f k = some (lo, hi, s)) :
    (lo : ℝ) + s * Real.pi ≤ (Complex.log x).im ∧ (Complex.log x).im ≤ hi + s * Real.pi := by
  unfold logIm at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq,
    Prod.mk.injEq] at h
  obtain ⟨b, hb, c, hc, q, hq, l, hl, rfl, rfl, rfl⟩ := h
  obtain ⟨-, -, hlog⟩ := dirOf_sound (fun h ↦ absurd h Bool.false_ne_true) (hf.1 _ b hb) hc
  have ht : ((f.mul (CSeq.const (QI.inv c))).round).To (x * QI.toC (QI.inv c)) :=
    (hf.mul (CSeq.to_const _)).round
  obtain ⟨i, -, hi⟩ := List.exists_of_findSome?_eq_some hq
  obtain ⟨r, hr⟩ := test_of_searchStep hi
  obtain ⟨h0, h1⟩ := logTestQ_sound ht hr
  have hn := (ht.logNear (Complex.exp_log h0) h1).1 _ l hl
  have him := (Complex.abs_im_le_norm _).trans hn
  rw [Complex.sub_im] at him
  have hc' : (Complex.log (QI.toC c)).im =
      ((if c = (0, 1) then 1 / 2 else if c = (0, -1) then -1 / 2 else 0 : ℚ) : ℝ) * Real.pi := by
    rcases dirOf_false hc with rfl | rfl | rfl
    · rw [show QI.toC (1, 0) = 1 by apply Complex.ext <;> simp [QI.toC], Complex.log_one]; norm_num
    · rw [QI.toC_I, Complex.log_I]; norm_num; ring
    · rw [QI.toC_negI, Complex.log_neg_I]; norm_num; ring
  rw [hlog, Complex.add_im, hc']
  have e : (QI.toC l.1).im = (l.1.2 : ℝ) := by simp [QI.toC]
  rw [e] at him
  obtain ⟨a1, a2⟩ := abs_le.1 him
  push_cast
  constructor <;> linarith

omit hS in
include hs in
lemma evalCode_isZero {W : ℕ → ℂ} {r : ℕ} (ht : ∀ j < r, Transcendental (Ef W j) (W j))
    {a : PT β r} (h : (ops T.P r).O.isZero a = true) : evalCode M0 W r a = 0 := by
  rw [← towerModel_val_eq M0 hs.alg W r ht, Model.val, (CField.isZero_iff _ a).1 h, map_zero]

omit hS in
include hs in
lemma evalCode_one {W : ℕ → ℂ} {r : ℕ} (ht : ∀ j < r, Transcendental (Ef W j) (W j)) :
    evalCode M0 W r (ops T.P r).O.one = 1 := by
  rw [← towerModel_val_eq M0 hs.alg W r ht, Model.val_one]

omit hS hs in
lemma polyEval_im {α : Type} {g : α → ℂ} {X : ℂ} (hX : X.im = 0) :
    ∀ p : List α, (∀ a ∈ p, (g a).im = 0) → (polyEval g p X).im = 0
  | [], _ => by simp [polyEval]
  | a :: p, h => by
    simp [polyEval, Complex.mul_im, hX, h a List.mem_cons_self,
      polyEval_im hX p fun b hb ↦ h b (List.mem_cons_of_mem _ hb)]

omit hS hs in
lemma polyEval_head {α : Type} {g : α → ℂ} {X : ℂ} :
    ∀ p : List α, (∀ a ∈ p.drop 1, g a = 0) → (∀ a ∈ p, (g a).im = 0) → (polyEval g p X).im = 0
  | [], _, _ => by simp [polyEval]
  | a :: p, h0, h => by
    have : polyEval g p X = 0 := by
      clear h
      induction p with
      | nil => simp [polyEval]
      | cons b p ih =>
        simp only [List.drop_one, List.tail_cons, List.mem_cons, forall_eq_or_imp] at h0
        simp only [polyEval, h0.1, zero_add]
        rw [ih (by simpa using h0.2)]; simp
    simp [polyEval, this, h a List.mem_cons_self]

/-- `z` is real (`t = false`) or purely imaginary (`t = true`). -/
def IsPar (t : Bool) (z : ℂ) : Prop := (if t then z.re else z.im) = 0

omit hS hs in
lemma isPar_zero (t : Bool) : IsPar t 0 := by cases t <;> simp [IsPar]

omit hS hs in
lemma isPar_add {t : Bool} {a b : ℂ} (ha : IsPar t a) (hb : IsPar t b) : IsPar t (a + b) := by
  cases t <;> simp_all [IsPar]

omit hS hs in
lemma isPar_mul {s t : Bool} {a b : ℂ} (ha : IsPar s a) (hb : IsPar t b) : IsPar (xor s t) (a * b) := by
  cases s <;> cases t <;> simp_all [IsPar, Complex.mul_re, Complex.mul_im]

omit hS hs in
lemma isPar_inv {t : Bool} {a : ℂ} (ha : IsPar t a) : IsPar t a⁻¹ := by
  cases t <;> simp_all [IsPar, Complex.inv_re, Complex.inv_im]

omit hS hs in
lemma homPoly_spec {α : Type} {f : Bool → α → Bool} {z : α → Bool} {w : Bool} {g : α → ℂ} {X : ℂ}
    (hX : IsPar w X) : ∀ (p : List α) (t : Bool), (∀ a ∈ p, z a = true → g a = 0) →
      (∀ a ∈ p, ∀ t, f t a = true → IsPar t (g a)) → homPoly f z w t p = true → IsPar t (polyEval g p X)
  | [], t, _, _, _ => by simpa [polyEval] using isPar_zero t
  | a :: p, t, hz, hf, h => by
    simp only [homPoly, Bool.and_eq_true, Bool.or_eq_true] at h
    have ih := homPoly_spec hX p (xor t w) (fun b hb ↦ hz b (List.mem_cons_of_mem _ hb))
      (fun b hb ↦ hf b (List.mem_cons_of_mem _ hb)) h.2
    have ha : IsPar t (g a) := by
      rcases h.1 with h0 | h1
      · rw [hz a List.mem_cons_self h0]; exact isPar_zero t
      · exact hf a List.mem_cons_self t h1
    have hm := isPar_mul hX ih
    rw [show xor w (xor t w) = t by cases t <;> cases w <;> rfl] at hm
    exact isPar_add ha hm

omit hS hs in
lemma polyEval_const {α : Type} {g : α → ℂ} {X : ℂ} :
    ∀ p : List α, (∀ a ∈ p.drop 1, g a = 0) → polyEval g p X = (p.head?.map g).getD 0
  | [], _ => by simp [polyEval]
  | a :: p, h0 => by
    have : polyEval g p X = 0 := by
      induction p with
      | nil => simp [polyEval]
      | cons b p ih =>
        simp only [List.drop_one, List.tail_cons, List.mem_cons, forall_eq_or_imp] at h0
        simp only [polyEval, h0.1, zero_add]
        rw [ih (by simpa using h0.2)]; simp
    simp [polyEval, this]

omit hS in
include hs in
lemma rePart_spec' {b : β} {x : ℚ} (h : T.rePart b = some x) : (M0.val b).re = x := by
  unfold rePart at h
  cases hi : T.imag with
  | some ι =>
    rw [hi] at h
    cases hr : relQ T.P 0 [T.P.O.one, ι] b with
    | none => simp [hr] at h
    | some w =>
      simp only [hr, Option.bind_eq_bind, Option.bind_some] at h
      split_ifs at h with hz
      cases h
      rw [M0.val_eq_of_isZero hz]
      simp [hs.imag ι hi]
  | none =>
    rw [hi] at h
    split_ifs at h with hz
    cases h
    rw [show M0.val b = 0 by rw [Model.val, (CField.isZero_iff _ b).1 hz, map_zero]]; simp

omit hS in
include hs in
/-- **Codes of a parity have values of that parity**, given the parities of the parameters. -/
lemma parCode_spec (pk : ℕ → Option Bool) (W : ℕ → ℂ) :
    ∀ (r : ℕ) (ht : ∀ j < r, Transcendental (Ef W j) (W j)) (s : Bool) (c : PT β r),
      T.parCode pk s r c = true → (∀ j < r, ∀ w, pk j = some w → IsPar w (W j)) →
        IsPar s (evalCode M0 W r c)
  | 0, _, s, b, hc, _ => by
    show IsPar s (M0.val b)
    cases s
    · simp only [parCode, beq_iff_eq, Bool.false_eq_true, ite_false] at hc
      simpa [IsPar] using imPart_spec' hs hc
    · simp only [parCode, beq_iff_eq, ite_true] at hc
      simpa [IsPar] using rePart_spec' hs hc
  | r + 1, ht, s, c, hc, hW => by
    have ht' : ∀ j < r, Transcendental (Ef W j) (W j) := fun j hj ↦ ht j (by omega)
    have hW' : ∀ j < r, ∀ w, pk j = some w → IsPar w (W j) := fun j hj ↦ hW j (by omega)
    have hz : ∀ a : PT β r, (ops T.P r).O.isZero a = true → evalCode M0 W r a = 0 :=
      fun a ha ↦ evalCode_isZero hs ht' ha
    have hrec : ∀ t (a : PT β r), T.parCode pk t r a = true → IsPar t (evalCode M0 W r a) :=
      fun t a ha ↦ parCode_spec pk W r ht' t a ha hW'
    -- each part has the parity asked for
    have hom : ∀ t (p : GPoly (PT β r)), (match pk r with
        | some w => homPoly (fun t a ↦ T.parCode pk t r a) (ops T.P r).O.isZero w t p
        | none => (p.drop 1).all (ops T.P r).O.isZero &&
            p.all fun a ↦ (ops T.P r).O.isZero a || T.parCode pk t r a) = true →
        IsPar t (polyEval (evalCode M0 W r) p (W r)) := by
      intro t p hp
      cases hk : pk r with
      | some w =>
        rw [hk] at hp
        exact homPoly_spec (hW r (by omega) w hk) p t (fun a _ ha ↦ hz a ha) (fun a _ t ha ↦ hrec t a ha) hp
      | none =>
        rw [hk] at hp
        simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true] at hp
        rw [polyEval_const p fun a ha ↦ hz a (hp.1 a ha)]
        cases p with
        | nil => exact isPar_zero t
        | cons a p =>
          rcases hp.2 a List.mem_cons_self with h0 | h1
          · simpa [hz a h0] using isPar_zero t
          · simpa using hrec t a h1
    simp only [parCode, Bool.or_eq_true, Bool.and_eq_true] at hc
    show IsPar s (polyEval (evalCode M0 W r) c.1 (W r) / polyEval (evalCode M0 W r) c.2 (W r))
    rw [div_eq_mul_inv]
    rcases hc with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have := isPar_mul (hom s c.1 h1) (isPar_inv (hom false c.2 h2))
      simpa using this
    · have := isPar_mul (hom (!s) c.1 h1) (isPar_inv (hom true c.2 h2))
      simpa using this

include hS hs in
lemma paramKind1_spec {j : ℕ} (hj : j < T.r1) {w : Bool} (h : T.paramKind1 j = some w) :
    IsPar w (T.wv1 ω M0 j) := by
  have h0 : ∀ i < T.r0, ∀ w, T.paramKind0 i = some w → IsPar w (T.wv0 ω i) := by
    intro i hi w hp
    unfold paramKind0 at hp
    unfold wv0
    split_ifs at hp ⊢ with g1 g2 g3 <;> simp only [Option.some.injEq] at hp <;> subst hp
    · simp only [IsPar, Bool.false_eq_true, ite_false]
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_log (Nat.cast_nonneg _), Complex.ofReal_im]
    · simp [IsPar]
    · have hge : T.np ≤ i := by
        simp only [np]; split_ifs with hp
        · have : i ≠ T.logB.length := fun e ↦ g2 ⟨hp, e⟩
          omega
        · omega
      have hlt : i - T.np < T.expB.length := by simp only [r0] at hi; omega
      have hv : T.expB.getD (i - T.np) [] ∈ T.expB := by
        rw [List.getD_eq_getElem _ _ hlt]; exact List.getElem_mem _
      have := imPart_spec hs (hs.expLen _ hv)
        (show T.imPart (T.ofCoords (T.expB.getD (i - T.np) [])) = some 0 by exact beq_iff_eq.1 g3)
      simp only [IsPar, Bool.false_eq_true, ite_false]
      rw [Complex.exp_im, this]; simp
  unfold paramKind1 at h
  unfold wv1
  split_ifs at h ⊢ with g g'
  · exact h0 j g w h
  · simp only [Option.some.injEq] at h
    subst h
    have := parCode_spec hs _ _ T.r0 (hs.trans0 hS) false _ g' h0
    simp only [IsPar, Bool.false_eq_true, ite_false] at this ⊢
    rw [Complex.exp_im, uval, this]; simp

include hS hs in
/-- `logImCode` bounds the imaginary part of the logarithm of a code of level `r₁`. -/
lemma logImCode_spec (hc : ∀ v ∈ T.expB, (T.coordsOf (T.ofCoords v)).isSome = true)
    (hu : ∀ u ∈ T.upL, T.codeWf T.r0 u = true) {x : PT β T.r1} (hx : T.codeWf T.r1 x = true)
    {lo hi s : ℚ} (h : T.logImCode x = some (lo, hi, s)) :
    (lo : ℝ) + s * Real.pi ≤ (Complex.log (evalCode M0 (T.wv1 ω M0) T.r1 x)).im ∧
      (Complex.log (evalCode M0 (T.wv1 ω M0) T.r1 x)).im ≤ hi + s * Real.pi := by
  have hf := codeNum_to hs T.paramNum1 (T.wv1 ω M0) T.r1 (hs.trans1 hS) x hx
    fun j hj ↦ paramNum1_to hS hs hc hu hj
  unfold logImCode at h
  split_ifs at h with hr
  · set X := evalCode M0 (T.wv1 ω M0) T.r1 x
    have hX : X.im = 0 := by
      have := parCode_spec hs _ _ T.r1 (hs.trans1 hS) false x hr fun j hj w hp ↦ paramKind1_spec hS hs hj hp
      simpa [IsPar] using this
    have hXr : X = (X.re : ℂ) := by apply Complex.ext <;> simp [hX]
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨b, hb, h⟩ := h
    have hn := (Complex.abs_re_le_norm _).trans (hf.1 _ b hb)
    rw [Complex.sub_re] at hn
    have e : (QI.toC b.1).re = (b.1.1 : ℝ) := by simp [QI.toC]
    rw [e] at hn
    obtain ⟨a1, a2⟩ := abs_le.1 hn
    split_ifs at h with g1 g2 <;> simp only [Option.some.injEq, Prod.mk.injEq] at h <;>
      obtain ⟨rfl, rfl, rfl⟩ := h
    · have : (0 : ℝ) ≤ X.re := by
        have : (b.2 : ℝ) < b.1.1 := by exact_mod_cast g1
        linarith
      rw [hXr, Complex.log_im, Complex.arg_ofReal_of_nonneg this]; simp
    · have : X.re < 0 := by
        have : (b.1.1 : ℝ) < -b.2 := by exact_mod_cast g2
        linarith
      rw [hXr, Complex.log_im, Complex.arg_ofReal_of_neg this]; simp
  · exact logIm_spec hf h

omit hS hs in
lemma piLo_le (x : ℚ) : (piLo x : ℝ) ≤ x / (2 * Real.pi) := by
  have p1 := Real.pi_gt_d6
  have p2 := Real.pi_lt_d6
  unfold piLo
  split_ifs with g
  · have g' : (0 : ℝ) ≤ x := by exact_mod_cast g
    push_cast
    rw [mul_div_assoc]
    exact div_le_div_of_nonneg_left g' (by positivity) (by linarith)
  · have g' : (x : ℝ) < 0 := by push Not at g; exact_mod_cast g
    push_cast
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith

omit hS hs in
lemma le_piHi (x : ℚ) : x / (2 * Real.pi) ≤ (piHi x : ℝ) := by
  have p1 := Real.pi_gt_d6
  have p2 := Real.pi_lt_d6
  unfold piHi
  split_ifs with g
  · have g' : (0 : ℝ) ≤ x := by exact_mod_cast g
    push_cast
    rw [mul_div_assoc]
    exact div_le_div_of_nonneg_left g' (by positivity) (by linarith)
  · have g' : (x : ℝ) < 0 := by push Not at g; exact_mod_cast g
    push_cast
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith

omit hS hs in
/-- `intIn` finds the one integer `m` with `lo + sπ ≤ 2πm ≤ hi + sπ`. -/
lemma intIn_spec {lo hi s : ℚ} {j : ℤ} (h : intIn lo hi s = some j) {m : ℤ}
    (h1 : (lo : ℝ) + s * Real.pi ≤ 2 * Real.pi * m) (h2 : 2 * Real.pi * m ≤ (hi : ℝ) + s * Real.pi) :
    m = j := by
  have pp : 0 < Real.pi := Real.pi_pos
  unfold intIn at h
  split_ifs at h with hb
  cases h
  have ha : ((piLo lo + s / 2 : ℚ) : ℝ) ≤ m := by
    have : (lo : ℝ) / (2 * Real.pi) + s / 2 ≤ m := by
      rw [div_add' _ _ _ (by positivity), div_le_iff₀ (by positivity)]; linarith
    push_cast; linarith [piLo_le lo]
  have hbm : (m : ℝ) ≤ ((piHi hi + s / 2 : ℚ) : ℝ) := by
    have : (m : ℝ) ≤ hi / (2 * Real.pi) + s / 2 := by
      rw [div_add' _ _ _ (by positivity), le_div_iff₀ (by positivity)]; linarith
    push_cast; linarith [le_piHi hi]
  have e1 : ⌈piLo lo + s / 2⌉ ≤ m := Int.ceil_le.2 (by exact_mod_cast ha)
  have e2 : (m : ℚ) < ⌈piLo lo + s / 2⌉ + 1 := lt_of_le_of_lt (by exact_mod_cast hbm) hb.2
  have e3 : m < ⌈piLo lo + s / 2⌉ + 1 := by exact_mod_cast e2
  omega


omit hS in
include hs in
lemma towerModel_liftK (w : ℕ → ℂ) : ∀ (r k : ℕ) (h : ∀ j < r + k, Transcendental (Ef w j) (w j))
    (c : PT β r), (towerModel M0 hs.alg w (r + k) h).1.val (T.liftK r k c) =
      (towerModel M0 hs.alg w r fun j hj ↦ h j (by omega)).1.val c
  | _, 0, _, _ => rfl
  | r, k + 1, h, c =>
    (towerModel_lift M0 hs.alg w (r + k) h (T.liftK r k c)).trans (towerModel_liftK w r k _ c)

lemma V_liftK1 (q1 : PT β T.r1) : V hS hs (T.liftK T.r1 T.logW.length q1) = (Mr1 hs hS).1.val q1 := by
  refine (towerModel_liftK hs (T.wv ω M0) T.r1 T.logW.length (hs.trans hS) q1).trans ?_
  rw [Mr1, towerModel_val_eq, towerModel_val_eq]
  exact evalCode_congr M0 T.r1 (fun j hj ↦ wv_lt hj) q1

lemma wv_log {k : ℕ} : T.wv ω M0 (T.r1 + k) = Complex.log (T.lval ω M0 k) := by
  simp [wv]

lemma V_linLogs_cons (n : ℤ) (ns : List ℤ) {k : ℕ} (hk : k < T.logW.length) :
    V hS hs (T.linLogs (n :: ns) k) = n * Complex.log (T.lval ω M0 k) + V hS hs (T.linLogs ns (k + 1)) := by
  rw [linLogs, V_add, V_mul, V_cst, V_gen hS hs (by simp only [r]; omega), wv_log]
  push_cast; ring

/-- `exp (Σ nₖ log wₖ) · ∏ wₖ^(−nₖ) = 1`. -/
lemma exp_linLogs_mul : ∀ (ns : List ℤ) (k : ℕ), k + ns.length ≤ T.logW.length →
    Complex.exp (V hS hs (T.linLogs ns k)) * (Mr1 hs hS).1.val (T.prodLogs ns k) = 1
  | [], k, _ => by
    rw [linLogs, prodLogs, V, Model.val_zero, Model.val_one, Complex.exp_zero, one_mul]
  | n :: ns, k, hk => by
    have hk' : k < T.logW.length := by simp at hk; omega
    have ih := exp_linLogs_mul ns (k + 1) (by simp at hk; omega)
    rw [V_linLogs_cons hS hs n ns hk', prodLogs, Model.val_mul, Model.val_zpowC, ← lval_eq hs hS,
      Complex.exp_add, Complex.exp_int_mul, Complex.exp_log (lval_ne_zero hs hS hk')]
    have hL := lval_ne_zero hs hS hk' (ω := ω)
    calc _ = (T.lval ω M0 k ^ n * T.lval ω M0 k ^ (-n)) *
          (Complex.exp (V hS hs (T.linLogs ns (k + 1))) * (Mr1 hs hS).1.val (T.prodLogs ns (k + 1))) := by ring
      _ = 1 := by rw [ih, zpow_neg, mul_inv_cancel₀ (zpow_ne_zero _ hL), one_mul]

/-- `partsIm` bounds `Im Σ nₖ log wₖ`. -/
lemma partsIm_spec (hc : ∀ v ∈ T.expB, (T.coordsOf (T.ofCoords v)).isSome = true)
    (hu : ∀ u ∈ T.upL, T.codeWf T.r0 u = true) (hw : ∀ x ∈ T.logL, T.codeWf T.r1 x = true) :
    ∀ (ns : List ℤ) (k : ℕ), k + ns.length ≤ T.logW.length → ∀ {lo hi s : ℚ},
      T.partsIm ns k = some (lo, hi, s) →
      (lo : ℝ) + s * Real.pi ≤ (V hS hs (T.linLogs ns k)).im ∧
        (V hS hs (T.linLogs ns k)).im ≤ hi + s * Real.pi
  | [], k, _, lo, hi, s, h => by
    simp only [partsIm, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    rw [linLogs, V, Model.val_zero]; simp
  | n :: ns, k, hk, lo, hi, s, h => by
    have hk' : k < T.logW.length := by simp at hk; omega
    cases hp : T.partsIm ns (k + 1) with
    | none => simp [partsIm, hp] at h
    | some t =>
      obtain ⟨l0, h0, s0⟩ := t
      obtain ⟨a1, a2⟩ := partsIm_spec hc hu hw ns (k + 1) (by simp at hk; omega) hp
      rw [V_linLogs_cons hS hs n ns hk', Complex.add_im]
      have him : ((n : ℂ) * Complex.log (T.lval ω M0 k)).im = n * (Complex.log (T.lval ω M0 k)).im := by
        simp
      rw [him]
      set x := T.logL.getD k (ops T.P T.r1).O.zero with hx
      simp only [partsIm, hp, Option.bind_eq_bind, Option.bind_some, ← hx] at h
      by_cases hn : n = 0
      · simp only [hn, ite_true, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        subst hn; simp only [Int.cast_zero, zero_mul, zero_add]; exact ⟨a1, a2⟩
      · rw [if_neg hn] at h
        cases hl : T.logImCode x with
        | none => rw [hl, Option.bind_none] at h; exact absurd h (by simp)
        | some u =>
          obtain ⟨l, hh, ss⟩ := u
          have hxw : T.codeWf T.r1 x = true := by
            apply hw; rw [hx, List.getD_eq_getElem _ _ (by exact hk')]; exact List.getElem_mem _
          obtain ⟨b1, b2⟩ := logImCode_spec hS hs hc hu hxw hl
          rw [hx, ← lval] at b1 b2
          rw [hl, Option.bind_some] at h
          by_cases hn0 : 0 ≤ n
          · simp only [hn0, ite_true, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl, rfl⟩ := h
            have hn0' : (0 : ℝ) ≤ n := by exact_mod_cast hn0
            have c1 := mul_le_mul_of_nonneg_left b1 hn0'
            have c2 := mul_le_mul_of_nonneg_left b2 hn0'
            push_cast
            constructor <;> nlinarith
          · simp only [hn0, ite_false, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl, rfl⟩ := h
            have hn0' : (n : ℝ) ≤ 0 := by exact_mod_cast (not_le.1 hn0).le
            have c1 := mul_le_mul_of_nonpos_left b1 hn0'
            have c2 := mul_le_mul_of_nonpos_left b2 hn0'
            push_cast
            constructor <;> nlinarith

omit hS hs in
lemma foldr_lcm_pos (G : List ℚ) : 0 < G.foldr (fun g m ↦ Nat.lcm g.den m) 1 := by
  induction G with
  | nil => simp
  | cons g G ih => exact Nat.lcm_pos g.den_pos ih

omit hS hs in
lemma depRel_length {b : PT β T.r1} {G : List ℚ} (h : T.depRel b = some G) : G.length = T.logW.length := by
  unfold depRel at h
  simp only at h
  split at h
  · simp at h
  · simp only [Option.some.injEq] at h; subst h; simp only [List.length_map, List.length_range]; rfl

lemma logDepData_spec {c q : PT β T.r} {nG : List ℤ} {dd : ℕ} {j : ℤ}
    (h : T.logDepData c = some (nG, dd, q, j)) :
    0 < dd ∧ (dd : ℂ) * Complex.log (V hS hs c) =
      V hS hs (T.linLogs nG 0) + Complex.log (V hS hs q) + j * (2 * Real.pi * Complex.I) := by
  unfold logDepData at h
  cases hb : downTo T.P T.r1 T.logW.length c with
  | none => simp [hb] at h
  | some b =>
  cases hG : T.depRel b with
  | none => simp [hb, hG] at h
  | some G =>
  simp only [hb, hG, Option.bind_eq_bind, Option.bind_some] at h
  set D := List.foldr (fun g m ↦ g.den.lcm m) 1 G with hD
  set N := List.map (fun g ↦ (g * (D : ℚ)).num) G with hN
  set q1 := (ops T.P T.r1).O.mul (CodeEval.zpowC (ops T.P T.r1).O b (D : ℤ)) (T.prodLogs N 0) with hq1
  cases hmd : T.logMonoData (T.liftK T.r1 T.logW.length q1) with
  | none => simp [hmd] at h
  | some md =>
  obtain ⟨q0, ks0, ns, σ⟩ := md
  cases hy : T.imSum ns T.expB with
  | none => simp [hmd, hy] at h
  | some y =>
  simp only [hmd, hy, Option.bind_some] at h
  by_cases hg : (T.codeWf T.r1 b && T.logL.all (T.codeWf T.r1) && T.upL.all (T.codeWf T.r0) &&
      T.expB.all fun v ↦ (T.coordsOf (T.ofCoords v)).isSome) = true
  swap
  · simp [hg] at h
  simp only [hg, guard_true, Option.pure_def, Option.bind_some] at h
  simp only [Bool.and_eq_true, List.all_eq_true] at hg
  obtain ⟨⟨⟨hbw, hw⟩, hu⟩, hc⟩ := hg
  cases hbi : T.logImCode b with
  | none => simp [hbi] at h
  | some bi =>
  obtain ⟨bl, bh, bs⟩ := bi
  cases hpi : T.partsIm N 0 with
  | none => simp [hbi, hpi] at h
  | some pi =>
  obtain ⟨pl, ph, ps⟩ := pi
  simp only [hbi, hpi, Option.bind_some] at h
  cases hj : intIn (D * bl - ph - y) (D * bh - pl - y) (D * bs - ps - σ) with
  | none => simp [hj] at h
  | some j' =>
  simp only [hj, Option.bind_some, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl, rfl⟩ := h
  have hDp : 0 < D := foldr_lcm_pos G
  refine ⟨hDp, ?_⟩
  have hNl : N.length = T.logW.length := by rw [hN, List.length_map, depRel_length hG]
  set X := V hS hs c with hX
  set E := V hS hs (T.linLogs N 0) with hE
  set Q := V hS hs (T.liftK T.r1 T.logW.length q1) with hQ
  have hXb : X = (Mr1 hs hS).1.val b := V_downTo1 hS hs hb
  have hEP := exp_linLogs_mul hS hs N 0 (by omega)
  have hQv : Q = X ^ D * (Mr1 hs hS).1.val (T.prodLogs N 0) := by
    rw [hQ, V_liftK1, hq1, Model.val_mul, Model.val_zpowC, zpow_natCast, hXb]
  obtain ⟨hq0, -, hvq, -⟩ := logMonoData_spec hS hs hmd
  have hQ0 : Q ≠ 0 := by
    rw [hQ, hvq, rootPow_eq _ _ fun t ht ↦ (hs.root t ht).1]
    exact mul_ne_zero (mul_ne_zero (by exact_mod_cast hq0) (Complex.exp_ne_zero _))
      (Complex.exp_ne_zero _)
  have hXD : X ^ D = Complex.exp (E + Complex.log Q) := by
    rw [Complex.exp_add, Complex.exp_log hQ0, hQv]
    calc X ^ D = X ^ D * (Complex.exp E * (Mr1 hs hS).1.val (T.prodLogs N 0)) := by rw [hEP, mul_one]
      _ = _ := by ring
  have hX0 : X ≠ 0 := by
    intro h0
    rw [h0, zero_pow hDp.ne'] at hXD
    exact Complex.exp_ne_zero _ hXD.symm
  have hexp : Complex.exp ((D : ℂ) * Complex.log X) = Complex.exp (E + Complex.log Q) := by
    rw [Complex.exp_nat_mul, Complex.exp_log hX0, hXD]
  obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.1 hexp
  have him : (D : ℝ) * (Complex.log X).im = E.im + (Complex.log Q).im + 2 * Real.pi * m := by
    have := congrArg Complex.im hm
    simp at this
    linarith
  -- the bounds
  have hbx : T.codeWf T.r1 b = true := hbw
  obtain ⟨b1, b2⟩ := logImCode_spec hS hs hc hu hbx hbi
  have hXe : evalCode M0 (T.wv1 ω M0) T.r1 b = X := by rw [hXb, Mr1, towerModel_val_eq]
  rw [hXe] at b1 b2
  obtain ⟨p1, p2⟩ := partsIm_spec hS hs hc hu hw N 0 (by omega) hpi
  have hQi : (Complex.log Q).im = σ * Real.pi + y := by
    rw [hQ, logMonoData_im hS hs hmd, imSum_spec hs ns T.expB hs.expLen hy]
  have hDr : (0 : ℝ) ≤ D := Nat.cast_nonneg _
  have c1 := mul_le_mul_of_nonneg_left b1 hDr
  have c2 := mul_le_mul_of_nonneg_left b2 hDr
  have hmj := intIn_spec hj (m := m) (by push_cast; nlinarith) (by push_cast; nlinarith)
  rw [hm, hmj]

lemma logDep_val {c d : PT β T.r} (h : T.logDep c = some d) :
    V hS hs d = Complex.log (V hS hs c) := by
  unfold logDep at h
  cases hd : T.logDepData c with
  | none => simp [hd] at h
  | some t =>
  obtain ⟨nG, dd, q, j⟩ := t
  cases hM : T.logMono q with
  | none => simp [hd, hM] at h
  | some M =>
  simp only [hd, hM, Option.bind_eq_bind, Option.bind_some] at h
  obtain ⟨hdd, he⟩ := logDepData_spec hS hs hd
  have hd0 : (dd : ℂ) ≠ 0 := by exact_mod_cast hdd.ne'
  have key : V hS hs (T.linLogs nG 0) + Complex.log (V hS hs q) = dd * Complex.log (V hS hs c) -
      j * (2 * Real.pi * Complex.I) := by rw [he]; ring
  split_ifs at h with hj hpi
  · cases h
    have hz : V hS hs (ops T.P T.r).O.zero = 0 := Model.val_zero _
    rw [V_mul, V_cst, V_add, V_add, logMono_val hS hs hM, hz, add_zero, key, hj]
    push_cast
    rw [zero_mul, sub_zero, ← mul_assoc, one_div, inv_mul_cancel₀ hd0, one_mul]
  · cases h
    have hlr0 : T.logB.length < T.r0 := by simp [r0, np, hpi]; omega
    have hlr : T.logB.length < T.r := by simp [r, r1]; omega
    rw [V_mul, V_cst, V_add, V_add, logMono_val hS hs hM, V_mul, V_cst, V_gen hS hs hlr, wv_lt0 hlr0]
    simp only [wv0, show ¬ T.logB.length < T.logB.length from lt_irrefl _, hpi, true_and, if_false,
      if_true]
    rw [← add_assoc, key]
    push_cast
    rw [one_div, show (2 * (j : ℂ)) * (Real.pi * Complex.I) = j * (2 * Real.pi * Complex.I) by ring,
      sub_add_cancel, ← mul_assoc, inv_mul_cancel₀ hd0, one_mul]
  · cases h

omit hS in
include hs in
/-- **A root of an element of `C` found in `C`** is the principal one. -/
lemma nestedRoot_val {b u' : β} {q : ℚ} (h : T.nestedRoot b q = some u') :
    M0.val u' = Complex.exp (Complex.log (M0.val b) * q) := by
  have hb : ¬(T.P.O.isZero b = true ∨ (T.coordsOf b).isNone = true) := by
    intro hc; unfold nestedRoot at h; rw [if_pos hc] at h; cases h
  push Not at hb
  obtain ⟨u, hu⟩ : ∃ u, T.nestChk b q u = some u' := by
    unfold nestedRoot at h
    split_ifs at h
    all_goals
      cases h1 : (T.xg.filterMap fun g ↦ if q.den ∣ g.1 then some (CodeEval.zpowC T.P.O g.2.1 ((g.1 / q.den : ℕ) : ℤ))
          else none).findSome? (T.nestChk b q) with
      | some v =>
        rw [h1, Option.orElse_some] at h
        cases h
        obtain ⟨u, -, hu⟩ := List.exists_of_findSome?_eq_some h1
        exact ⟨u, hu⟩
      | none =>
        rw [h1, Option.orElse_none] at h
        first
        | cases h
        | (obtain ⟨u, -, hu⟩ := List.exists_of_findSome?_eq_some h; exact ⟨u, hu⟩)
  unfold nestChk at hu
  split_ifs at hu with hc
  split at hu
  · rename_i ul uh us bl bh bs hlu hlb
    split_ifs at hu with hj
    cases hu
    have hd : 0 < q.den := q.den_pos
    have hb0 : M0.val b ≠ 0 := by
      intro h0
      rw [Model.val, map_eq_zero_iff _ (RingHom.injective _), ← CField.isZero_iff] at h0
      exact absurd h0 (by simpa using hb.1)
    have hun : M0.val u ^ q.den = M0.val b := by
      have := M0.val_eq_of_isZero hc.1
      rwa [Model.val_zpowC, zpow_natCast] at this
    have hu0 : M0.val u ≠ 0 := by
      intro h0; rw [h0, zero_pow hd.ne'] at hun; exact hb0 hun.symm
    have hexp : Complex.exp ((q.den : ℂ) * Complex.log (M0.val u)) = Complex.exp (Complex.log (M0.val b)) := by
      rw [Complex.exp_nat_mul, Complex.exp_log hu0, Complex.exp_log hb0, hun]
    obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.1 hexp
    have him : (q.den : ℝ) * (Complex.log (M0.val u)).im = (Complex.log (M0.val b)).im + 2 * Real.pi * m := by
      have := congrArg Complex.im hm
      simp at this
      linarith
    have hbc : (T.coordsOf b).isSome = true := by
      have := hb.2; cases hcb : T.coordsOf b <;> simp_all
    obtain ⟨a1, a2⟩ := logIm_spec (cNum_to hs hc.2) hlu
    obtain ⟨b1, b2⟩ := logIm_spec (cNum_to hs hbc) hlb
    have hdr : (0 : ℝ) ≤ q.den := Nat.cast_nonneg _
    have c1 := mul_le_mul_of_nonneg_left a1 hdr
    have c2 := mul_le_mul_of_nonneg_left a2 hdr
    have hm0 := intIn_spec hj (m := m) (by push_cast; nlinarith) (by push_cast; nlinarith)
    rw [hm0, Int.cast_zero, zero_mul, add_zero] at hm
    have hd' : (q.den : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
    have hlu' : Complex.log (M0.val u) = Complex.log (M0.val b) / q.den := by
      rw [← hm]; field_simp
    rw [Model.val_zpowC, ← Complex.exp_log hu0, hlu', ← Complex.exp_int_mul]
    congr 1
    have hq : (q : ℂ) = (q.num : ℂ) / q.den := by
      rw [← Rat.num_div_den q]; push_cast; rw [Rat.num_div_den]
    rw [hq]; field_simp
  · exact absurd hu (by simp)

lemma nestedOf_val {oc : Option (PT β T.r)} {q : QI} {x : ℂ} (ih : ∀ c, oc = some c → V hS hs c = x)
    {c : PT β T.r} (h : T.nestedOf oc q = some c) : V hS hs c = Complex.exp (Complex.log x * QI.toC q) := by
  unfold nestedOf at h
  split_ifs at h with hq
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
  obtain ⟨c', hc', b, hb, u, hu, rfl⟩ := h
  rw [V_up, nestedRoot_val hs hu, ← V_down hS hs hb, ih c' hc', toC_of_im hq.1]

lemma codeLog_val {x : ℂ} {oc : Option (PT β T.r)} (ih : ∀ c, oc = some c → V hS hs c = x)
    {c : PT β T.r} (h : T.codeLog oc = some c) : V hS hs c = Complex.log x := by
  unfold codeLog at h
  cases oc with
  | none => simp at h
  | some cz =>
    simp only [Option.bind_some] at h
    rw [← ih cz rfl]
    cases hp : T.logParam cz with
    | some d =>
      rw [hp, Option.orElse_some, Option.orElse_some, Option.some.injEq] at h
      exact h ▸ logParam_val hS hs hp
    | none =>
      rw [hp, Option.orElse_none] at h
      cases hm : T.logMono cz with
      | some d =>
        rw [hm, Option.orElse_some, Option.some.injEq] at h
        exact h ▸ logMono_val hS hs hm
      | none =>
        rw [hm, Option.orElse_none] at h
        exact logDep_val hS hs h

/-- **The codes mean what they say** (assuming Schanuel): in the embedding of the tower into `ℂ`
that sends each parameter to its value, the code of an expression is sent to its value. -/
theorem code_val : ∀ (e : CExpr) {c : PT β T.r}, T.code e = some c → V hS hs c = e.val
  | .num q, c, h => by
    simp only [code] at h
    split_ifs at h with hq
    · cases h
      rw [V_cst, CExpr.val, toC_of_im hq]
    · obtain ⟨ι, hι, rfl⟩ := Option.map_eq_some_iff.1 h
      rw [V_add, V_mul, V_cst, V_cst, V_up, hs.imag ι hι, CExpr.val]
      apply Complex.ext <;> simp [QI.toC]
  | .add a b, c, h => by
    cases ha : T.code a <;> cases hb : T.code b <;> simp [code, ha, hb] at h
    subst h
    rw [V_add, code_val a ha, code_val b hb, CExpr.val]
  | .mul a b, c, h => by
    cases ha : T.code a <;> cases hb : T.code b <;> simp [code, ha, hb] at h
    subst h
    rw [V_mul, code_val a ha, code_val b hb, CExpr.val]
  | .neg a, c, h => by
    cases ha : T.code a <;> simp [code, ha] at h
    subst h
    rw [V_neg, code_val a ha, CExpr.val]
  | .inv a, c, h => by
    cases ha : T.code a <;> simp [code, ha] at h
    subst h
    rw [V_inv, code_val a ha, CExpr.val]
  | .exp z, c, h => by
    rw [CExpr.val]
    rw [code.eq_def] at h
    simp only at h
    unfold codeExpN at h
    split at h
    · rw [Option.bind_none, Option.orElse_none] at h
      exact codeExp_val hS hs _ (fun c hc ↦ by split_ifs at hc; exact code_val _ hc) h
    · rename_i w q _
      cases hn : T.nestedOf (T.code w) q with
      | some d =>
        rw [Option.bind_some, hn, Option.orElse_some, Option.some.injEq] at h
        subst h
        rw [nestedOf_val hS hs (fun c hc ↦ code_val w hc) hn, CExpr.val, CExpr.val, CExpr.val]
      | none =>
        rw [Option.bind_some, hn, Option.orElse_none] at h
        exact codeExp_val hS hs _ (fun c hc ↦ by split_ifs at hc; exact code_val _ hc) h
    · rw [Option.bind_none, Option.orElse_none] at h
      exact codeExp_val hS hs z (fun c hc ↦ by split_ifs at hc; exact code_val z hc) h
  | .log z, c, h => by
    rw [CExpr.val]
    exact codeLog_val hS hs (fun c hc ↦ code_val z hc) h

/-- The same, for a code known to exist. -/
theorem code_val_get {e : CExpr} (h : (T.code e).isSome = true) :
    V hS hs ((T.code e).get h) = e.val :=
  code_val hS hs e (Option.some_get h).symm

end Tower

/-! ### The bases `ℚ` and `ℚ(θ)` -/

/-- `ℚ`, embedded into `ℂ`. -/
noncomputable def modelQ : Model ratOps where
  K := ℚ
  R := ratRischField
  hK := rat_deriv
  ev := Rat.castHom ℂ

lemma modelQ_val (q : ℚ) : modelQ.val q = q := rfl

lemma linearIndependent_one :
    LinearIndependent ℚ fun _ : Fin 1 ↦ (1 : ℂ) := by
  rw [linearIndependent_unique_iff]; exact one_ne_zero

lemma Tower.check_spec {T : Tower β} (h : T.check = true) :
    okBase T.logB = true ∧ echelonFrom T.dim 0 T.expB = true ∧ (∀ v ∈ T.expB, v.length ≤ T.dim) ∧
      T.upOk = true ∧ logsOk T.P T.np T.r1 T.logL = true := by
  simp only [Tower.check, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

/-- **The tower over `ℚ` means what it says** when it passes its computed checks. -/
theorem soundQ (es : List CExpr) (h : (towerQ es).check = true) :
    (towerQ es).Sound (fun _ ↦ 1) modelQ where
  alg q := mem_algebraicClosure_iff.2 (isAlgebraic_ratCast q)
  ω_alg _ := isAlgebraic_one
  ofCoords v hv := by simp [towerQ, modelQ_val]
  expLen := (Tower.check_spec h).2.2.1
  root _ h := by simp [towerQ] at h
  xg _ h := by simp [towerQ] at h
  imag _ h := by simp [towerQ] at h
  val_real _ b := by change ((b : ℚ) : ℂ).im = 0; simp
  base := (Tower.check_spec h).1
  indep := (towerQ es).indep_of_echelon _ linearIndependent_one (Tower.check_spec h).2.1
  up := (Tower.check_spec h).2.2.2.1
  logs := (Tower.check_spec h).2.2.2.2

section Nf

open CPoly
open scoped VerifiedRisch.Nf

variable (f : CPoly ℚ) [Fact (Irreducible (toPoly f))] (θ : ℂ) (hθ : aeval θ (toPoly f) = 0)

omit [Fact (Irreducible (toPoly f))] in
include hθ in
lemma eval₂_theta : (toPoly f).eval₂ (algebraMap ℚ ℂ) θ = 0 := by rwa [aeval_def] at hθ

/-- `ℚ(θ) = ℚ[y]/(f)`, embedded into `ℂ` by `y ↦ θ` for a complex root `θ` of `f`. -/
noncomputable def modelNf : Model (Nf.nfOps f) where
  K := NFK.NF f
  R := Nf.nfRischField f
  hK := Nf.nf_deriv f
  ev := (AdjoinRoot.lift (algebraMap ℚ ℂ) θ (eval₂_theta f θ hθ)).comp (NFK.toARHom f)

lemma modelNf_val_mk (l : CPoly ℚ) : (modelNf f θ hθ).val (NFK.mk f l) = aeval θ (toPoly l) := by
  show AdjoinRoot.lift (algebraMap ℚ ℂ) θ (eval₂_theta f θ hθ) (NFK.toAR f (NFK.mk f l)) = _
  rw [NFK.toAR_mk, AdjoinRoot.lift_mk, aeval_def]

lemma modelNf_val (x : NFK.NF f) : (modelNf f θ hθ).val x = aeval θ (toPoly x.1) := by
  show AdjoinRoot.lift (algebraMap ℚ ℂ) θ (eval₂_theta f θ hθ) (NFK.toAR f x) = _
  rw [NFK.toAR, AdjoinRoot.lift_mk, aeval_def]

omit [Fact (Irreducible (toPoly f))] in
lemma aeval_toPoly_sum : ∀ (v : CPoly ℚ) (n : ℕ), v.length ≤ n →
    aeval θ (toPoly v) = ∑ i ∈ Finset.range n, (v.getD i 0 : ℂ) * θ ^ i
  | [], n, _ => by simp
  | a :: v, n + 1, h => by
    rw [Finset.sum_range_succ', toPoly_cons, map_add, map_mul, aeval_C, aeval_X,
      aeval_toPoly_sum v n (by simpa using h), Finset.mul_sum]
    simp only [List.getD_cons_succ, List.getD_cons_zero, pow_zero, mul_one, pow_succ]
    rw [add_comm]
    congr 1
    · simp
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
  | _ :: _, 0, h => by simp at h

include hθ in
lemma isAlgebraic_theta : IsAlgebraic ℚ θ :=
  ⟨toPoly f, (Fact.out : Irreducible (toPoly f)).ne_zero, hθ⟩

include hθ in
lemma linearIndependent_theta :
    LinearIndependent ℚ fun i : Fin (toPoly f).natDegree ↦ θ ^ (i : ℕ) := by
  have hm := minpoly.eq_of_irreducible (Fact.out : Irreducible (toPoly f)) hθ
  have hd : (minpoly ℚ θ).natDegree = (toPoly f).natDegree := by
    rw [← hm, natDegree_mul_C (inv_ne_zero (leadingCoeff_ne_zero.2
      (Fact.out : Irreducible (toPoly f)).ne_zero))]
  have := linearIndependent_pow (K := ℚ) θ
  rw [hd] at this
  exact this

/-- **The tower over `ℚ(θ)` means what it says**, for `θ = exp (log a / n)` a root of `f`, when its
base, lattice basis and upper parameters pass the computed checks. -/
theorem soundNf {a : ℚ} {n d : ℕ} (hn : 0 < n) (hθ' : θ = Complex.exp (Complex.log a / n))
    (hd : (toPoly f).natDegree = d) (im : Option (NFK.NF f))
    (him : ∀ ι, im = some ι → (modelNf f θ hθ).val ι = Complex.I) (es : List CExpr)
    (h : (mkTower (Nf.nfOps f) (fun b ↦ b.1) (NFK.mk f) d [(a, n, Nf.theta f)] im es).check = true) :
    (mkTower (Nf.nfOps f) (fun b ↦ b.1) (NFK.mk f) d [(a, n, Nf.theta f)] im es).Sound
      (fun i ↦ θ ^ i) (modelNf f θ hθ) where
  alg x := by
    change (modelNf f θ hθ).val (x : NFK.NF f) ∈ Alg
    erw [modelNf_val]
    exact eval₂_mem (algebraMap ℚ ℂ) Alg (fun q ↦ IntermediateField.algebraMap_mem _ q)
      (mem_algebraicClosure_iff.2 (isAlgebraic_theta f θ hθ)) _
  ω_alg i := (isAlgebraic_theta f θ hθ).pow i
  ofCoords v hv := by
    simp only [mkTower] at hv ⊢
    erw [modelNf_val_mk]
    exact aeval_toPoly_sum θ v d hv
  expLen := (Tower.check_spec h).2.2.1
  xg _ h' := by simp at h'
  root t h' := by
    simp only [mkTower_roots, List.mem_singleton] at h'
    subst h'
    refine ⟨hn, ?_⟩
    rw [Nf.theta]
    erw [modelNf_val_mk]
    rw [← hθ']
    simp
  imag ι h' := by simp only [mkTower_imag] at h'; exact him ι h'
  val_real hp x := by
    have ha : 0 < a := by simpa using hp _ List.mem_cons_self
    have hθr : θ = ((Real.exp (Real.log a / n) : ℝ) : ℂ) := by
      rw [hθ', Complex.ofReal_exp, Complex.ofReal_div, Complex.ofReal_log (by exact_mod_cast ha.le)]
      push_cast; rfl
    erw [modelNf_val]
    rw [hθr, ← Complex.coe_algebraMap, Polynomial.aeval_algebraMap_apply, Complex.coe_algebraMap,
      Complex.ofReal_im]
  base := (Tower.check_spec h).1
  indep := Tower.indep_of_echelon _ _ (hd ▸ linearIndependent_theta f θ hθ) (Tower.check_spec h).2.1
  up := (Tower.check_spec h).2.2.2.1
  logs := (Tower.check_spec h).2.2.2.2

end Nf

end VerifiedRisch.CTower
