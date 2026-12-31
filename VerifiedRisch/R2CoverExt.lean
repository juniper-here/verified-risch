import VerifiedRisch.R2CoverRel

/-!
# Constant extensions when every place over `e` and infinity has residue field `K`

`ExtSplit` asks: in every finite Galois extension `E` of the curve `L` by constants, a conjugate
`σ u` of a unit `u` away from `e` differs from `u` by an element algebraic over `K`. This file
proves it from valuations `ν s` on `L` (the places over `e` and infinity) whose residue fields
are `K`: every `x` with `ν s x ≤ 1` is congruent to a constant of `K` (`hres`).

**Coordinates.** `E` has a basis `b` over `L` made of constants (`exists_const_basis`); the
coordinates of a constant lie in `K` (`coord_const`), and so do the structure constants `bᵢ bⱼ`.
For a place `ν` of `L`, call `x ∈ E` *`ν`-integral* (`CInt`) when all its coordinates have
`ν ≤ 1`: these elements form a ring, stable under `Gal(E/L)` (`cint_mul`, `cint_conj`). This is
the ring `O_ν ⊗_K K′`.

**The residue field is `K`** (`cint_inv`). If `x` is `ν`-integral and one coordinate has
`ν = 1`, then `x⁻¹` is `ν`-integral: replacing the coordinates by constants of `K` congruent to
them gives a nonzero `x̄`, whose multiplication matrix has determinant `N(x̄) ∈ K*`; the
multiplication matrix of `x` is congruent to it entry by entry, so its determinant has `ν = 1`,
and the inverse matrix has `ν`-integral entries. (This is where the residue field matters: with a
larger residue field, `x̄` could be `0` while `x` is not.)

**Conjugates** (`cint_conj_div_of_inv`). Divide a unit `u` by its coordinate of largest `ν`, which lies
in `L` and is fixed by `σ`: the quotient has a coordinate with `ν = 1`, so `σ u / u` is
`ν`-integral. Over all places over `e` and infinity, the coordinates of `σ u / u` lie in `L`, are
integral away from `e` (`awayInt_coord`, by the trace dual basis, which is made of constants), and
have no pole at these places; when these conditions force an element of `L` into `K`
(`hplace`), `σ u / u` is a `K`-combination of constants, hence algebraic over `K`
(`isIntegral_conj_div_of_res`, `extSplit_of_res`).
-/

open Polynomial Differential IntermediateField Module

set_option linter.unusedSectionVars false

namespace VerifiedRisch.R2

/-! ### A basis of constants -/

section Const

variable {L E : Type*} [Field L] [Differential L] [CharZero L] [Field E] [Differential E]
  [Algebra L E] [DifferentialAlgebra L E] [FiniteDimensional L E]

/-- Automorphisms over `L` commute with the derivation. -/
lemma algEquiv_deriv (σ : E ≃ₐ[L] E) (z : E) : σ z′ = (σ z)′ := by
  have hz : IsIntegral L z := Algebra.IsIntegral.isIntegral z
  rw [deriv_eq_algDerivFun z hz, deriv_eq_algDerivFun (σ z) (hz.map σ)]
  unfold algDerivFun
  rw [minpoly.algEquiv_eq, map_div₀, map_neg]
  simp only [Polynomial.aeval_algEquiv, AlgHom.comp_apply]
  rfl

/-- The constants of `E` span `E` over `L` when they generate it. -/
lemma span_consts (hgen : adjoin L {c : E | c′ = 0} = ⊤) :
    ⊤ ≤ Submodule.span L {c : E | c′ = 0} := by
  set S : Submonoid E := { carrier := {c : E | c′ = 0}
                           one_mem' := Derivation.map_one_eq_zero _
                           mul_mem' := fun {a b} (ha : a′ = 0) (hb : b′ = 0) ↦ by
                             show (a * b)′ = 0
                             rw [Derivation.leibniz, ha, hb, smul_zero, smul_zero, add_zero] }
  have h1 := adjoin_toSubalgebra_of_isAlgebraic (F := L)
    (S := {c : E | c′ = 0}) fun x _ ↦ Algebra.IsAlgebraic.isAlgebraic x
  rw [hgen, top_toSubalgebra] at h1
  have h2 := Algebra.adjoin_eq_span L {c : E | c′ = 0}
  rw [← h1, Algebra.top_toSubmodule] at h2
  rw [h2]
  refine Submodule.span_mono ?_
  exact (Submonoid.closure_le (S := S)).2 le_rfl

/-- **A basis of `E` over `L` made of constants.** -/
theorem exists_const_basis (hgen : adjoin L {c : E | c′ = 0} = ⊤) :
    ∃ (n : ℕ) (b : Basis (Fin n) L E), ∀ j, (b j)′ = 0 := by
  obtain ⟨t, hts, hspan, hli⟩ := exists_linearIndependent L {c : E | c′ = 0}
  have htop : ⊤ ≤ Submodule.span L (Set.range ((↑) : t → E)) := by
    rw [Subtype.range_coe, hspan]; exact span_consts hgen
  let b := Basis.mk hli htop
  have : Finite t := Module.Finite.finite_basis b
  let _ := Fintype.ofFinite t
  refine ⟨_, b.reindex (Fintype.equivFin t), fun j ↦ ?_⟩
  rw [Basis.reindex_apply, Basis.mk_apply]
  exact hts (Subtype.prop _)

variable {n : ℕ} (b : Basis (Fin n) L E) (hb : ∀ j, (b j)′ = 0)
include hb

/-- The coordinates of a derivative are the derivatives of the coordinates. -/
lemma coord_deriv (x : E) (j : Fin n) : b.equivFun x′ j = (b.equivFun x j)′ := by
  have hx : x′ = ∑ i, (b.equivFun x i)′ • b i := by
    conv_lhs => rw [← b.sum_equivFun x]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Algebra.smul_def, Derivation.leibniz, hb i, smul_zero, zero_add, smul_eq_mul,
      deriv_algebraMap, Algebra.smul_def, mul_comm]
  rw [hx, ← b.equivFun_symm_apply, LinearEquiv.apply_symm_apply]

/-- **The coordinates of a constant are constants of `L`.** -/
lemma coord_const {c : E} (hc : c′ = 0) (j : Fin n) : (b.equivFun c j)′ = 0 := by
  rw [← coord_deriv b hb, hc, map_zero, Pi.zero_apply]

end Const

/-! ### Integrality at a place, coordinatewise -/

section Val

variable {K L E : Type*} [Field K] [Field L] [Field E] [Algebra L E] [FiniteDimensional L E]
  {Γ : Type*} [LinearOrderedCommGroupWithZero Γ] (ν : Valuation L Γ) (κ : K →+* L)
  {n : ℕ} (b : Basis (Fin n) L E)

/-- `x` is integral at `ν`, coordinatewise. -/
def CInt (x : E) : Prop := ∀ j, ν (b.equivFun x j) ≤ 1

variable {ν κ b}

lemma coord_mul_basis (x : E) (j k : Fin n) :
    b.equivFun (x * b j) k = ∑ l, b.equivFun x l * b.equivFun (b l * b j) k := by
  conv_lhs => rw [← b.sum_equivFun x]
  rw [Finset.sum_mul, map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [smul_mul_assoc, map_smul, Pi.smul_apply, smul_eq_mul]

lemma coord_mul (x y : E) (k : Fin n) :
    b.equivFun (x * y) k =
      ∑ i, ∑ j, b.equivFun x i * b.equivFun y j * b.equivFun (b i * b j) k := by
  conv_lhs => rw [← b.sum_equivFun x, ← b.sum_equivFun y]
  rw [Finset.sum_mul_sum, map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [smul_mul_smul_comm, map_smul, Pi.smul_apply, smul_eq_mul]

lemma val_range_le (hκ : ∀ a, a ≠ 0 → ν (κ a) = 1) {x : L} (hx : x ∈ Set.range κ) : ν x ≤ 1 := by
  obtain ⟨a, rfl⟩ := hx
  rcases eq_or_ne a 0 with rfl | ha
  · rw [map_zero, map_zero]; exact zero_le'
  · rw [hκ a ha]

lemma cint_mul (hκ : ∀ a, a ≠ 0 → ν (κ a) = 1)
    (hγ : ∀ i j k, b.equivFun (b i * b j) k ∈ Set.range κ) {x y : E}
    (hx : CInt ν b x) (hy : CInt ν b y) : CInt ν b (x * y) := fun k ↦ by
  rw [coord_mul]
  refine ν.map_sum_le fun i _ ↦ ν.map_sum_le fun j _ ↦ ?_
  rw [map_mul, map_mul]
  exact mul_le_one' (mul_le_one' (hx i) (hy j)) (val_range_le hκ (hγ i j k))

/-- **The conjugates of a `ν`-integral element are `ν`-integral.** -/
lemma cint_conj (hκ : ∀ a, a ≠ 0 → ν (κ a) = 1) (σ : E ≃ₐ[L] E)
    (hσ : ∀ j k, b.equivFun (σ (b j)) k ∈ Set.range κ) {x : E} (hx : CInt ν b x) :
    CInt ν b (σ x) := fun k ↦ by
  have h : b.equivFun (σ x) k = ∑ j, b.equivFun x j * b.equivFun (σ (b j)) k := by
    conv_lhs => rw [← b.sum_equivFun x]
    rw [map_sum, map_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, map_smul, Pi.smul_apply, smul_eq_mul]
  rw [h]
  refine ν.map_sum_le fun j _ ↦ ?_
  rw [map_mul]
  exact mul_le_one' (hx j) (val_range_le hκ (hσ j k))

/-! ### Determinants modulo the maximal ideal -/

section Det

variable {m : Type*} [Fintype m] [DecidableEq m]

/-- Lift a matrix with `ν`-integral entries to the valuation ring. -/
def liftMat (A : Matrix m m L) (hA : ∀ i j, ν (A i j) ≤ 1) : Matrix m m ν.valuationSubring :=
  fun i j ↦ ⟨A i j, (ν.mem_valuationSubring_iff _).2 (hA i j)⟩

lemma liftMat_map (A : Matrix m m L) (hA : ∀ i j, ν (A i j) ≤ 1) :
    (ν.valuationSubring.subtype.mapMatrix (liftMat A hA)) = A := rfl

/-- **Congruent matrices have congruent determinants.** -/
lemma val_det_sub_lt (A B : Matrix m m L) (hA : ∀ i j, ν (A i j) ≤ 1)
    (hB : ∀ i j, ν (B i j) ≤ 1) (hAB : ∀ i j, ν (A i j - B i j) < 1) :
    ν (A.det - B.det) < 1 := by
  set O := ν.valuationSubring
  have hr : (IsLocalRing.residue O).mapMatrix (liftMat A hA) =
      (IsLocalRing.residue O).mapMatrix (liftMat B hB) := by
    ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply]
    rw [← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff,
      Valuation.mem_maximalIdeal_iff]
    exact hAB i j
  have h : IsLocalRing.residue O ((liftMat A hA).det - (liftMat B hB).det) = 0 := by
    rw [map_sub, RingHom.map_det, RingHom.map_det, hr, sub_self]
  rw [IsLocalRing.residue_eq_zero_iff, Valuation.mem_maximalIdeal_iff] at h
  have hc : (((liftMat A hA).det - (liftMat B hB).det : O) : L) = A.det - B.det := by
    have h1 := RingHom.map_det O.subtype (liftMat A hA)
    have h2 := RingHom.map_det O.subtype (liftMat B hB)
    rw [liftMat_map] at h1 h2
    rw [← h1, ← h2]; rfl
  rwa [hc] at h

/-- The adjugate of a `ν`-integral matrix is `ν`-integral. -/
lemma val_adjugate_le (A : Matrix m m L) (hA : ∀ i j, ν (A i j) ≤ 1) (i j : m) :
    ν (A.adjugate i j) ≤ 1 := by
  have h := RingHom.map_adjugate ν.valuationSubring.subtype (liftMat A hA)
  rw [liftMat_map] at h
  rw [← h]
  exact (ν.mem_valuationSubring_iff _).1 ((liftMat A hA).adjugate i j).2

end Det

/-- The multiplication matrix of a `ν`-integral element has `ν`-integral entries. -/
lemma val_leftMulMatrix_le (hκ : ∀ a, a ≠ 0 → ν (κ a) = 1)
    (hγ : ∀ i j k, b.equivFun (b i * b j) k ∈ Set.range κ) {x : E} (hx : CInt ν b x) (i j : Fin n) :
    ν (Algebra.leftMulMatrix b x i j) ≤ 1 := by
  rw [Algebra.leftMulMatrix_eq_repr_mul, ← b.equivFun_apply, coord_mul_basis]
  refine ν.map_sum_le fun l _ ↦ ?_
  rw [map_mul]
  exact mul_le_one' (hx l) (val_range_le hκ (hγ l j i))

/-- **A `ν`-integral element whose multiplication matrix has a determinant of valuation `1` has
a `ν`-integral inverse** (the adjugate). -/
theorem cint_inv_of_det (hκ : ∀ a, a ≠ 0 → ν (κ a) = 1)
    (hγ : ∀ i j k, b.equivFun (b i * b j) k ∈ Set.range κ)
    (h1 : ∀ k, b.equivFun 1 k ∈ Set.range κ) {x : E} (hx : CInt ν b x)
    (hdet : ν (Algebra.leftMulMatrix b x).det = 1) : CInt ν b x⁻¹ := by
  classical
  set M := Algebra.leftMulMatrix b x with hM
  have hMint : ∀ i j, ν (M i j) ≤ 1 := val_leftMulMatrix_le hκ hγ hx
  have hdet0 : M.det ≠ 0 := fun h0 ↦ by rw [h0, map_zero] at hdet; exact zero_ne_one hdet
  rcases eq_or_ne x 0 with hx0 | hx0
  · intro j; rw [hx0, inv_zero, map_zero, Pi.zero_apply, map_zero]; exact zero_le'
  have hinv : Algebra.leftMulMatrix b x⁻¹ = M⁻¹ := by
    refine (Matrix.inv_eq_left_inv ?_).symm
    rw [hM, ← map_mul, inv_mul_cancel₀ hx0, map_one]
  intro i
  have h2 := congrFun (Algebra.leftMulMatrix_mulVec_repr b x⁻¹ 1) i
  rw [mul_one] at h2
  rw [b.equivFun_apply, ← h2, hinv, Matrix.inv_def]
  simp only [Matrix.mulVec, dotProduct, Matrix.smul_apply, smul_eq_mul]
  refine ν.map_sum_le fun j _ ↦ ?_
  rw [map_mul, map_mul]
  refine mul_le_one' (mul_le_one' ?_ (val_adjugate_le M hMint _ _)) ?_
  · rw [Ring.inverse_eq_inv', map_inv₀, hdet, inv_one]
  · rw [← b.equivFun_apply]; exact val_range_le hκ (h1 j)

/-- **The residue field is `K`: a `ν`-integral element with a coordinate of valuation `1` is
invertible in the `ν`-integral elements.** -/
theorem cint_inv (hκ : ∀ a, a ≠ 0 → ν (κ a) = 1) (hres : ∀ x, ν x ≤ 1 → ∃ a, ν (x - κ a) < 1)
    (hγ : ∀ i j k, b.equivFun (b i * b j) k ∈ Set.range κ)
    (h1 : ∀ k, b.equivFun 1 k ∈ Set.range κ) {x : E} (hx : CInt ν b x) {j0 : Fin n}
    (hj0 : ν (b.equivFun x j0) = 1) : CInt ν b x⁻¹ := by
  classical
  choose c hc using fun j ↦ hres _ (hx j)
  choose g hg using hγ
  -- the constant `x̄` congruent to `x`
  set xb : E := ∑ j, κ (c j) • b j with hxb
  have hxbc : ∀ j, b.equivFun xb j = κ (c j) := fun j ↦ by
    rw [hxb, ← b.equivFun_symm_apply, LinearEquiv.apply_symm_apply]
  clear_value xb
  have hxb0 : xb ≠ 0 := fun h ↦ by
    have := hxbc j0
    rw [h, map_zero, Pi.zero_apply] at this
    have h2 := hc j0
    rw [← this, sub_zero, hj0] at h2
    exact lt_irrefl _ h2
  -- the multiplication matrices
  set M := Algebra.leftMulMatrix b x with hM
  set Mk : Matrix (Fin n) (Fin n) K := fun i j ↦ ∑ l, c l * g l j i with hMk
  have hMe : ∀ i j, M i j = ∑ l, b.equivFun x l * κ (g l j i) := fun i j ↦ by
    rw [hM, Algebra.leftMulMatrix_eq_repr_mul, ← b.equivFun_apply, coord_mul_basis]
    exact Finset.sum_congr rfl fun l _ ↦ by rw [← hg]
  have hMb : Algebra.leftMulMatrix b xb = κ.mapMatrix Mk := by
    ext i j
    rw [Algebra.leftMulMatrix_eq_repr_mul, ← b.equivFun_apply, coord_mul_basis,
      RingHom.mapMatrix_apply, Matrix.map_apply]
    show _ = κ (∑ l, c l * g l j i)
    rw [map_sum]
    exact Finset.sum_congr rfl fun l _ ↦ by rw [← hg, hxbc, map_mul]
  have hMint : ∀ i j, ν (M i j) ≤ 1 := val_leftMulMatrix_le hκ (fun i j k ↦ ⟨_, hg i j k⟩) hx
  have hMkint : ∀ i j, ν (κ.mapMatrix Mk i j) ≤ 1 := fun i j ↦ val_range_le hκ ⟨_, rfl⟩
  have hcong : ∀ i j, ν (M i j - κ.mapMatrix Mk i j) < 1 := fun i j ↦ by
    rw [hMe, RingHom.mapMatrix_apply, Matrix.map_apply, hMk, map_sum, ← Finset.sum_sub_distrib]
    refine ν.map_sum_lt one_ne_zero fun l _ ↦ ?_
    rw [map_mul, ← sub_mul, map_mul]
    exact mul_lt_one_of_lt_of_le (hc l) (val_range_le hκ ⟨_, rfl⟩)
  -- the determinant of `x̄` is a nonzero constant
  have hdetb : (κ.mapMatrix Mk).det ≠ 0 := by
    rw [← hMb, ← Algebra.norm_eq_matrix_det]
    exact Algebra.norm_ne_zero_iff.2 hxb0
  have hdetb1 : ν (κ.mapMatrix Mk).det = 1 := by
    rw [← RingHom.map_det] at hdetb ⊢
    exact hκ _ fun h0 ↦ hdetb (by rw [h0, map_zero])
  have hdet : ν M.det = 1 := by
    have := val_det_sub_lt M _ hMint hMkint hcong
    rw [← hdetb1] at this
    rw [Valuation.map_eq_of_sub_lt _ this, hdetb1]
  exact cint_inv_of_det hκ (fun i j k ↦ ⟨_, hg i j k⟩) h1 hx hdet

/-- **`σ u / u` is `ν`-integral** for every unit `u` and automorphism `σ`, when a `ν`-integral
element with a coordinate of valuation `1` has a `ν`-integral inverse (`hinv`). -/
theorem cint_conj_div_of_inv (hκ : ∀ a, a ≠ 0 → ν (κ a) = 1)
    (hinv : ∀ x : E, CInt ν b x → ∀ j0, ν (b.equivFun x j0) = 1 → CInt ν b x⁻¹)
    (hγ : ∀ i j k, b.equivFun (b i * b j) k ∈ Set.range κ) (σ : E ≃ₐ[L] E)
    (hσ : ∀ j k, b.equivFun (σ (b j)) k ∈ Set.range κ) {u : E} (hu : u ≠ 0) :
    CInt ν b (σ u / u) := by
  have hn : (Finset.univ : Finset (Fin n)).Nonempty := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact absurd (b.ext_elem (fun i ↦ i.elim0) : u = 0) hu
    · exact ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  obtain ⟨j0, -, hj0⟩ := Finset.exists_max_image Finset.univ (fun j ↦ ν (b.equivFun u j)) hn
  set a := b.equivFun u j0 with ha
  have ha0 : a ≠ 0 := fun h0 ↦ hu <| b.equivFun.injective <| funext fun j ↦ by
    have := hj0 j (Finset.mem_univ _)
    rw [h0, map_zero, le_zero_iff, Valuation.zero_iff] at this
    rw [this, map_zero, Pi.zero_apply]
  set v := algebraMap L E a⁻¹ * u with hv
  have hvc : ∀ j, b.equivFun v j = a⁻¹ * b.equivFun u j := fun j ↦ by
    rw [hv, ← Algebra.smul_def, map_smul, Pi.smul_apply, smul_eq_mul]
  have hνa : ν a ≠ 0 := (Valuation.ne_zero_iff _).2 ha0
  have hvint : CInt ν b v := fun j ↦ by
    rw [hvc, map_mul, map_inv₀, inv_mul_le_iff₀ (zero_lt_iff.2 hνa), mul_one]
    exact hj0 j (Finset.mem_univ _)
  have hv1 : ν (b.equivFun v j0) = 1 := by
    rw [hvc, ← ha, map_mul, map_inv₀, inv_mul_cancel₀ hνa]
  have hσv : σ u / u = σ v * v⁻¹ := by
    rw [hv, map_mul, AlgEquiv.commutes]
    have : algebraMap L E a⁻¹ ≠ 0 := (_root_.map_ne_zero _).2 (inv_ne_zero ha0)
    generalize algebraMap L E a⁻¹ = A at this ⊢
    rw [mul_inv, div_eq_mul_inv]
    calc σ u * u⁻¹ = A * A⁻¹ * (σ u * u⁻¹) := by rw [mul_inv_cancel₀ this, one_mul]
      _ = _ := by ring
  rw [hσv]
  exact cint_mul hκ hγ (cint_conj hκ σ hσ hvint) (hinv v hvint j0 hv1)

end Val

/-! ### The coordinates of an element integral away from `e` -/

section Coord

variable {K L E : Type*} [Field K] [Field L] [Differential L] [CharZero L] [Algebra K[X] L]
  [Field E] [Differential E] [Algebra L E] [DifferentialAlgebra L E] [FiniteDimensional L E]
  {n : ℕ} (b : Basis (Fin n) L E) (hb : ∀ j, (b j)′ = 0)
include hb

/-- **The coordinates of an element integral away from `e` are integral away from `e`**, when
the constants of `E` are algebraic over `K`: the coordinates are traces against the dual basis,
which is made of constants. -/
lemma awayInt_coord (e : K[X])
    (hcint : ∀ c : E, c′ = 0 → ((algebraMap L E).comp ((algebraMap K[X] L).comp C)).IsIntegralElem c)
    {x : E} (hx : AwayInt ((algebraMap L E).comp (algebraMap K[X] L)) e x) (j : Fin n) :
    AwayInt (algebraMap K[X] L) e (b.equivFun x j) := by
  classical
  have : Algebra.IsSeparable L E := Algebra.IsSeparable.of_integral L E
  set B := Algebra.traceForm L E
  have hB : B.Nondegenerate := traceForm_nondegenerate L E
  set d := B.dualBasis hB b with hd
  have hbd : b = B.dualBasis hB d := (B.dualBasis_dualBasis hB (Algebra.traceForm_isSymm L) b).symm
  have hcoord : ∀ y : E, b.equivFun y j = Algebra.trace L E (y * d j) := fun y ↦ by
    rw [b.equivFun_apply]
    conv_lhs => rw [hbd]
    rw [LinearMap.BilinForm.dualBasis_repr_apply, Algebra.traceForm_apply]
  -- the dual basis is made of constants
  have hdc : (d j)′ = 0 := by
    refine hB.1 _ fun y ↦ ?_
    rw [Algebra.traceForm_apply]
    have h1 : (d j)′ * y = (y * d j)′ - y′ * d j := by
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]; ring
    rw [h1, map_sub, trace_deriv, ← hcoord, ← hcoord, coord_deriv b hb, sub_self]
  let _ : Algebra K[X] E := ((algebraMap L E).comp (algebraMap K[X] L)).toAlgebra
  have : IsScalarTower K[X] L E := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  obtain ⟨N, hN⟩ := hx
  have hdi : IsIntegral K[X] (d j) := RingHom.IsIntegralElem.of_comp (f := C) (hcint _ hdc)
  have h2 : IsIntegral K[X] (Algebra.trace L E (algebraMap K[X] E e ^ N * x * d j)) :=
    Algebra.isIntegral_trace ((show IsIntegral K[X] _ from hN).mul hdi)
  refine ⟨N, ?_⟩
  have h3 : Algebra.trace L E (algebraMap K[X] E e ^ N * x * d j) =
      algebraMap K[X] L e ^ N * b.equivFun x j := by
    rw [hcoord, IsScalarTower.algebraMap_apply K[X] L E, ← map_pow, mul_assoc, ← Algebra.smul_def,
      map_smul, smul_eq_mul]
  rw [h3] at h2
  exact h2

end Coord

/-! ### Constant extensions -/

lemma algebraMap_K_eq {K L : Type*} [Field K] [CommRing L] [Algebra K[X] L] [Algebra K L]
    [IsScalarTower K K[X] L] : algebraMap K L = (algebraMap K[X] L).comp C := by
  ext c; exact IsScalarTower.algebraMap_apply K K[X] L c

section Split

variable {K L : Type*} [Field K] [Differential K] [CharZero K] [Field L] [Differential L]
  [CharZero L] [Algebra K[X] L] [Algebra K L] [IsScalarTower K K[X] L] [DifferentialAlgebra K L]

/-- The coordinates of a constant in a basis of constants lie in `K`. -/
lemma coord_const_mem {E : Type*} [Field E] [Differential E] [Algebra L E]
    [DifferentialAlgebra L E] [FiniteDimensional L E]
    (hconstL : ∀ x : L, x′ = 0 → x ∈ Set.range (algebraMap K L)) {n : ℕ} (b : Basis (Fin n) L E)
    (hb : ∀ j, (b j)′ = 0) {c : E} (hc : c′ = 0) (k : Fin n) :
    b.equivFun c k ∈ Set.range (algebraMap K L) :=
  hconstL _ (coord_const b hb hc k)

/-- **Conjugate units differ by constants, given a basis of constants.** `ν s` are valuations of
`L` (the places over `e` and infinity); `b` is a basis of `E` over `L` made of constants in which
a `ν s`-integral element with a coordinate of valuation `1` has a `ν s`-integral inverse
(`hinv`); an element of `L` integral away from `e` without pole at these places is algebraic over
`K` (`hplace`). Then `σ u / u` is algebraic over `K` for every unit `u` away from `e` and every
`σ ∈ Aut(E/L)`. -/
theorem isIntegral_conj_div_of_basis (e : K[X]) {ι Γ : Type*} [LinearOrderedCommGroupWithZero Γ]
    (ν : ι → Valuation L Γ) (hconstL : ∀ x : L, x′ = 0 → x ∈ Set.range (algebraMap K L))
    (hκ : ∀ s (a : K), a ≠ 0 → ν s (algebraMap K L a) = 1)
    (hplace : ∀ y : L, AwayInt (algebraMap K[X] L) e y → (∀ s, ν s y ≤ 1) → IsIntegral K y)
    {E : Type*} [Field E] [Differential E] [Algebra L E] [DifferentialAlgebra L E]
    [FiniteDimensional L E] {n : ℕ} (b : Basis (Fin n) L E) (hb : ∀ j, (b j)′ = 0)
    (hinv : ∀ s (x : E), CInt (ν s) b x → ∀ j0, ν s (b.equivFun x j0) = 1 → CInt (ν s) b x⁻¹)
    (u : E) (hu : AwayUnit ((algebraMap L E).comp (algebraMap K[X] L)) e u) (σ : E ≃ₐ[L] E) :
    ((algebraMap L E).comp ((algebraMap K[X] L).comp C)).IsIntegralElem (σ u / u) := by
  classical
  let _ : Algebra K E := ((algebraMap L E).comp (algebraMap K L)).toAlgebra
  have : IsScalarTower K L E := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : DifferentialAlgebra K E := ⟨fun a ↦ by
    show (algebraMap L E (algebraMap K L a))′ = algebraMap L E (algebraMap K L a′)
    rw [deriv_algebraMap, deriv_algebraMap]⟩
  have hφK : (algebraMap L E).comp ((algebraMap K[X] L).comp C) = algebraMap K E := by
    rw [← algebraMap_K_eq]; rfl
  have hcint : ∀ c : E, c′ = 0 → IsIntegral K c := fun c hc ↦
    isIntegral_of_const hconstL hc (Algebra.IsIntegral.isIntegral c)
  have hγ : ∀ i j k, b.equivFun (b i * b j) k ∈ Set.range (algebraMap K L) := fun i j ↦
    coord_const_mem hconstL b hb (by rw [Derivation.leibniz, hb i, hb j, smul_zero, smul_zero,
      add_zero])
  have hσ : ∀ j k, b.equivFun (σ (b j)) k ∈ Set.range (algebraMap K L) := fun j ↦
    coord_const_mem hconstL b hb (by rw [← algEquiv_deriv, hb j, map_zero])
  -- `w = σ u / u` is integral away from `e`
  set φE := (algebraMap L E).comp (algebraMap K[X] L) with hφE
  have hσφ : (σ : E →+* E).comp φE = φE := RingHom.ext fun x ↦ σ.commutes _
  have hσu : AwayInt φE e (σ u) := by
    have := awayInt_map φE (σ : E →+* E) e hu.2.1
    rwa [hσφ] at this
  have hw : AwayInt φE e (σ u / u) := by
    rw [div_eq_mul_inv]; exact awayInt_mul φE e hσu hu.2.2
  -- its coordinates lie in `K`
  have hwc : ∀ j, IsIntegral K (b.equivFun (σ u / u) j) := fun j ↦ by
    refine hplace _ (awayInt_coord b hb e (fun c hc ↦ ?_) hw j) fun s ↦ ?_
    · rw [hφK]; exact hcint c hc
    · exact cint_conj_div_of_inv (hκ s) (hinv s) hγ σ hσ hu.1 j
  rw [hφK]
  show IsIntegral K (σ u / u)
  rw [← b.sum_equivFun (σ u / u)]
  refine Finset.sum_induction _ (IsIntegral K) (fun _ _ ↦ IsIntegral.add) isIntegral_zero
    fun j _ ↦ ?_
  rw [Algebra.smul_def]
  exact ((hwc j).map (IsScalarTower.toAlgHom K L E)).mul (hcint _ (hb j))

/-- **Conjugate units differ by constants when every place has residue field `K`.** `ν s` are
valuations of `L` (the places over `e` and infinity) whose residue fields are `K` (`hres`), and
an element of `L` integral away from `e` without pole at these places is algebraic over `K`
(`hplace`). Then in every finite extension `E` of `L` by constants, `σ u / u` is algebraic over
`K` for every unit `u` away from `e` and every `σ ∈ Aut(E/L)`. -/
theorem isIntegral_conj_div_of_res (e : K[X]) {ι Γ : Type*} [LinearOrderedCommGroupWithZero Γ]
    (ν : ι → Valuation L Γ) (hconstL : ∀ x : L, x′ = 0 → x ∈ Set.range (algebraMap K L))
    (hκ : ∀ s (a : K), a ≠ 0 → ν s (algebraMap K L a) = 1)
    (hres : ∀ s x, ν s x ≤ 1 → ∃ a : K, ν s (x - algebraMap K L a) < 1)
    (hplace : ∀ y : L, AwayInt (algebraMap K[X] L) e y → (∀ s, ν s y ≤ 1) → IsIntegral K y)
    {E : Type*} [Field E] [Differential E] [Algebra L E] [DifferentialAlgebra L E]
    [FiniteDimensional L E] (hgen : adjoin L {c : E | c′ = 0} = ⊤) (u : E)
    (hu : AwayUnit ((algebraMap L E).comp (algebraMap K[X] L)) e u) (σ : E ≃ₐ[L] E) :
    ((algebraMap L E).comp ((algebraMap K[X] L).comp C)).IsIntegralElem (σ u / u) := by
  obtain ⟨n, b, hb⟩ := exists_const_basis hgen
  refine isIntegral_conj_div_of_basis e ν hconstL hκ hplace b hb (fun s x hx j0 hj0 ↦ ?_) u hu σ
  exact cint_inv (hκ s) (hres s)
    (fun i j ↦ coord_const_mem hconstL b hb (by rw [Derivation.leibniz, hb i, hb j, smul_zero,
      smul_zero, add_zero]))
    (coord_const_mem hconstL b hb (Derivation.map_one_eq_zero _)) hx hj0

/-- **The constants of `L` lie in `K`**, from those of `F = K(t)` (`decideL_spec`'s `hconst`) and
"`K` is algebraically closed in `L`" (`hcl`). -/
lemma constL_of {F : Type*} [Field F] [Differential F] [CharZero F] [Algebra F L]
    [DifferentialAlgebra F L] [Algebra K F] [IsScalarTower K F L] [Algebra.IsIntegral F L]
    (hconst : ∀ a : F, a′ = 0 → a ∈ Set.range (algebraMap K F))
    (hcl : ∀ x : L, IsIntegral K x → ∃ c : K, x = algebraMap K[X] L (C c)) :
    ∀ x : L, x′ = 0 → x ∈ Set.range (algebraMap K L) := fun x hx ↦ by
  obtain ⟨c, hc⟩ := hcl x (isIntegral_of_const hconst hx (Algebra.IsIntegral.isIntegral x))
  exact ⟨c, by rw [hc, algebraMap_K_eq, RingHom.comp_apply]⟩

/-- **`ExtSplit` when every place over `e` and infinity has residue field `K`.** -/
theorem extSplit_of_res {K L : Type} [Field K] [Differential K] [CharZero K] [Field L]
    [Differential L] [CharZero L] [Algebra K[X] L] [Algebra K L] [IsScalarTower K K[X] L]
    [DifferentialAlgebra K L] (e : K[X]) {ι Γ : Type*} [LinearOrderedCommGroupWithZero Γ]
    (ν : ι → Valuation L Γ) (hconstL : ∀ x : L, x′ = 0 → x ∈ Set.range (algebraMap K L))
    (hκ : ∀ s (a : K), a ≠ 0 → ν s (algebraMap K L a) = 1)
    (hres : ∀ s x, ν s x ≤ 1 → ∃ a : K, ν s (x - algebraMap K L a) < 1)
    (hplace : ∀ y : L, AwayInt (algebraMap K[X] L) e y → (∀ s, ν s y ≤ 1) → IsIntegral K y) :
    ExtSplit K L e := by
  intro E _ _ _ _ _ _ hgen u hu σ
  exact isIntegral_conj_div_of_res e ν hconstL hκ hres hplace hgen u hu σ

end Split

end VerifiedRisch.R2
