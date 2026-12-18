import VerifiedRisch.R2RbarDef

/-!
# `R̄` has the basis `w̄ᵢ` (W4, part 3)

`ND`: a basis `bᵢ` of `L` over `F = K(t)` that is normal at infinity with exponents `eᵢ`
(what `normBasis_spec` gives). Then the classes of `w̃ᵢ = t^eᵢ bᵢ` form a `K`-basis of
`R̄ = O_∞ / (1/t) O_∞` (`rbarBasis`).
-/

open Polynomial

set_option linter.unusedSectionVars false

namespace VerifiedRisch.R2

variable (K : Type*) [Field K] (F : Type*) [Field F] [Algebra K[X] F] [FaithfulSMul K[X] F]
  (L : Type*) [CommRing L] [Algebra K[X] L] [FaithfulSMul K[X] L] [NzUnit K L] [Algebra F L]
  [IsScalarTower K[X] F L] [Algebra K L] [IsScalarTower K K[X] L] (n : ℕ)

/-- A basis of `L` over `F` that is normal at infinity. -/
structure ND where
  b : Module.Basis (Fin n) F L
  e : Fin n → ℤ
  norm : ∀ y : Fin n → F, IntInf K L (∑ i, algebraMap F L (y i) * b i) ↔
    ∀ i, y i * tE K F ^ (-e i) ∈ infRing K F

variable {K F L n} (N : ND K F L n)

namespace ND

/-- `w̃ᵢ = t^eᵢ bᵢ`. -/
noncomputable def wt (i : Fin n) : L := algebraMap F L (tE K F ^ N.e i) * N.b i

lemma sum_wt (c : Fin n → F) :
    ∑ i, algebraMap F L (c i) * N.wt i = ∑ i, algebraMap F L (c i * tE K F ^ N.e i) * N.b i := by
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [wt, map_mul]; ring

lemma sum_mem_oInf {c : Fin n → F} (hc : ∀ i, c i ∈ infRing K F) :
    ∑ i, algebraMap F L (c i) * N.wt i ∈ oInf K L := by
  rw [sum_wt, mem_oInf, N.norm]
  intro i
  have : c i * tE K F ^ N.e i * tE K F ^ (-N.e i) = c i := by
    rw [mul_assoc, ← zpow_add₀ tE_ne_zero, add_neg_cancel, zpow_zero, mul_one]
  rw [this]; exact hc i

lemma wt_mem (i : Fin n) : N.wt i ∈ oInf K L := by
  classical
  have := N.sum_mem_oInf (c := Pi.single i 1) (fun j ↦ by
    by_cases h : j = i
    · subst h; simp [one_mem]
    · simp [h, zero_mem])
  simpa [Pi.single_apply] using this

lemma wt_ne_zero (i : Fin n) : N.wt i ≠ 0 :=
  fun h ↦ N.b.ne_zero i (((isUnit_iff_ne_zero.2 (zpow_ne_zero _ tE_ne_zero)).map
    (algebraMap F L)).mul_right_eq_zero.1 h)

/-- **Coordinates in `w̃`** of an element integral at infinity. -/
lemma coords {x : L} (hx : x ∈ oInf K L) :
    ∃ c : Fin n → F, (∀ i, c i ∈ infRing K F) ∧ x = ∑ i, algebraMap F L (c i) * N.wt i := by
  refine ⟨fun i ↦ N.b.repr x i * tE K F ^ (-N.e i), fun i ↦ ?_, ?_⟩
  · have h := (N.norm (fun i ↦ N.b.repr x i)).1 (by
      rw [mem_oInf] at hx
      convert hx using 1
      conv_rhs => rw [← N.b.sum_repr x]
      simp [Algebra.smul_def]) i
    exact h
  · rw [sum_wt]
    conv_lhs => rw [← N.b.sum_repr x]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Algebra.smul_def]
    congr 2
    rw [mul_assoc, ← zpow_add₀ tE_ne_zero, neg_add_cancel, zpow_zero, mul_one]

lemma coords_unique {c c' : Fin n → F}
    (h : ∑ i, algebraMap F L (c i) * N.wt i = ∑ i, algebraMap F L (c' i) * N.wt i) : c = c' := by
  rw [sum_wt, sum_wt] at h
  have h2 : ∑ i, (c i * tE K F ^ N.e i - c' i * tE K F ^ N.e i) • N.b i = 0 := by
    simp only [Algebra.smul_def, ← sub_mul]
    rw [← sub_eq_zero.2 h]
    simp only [Finset.sum_sub_distrib, sub_mul, map_sub]
  have := Fintype.linearIndependent_iff.1 N.b.linearIndependent _ h2
  funext i
  have h3 := this i
  rw [sub_eq_zero] at h3
  exact mul_right_cancel₀ (zpow_ne_zero _ tE_ne_zero) h3

/-- The element of `oInf` with coordinates `a` in `w̃`. -/
noncomputable def lin : (Fin n → K) →ₗ[K] oInf K L :=
  Fintype.linearCombination K (fun i ↦ (⟨N.wt i, N.wt_mem i⟩ : oInf K L))

lemma lin_coe (a : Fin n → K) :
    ((N.lin a : oInf K L) : L) = ∑ i, algebraMap K L (a i) * N.wt i := by
  simp [lin, Fintype.linearCombination_apply, Algebra.smul_def]

/-- `a ↦ class of Σ aᵢ w̃ᵢ`. -/
noncomputable def toR : (Fin n → K) →ₗ[K] RBar K L :=
  (Ideal.Quotient.mkₐ K (Ideal.span {zO K L})).toLinearMap ∘ₗ N.lin

lemma algebraMap_C_eq (a : K) :
    algebraMap F L (algebraMap K[X] F (C a)) = algebraMap K L a := by
  rw [← IsScalarTower.algebraMap_apply, algebraMap_C]

lemma mk_eq_toR {y : oInf K L} {c : Fin n → F} (hc : ∀ i, c i ∈ infRing K F)
    (hy : (y : L) = ∑ i, algebraMap F L (c i) * N.wt i) :
    Ideal.Quotient.mk (Ideal.span {zO K L}) y = N.toR (fun i ↦ infVal K (c i)) := by
  choose g hg hcg using fun i ↦ exists_const_add (hc i)
  show _ = Ideal.Quotient.mk _ (N.lin _)
  rw [Ideal.Quotient.eq, Ideal.mem_span_singleton']
  refine ⟨⟨_, N.sum_mem_oInf hg⟩, Subtype.ext ?_⟩
  simp only [Subalgebra.coe_mul, Subalgebra.coe_sub, lin_coe, hy, zO]
  rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h := hcg i
  generalize infVal K (c i) = a at h ⊢
  rw [h]
  rw [map_add, map_mul, tE_inv_tower, ← algebraMap_C_eq (K := K) (F := F) (L := L), zMap_X]
  ring

lemma toR_surjective : Function.Surjective N.toR := by
  intro r
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective r
  obtain ⟨c, hc, hy⟩ := N.coords y.2
  exact ⟨_, (N.mk_eq_toR hc hy).symm⟩

lemma toR_injective : Function.Injective N.toR := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro a ha
  have ha' : N.lin a ∈ Ideal.span {zO K L} := Ideal.Quotient.eq_zero_iff_mem.1 ha
  obtain ⟨q, hq⟩ := Ideal.mem_span_singleton'.1 ha'
  obtain ⟨c, hc, hqc⟩ := N.coords q.2
  have h1 : ∑ i, algebraMap F L (algebraMap K[X] F (C (a i))) * N.wt i =
      ∑ i, algebraMap F L (c i * (tE K F)⁻¹) * N.wt i := by
    have := congrArg (fun x : oInf K L ↦ (x : L)) hq
    simp only [Subalgebra.coe_mul, lin_coe, hqc, zO] at this
    rw [Finset.sum_mul] at this
    simp only [algebraMap_C_eq (K := K) (F := F) (L := L)]
    rw [← this]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_mul, tE_inv_tower, zMap_X]; ring
  have h2 := congrFun (N.coords_unique h1)
  funext i
  by_contra hne
  have hci : c i = algebraMap K[X] F (C (a i)) * tE K F := by
    have := h2 i
    rw [this]; field_simp [tE_ne_zero (K := K) (E := F)]
  have hai : algebraMap K[X] F (C (a i)⁻¹) * algebraMap K[X] F (C (a i)) = 1 := by
    rw [← map_mul, ← C_mul, inv_mul_cancel₀ hne]; simp
  have ht : tE K F ∈ infRing K F := by
    have := (infRing K F).mul_mem (const_mem_infRing (E := F) (a i)⁻¹) (hc i)
    rwa [hci, ← mul_assoc, hai, one_mul] at this
  exact tE_pow_not_mem (E := F) (K := K) (n := 1) one_pos (by simpa using ht)

/-- **`R̄` has the basis `w̄ᵢ`.** -/
noncomputable def rbarBasis : Module.Basis (Fin n) K (RBar K L) :=
  (Pi.basisFun K (Fin n)).map (LinearEquiv.ofBijective N.toR ⟨N.toR_injective, N.toR_surjective⟩)

lemma repr_toR (a : Fin n → K) (l : Fin n) : N.rbarBasis.repr (N.toR a) l = a l := by
  have : (LinearEquiv.ofBijective N.toR ⟨N.toR_injective, N.toR_surjective⟩).symm (N.toR a) = a :=
    (LinearEquiv.ofBijective N.toR ⟨N.toR_injective, N.toR_surjective⟩).symm_apply_apply a
  simp [rbarBasis, this]

/-- **The coordinates of a class** are the values at infinity of the `w̃`-coordinates. -/
lemma repr_mk {y : oInf K L} {c : Fin n → F} (hc : ∀ i, c i ∈ infRing K F)
    (hy : (y : L) = ∑ i, algebraMap F L (c i) * N.wt i) (l : Fin n) :
    N.rbarBasis.repr (Ideal.Quotient.mk (Ideal.span {zO K L}) y) l = infVal K (c l) := by
  rw [N.mk_eq_toR hc hy, repr_toR]

lemma rbarBasis_apply (i : Fin n) :
    N.rbarBasis i = Ideal.Quotient.mk _ (⟨N.wt i, N.wt_mem i⟩ : oInf K L) := by
  classical
  simp [rbarBasis, toR, lin, Fintype.linearCombination_apply, Pi.single_apply]

end ND

end VerifiedRisch.R2
