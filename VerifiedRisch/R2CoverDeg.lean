import VerifiedRisch.R2CoverRiemann

/-!
# Elements of exact order at the places over `e` and infinity

The pieces of the degree bounds `Σ_s deg(s) ord_s(e) ≤ n deg e` and `Σ_P deg(P) ord_P(z) ≤ n`
(`sum_plcN_fin_le_d`, `sum_plcN_inf_le_d` in `R2CoverDegD`):

* `mem_span_add_eOb`: if `w₀, …, w_{n−1}` span `Ō` over `K[t]`, then `Ō` is spanned over `K` by
  the `n deg e` elements `tʲ wᵢ` (`j < deg e`) modulo `e Ō`; `exists_fin_val`: elements with order
  exactly `i` at one place over `e` and order `≥ ord(e)` at the others (from `exists_val_eq`);
* at infinity the same with the basis `v₀, …, v_k` of the order at infinity and `z = 1/t`: an
  element without pole at infinity is `Σ cⱼ vⱼ` with `cⱼ` without pole at infinity
  (`exists_coord_of_intInf`), and `cⱼ = cⱼ(∞) + z c'ⱼ` (`infRing_decomp`); `exists_inf_val`.
-/

open Polynomial Differential IsDedekindDomain WithZero Module

set_option linter.unusedSectionVars false

namespace VerifiedRisch.R2

open GPoly Ech Round2

variable {α K : Type*} [Field K] [CharZero K] [Differential K] {O : COps α} {M : CField α K O}
variable {L : Type*} [Field L] [CharZero L] [Differential L] [Algebra K[X] L] [FaithfulSMul K[X] L]
  [NoZeroSMulDivisors K[X] L] [Algebra K L] [IsScalarTower K K[X] L] [DifferentialAlgebra K L]
  {θ : L} {k : ℕ} {fs : Row α}
  [IsDedekindDomain (integralClosure K[X] L)] [IsFractionRing (integralClosure K[X] L) L]
  [IsDedekindDomain (integralClosure K[X] (AtInf L))]
  [IsFractionRing (integralClosure K[X] (AtInf L)) (AtInf L)]
  [Module.Finite K[X] (integralClosure K[X] (AtInf L))]

local notation "BI" => integralClosure K[X] (AtInf L)

lemma ResK.comp {σ τ : Type*} {v : σ → Valuation L ℤᵐ⁰} (h : ResK (K := K) v) (f : τ → σ) :
    ResK (K := K) (v ∘ f) :=
  ⟨fun s a ha ↦ h.1 (f s) a ha, fun s x hx ↦ h.2 (f s) x hx⟩

/-! ### At the places over `e` -/

section Fin

variable {e : K[X]}

/-- **`Ō` is spanned by `tʲ wᵢ` (`j < deg e`) modulo `e Ō`.** -/
lemma mem_span_add_eOb (he : e ≠ 0) {n : ℕ} (w : Fin n → L) (hw : ∀ i, IsIntegral K[X] (w i))
    (p : Fin n → K[X]) :
    ∑ i, algebraMap K[X] L (p i) * w i ∈
      Submodule.span K (Set.range fun q : Fin n × Fin e.natDegree ↦
        algebraMap K[X] L (X ^ (q.2 : ℕ)) * w q.1) ⊔
      Submodule.span K {x | ∃ y, IsIntegral K[X] y ∧ x = algebraMap K[X] L e * y} := by
  classical
  refine Submodule.sum_mem _ fun i _ ↦ ?_
  set q := e * C (leadingCoeff e)⁻¹ with hqdef
  have hq : q.Monic := monic_mul_leadingCoeff_inv he
  have hqd : q.degree = e.natDegree := by
    rw [hqdef, degree_mul_leadingCoeff_inv _ he, degree_eq_natDegree he]
  have hsplit : algebraMap K[X] L (p i) * w i = algebraMap K[X] L (p i %ₘ q) * w i +
      algebraMap K[X] L e * (algebraMap K[X] L (C (leadingCoeff e)⁻¹ * (p i /ₘ q)) * w i) := by
    conv_lhs => rw [← modByMonic_add_div (p i) q]
    rw [hqdef]; simp only [map_add, map_mul]; ring
  rw [hsplit]
  refine Submodule.add_mem_sup ?_ (Submodule.subset_span ⟨_, ?_, rfl⟩)
  · set ψ : K[X] →ₗ[K] L := LinearMap.mulRight K (w i) ∘ₗ
      (IsScalarTower.toAlgHom K K[X] L).toLinearMap with hψ
    have hmem : p i %ₘ q ∈ degreeLT K e.natDegree := by
      rw [mem_degreeLT, ← hqd]; exact degree_modByMonic_lt _ hq
    rw [degreeLT_eq_span_X_pow] at hmem
    have h1 : ψ (p i %ₘ q) ∈ Submodule.map ψ (Submodule.span K
        ↑((Finset.range e.natDegree).image fun n ↦ (X : K[X]) ^ n)) :=
      Submodule.mem_map_of_mem hmem
    rw [Submodule.map_span] at h1
    refine Submodule.span_le.2 ?_ h1
    rintro _ ⟨f, hf, rfl⟩
    simp only [Finset.coe_image, Finset.coe_range, Set.mem_image, Set.mem_Iio] at hf
    obtain ⟨j, hj, rfl⟩ := hf
    exact Submodule.subset_span ⟨(i, ⟨j, hj⟩), by simp [hψ]⟩
  · exact (integralClosure K[X] L).mul_mem (Subalgebra.algebraMap_mem _ _) (hw i)

/-- **An element of `Ō` with order exactly `i` at one place over `e` and order `≥ ord(e)` at the
others** (`exists_val_eq`). -/
lemma exists_fin_val (he : e ≠ 0) [Fintype (PlcF K L e)] (a : PlcF K L e) (i : ℕ) :
    ∃ y : L, IsIntegral K[X] y ∧ plcVal K L e (.inl a) y = exp (-(i : ℤ)) ∧
      ∀ a', a' ≠ a → plcVal K L e (.inl a') y ≤ exp (-(plcN K L e (.inl a') : ℤ)) := by
  classical
  set m : PlcF K L e → ℕ := fun a ↦ plcN K L e (.inl a) with hm
  set εB := algebraMap K[X] (integralClosure K[X] L) e
  have hεB : εB ≠ 0 := algebraMap_intClosure_ne_zero (E := L) he
  set r : HeightOneSpectrum (integralClosure K[X] L) → ℤ := fun w ↦
    if w = a.1 then (i : ℤ) else if h : εB ∈ w.asIdeal then (m ⟨w, h⟩ : ℤ) else 0 with hr
  have hr0 : ∀ w, εB ∉ w.asIdeal → r w = 0 := fun w hw ↦ by
    have : w ≠ a.1 := fun h ↦ hw (h ▸ a.2)
    simp [hr, this, hw]
  obtain ⟨y, hy, hya⟩ := exists_val_eq (L := L) hεB r hr0 a.1
  have hrnn : ∀ w, 0 ≤ r w := fun w ↦ by
    simp only [hr]; split_ifs <;> positivity
  have hy1 : ∀ w : HeightOneSpectrum (integralClosure K[X] L), w.valuation L y ≤ 1 :=
    fun w ↦ (hy w).trans (by rw [← exp_zero, exp_le_exp]; linarith [hrnn w])
  obtain ⟨b, hb⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one
    (R := integralClosure K[X] L) L y hy1
  refine ⟨y, by rw [← hb]; exact b.2, ?_, fun a' ha' ↦ ?_⟩
  · show a.1.valuation L y = _
    rw [hya]; simp [hr]
  · show a'.1.valuation L y ≤ _
    have hne : a'.1 ≠ a.1 := fun h ↦ ha' (Subtype.ext h)
    refine (hy a'.1).trans (le_of_eq ?_)
    have h2 : εB ∈ a'.1.asIdeal := a'.2
    simp [hr, hne, h2, m]

end Fin

/-! ### At the places over infinity -/

section Inf

/-- **A function without pole at infinity is its value at infinity plus `z` times such a
function.** -/
lemma infRing_decomp {E : Type*} [Field E] [Algebra K[X] E] [FaithfulSMul K[X] E] {c : E}
    (hc : c ∈ infRing K E) :
    ∃ a : K, ∃ c' ∈ infRing K E, c = algebraMap K[X] E (C a) + zMap K E X * c' := by
  have : NzUnit K E := nzUnit_field
  obtain ⟨p, q, hq, hpq⟩ := hc
  set a := p.coeff 0 / q.coeff 0
  have hX : X ∣ p - C a * q := by
    rw [X_dvd_iff, coeff_sub, coeff_C_mul, div_mul_cancel₀ _ hq, sub_self]
  obtain ⟨r, hr⟩ := hX
  have hq0 : zMap K E q ≠ 0 := zMap_ne_zero (ne_zero_of_coeff hq)
  refine ⟨a, zMap K E r * (zMap K E q)⁻¹,
    (infRing K E).mul_mem (zMap_mem_infRing r) (inv_zMap_mem_infRing hq), ?_⟩
  have h1 : zMap K E p = zMap K E (C a) * zMap K E q + zMap K E X * zMap K E r := by
    rw [← map_mul, ← map_mul, ← map_add, ← hr]; ring_nf
  rw [← zMap_C]
  field_simp
  rw [hpq, h1]

variable (F : Type*) [Field F] [Algebra K[X] F] [IsFractionRing K[X] F] [Algebra F L]
  [IsScalarTower K[X] F L] [Algebra.IsSeparable F L]
variable (S : Setup M θ k fs)
  (hsp : ⊤ ≤ Submodule.span F (Set.range fun i : Fin (k + 1) ↦ θ ^ (i : ℕ)))

include S hsp in
/-- **Coordinates at infinity**: an element without pole at infinity is a combination of the basis
`vⱼ` of the order at infinity. -/
lemma exists_coord_of_intInf {o : Ord α} {Ob : Subalgebra K[X] (AtInf L)}
    (I : Inv M (etaInf K θ (mC (k + 1) fs)) k o Ob) (hP : PMax Ob X) {x : L} (hx : IntInf K L x) :
    ∃ c : Fin (k + 1) → F,
      x = ∑ j, algebraMap F L (c j) * vInf (M := M) (θ := θ) (k := k) (fs := fs) o j := by
  have : NzUnit K L := nzUnit_field
  obtain ⟨s, hs, hmem⟩ := (intInf_iff F S hsp I hP x).1 hx
  set S' := setupInf M F S
  set B := obasis S' I.good Ob I.span
  have hsum := congrArg Subtype.val (B.sum_repr ⟨_, hmem⟩)
  simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul] at hsum
  set a := B.repr ⟨_, hmem⟩
  have h2 : ∑ j, zMap K L (a j) * vInf (M := M) (θ := θ) (k := k) (fs := fs) o j =
      zMap K L s * x := by
    have := congrArg ofInf hsum
    rw [ofInf_toInf] at this
    rw [← this]
    show _ = ∑ j, ofInf ((a j) • (B j : AtInf L))
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [smul_atInf, ofInf_toInf, obasis_apply]
    rfl
  have hs0 : zMap K L s ≠ 0 := zMap_ne_zero (ne_zero_of_coeff hs)
  refine ⟨fun j ↦ zMap K F (a j) * (zMap K F s)⁻¹, ?_⟩
  simp only [map_mul, map_inv₀, zMap_tower]
  calc x = (zMap K L s)⁻¹ * (zMap K L s * x) := by rw [← mul_assoc, inv_mul_cancel₀ hs0, one_mul]
    _ = _ := by
      rw [← h2, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by ring

include S hsp in
/-- **An element without pole at infinity lies in `span (vⱼ) + z · (no pole at infinity)`.** -/
lemma mem_span_add_zInt {o : Ord α} {Ob : Subalgebra K[X] (AtInf L)}
    (I : Inv M (etaInf K θ (mC (k + 1) fs)) k o Ob) (hP : PMax Ob X) {x : L} (hx : IntInf K L x) :
    x ∈ Submodule.span K (Set.range fun j : Fin (k + 1) ↦
        vInf (M := M) (θ := θ) (k := k) (fs := fs) o j) ⊔
      Submodule.span K {y | ∃ y', IntInf K L y' ∧ y = zMap K L X * y'} := by
  obtain ⟨c, rfl⟩ := exists_coord_of_intInf F S hsp I hP hx
  have hc := (intInf_coord_iff F S hsp I hP c).1 hx
  choose a c' hc' hdec using fun j ↦ infRing_decomp (hc j)
  have hsplit : ∑ j, algebraMap F L (c j) * vInf (M := M) (θ := θ) (k := k) (fs := fs) o j =
      ∑ j, a j • vInf (M := M) (θ := θ) (k := k) (fs := fs) o j +
        zMap K L X * ∑ j, algebraMap F L (c' j) * vInf (M := M) (θ := θ) (k := k) (fs := fs) o j := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hdec j, map_add, map_mul, zMap_tower, Algebra.smul_def,
      ← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply K K[X] L]
    rw [show algebraMap K K[X] (a j) = C (a j) from rfl]
    ring
  rw [hsplit]
  refine Submodule.add_mem_sup (Submodule.sum_mem _ fun j _ ↦
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)) (Submodule.subset_span ⟨_, ?_, rfl⟩)
  exact (intInf_coord_iff F S hsp I hP c').2 hc'

/-- **An element without pole at infinity with order exactly `i` at one place over infinity and
order `≥ ord(z)` at the others** (`exists_val_eq`). -/
lemma exists_inf_val {e : K[X]} [Fintype (PlcI K L)] (b : PlcI K L) (i : ℕ) :
    ∃ y : L, IntInf K L y ∧ plcVal K L e (.inr b) y = exp (-(i : ℤ)) ∧
      ∀ b', b' ≠ b → plcVal K L e (.inr b') y ≤ exp (-(plcN K L e (.inr b') : ℤ)) := by
  classical
  set m : PlcI K L → ℕ := fun b ↦ plcN K L e (.inr b) with hm
  set εB := algebraMap K[X] BI X
  have hεB : εB ≠ 0 :=
    algebraMap_intClosure_ne_zero (B := BI) (E := AtInf L) (X_ne_zero (R := K))
  set r : HeightOneSpectrum BI → ℤ := fun w ↦
    if w = b.1 then (i : ℤ) else if h : AtZ w then (m ⟨w, h⟩ : ℤ) else 0 with hr
  have hr0 : ∀ w, εB ∉ w.asIdeal → r w = 0 := fun w hw ↦ by
    have h1 : ¬ AtZ w := fun h ↦ hw ((h X).2 dvd_rfl)
    have h2 : w ≠ b.1 := fun h ↦ h1 (h ▸ b.2)
    simp [hr, h1, h2]
  obtain ⟨y, hy, hyb⟩ := exists_val_eq (L := AtInf L) hεB r hr0 b.1
  have hrnn : ∀ w, 0 ≤ r w := fun w ↦ by
    simp only [hr]; split_ifs <;> positivity
  refine ⟨ofInf y, intInf_of_val fun w _ ↦ (hy w).trans
    (by rw [← exp_zero, exp_le_exp]; linarith [hrnn w]), ?_, fun b' hb' ↦ ?_⟩
  · show b.1.valuation (AtInf L) y = _
    rw [hyb]; simp [hr]
  · show b'.1.valuation (AtInf L) y ≤ _
    have hne : b'.1 ≠ b.1 := fun h ↦ hb' (Subtype.ext h)
    refine (hy b'.1).trans (le_of_eq ?_)
    simp [hr, hne, b'.2, m]

end Inf

end VerifiedRisch.R2
