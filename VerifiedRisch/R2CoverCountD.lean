import VerifiedRisch.R2CoverCount

/-!
# Counting conditions at places with residue fields of finite degree

`R2CoverCount` for residue fields of any finite degree over `K`. `ResD v d r`: the valuations
`v_s` are trivial on `K`, and the residue field of `v_s` has the basis `r_s 0, …, r_s (d_s − 1)`
over `K` (spanning: every `x` without pole is congruent to a `K`-combination of the `r_s j`;
independence: no nonzero `K`-combination of them has positive order).

* **`exists_val_le_d`** (Riemann's inequality without genus): if every element of a `K`-space `A`
  of finite dimension has order `≥ b_s` at `s`, and `dim A > Σ_s d_s (m_s − b_s)⁺`, some nonzero
  element of `A` has order `≥ m_s` at every `s`. One step from order `≥ i` to `≥ i + 1` costs at
  most `d_s` conditions (`finrank_le_valSubD`): `x ↦ (x / x₀) mod m_s` is a linear map to `K^{d_s}`
  with kernel the elements of order `≥ i + 1`.
* **`sum_le_of_span_d`** (the other direction): if `y s i j` (`i < m_s`, `j < d_s`) have order
  `≥ i` at `s`, every nonzero combination `Σ_j c_j y s i j` has order exactly `i` there, all have
  order `≥ m_{s'}` at every other `s'`, and they lie in `span (u) + Z` for `n` elements `u` and a
  space `Z` of elements of order `≥ m_s` at every `s`, then `Σ_s m_s d_s ≤ n`.
-/

open WithZero Module

set_option linter.unusedSectionVars false

namespace VerifiedRisch.R2

section Count

variable {K L σ : Type*} [Field K] [Field L] [Algebra K L]

/-- **The residue field of `v_s` has the basis `r_s` over `K`.** -/
structure ResD (v : σ → Valuation L ℤᵐ⁰) (d : σ → ℕ) (r : (s : σ) → Fin (d s) → L) : Prop where
  one : ∀ s (a : K), a ≠ 0 → v s (algebraMap K L a) = 1
  le : ∀ s j, v s (r s j) ≤ 1
  span : ∀ s x, v s x ≤ 1 → ∃ c : Fin (d s) → K, v s (x - ∑ j, c j • r s j) < 1
  indep : ∀ s (c : Fin (d s) → K), v s (∑ j, c j • r s j) < 1 → c = 0

variable {v : σ → Valuation L ℤᵐ⁰} {d : σ → ℕ} {r : (s : σ) → Fin (d s) → L}

lemma val_smul_le_of_one (hone : ∀ s (a : K), a ≠ 0 → v s (algebraMap K L a) = 1) (s : σ) (c : K)
    (x : L) : v s (c • x) ≤ v s x := by
  rw [Algebra.smul_def, map_mul]
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  · rw [hone s c hc, one_mul]

lemma val_smul_eq_of_one (hone : ∀ s (a : K), a ≠ 0 → v s (algebraMap K L a) = 1) (s : σ) {c : K}
    (hc : c ≠ 0) (x : L) : v s (c • x) = v s x := by
  rw [Algebra.smul_def, map_mul, hone s c hc, one_mul]

/-- The coefficients of a residue are unique. -/
lemma ResD.unique (h : ResD (K := K) v d r) (s : σ) {x : L} {c c' : Fin (d s) → K}
    (hc : v s (x - ∑ j, c j • r s j) < 1) (hc' : v s (x - ∑ j, c' j • r s j) < 1) : c = c' := by
  have h0 := h.indep s (c' - c) (by
    have : ∑ j, (c' - c) j • r s j = (x - ∑ j, c j • r s j) - (x - ∑ j, c' j • r s j) := by
      simp only [Pi.sub_apply, sub_smul, Finset.sum_sub_distrib]; ring
    rw [this]
    exact (Valuation.map_sub _ _ _).trans_lt (max_lt hc hc'))
  exact (sub_eq_zero.1 h0).symm

/-- A residue field is not `0`: every degree is positive. -/
lemma ResD.ne_zero (h : ResD (K := K) v d r) (s : σ) : d s ≠ 0 := fun h0 ↦ by
  obtain ⟨c, hc⟩ := h.span s 1 (by rw [map_one])
  have : ∑ j, c j • r s j = 0 := by
    rw [Finset.univ_eq_empty_iff.2 (by rw [h0]; infer_instance), Finset.sum_empty]
  rw [this, sub_zero, map_one] at hc
  exact lt_irrefl _ hc

/-- The elements of `A` with order `≥ i` at `s`. -/
def valSubD (hone : ∀ s (a : K), a ≠ 0 → v s (algebraMap K L a) = 1) (A : Submodule K L) (s : σ)
    (i : ℤ) : Submodule K L where
  carrier := {x | x ∈ A ∧ v s x ≤ exp (-i)}
  add_mem' := fun ⟨ha, hx⟩ ⟨hb, hy⟩ ↦
    ⟨A.add_mem ha hb, (Valuation.map_add _ _ _).trans (max_le hx hy)⟩
  zero_mem' := ⟨A.zero_mem, by simp⟩
  smul_mem' := fun c _ ⟨ha, hx⟩ ↦ ⟨A.smul_mem c ha, (val_smul_le_of_one hone s c _).trans hx⟩

lemma valSubD_le (hone : ∀ s (a : K), a ≠ 0 → v s (algebraMap K L a) = 1) (A : Submodule K L)
    (s : σ) (i : ℤ) : valSubD hone A s i ≤ A := fun _ hx ↦ hx.1

/-- **One step costs at most `d_s` conditions.** -/
theorem finrank_le_valSubD (h : ResD (K := K) v d r) (A : Submodule K L) [FiniteDimensional K A]
    (s : σ) (i : ℤ) (hb : ∀ x ∈ A, v s x ≤ exp (-i)) :
    finrank K A ≤ finrank K (valSubD h.one A s (i + 1)) + d s := by
  classical
  have : FiniteDimensional K (valSubD h.one A s (i + 1)) :=
    Submodule.finiteDimensional_of_le (valSubD_le h.one A s _)
  by_cases hall : ∀ x ∈ A, v s x ≤ exp (-(i + 1))
  · have : valSubD h.one A s (i + 1) = A :=
      le_antisymm (valSubD_le h.one A s _) fun x hx ↦ ⟨hx, hall x hx⟩
    rw [this]; omega
  push Not at hall
  obtain ⟨x0, hx0, hlt⟩ := hall
  have hv0 : v s x0 = exp (-i) := le_antisymm (hb x0 hx0) (not_lt.1 fun h' ↦
    (not_le.2 hlt) ((lt_exp_neg_iff i).1 h'))
  have hx00 : x0 ≠ 0 := fun h0 ↦ by rw [h0, map_zero] at hv0; exact exp_ne_zero hv0.symm
  have hq : ∀ x ∈ A, v s (x * x0⁻¹) ≤ 1 := fun x hx ↦ by
    rw [map_mul, map_inv₀, hv0]
    calc v s x * (exp (-i))⁻¹ ≤ exp (-i) * (exp (-i))⁻¹ := mul_le_mul' (hb x hx) le_rfl
      _ = 1 := mul_inv_cancel₀ exp_ne_zero
  -- the residue coefficients of `x / x₀`
  set c : A → Fin (d s) → K := fun x ↦ (h.span s _ (hq x x.2)).choose with hcdef
  have hc : ∀ x : A, v s ((x : L) * x0⁻¹ - ∑ j, c x j • r s j) < 1 := fun x ↦
    (h.span s _ (hq x x.2)).choose_spec
  have hadd : ∀ x y : A, c (x + y) = c x + c y := fun x y ↦ h.unique s (hc (x + y)) (by
    have : ((x + y : A) : L) * x0⁻¹ - ∑ j, (c x + c y) j • r s j =
        ((x : L) * x0⁻¹ - ∑ j, c x j • r s j) + ((y : L) * x0⁻¹ - ∑ j, c y j • r s j) := by
      simp only [Submodule.coe_add, Pi.add_apply, add_smul, Finset.sum_add_distrib]; ring
    rw [this]
    exact (Valuation.map_add _ _ _).trans_lt (max_lt (hc x) (hc y)))
  have hsmul : ∀ (a : K) (x : A), c (a • x) = a • c x := fun a x ↦ h.unique s (hc (a • x)) (by
    have : ((a • x : A) : L) * x0⁻¹ - ∑ j, (a • c x) j • r s j =
        a • ((x : L) * x0⁻¹ - ∑ j, c x j • r s j) := by
      simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, smul_sub, Finset.smul_sum,
        mul_smul, smul_mul_assoc]
    rw [this]
    exact (val_smul_le_of_one h.one s a _).trans_lt (hc x))
  let φ : A →ₗ[K] Fin (d s) → K := ⟨⟨c, hadd⟩, hsmul⟩
  -- the kernel is the elements of order `≥ i + 1`
  have hker : ∀ x : A, φ x = 0 → v s (x : L) ≤ exp (-(i + 1)) := fun x hx ↦ by
    have h1 := hc x
    rw [show c x = 0 from hx] at h1
    simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, sub_zero, map_mul, map_inv₀,
      hv0] at h1
    have h2 : v s (x : L) < exp (-i) := by
      have := mul_lt_mul_of_pos_right h1 (zero_lt_iff.2 (exp_ne_zero (a := -i)))
      rwa [inv_mul_cancel_right₀ exp_ne_zero, one_mul] at this
    exact (lt_exp_neg_iff i).1 h2
  let ι : LinearMap.ker φ →ₗ[K] valSubD h.one A s (i + 1) :=
    { toFun := fun x ↦ ⟨(x : A), (x : A).2, hker _ x.2⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hι : Function.Injective ι := fun x y hxy ↦ by
    have := congrArg Subtype.val hxy
    exact Subtype.ext (Subtype.ext this)
  have h1 := LinearMap.finrank_range_add_finrank_ker φ
  have h2 : finrank K (LinearMap.range φ) ≤ d s :=
    (Submodule.finrank_le _).trans (by rw [Module.finrank_fin_fun])
  have h3 := LinearMap.finrank_le_finrank_of_injective hι
  omega

/-- **A Riemann inequality without genus, at residue fields of finite degree.** -/
theorem exists_val_le_d [Fintype σ] (h : ResD (K := K) v d r) (m : σ → ℤ) :
    ∀ (N : ℕ) (A : Submodule K L) [FiniteDimensional K A] (b : σ → ℤ),
      (∀ x ∈ A, ∀ s, v s x ≤ exp (-b s)) → ∑ s, d s * (m s - b s).toNat = N → N < finrank K A →
      ∃ x ∈ A, x ≠ 0 ∧ ∀ s, v s x ≤ exp (-m s) := by
  classical
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro A _ b hb hN hdim
  by_cases hz : ∀ s, d s = 0 ∨ (m s - b s).toNat = 0
  · obtain ⟨x, hxA, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (p := A) fun hA ↦ by
      rw [hA, finrank_bot] at hdim; omega
    refine ⟨x, hxA, hx0, fun s ↦ ?_⟩
    rcases hz s with h0 | h0
    · exact absurd h0 (h.ne_zero s)
    · exact (hb x hxA s).trans (by rw [exp_le_exp]; omega)
  push Not at hz
  obtain ⟨s0, hd0, hs0⟩ := hz
  set A' := valSubD h.one A s0 (b s0 + 1)
  have : FiniteDimensional K A' := Submodule.finiteDimensional_of_le (valSubD_le h.one A s0 _)
  have hstep := finrank_le_valSubD h A s0 (b s0) fun x hx ↦ hb x hx s0
  set b' := Function.update b s0 (b s0 + 1)
  have hb' : ∀ x ∈ A', ∀ s, v s x ≤ exp (-b' s) := fun x hx s ↦ by
    by_cases hs : s = s0
    · subst hs; simp only [b', Function.update_self]; exact hx.2
    · simp only [b', Function.update_of_ne hs]; exact hb x hx.1 s
  have e1 : ∀ s, d s * (m s - b s).toNat = d s * (m s - b' s).toNat + if s = s0 then d s0 else 0 :=
    fun s ↦ by
      by_cases hs : s = s0
      · subst hs
        simp only [b', Function.update_self, ite_true]
        have : (m s - b s).toNat = (m s - (b s + 1)).toNat + 1 := by omega
        rw [this, mul_add, mul_one]
      · simp [b', hs]
  have hN' : ∑ s, d s * (m s - b' s).toNat = N - d s0 := by
    rw [Finset.sum_congr rfl fun s _ ↦ e1 s, Finset.sum_add_distrib,
      Finset.sum_ite_eq' Finset.univ s0] at hN
    simp only [Finset.mem_univ, ite_true] at hN
    omega
  have hNd : d s0 ≤ N := by
    rw [← hN]
    exact (Nat.le_mul_of_pos_right _ (by omega)).trans
      (Finset.single_le_sum (f := fun s ↦ d s * (m s - b s).toNat) (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_univ s0))
  have hlt : N - d s0 < finrank K A' := by
    have h5 : finrank K A ≤ finrank K A' + d s0 := hstep
    omega
  obtain ⟨x, hx, hx0, hxm⟩ := ih (N - d s0) (by omega) A' b' hb' hN' hlt
  exact ⟨x, hx.1, hx0, hxm⟩

/-- **The sum of the orders, weighted by the residue degrees, is at most the number of
generators.** See the head of the file. -/
theorem sum_le_of_span_d [Fintype σ] [DecidableEq σ]
    (hone : ∀ s (a : K), a ≠ 0 → v s (algebraMap K L a) = 1) {n : ℕ} (u : Fin n → L)
    (Z : Submodule K L) (m : σ → ℕ) (hZ : ∀ x ∈ Z, ∀ s, v s x ≤ exp (-(m s : ℤ)))
    (y : (s : σ) → Fin (m s) → Fin (d s) → L)
    (hy : ∀ s i j, y s i j ∈ Submodule.span K (Set.range u) ⊔ Z)
    (hle : ∀ s i j, v s (y s i j) ≤ exp (-((i : ℕ) : ℤ)))
    (hex : ∀ s i (c : Fin (d s) → K), c ≠ 0 → v s (∑ j, c j • y s i j) = exp (-((i : ℕ) : ℤ)))
    (hoth : ∀ s i j s', s' ≠ s → v s' (y s i j) ≤ exp (-(m s' : ℤ))) :
    ∑ s, m s * d s ≤ n := by
  classical
  set π := Z.mkQ
  set Y : (Σ s, Fin (m s) × Fin (d s)) → L ⧸ Z := fun p ↦ π (y p.1 p.2.1 p.2.2)
  have hind : LinearIndependent K Y := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    by_contra hne; push Not at hne
    obtain ⟨p, hp⟩ := hne
    set s := p.1
    -- the smallest `i` with a nonzero coefficient at `s`
    set S := (Finset.univ.filter fun q : Fin (m s) × Fin (d s) ↦ g ⟨s, q⟩ ≠ 0) with hSdef
    have hS : S.Nonempty := ⟨p.2, by simp [S, hp, s]⟩
    obtain ⟨q0, hq0S, hq0⟩ := S.exists_min_image (fun q ↦ (q.1 : ℕ)) hS
    set i0 := q0.1
    have hmin : ∀ i : Fin (m s), (i : ℕ) < i0 → ∀ j, g ⟨s, (i, j)⟩ = 0 := fun i hi j ↦
      by_contra fun h0 ↦ by
        have : (q0.1 : ℕ) ≤ i := hq0 (i, j) (by simp [S, h0])
        omega
    have hz : ∑ q, g q • y q.1 q.2.1 q.2.2 ∈ Z := by
      rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, map_sum]
      simpa [Y, π, map_smul] using hg
    have hZs := hZ _ hz s
    -- split the sum
    have hsplit : ∑ q, g q • y q.1 q.2.1 q.2.2 =
        ∑ j, g ⟨s, (i0, j)⟩ • y s i0 j +
        ((∑ i ∈ Finset.univ.erase i0, ∑ j, g ⟨s, (i, j)⟩ • y s i j) +
          ∑ s' ∈ Finset.univ.erase s, ∑ q : Fin (m s') × Fin (d s'), g ⟨s', q⟩ • y s' q.1 q.2) := by
      rw [Fintype.sum_sigma, ← Finset.add_sum_erase _ _ (Finset.mem_univ s), Fintype.sum_prod_type,
        ← Finset.add_sum_erase _ _ (Finset.mem_univ i0), add_assoc]
    have hrest : v s ((∑ i ∈ Finset.univ.erase i0, ∑ j, g ⟨s, (i, j)⟩ • y s i j) +
        ∑ s' ∈ Finset.univ.erase s, ∑ q : Fin (m s') × Fin (d s'), g ⟨s', q⟩ • y s' q.1 q.2) ≤
        exp (-((i0 : ℕ) + 1 : ℤ)) := by
      refine (Valuation.map_add _ _ _).trans (max_le ?_ ?_)
      · refine Valuation.map_sum_le _ fun i hi ↦ Valuation.map_sum_le _ fun j _ ↦ ?_
        rcases lt_or_gt_of_ne (fun h : (i : ℕ) = i0 ↦ (Finset.mem_erase.1 hi).1 (Fin.ext h)) with
          hlt | hgt
        · rw [hmin i hlt j, zero_smul, map_zero]; exact zero_le
        · exact (val_smul_le_of_one hone s _ _).trans ((hle s i j).trans (by
            rw [exp_le_exp]; omega))
      · refine Valuation.map_sum_le _ fun s' hs' ↦ Valuation.map_sum_le _ fun q _ ↦ ?_
        refine (val_smul_le_of_one hone s _ _).trans ((hoth s' q.1 q.2 s
          (Finset.mem_erase.1 hs').1.symm).trans ?_)
        rw [exp_le_exp]; have := i0.2; omega
    have hc0 : (fun j ↦ g ⟨s, (i0, j)⟩) ≠ 0 := fun h0 ↦ by
      have := congrFun h0 q0.2
      simp only [Pi.zero_apply] at this
      exact (Finset.mem_filter.1 hq0S).2 this
    have hblk := hex s i0 _ hc0
    have hv := Valuation.map_add_eq_of_lt_left (v s) (hrest.trans_lt (by
      rw [hblk, exp_lt_exp]; omega))
    rw [← hsplit, hblk] at hv
    rw [hv, exp_le_exp] at hZs
    have := i0.2; omega
  -- count
  set W := Submodule.span K (Set.range (π ∘ u))
  have hmem : ∀ p, Y p ∈ W := fun p ↦ by
    have h1 : π (y p.1 p.2.1 p.2.2) ∈ (Submodule.span K (Set.range u) ⊔ Z).map π :=
      Submodule.mem_map_of_mem (hy _ _ _)
    rwa [Submodule.map_sup, Submodule.map_span, Submodule.mkQ_map_self, sup_bot_eq,
      ← Set.range_comp] at h1
  have : FiniteDimensional K W := FiniteDimensional.span_of_finite K (Set.finite_range _)
  set Y' : (Σ s, Fin (m s) × Fin (d s)) → W := fun p ↦ ⟨Y p, hmem p⟩
  have hind' : LinearIndependent K Y' := LinearIndependent.of_comp W.subtype hind
  have h1 := hind'.fintype_card_le_finrank
  have h2 : finrank K W ≤ n := (finrank_range_le_card (R := K) (b := π ∘ u)).trans (by simp)
  simp only [Fintype.card_sigma, Fintype.card_prod, Fintype.card_fin] at h1
  omega

end Count

end VerifiedRisch.R2
