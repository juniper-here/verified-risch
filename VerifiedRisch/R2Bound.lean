import VerifiedRisch.R2Final
import VerifiedRisch.R2RedDiscr

/-!
# Round 2 halts within an explicit fuel (milestone 2, step 4)

Each order `Ō` met by Round 2 has a discriminant `disc Ō` over `K[t]`. When `Ō ⊊ Ō'`, the
change of basis `P` has `disc Ō = (det P)² disc Ō'` with `det P` not a unit, so the degree
of the discriminant drops (`mu_lt`). Round 2 starts at `deg D`, so `deg D + 1` steps are
enough (`loop_bound`), and `intBasisR`, which runs with the length of `D` as fuel, always returns
the integral closure (`intBasisR_spec`). So does `intBasisT` (`intBasisT_spec`), which runs it for `θ / h`.
-/

open Polynomial

set_option linter.unusedSectionVars false

namespace VerifiedRisch.R2

open GPoly Ech Round2

variable {α K : Type*} [Field K] [Differential K] [CharZero K] {O : COps α} {M : CField α K O}
variable {L : Type*} [CommRing L] [IsReduced L] [Algebra K[X] L] [NzUnit K L] {θ : L} {k : ℕ}
variable (F : Type*) [Field F] [Algebra K[X] F] [IsFractionRing K[X] F] [Algebra F L]
  [IsScalarTower K[X] F L]
variable {fs : Row α} (S : Setup M θ k fs)
  (hsp : ⊤ ≤ Submodule.span F (Set.range fun i : Fin (k + 1) ↦ θ ^ (i : ℕ)))

/-- The degree of the discriminant of an order. -/
noncomputable def mu {o : Ord α} {Ob : Subalgebra K[X] L} (I : Inv M θ k o Ob) : ℕ :=
  (Algebra.discr K[X] (obasis S I.good Ob I.span)).natDegree

/-- An order of Round 2 has its basis as an `F`-basis of `L`. -/
noncomputable def fbasisOf {o : Ord α} {Ob : Subalgebra K[X] L} (I : Inv M θ k o Ob) :
    Module.Basis (Fin (k + 1)) F L := by
  refine Module.Basis.mk (v := fun i ↦ (obasis S I.good Ob I.span i : L))
    ((LinearIndependent.iff_fractionRing K[X] F).1 ?_) (hsp.trans (Submodule.span_le.2 ?_))
  · exact (obasis S I.good Ob I.span).linearIndependent.map' Ob.val.toLinearMap
      (LinearMap.ker_eq_bot.2 Subtype.val_injective)
  · rintro _ ⟨i, rfl⟩
    have hi : θ ^ (i : ℕ) ∈ Ob := Ob.pow_mem I.hθ _
    have := congrArg Subtype.val ((obasis S I.good Ob I.span).sum_repr ⟨_, hi⟩)
    simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul] at this
    show θ ^ (i : ℕ) ∈ _
    rw [← this]
    refine Submodule.sum_mem _ fun j _ ↦ ?_
    rw [← algebraMap_smul F]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

lemma fbasisOf_apply {o : Ord α} {Ob : Subalgebra K[X] L} (I : Inv M θ k o Ob) (i : Fin (k + 1)) :
    fbasisOf F S hsp I i = (obasis S I.good Ob I.span i : L) := by
  simp [fbasisOf]

variable [Algebra.IsSeparable F L]

include hsp in
lemma discr_ne_zero {o : Ord α} {Ob : Subalgebra K[X] L} (I : Inv M θ k o Ob) :
    Algebra.discr K[X] (obasis S I.good Ob I.span) ≠ 0 := by
  have := Module.Finite.of_basis (fbasis F S hsp)
  have := IsArtinianRing.of_finite F L
  have : CharZero F := charZero_of_injective_algebraMap (IsFractionRing.injective K[X] F)
  intro h0
  apply discr_ne_zero_red (fbasisOf F S hsp I)
  rw [discr_coe _ _ (fbasisOf_apply F S hsp I), h0, map_zero]

include hsp in
/-- **The discriminant's degree drops** along a strict inclusion of orders. -/
theorem mu_lt {o o' : Ord α} {Ob Ob' : Subalgebra K[X] L} (I : Inv M θ k o Ob)
    (I' : Inv M θ k o' Ob') (hlt : Ob < Ob') : mu S I' < mu S I := by
  set b := obasis S I.good Ob I.span
  set b' := obasis S I'.good Ob' I'.span
  let P : Matrix (Fin (k + 1)) (Fin (k + 1)) K[X] := fun i j ↦ b'.repr ⟨b i, hlt.le (b i).2⟩ j
  have hb : ∀ i, (b i : L) = ∑ j, P i j • (b' j : L) := fun i ↦ by
    have := congrArg Subtype.val (b'.sum_repr ⟨b i, hlt.le (b i).2⟩)
    simpa only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul] using this.symm
  -- `disc Ō = (det P)² disc Ō'`
  have hd : Algebra.discr K[X] b = P.det ^ 2 * Algebra.discr K[X] b' := by
    apply IsFractionRing.injective K[X] F
    rw [map_mul, map_pow, ← discr_coe b (fbasisOf F S hsp I) (fbasisOf_apply F S hsp I),
      ← discr_coe b' (fbasisOf F S hsp I') (fbasisOf_apply F S hsp I'), RingHom.map_det,
      ← Algebra.discr_of_matrix_mulVec]
    congr 1
    funext i
    simp only [fbasisOf_apply, Matrix.mulVec, dotProduct, RingHom.mapMatrix_apply,
      Matrix.map_apply]
    change (b i : L) = _
    rw [hb i]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Algebra.smul_def, ← IsScalarTower.algebraMap_apply]
  -- `det P` is not a unit, or `Ō' ≤ Ō`
  have hP : ¬ IsUnit P.det := by
    intro hu
    apply hlt.not_ge
    intro x hx
    have hx' := congrArg Subtype.val (b'.sum_repr ⟨x, hx⟩)
    simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul] at hx'
    rw [← hx']
    refine Subalgebra.sum_mem _ fun j _ ↦ Subalgebra.smul_mem _ ?_ _
    have : (b' j : L) = ∑ i, P⁻¹ j i • (b i : L) := by
      simp only [hb, Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      simp only [← Finset.sum_smul, ← Matrix.mul_apply, Matrix.nonsing_inv_mul P hu,
        Matrix.one_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ,
        ite_true]
    rw [this]
    exact Subalgebra.sum_mem _ fun i _ ↦ Subalgebra.smul_mem _ (b i).2 _
  have h0 : Algebra.discr K[X] b ≠ 0 := discr_ne_zero F S hsp I
  have h0' : Algebra.discr K[X] b' ≠ 0 := discr_ne_zero F S hsp I'
  have hdet : P.det ≠ 0 := fun h ↦ h0 (by rw [hd, h, zero_pow two_ne_zero, zero_mul])
  have hdeg : 0 < P.det.natDegree := by
    rw [Nat.pos_iff_ne_zero]
    intro h
    exact hP (isUnit_iff_degree_eq_zero.2 (by rw [degree_eq_natDegree hdet, h]; rfl))
  show (Algebra.discr K[X] b').natDegree < (Algebra.discr K[X] b).natDegree
  rw [hd, natDegree_mul (pow_ne_zero _ hdet) h0', natDegree_pow]
  omega

section Loop

variable (p : K[X]) [IsReduced (K[X] ⧸ Ideal.span {p})] [Algebra ℚ (K[X] ⧸ Ideal.span {p})]
  (hp : p ≠ 0) (pc : GPoly α) (hpc : toPoly M pc = p)
include S hsp hp hpc

/-- **Fuel above the discriminant's degree is enough.** -/
theorem loop_bound (fuel : ℕ) {o : Ord α} {Ob : Subalgebra K[X] L} (I : Inv M θ k o Ob)
    (hf : mu S I < fuel) : ∃ o', loop O (k + 1) fs pc fuel o = some o' := by
  induction fuel generalizing o Ob with
  | zero => omega
  | succ fuel ih =>
    rw [loop]
    cases hs : step O (k + 1) fs pc o with
    | none => exact ⟨o, rfl⟩
    | some o₁ =>
      obtain ⟨I₁, hlt⟩ := inv_step S p hp pc hpc I hs
      have := mu_lt F S hsp I I₁ hlt
      exact ih I₁ (by omega)

end Loop

include S hsp in
/-- **Round 2, total**: `intBasisR` always returns, and what it returns is a good order whose
span is exactly the integral closure of `K[t]` in `L`. -/
theorem intBasisR_spec : ∃ o, intBasisR O (k + 1) fs = some o ∧
    Good M k o ∧ ∀ x, x ∈ ordOf M θ k o ↔ IsIntegral K[X] x := by
  have hD := disc_ne_zero F S hsp
  obtain ⟨hp0, hsq, -⟩ := sqf_spec M _ hD
  have := isReduced_quot hsq
  have hlen : mu S (inv_ord0 S) < (disc O (k + 1) fs).length := by
    have h1 : mu S (inv_ord0 S) = (toPoly M (disc O (k + 1) fs)).natDegree := by
      rw [disc_eq S]; rfl
    rw [h1, ← Nat.cast_lt (α := WithBot ℕ), ← degree_eq_natDegree hD]
    exact degree_toPoly_lt M _
  obtain ⟨o, ho⟩ := loop_bound F S hsp _ hp0 (discRad O (k + 1) fs) rfl _ (inv_ord0 S) hlen
  exact ⟨o, ho, intBasis_spec F S hsp ho⟩

section Shrink

omit [CharZero K] [IsReduced L]

variable {h : GPoly α} {θ₁ : L} (h0 : toPoly M h ≠ 0) (hθ : θ = algebraMap K[X] L (toPoly M h) * θ₁)
include h0 hθ

/-- `Σ f_j h ^ (k - j) θ ^ j = h ^ k Σ f_j θ₁ ^ j`. -/
lemma evF_shrink (f : ℕ → K[X]) :
    ∑ j ∈ Finset.range (k + 1), algebraMap K[X] L (f j * toPoly M h ^ (k - j)) * θ ^ j = algebraMap K[X] L (toPoly M h) ^ k * evF θ₁ k f := by
  rw [evF, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [hθ, mul_pow, map_mul, map_pow, ← Nat.sub_add_cancel (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)), pow_add, Nat.add_sub_cancel]
  ring

/-- The data of the curve of `θ₁`. -/
lemma Setup.shrink {fs fs₁ : Row α} (S : Setup M θ k fs) (hs : rsem M fs₁ ∈ supp (k + 1))
    (hf : ∀ j < k + 1, rsem M fs j = rsem M fs₁ j * toPoly M h ^ (k + 1 - j)) : Setup M θ₁ k fs₁ := by
  have hu : IsUnit (algebraMap K[X] L (toPoly M h)) := NzUnit.isUnit_algebraMap h0
  refine ⟨hs, (hu.pow (k + 1)).mul_left_cancel ?_, ?_⟩
  · have h1 := S.hθ
    rw [hθ, mul_pow] at h1
    rw [h1, mul_neg, neg_inj, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj := Finset.mem_range.1 hj
    rw [hf j hj, mul_pow, map_mul, map_pow]
    have : algebraMap K[X] L (toPoly M h) ^ (k + 1) = algebraMap K[X] L (toPoly M h) ^ (k + 1 - j) * algebraMap K[X] L (toPoly M h) ^ j := by
      rw [← pow_add]; congr 1; omega
    rw [this]; ring
  · rw [Fintype.linearIndependent_iff]
    intro c hc
    have h2 := S.evF_eq_zero (f := fun j ↦ if hj : j < k + 1 then c ⟨j, hj⟩ * toPoly M h ^ (k - j) else 0) (fun j hj ↦ dite_eq_right (by omega)) (by
      have h3 := evF_shrink (k := k) h0 hθ fun j ↦ if hj : j < k + 1 then c ⟨j, hj⟩ else 0
      have h4 : evF θ₁ k (fun j ↦ if hj : j < k + 1 then c ⟨j, hj⟩ else 0) = 0 := by
        rw [evF, Finset.sum_range, ← hc]
        exact Finset.sum_congr rfl fun j _ ↦ by simp only [j.2, ↓reduceDIte, Fin.eta, Algebra.smul_def]
      rw [h4, mul_zero] at h3
      rw [evF, ← h3]
      exact Finset.sum_congr rfl fun j hj ↦ by simp only [Finset.mem_range.1 hj, ↓reduceDIte])
    intro i
    have h5 := congrFun h2 i
    simp only [i.2, ↓reduceDIte, Pi.zero_apply, Fin.eta] at h5
    exact (mul_eq_zero.1 h5).resolve_right (pow_ne_zero _ h0)

lemma rsem_widen (o : Ord α) (i j : ℕ) : rsem M ((widen O (k + 1) h o).2.getD i []) j =
    if j < k + 1 then rsem M (o.2.getD i []) j * toPoly M h ^ (k - j) else 0 := by
  rw [widen, List.getD_eq_getElem?_getD, List.getElem?_map, List.getD_eq_getElem?_getD]
  cases o.2[i]? with
  | none => simp
  | some r => simp only [Option.map_some, Option.getD_some, rsem_mkRow, toPoly_mul, toPoly_prodC_replicate, Nat.add_sub_cancel]; rfl

lemma wv_widen (o : Ord α) (hd : toPoly M o.1 ≠ 0) (i : ℕ) : wv M θ k (widen O (k + 1) h o) i = wv M θ₁ k o i := by
  have hu : IsUnit (algebraMap K[X] L (toPoly M h)) := NzUnit.isUnit_algebraMap h0
  have hd' : IsUnit (algebraMap K[X] L (toPoly M o.1)) := NzUnit.isUnit_algebraMap hd
  have h1 : ev M θ (k + 1) ((widen O (k + 1) h o).2.getD i []) = algebraMap K[X] L (toPoly M h) ^ k * ev M θ₁ (k + 1) (o.2.getD i []) := by
    change evF θ k _ = _ * evF θ₁ k _
    rw [← evF_shrink h0 hθ, evF]
    exact Finset.sum_congr rfl fun j hj ↦ by rw [rsem_widen h0 hθ, ite_eq_left (Finset.mem_range.1 hj)]
  rw [wv, wv, h1]
  change Ring.inverse (algebraMap K[X] L (toPoly M (GPoly.mul O o.1 (prodC O (List.replicate k h))))) * _ = _
  rw [toPoly_mul, toPoly_prodC_replicate, map_mul, map_pow, Ring.mul_inverse_rev' (Commute.all _ _), mul_comm (Ring.inverse _), mul_assoc, ← mul_assoc (Ring.inverse _) (_ ^ k),
    Ring.inverse_mul_cancel _ (hu.pow k), one_mul]

lemma good_widen {o : Ord α} (G : Good M k o) : Good M k (widen O (k + 1) h o) where
  d0 := by
    change toPoly M (GPoly.mul O o.1 (prodC O (List.replicate k h))) ≠ 0
    rw [toPoly_mul, toPoly_prodC_replicate]; exact mul_ne_zero G.d0 (pow_ne_zero _ h0)
  supp r hr j hj := by
    obtain ⟨r, -, rfl⟩ := List.mem_map.1 hr
    rw [rsem_mkRow, ite_eq_right (by omega)]
  tri := by
    have key : ∀ (L' : List (Row α)) (j : ℕ), j + L'.length ≤ k + 1 → IsTri M (k + 1) j L' →
        IsTri M (k + 1) j (L'.map fun r ↦ mkRow (k + 1) fun j ↦ GPoly.mul O (ent j r) (prodC O (List.replicate (k + 1 - 1 - j) h))) := by
      intro L'
      induction L' with
      | nil => intro j _ h; exact h
      | cons r L' ih =>
        intro j hj ⟨h1, h2, h3⟩
        simp only [List.length_cons] at hj
        refine ⟨fun i hi ↦ ?_, ?_, ih (j + 1) (by omega) h3⟩
        · rw [rsem_mkRow, toPoly_mul, show toPoly M (ent i r) = 0 from h1 i hi]; simp
        · rw [rsem_mkRow, ite_eq_left (by omega), toPoly_mul, toPoly_prodC_replicate]; exact mul_ne_zero h2 (pow_ne_zero _ h0)
    exact key o.2 0 (by rw [G.length]; omega) G.tri

end Shrink

include S hsp in
/-- **The integral basis**: `intBasisT` always returns, and what it returns is a good order whose span is exactly the integral closure of `K[t]` in `L`. -/
theorem intBasisT_spec : ∃ o, intBasisT O (k + 1) fs = some o ∧ Good M k o ∧ ∀ x, x ∈ ordOf M θ k o ↔ IsIntegral K[X] x := by
  rw [intBasisT]
  split_ifs with hc
  · exact intBasisR_spec F S hsp
  rw [Bool.or_eq_true, not_or, decide_eq_true_eq, Bool.not_eq_true', Bool.not_eq_false] at hc
  obtain ⟨hh, hq⟩ := hc
  set h := rootContent O (k + 1) fs
  have h0 : toPoly M h ≠ 0 := fun h1 ↦ hh (by rw [(GPoly.trim_eq_nil_iff M h).2 h1]; simp)
  have hu : IsUnit (algebraMap K[X] L (toPoly M h)) := NzUnit.isUnit_algebraMap h0
  set θ₁ := Ring.inverse (algebraMap K[X] L (toPoly M h)) * θ with hθ₁
  have hθ : θ = algebraMap K[X] L (toPoly M h) * θ₁ := by rw [hθ₁, ← mul_assoc, Ring.mul_inverse_cancel _ hu, one_mul]
  rw [List.map_map]
  set fs₁ := (List.range (k + 1)).map (Prod.fst ∘ fun j ↦ divMod O (ent j fs) (prodC O (List.replicate (k + 1 - j) h)))
  have hfs : ∀ j, rsem M fs₁ j = if j < k + 1 then toPoly M (divMod O (ent j fs) (prodC O (List.replicate (k + 1 - j) h))).1 else 0 := rsem_mkRow M (k + 1) _
  have S₁ : Setup M θ₁ k fs₁ := S.shrink h0 hθ (fun j hj ↦ by rw [hfs, ite_eq_right (by omega)]) fun j hj ↦ by
    have h1 := List.all_eq_true.1 hq _ (List.mem_map_of_mem (List.mem_range.2 hj))
    have h2 := divMod_spec M (ent j fs) (prodC O (List.replicate (k + 1 - j) h))
    rw [(isZero_iff M _).1 h1, add_zero, toPoly_prodC_replicate] at h2
    rw [hfs, ite_eq_left hj]; exact h2
  obtain ⟨o, ho, G, hm⟩ := intBasisR_spec F S₁ (hsp.trans (Submodule.span_le.2 (by
    rintro _ ⟨i, rfl⟩
    dsimp only
    rw [hθ, mul_pow, ← map_pow, ← Algebra.smul_def, ← algebraMap_smul F]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))))
  refine ⟨_, by rw [ho]; rfl, good_widen h0 hθ G, fun x ↦ ?_⟩
  rw [← hm, ordOf, ordOf]
  simp only [wv_widen h0 hθ o G.d0]

end VerifiedRisch.R2
