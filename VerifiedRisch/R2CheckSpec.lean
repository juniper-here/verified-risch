import VerifiedRisch.R2ElDeriv
import VerifiedRisch.R2Moeb

/-!
# A passing check is a correct answer (milestone 2)

`curveCheckS_sound`: in a differential field `L ⊇ K[t]` (`t′ = 1`) holding a root `θ` of
`F = θ^(k+1) + Σ fⱼ θʲ`, if `curveCheckS` accepts `f` and `(g, [(c₁, u₁), …])`, then
`f = g′ + Σ cᵢ uᵢ′/uᵢ` there. The pieces: `invOk_spec` (the checked inverse is the inverse),
`thetaD_spec` (`thetaD` denotes `θ′`, from differentiating `F(θ) = 0`), and the fold over the log
terms. So every answer the curve integrator returns with a passing check is an antiderivative,
whatever happens inside the integrator.
-/

open Polynomial

set_option linter.unusedSectionVars false

namespace VerifiedRisch.R2

open GPoly Ech Differential

variable {α K : Type*} [Field K] [Differential K] {O : COps α} (M : CField α K O)
variable {L : Type*} [CommRing L] [Algebra K[X] L] [FaithfulSMul K[X] L] [NzUnit K L]
  [Differential L] (θ : L)
  (k : ℕ)

lemma mkRow_supp (f : ℕ → GPoly α) : rsem M (mkRow (k + 1) f) ∈ supp (k + 1) := fun j hj ↦ by
  simp only [rsem, ent]; rw [List.getD_eq_default _ _ (by simp [mkRow]; omega)]; simp

lemma okEl_spec (a : El α) (h : okEl O (k + 1) a = true) : ElOk M k a := by
  simp only [okEl, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h
  refine ⟨fun h0 ↦ ?_, fun j hj ↦ ?_⟩
  · rw [← GPoly.isZero_iff M] at h0; simp [h0] at h
  · simp only [rsem, ent]; rw [List.getD_eq_default _ _ (by omega)]; simp

lemma rsem_fYRow (fs : Row α) (hfs : rsem M fs ∈ supp (k + 1)) (j : ℕ) (hj : j < k + 1) :
    rsem M (fYRow O (k + 1) fs) j =
      rsem M (rowY O k fs) j + if j = k then ((k + 1 : ℕ) : K[X]) else 0 := by
  rw [rsem_rowY]
  simp only [hj, ↓reduceIte]
  simp only [rsem, fYRow, ent_mkRow _ _ hj, toPoly_add]
  rcases Nat.lt_or_ge (j + 1) (k + 1) with h1 | h1
  · simp only [h1, ↓reduceIte, show j + 1 ≠ k + 1 by omega, show j ≠ k by omega, toPoly_smul,
      M.sem_natCast]
    simp
  · have hjk : j = k := by omega
    subst hjk
    simp only [lt_irrefl, ↓reduceIte, toPoly_nil, zero_add]
    have := hfs (j + 1) le_rfl
    simp only [rsem] at this
    rw [this]; simp [M.sem_natCast]

variable (fs : Row α) (hfs : rsem M fs ∈ supp (k + 1))
  (hθ : θ ^ (k + 1) = -∑ j ∈ Finset.range (k + 1), algebraMap K[X] L (rsem M fs j) * θ ^ j)
include hfs hθ

/-- **The checked inverse is the inverse.** -/
theorem invOk_spec (a : El α) (ha : ElOk M k a) (h : invOk O (k + 1) fs a = true) :
    ElOk M k (elInv O (k + 1) fs a) ∧ esem M θ k a * esem M θ k (elInv O (k + 1) fs a) = 1 := by
  simp only [invOk, Bool.and_eq_true, Bool.not_eq_true'] at h
  have hv : ElOk M k (elInv O (k + 1) fs a) := by
    refine ⟨fun h0 ↦ ?_, ?_⟩
    · rw [← GPoly.isZero_iff M] at h0; simp [h0] at h
    · show rsem M (rSmul O a.1 _) ∈ _
      rw [rsem_rSmul]; exact Submodule.smul_mem _ _ (mkRow_supp M k _)
  obtain ⟨m1, m2⟩ := elMul_spec M θ k fs hfs hθ _ _ ha hv
  obtain ⟨p1, p2⟩ := elPoly_spec M θ k (O := O) [O.one]
  obtain ⟨g1, g2⟩ := elNeg_spec M θ k _ p1
  obtain ⟨-, s2⟩ := elAdd_spec M θ k _ _ m1 g1
  have := elIsZero_spec M θ k _ h.2
  rw [s2, m2, g2, p2] at this
  refine ⟨hv, ?_⟩
  simpa [M.sem_one, sub_eq_zero, ← sub_eq_add_neg] using this

variable (hD : ∀ p : K[X], (algebraMap K[X] L p)′ =
    algebraMap K[X] L (Differential.implicitDeriv (toPoly M [O.one]) p))
include hD

/-- **`thetaD` denotes `θ′`**, once `F_Y(θ)` passes the inverse check. -/
theorem thetaD_spec (h : invOk O (k + 1) fs ([O.one], fYRow O (k + 1) fs) = true) :
    ElOk M k (thetaD O (k + 1) fs [O.one]) ∧ esem M θ k (thetaD O (k + 1) fs [O.one]) = θ′ := by
  obtain ⟨y1, y2⟩ := one_ok M θ k (O := O) (fYRow O (k + 1) fs) (mkRow_supp M k _)
  obtain ⟨i1, i2⟩ := invOk_spec M θ k fs hfs hθ _ y1 h
  have hneg : rsem M (rNeg O (fDRow O (k + 1) fs [O.one])) ∈ supp (k + 1) := by
    rw [rsem_rNeg]; exact neg_mem (mkRow_supp M k _)
  obtain ⟨d1, d2⟩ := one_ok M θ k (O := O) _ hneg
  obtain ⟨t1, t2⟩ := elMul_spec M θ k fs hfs hθ _ _ d1 i1
  refine ⟨t1, ?_⟩
  -- `F_Y(θ) θ′ + F^D(θ) = 0`, by differentiating `F(θ) = 0`
  have hFD : ev M θ (k + 1) (fDRow O (k + 1) fs [O.one]) =
      ev M θ (k + 1) (fs.map (GPoly.derivT O [O.one])) := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [rsem_map_derivT]
    simp only [rsem, fDRow, ent_mkRow _ _ (Finset.mem_range.mp hj), toPoly_derivT]
  have hFY : ev M θ (k + 1) (fYRow O (k + 1) fs) =
      ev M θ (k + 1) (rowY O k fs) + ((k + 1 : ℕ) : L) * θ ^ k := by
    simp only [ev]
    rw [Finset.sum_congr rfl fun j hj ↦ by rw [rsem_fYRow M k (O := O) fs hfs j
      (Finset.mem_range.mp hj)], ]
    simp only [map_add, add_mul, Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_eq_single k (fun j _ hj ↦ by simp [hj]) (by simp)]
    simp
  have hev : ev M θ (k + 1) fs = ∑ j ∈ Finset.range (k + 1),
      algebraMap K[X] L (rsem M fs j) * θ ^ j := rfl
  have hdiff := congrArg (fun x ↦ x′) hθ
  simp only [Derivation.leibniz_pow, map_neg, ← hev, ev_deriv M θ k [O.one] hD fs hfs,
    nsmul_eq_mul, smul_eq_mul, Nat.add_sub_cancel] at hdiff
  have key : ev M θ (k + 1) (fDRow O (k + 1) fs [O.one]) +
      ev M θ (k + 1) (fYRow O (k + 1) fs) * θ′ = 0 := by
    rw [hFD, hFY]; push_cast at hdiff ⊢; linear_combination hdiff
  show esem M θ k (elMul O (k + 1) fs ([O.one], rNeg O (fDRow O (k + 1) fs [O.one]))
    (elInv O (k + 1) fs ([O.one], fYRow O (k + 1) fs))) = θ′
  rw [t2, d2, ev_rNeg]
  rw [y2] at i2
  linear_combination -esem M θ k (elInv O (k + 1) fs ([O.one], fYRow O (k + 1) fs)) * key +
    θ′ * i2

/-- **The sum of the log terms**, as `curveCheck` folds it. -/
theorem fold_spec_red (thp : El α) (ht : ElOk M k thp) (hθ' : esem M θ k thp = θ′)
    (l : List (α × El α))
    (hl : ∀ t ∈ l, okEl O (k + 1) t.2 = true ∧ invOk O (k + 1) fs t.2 = true)
    (acc : El α) (hacc : ElOk M k acc) :
    ElOk M k (l.foldl (fun acc (c, u) ↦ elAdd O acc (elMul O (k + 1) fs (elPoly O (k + 1) [c])
        (elMul O (k + 1) fs (elDeriv O (k + 1) fs [O.one] thp u) (elInv O (k + 1) fs u)))) acc) ∧
      esem M θ k (l.foldl (fun acc (c, u) ↦ elAdd O acc (elMul O (k + 1) fs
        (elPoly O (k + 1) [c]) (elMul O (k + 1) fs (elDeriv O (k + 1) fs [O.one] thp u)
          (elInv O (k + 1) fs u)))) acc) = esem M θ k acc +
        (l.map fun t ↦ algebraMap K[X] L (C (M.sem t.1)) * (esem M θ k t.2)′ *
          Ring.inverse (esem M θ k t.2)).sum := by
  induction l generalizing acc with
  | nil => exact ⟨hacc, by simp⟩
  | cons t l ih =>
    obtain ⟨c, u⟩ := t
    obtain ⟨ho, hi⟩ := hl (c, u) List.mem_cons_self
    have hu := okEl_spec M k u ho
    obtain ⟨v1, v2⟩ := invOk_spec M θ k fs hfs hθ u hu hi
    obtain ⟨e1, e2⟩ := elDeriv_spec M θ k [O.one] hD fs hfs hθ thp u ht hθ' hu
    obtain ⟨q1, q2⟩ := elMul_spec M θ k fs hfs hθ _ _ e1 v1
    obtain ⟨p1, p2⟩ := elPoly_spec M θ k (O := O) [c]
    obtain ⟨r1, r2⟩ := elMul_spec M θ k fs hfs hθ _ _ p1 q1
    obtain ⟨s1, s2⟩ := elAdd_spec M θ k _ _ hacc r1
    obtain ⟨i1, i2⟩ := ih (fun t ht ↦ hl t (List.mem_cons_of_mem _ ht)) _ s1
    simp only [List.foldl_cons]
    refine ⟨i1, ?_⟩
    rw [i2, s2, r2, q2, p2, e2, List.map_cons, List.sum_cons]
    have hu0 : IsUnit (esem M θ k u) := IsUnit.of_mul_eq_one _ v2
    have hv : esem M θ k (elInv O (k + 1) fs u) = Ring.inverse (esem M θ k u) := by
      simpa using ((Ring.inverse_mul_eq_iff_eq_mul _ 1 _ hu0).2 v2.symm).symm
    rw [hv]
    simp only [toPoly_cons, toPoly_nil, mul_zero, add_zero]
    ring

/-- **A passing check is a correct answer**: `f = g′ + Σ cᵢ uᵢ′/uᵢ`. -/
theorem curveCheckS_sound_red (f : El α) (r : El α × List (α × El α))
    (h : curveCheckS O (k + 1) fs f r = true) :
    esem M θ k f = (esem M θ k r.1)′ +
      (r.2.map fun t ↦ algebraMap K[X] L (C (M.sem t.1)) * (esem M θ k t.2)′ *
        Ring.inverse (esem M θ k t.2)).sum := by
  simp only [curveCheckS, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨hf, hg⟩, hY⟩, hl⟩, hc⟩ := h
  have hf' := okEl_spec M k f hf
  have hg' := okEl_spec M k r.1 hg
  obtain ⟨t1, t2⟩ := thetaD_spec M θ k fs hfs hθ hD hY
  obtain ⟨e1, e2⟩ := elDeriv_spec M θ k [O.one] hD fs hfs hθ _ r.1 t1 t2 hg'
  obtain ⟨l1, l2⟩ := fold_spec_red M θ k fs hfs hθ hD _ t1 t2 r.2 hl _ e1
  obtain ⟨n1, n2⟩ := elNeg_spec M θ k _ l1
  obtain ⟨-, a2⟩ := elAdd_spec M θ k _ _ hf' n1
  have := elIsZero_spec M θ k _ hc
  rw [a2, n2, l2, e2] at this
  linear_combination this

section FieldCase

variable {L' : Type*} [Field L'] [Algebra K[X] L'] [FaithfulSMul K[X] L'] [Differential L']
  (θ' : L') (fs' : Row α) (hfs' : rsem M fs' ∈ supp (k + 1))
  (hθ'' : θ' ^ (k + 1) = -∑ j ∈ Finset.range (k + 1), algebraMap K[X] L' (rsem M fs' j) * θ' ^ j)
  (hD' : ∀ p : K[X], (algebraMap K[X] L' p)′ =
    algebraMap K[X] L' (Differential.implicitDeriv (toPoly M [O.one]) p))

include hfs' hθ'' hD' in
/-- **A passing check is a correct answer**, over a field: `f = g′ + Σ cᵢ uᵢ′/uᵢ`. -/
theorem curveCheckS_sound (f : El α) (r : El α × List (α × El α))
    (h : curveCheckS O (k + 1) fs' f r = true) :
    esem M θ' k f = (esem M θ' k r.1)′ +
      (r.2.map fun t ↦ algebraMap K[X] L' (C (M.sem t.1)) * (esem M θ' k t.2)′ /
        esem M θ' k t.2).sum := by
  have := curveCheckS_sound_red M θ' k fs' hfs' hθ'' hD' f r h
  simpa only [Ring.inverse_eq_inv', div_eq_mul_inv] using this

end FieldCase

end VerifiedRisch.R2
