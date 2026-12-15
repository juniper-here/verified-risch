import VerifiedRisch.NfNorm

/-!
# A shift that makes the norm squarefree

For a squarefree `Q` over `NF f` and `s ∈ ℕ`, let `Q_s(z) = Q(z − s θ)`. Its conjugates are
`φ(Q)(z − s φ(θ))`, whose roots are `ρ + s φ(θ)` for the roots `ρ` of `φ(Q)`. Two conjugates
share a root only when `s = (ρ' − ρ) / (φ(θ) − ψ(θ))` for one of at most `(d n)²` quadruples, so
some `s ≤ (d n)²` makes `∏_φ φ(Q_s)` separable (`exists_good_shift`). This is the step of
Trager's method that makes the norm squarefree.
-/

open Polynomial CPoly

namespace VerifiedRisch.Nf

variable {f : CPoly ℚ} [hf : Fact (Irreducible (toPoly f))]

omit hf in
lemma separable_comp_sub {K : Type*} [Field K] {p : K[X]} (hp : p.Separable) (a : K) :
    (p.comp (X - C a)).Separable := by
  have h := IsCoprime.map hp (compRingHom (X - C a))
  rw [Separable, derivative_comp, derivative_sub, derivative_X, derivative_C, sub_zero, one_mul]
  exact h

variable (f)

/-- `Q(z − s θ)`. -/
def qShift (Q : CPoly (NFK.NF f)) (s : ℕ) : CPoly (NFK.NF f) :=
  shiftP ((s : NFK.NF f) * theta f) Q

lemma map_qShift (Q : CPoly (NFK.NF f)) (s : ℕ) (φ : A f →ₐ[ℚ] E) :
    (toPoly (qShift f Q s)).map (sig f φ) =
      ((toPoly Q).map (sig f φ)).comp (X - C ((s : E) * φ (AdjoinRoot.root (toPoly f)))) := by
  rw [qShift, shiftP, toPoly_shiftP, map_comp, Polynomial.map_sub, map_X, map_C, map_mul,
    map_natCast, sig_theta]

/-- The conjugates of `Q_s`. -/
noncomputable def conjProd (Q : CPoly (NFK.NF f)) (s : ℕ) : E[X] :=
  ∏ φ : A f →ₐ[ℚ] E, (toPoly (qShift f Q s)).map (sig f φ)

lemma root_ne {φ ψ : A f →ₐ[ℚ] E} (h : φ ≠ ψ) :
    φ (AdjoinRoot.root (toPoly f)) ≠ ψ (AdjoinRoot.root (toPoly f)) := by
  intro he
  apply h
  apply (AdjoinRoot.equiv E ℚ (toPoly f) (f_ne_zero f)).injective
  exact Subtype.ext (by rw [equiv_apply, equiv_apply, he])

/-- **Some shift `s ≤ (d n)²` makes the conjugates of `Q_s` pairwise coprime and separable.** -/
theorem exists_good_shift (Q : CPoly (NFK.NF f)) (hQ : Squarefree (toPoly Q)) :
    ∃ s < ((toPoly f).natDegree * (toPoly Q).natDegree) ^ 2 + 1,
      (conjProd f Q s).Separable := by
  classical
  set r : (A f →ₐ[ℚ] E) → E := fun φ ↦ φ (AdjoinRoot.root (toPoly f)) with hr
  set Qφ : (A f →ₐ[ℚ] E) → E[X] := fun φ ↦ (toPoly Q).map (sig f φ) with hQφ
  have hsep : ∀ φ, (Qφ φ).Separable := fun φ ↦
    ((PerfectField.separable_iff_squarefree).2 hQ).map
  let pairs : Finset (E × E) :=
    Finset.univ.biUnion fun φ ↦ ((Qφ φ).roots.toFinset).image fun ρ ↦ (r φ, ρ)
  let bad : Finset E := (pairs ×ˢ pairs).image fun x ↦ (x.2.2 - x.1.2) / (x.1.1 - x.2.1)
  have hpairs : pairs.card ≤ (toPoly f).natDegree * (toPoly Q).natDegree := by
    refine Finset.card_biUnion_le.trans ?_
    refine (Finset.sum_le_sum fun φ _ ↦ Finset.card_image_le.trans
      ((Multiset.toFinset_card_le _).trans ((card_roots' _).trans natDegree_map_le))).trans ?_
    rw [Finset.sum_const, Finset.card_univ, card_emb, smul_eq_mul]
  have hbad : bad.card < ((Finset.range (((toPoly f).natDegree * (toPoly Q).natDegree) ^ 2 + 1)).image
      (Nat.cast : ℕ → E)).card := by
    rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
    refine Nat.lt_succ_of_le (Finset.card_image_le.trans ?_)
    rw [Finset.card_product, sq]
    exact Nat.mul_le_mul hpairs hpairs
  obtain ⟨x, hx, hxb⟩ := Finset.exists_mem_notMem_of_card_lt_card hbad
  obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hx
  refine ⟨s, Finset.mem_range.1 hs, ?_⟩
  rw [conjProd]
  simp_rw [map_qShift]
  refine separable_prod (fun φ ψ hφψ ↦ ?_) (fun φ ↦ separable_comp_sub (hsep φ) _)
  rw [Function.onFun, Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed (k := E) E]
  intro z
  by_contra hz
  push Not at hz
  simp only [aeval_def, Algebra.algebraMap_self, eval₂_id, eval_comp, eval_sub, eval_X, eval_C] at hz
  apply hxb
  have hrne : r φ - r ψ ≠ 0 := sub_ne_zero.2 (root_ne f hφψ)
  refine Finset.mem_image.2 ⟨((r φ, z - s * r φ), (r ψ, z - s * r ψ)), ?_, ?_⟩
  · refine Finset.mem_product.2 ⟨?_, ?_⟩ <;>
      refine Finset.mem_biUnion.2 ⟨_, Finset.mem_univ _, Finset.mem_image.2 ⟨_, ?_, rfl⟩⟩ <;>
      rw [Multiset.mem_toFinset, mem_roots (hsep _).ne_zero]
    · exact hz.1
    · exact hz.2
  · dsimp only
    field_simp
    ring

end VerifiedRisch.Nf
