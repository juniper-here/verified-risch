import VerifiedRisch.NfNorm
import VerifiedRisch.TragerLemmas

/-!
# A shift that makes the norm squarefree

For a squarefree `Q` over `NF f` and `s ∈ ℕ`, let `Q_s(z) = Q(z − s θ)`. Its conjugates are
`φ(Q)(z − s φ(θ))`. Some `s ≤ (d n)²` makes `∏_φ φ(Q_s)` separable (`exists_good_shift`, the case
`K = ℚ` of `VerifiedRisch.exists_good_shift`). This is the step of Trager's method that makes the
norm squarefree.
-/

open Polynomial CPoly

namespace VerifiedRisch.Nf

variable (f : CPoly ℚ) [hf : Fact (Irreducible (toPoly f))]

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

/-- `conjProd f Q s` is the product of the conjugates of `Q_s`, moved to `ℚ[y]/(f)`. -/
lemma conjProd_eq (Q : CPoly (NFK.NF f)) (s : ℕ) : conjProd f Q s =
    VerifiedRisch.conjProd ℚ E ((toPoly (qShift f Q s)).map (NFK.toARHom f)) := by
  refine Finset.prod_congr rfl fun φ _ ↦ ?_
  rw [Polynomial.map_map]
  rfl

instance : FiniteDimensional ℚ (A f) := (AdjoinRoot.powerBasis (f_ne_zero f)).finite

/-- **Some shift `s ≤ (d n)²` makes the conjugates of `Q_s` pairwise coprime and separable.** -/
theorem exists_good_shift (Q : CPoly (NFK.NF f)) (hQ : Squarefree (toPoly Q)) :
    ∃ s < ((toPoly f).natDegree * (toPoly Q).natDegree) ^ 2 + 1,
      (conjProd f Q s).Separable := by
  obtain ⟨s, hs, h⟩ := VerifiedRisch.exists_good_shift (K := ℚ) (E := E)
    (AdjoinRoot.root (toPoly f)) (fun φ ψ he ↦ by_contra fun hne ↦ root_ne f hne he)
    ((toPoly Q).map (NFK.toARHom f)) ((PerfectField.separable_iff_squarefree).2 hQ).map.squarefree
  rw [natDegree_map, (AdjoinRoot.powerBasis (f_ne_zero f)).finrank, AdjoinRoot.powerBasis_dim] at hs
  refine ⟨s, hs, ?_⟩
  convert h using 1
  refine Finset.prod_congr rfl fun φ _ ↦ ?_
  have hr : φ ((s : A f) * AdjoinRoot.root (toPoly f)) = (s : E) * φ (AdjoinRoot.root (toPoly f)) := by
    rw [map_mul, map_natCast]
  rw [map_qShift, Polynomial.map_comp, Polynomial.map_map, Polynomial.map_sub, Polynomial.map_X,
    Polynomial.map_C, RingHom.coe_coe, hr]
  rfl

end VerifiedRisch.Nf
