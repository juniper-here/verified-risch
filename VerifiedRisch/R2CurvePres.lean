import VerifiedRisch.R2PrimEltSpec
import VerifiedRisch.R2CurveAlg

/-!
# The residue algebra of a found primitive element is a curve (milestone H3)

When `primEltC` returns `(v, m)` on the table `c` of a finite `K`-algebra `A`
(`IsTable`, characteristic zero): `m` is the characteristic polynomial of multiplication by `v`,
squarefree (`squarefree_of_sqfreeP`), hence `A` is reduced (`isReduced_of_primEltC`) and
`A ≅ K[Z]/(m)` (`presEquiv`).
-/

namespace VerifiedRisch.R2

open GPoly Ech Polynomial

variable {α : Type*} {O : COps α} {K : Type*} [Field K] [Differential K] (M : CField α K O)

/-- **`sqfreeP` is sound** for nonzero polynomials (characteristic zero). -/
lemma squarefree_of_sqfreeP [CharZero K] (m : GPoly α) (hm : toPoly M m ≠ 0)
    (h : sqfreeP O m = true) : Squarefree (toPoly M m) := by
  simp only [sqfreeP, decide_eq_true_eq] at h
  obtain ⟨h1, h2⟩ := egcd_dvd M m (derivX O m)
  have hg := toPoly_gcd M m (derivX O m)
  have hu : IsUnit (toPoly M (egcd O m (derivX O m)).1) := by
    by_cases ht : GPoly.trim O (GPoly.gcd O m (derivX O m)) = []
    · rw [trim_eq_nil_iff M, hg] at ht
      rw [ht] at h1
      exact absurd (zero_dvd_iff.1 h1) hm
    · have h0 := natDegree_toPoly_of_trim_ne_nil (M := M) ht
      have hne : toPoly M (GPoly.gcd O m (derivX O m)) ≠ 0 := fun h0 ↦
        ht ((trim_eq_nil_iff M _).2 h0)
      have hlen : (GPoly.trim O (GPoly.gcd O m (derivX O m))).length = 1 := by
        have := List.length_pos_of_ne_nil ht
        omega
      rw [hlen] at h0
      rw [hg] at hne h0
      rw [isUnit_iff_degree_eq_zero, degree_eq_natDegree hne, h0.1]
      rfl
  have hsp := egcd_spec M m (derivX O m)
  rw [toPoly_derivX] at hsp
  obtain ⟨u, hu⟩ := hu
  refine Separable.squarefree ⟨↑u⁻¹ * toPoly M (egcd O m (derivX O m)).2.1,
    ↑u⁻¹ * toPoly M (egcd O m (derivX O m)).2.2, ?_⟩
  rw [mul_assoc, mul_assoc, ← mul_add, hsp, ← hu, Units.inv_mul]

/-- `primEltC` returns the characteristic polynomial of multiplication by `v`, squarefree. -/
lemma primEltC_spec {n : ℕ} {c : List (List (List α))} {cands : List (List α)} {N : ℕ}
    {v : List α} {m : GPoly α} (h : primEltC n O c cands N = some (v, m)) :
    m = charPolyK O n (mulMatK O n c v) ∧ sqfreeP O m = true := by
  unfold primEltC at h
  split at h
  · rename_i p hp
    obtain rfl := Option.some.inj h
    have h1 := List.find?_some hp
    obtain ⟨u, -, hu⟩ := List.mem_map.1 (List.mem_of_find?_eq_some hp)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hu
    exact ⟨rfl, h1⟩
  · unfold primElt at h
    have h1 := List.find?_some h
    obtain ⟨u, -, hu⟩ := List.mem_map.1 (List.mem_of_find?_eq_some h)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hu
    exact ⟨rfl, h1⟩

variable (n : ℕ) {A : Type*} [CommRing A] [Algebra K A] (b : Module.Basis (Fin n) K A)
  [CharZero K] [Module.Finite K A] {c : List (List (List α))} {cands : List (List α)}
  {v : List α} {m : GPoly α}

/-- The characteristic polynomial of `v` is `m`, and it is squarefree. -/
lemma charpoly_of_primEltC (hc : IsTable M n b c)
    (h : primEltC n O c cands (n ^ 3) = some (v, m)) :
    (Algebra.lmul K A (eltB M n b v)).charpoly = toPoly M m ∧ Squarefree (toPoly M m) := by
  have hch := toPoly_charPolyK_mulMatK M n b c hc v
  obtain ⟨rfl, hsq⟩ := primEltC_spec h
  refine ⟨hch.symm, squarefree_of_sqfreeP M _ ?_ hsq⟩
  rw [hch]
  exact (LinearMap.charpoly_monic _).ne_zero

/-- **The algebra of a found primitive element is reduced.** -/
theorem isReduced_of_primEltC (hc : IsTable M n b c)
    (h : primEltC n O c cands (n ^ 3) = some (v, m)) : IsReduced A := by
  obtain ⟨h1, h2⟩ := charpoly_of_primEltC M n b hc h
  exact isReduced_of_squarefree_charpoly (eltB M n b v) (h1 ▸ h2)

/-- **`A ≅ K[Z]/(m)`** for a found primitive element `v` (`presEquiv_root`: `Z ↦ v`). -/
noncomputable def presEquiv (hc : IsTable M n b c)
    (h : primEltC n O c cands (n ^ 3) = some (v, m)) : AdjoinRoot (toPoly M m) ≃ₐ[K] A :=
  presEquivOf (eltB M n b v) (charpoly_of_primEltC M n b hc h).1
    (charpoly_of_primEltC M n b hc h).2

lemma presEquiv_root (hc : IsTable M n b c) (h : primEltC n O c cands (n ^ 3) = some (v, m)) :
    presEquiv M n b hc h (AdjoinRoot.root _) = eltB M n b v :=
  presEquivOf_root _ _ _

end VerifiedRisch.R2
