import VerifiedRisch.R2Moeb
import VerifiedRisch.R2ToW
import VerifiedRisch.R2ResIdealSpec

/-!
# The coordinates of `1` (milestone 2, step 6e, bridge T2c)

`elt_oneW`: `oneW` holds the coordinates of `1` in the basis `w` of the integral closure, so
the residue ideal `resIdeal … (oneW …)` codes `(G − r D′)ᵏ Ō + D Ō` (`fracI_resIdeal`).
`toW` writes `1` as `(Σ cᵢ wᵢ)/d`; as `1 ∈ Ō`, each `cᵢ` is `d` times a polynomial, so the
division in `oneW` is exact (`divMod_exact`).
-/

open Polynomial

set_option linter.unusedSectionVars false

namespace VerifiedRisch.R2

open GPoly Ech Round2

variable {α K : Type*} [Field K] [Differential K] {O : COps α} {M : CField α K O}

/-- Exact division: when `d ∣ p`, `divMod` returns the quotient. -/
lemma divMod_exact {p d : GPoly α} {a : K[X]} (hd : toPoly M d ≠ 0)
    (h : toPoly M p = a * toPoly M d) : toPoly M (GPoly.divMod O p d).1 = a := by
  have hs := GPoly.divMod_spec M p d
  have hlt := GPoly.divMod_degree_lt M p d hd
  have hr : toPoly M (GPoly.divMod O p d).2 =
      (a - toPoly M (GPoly.divMod O p d).1) * toPoly M d := by
    linear_combination h - hs
  by_contra hne
  rw [hr, mul_comm] at hlt
  exact absurd (degree_le_mul_left _ (sub_ne_zero.2 (Ne.symm hne))) (not_le.2 hlt)

variable {L : Type*} [Field L] [Algebra K[X] L] [NoZeroSMulDivisors K[X] L] {θ : L} {k : ℕ}
variable {fs : Row α} (S : Setup M θ k fs) {o : Ord α} (G : Good M k o)
  (Ob : Subalgebra K[X] L) (hO : ∀ x, x ∈ Ob ↔ x ∈ ordOf M θ k o)

/-- `crd ∘ elt` is the identity on the first `k + 1` coordinates. -/
lemma crd_elt_lt (c : ℕ → K[X]) {i : ℕ} (hi : i < k + 1) :
    crd S G Ob hO (elt S G Ob hO c) i = c i := by
  have : elt S G Ob hO c = elt S G Ob hO fun j ↦ if j < k + 1 then c j else 0 :=
    elt_congr S G Ob hO fun j hj ↦ by simp [hj]
  rw [this, crd_elt S G Ob hO fun j hj ↦ by simp [show ¬ j < k + 1 by omega]]
  simp [hi]

/-- **`oneW` codes `1`.** -/
theorem elt_oneW : elt S G Ob hO (rsem M (oneW O (k + 1) o)) = 1 := by
  set e : El α := ([O.one], mkRow (k + 1) fun j ↦ if j = 0 then [O.one] else [])
  have he : ElOk M k e := ⟨by simp [e, toPoly_one (M := M)], rsem_mkRow_supp _⟩
  have he1 : esem M θ k e = 1 := by
    simp only [esem, ev, e, toPoly_one (M := M), map_one, div_one]
    rw [Finset.sum_eq_single 0 (fun j _ hj ↦ by simp [rsem_mkRow, hj])
      (fun h ↦ absurd (by simp) h)]
    simp [rsem_mkRow, toPoly_one (M := M)]
  obtain ⟨hd, hq⟩ := toW_spec (L := L) (θ := θ) M G e he
  set q := toW O (k + 1) o e
  set a := crd S G Ob hO 1
  have hrow : elt S G Ob hO (rsem M q.2) = elt S G Ob hO (toPoly M q.1 • a) := by
    apply Subtype.ext
    rw [coe_elt, elt_smul, Subalgebra.coe_smul, elt_crd, Subalgebra.coe_one, ← he1,
      Algebra.smul_def, mul_comm, hq]
    simp only [Algebra.smul_def]
  have hc : ∀ i < k + 1, toPoly M (ent i q.2) = a i * toPoly M q.1 := fun i hi ↦ by
    have := congrArg (fun x ↦ crd S G Ob hO x i) hrow
    simp only [crd_elt_lt S G Ob hO _ hi] at this
    rw [← rsem, this, Pi.smul_apply, smul_eq_mul, mul_comm]
  rw [← elt_crd S G Ob hO 1]
  refine elt_congr S G Ob hO fun i hi ↦ ?_
  change rsem M (mkRow (k + 1) fun i ↦ (GPoly.divMod O (ent i q.2) q.1).1) i = _
  rw [rsem_mkRow]
  simp only [hi, ↓reduceIte]
  exact divMod_exact hd (hc i hi)

end VerifiedRisch.R2
