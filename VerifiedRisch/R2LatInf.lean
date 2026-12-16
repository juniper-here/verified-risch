import VerifiedRisch.R2InfRing

/-!
# Lattices at infinity (milestone 2, step 6a)

`LocInf v x`: `x` lies in the lattice spanned by `v` over the functions without a pole at
infinity, i.e. `s(1/t) x` is a `K[1/t]`-combination of the `v_j` for some `s` with `s(0) ≠ 0`.
`locInf_coord_iff`: when the `v_j` are independent over `K(t)`, `Σ c_j v_j` lies there exactly
when no `c_j` has a pole at infinity.
-/

open Polynomial

set_option linter.unusedSectionVars false

namespace VerifiedRisch.R2

variable {K : Type*} [Field K] {F : Type*} [Field F] [Algebra K[X] F] [FaithfulSMul K[X] F]
variable {L : Type*} [Field L] [Algebra K[X] L] [FaithfulSMul K[X] L] [Algebra F L]
  [IsScalarTower K[X] F L] {n : ℕ}

variable (K) in
/-- `x` lies in the span of `v` over the functions without a pole at infinity. -/
def LocInf (v : Fin n → L) (x : L) : Prop :=
  ∃ s : K[X], s.coeff 0 ≠ 0 ∧ ∃ a : Fin n → K[X], zMap K L s * x = ∑ j, zMap K L (a j) * v j

lemma locInf_zero (v : Fin n → L) : LocInf K v 0 :=
  ⟨1, by simp, fun _ ↦ 0, by simp⟩

lemma locInf_add {v : Fin n → L} {x y : L} (hx : LocInf K v x) (hy : LocInf K v y) :
    LocInf K v (x + y) := by
  obtain ⟨s, hs, a, ha⟩ := hx
  obtain ⟨r, hr, b, hb⟩ := hy
  refine ⟨s * r, coeff_zero_mul_ne hs hr, fun j ↦ r * a j + s * b j, ?_⟩
  simp only [map_mul, map_add, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum,
    ← ha, ← hb]
  ring

lemma locInf_mul {v : Fin n → L} {f : F} (hf : f ∈ infRing K F) {x : L} (hx : LocInf K v x) :
    LocInf K v (algebraMap F L f * x) := by
  obtain ⟨a, b, hb, hab⟩ := hf
  obtain ⟨s, hs, c, hc⟩ := hx
  refine ⟨b * s, coeff_zero_mul_ne hb hs, fun j ↦ a * c j, ?_⟩
  have h : algebraMap F L f * zMap K L b = zMap K L a := by
    rw [← zMap_tower (F := F) (L := L) b, ← zMap_tower (F := F) (L := L) a, ← map_mul, hab]
  calc zMap K L (b * s) * (algebraMap F L f * x)
      = (algebraMap F L f * zMap K L b) * (zMap K L s * x) := by rw [map_mul]; ring
    _ = _ := by
      rw [h, hc, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_mul]; ring

lemma locInf_basis (v : Fin n → L) (j : Fin n) : LocInf K v (v j) := by
  classical
  refine ⟨1, by simp, fun i ↦ if i = j then 1 else 0, ?_⟩
  simp

/-- **Coordinates in a lattice at infinity.** -/
theorem locInf_coord_iff (v : Fin n → L)
    (hli : ∀ g : Fin n → F, ∑ j, algebraMap F L (g j) * v j = 0 → ∀ j, g j = 0) (c : Fin n → F) :
    LocInf K v (∑ j, algebraMap F L (c j) * v j) ↔ ∀ j, c j ∈ infRing K F := by
  constructor
  · rintro ⟨s, hs, a, ha⟩ j
    have h0 : ∑ j, algebraMap F L (zMap K F s * c j - zMap K F (a j)) * v j = 0 := by
      simp only [map_sub, map_mul, zMap_tower, sub_mul, Finset.sum_sub_distrib, mul_assoc,
        ← Finset.mul_sum, ha]
      exact sub_self _
    have := hli _ h0 j
    exact ⟨a j, s, hs, by rw [mul_comm]; exact sub_eq_zero.1 this⟩
  · intro h
    rw [← Finset.sum_attach]
    refine Finset.sum_induction _ (LocInf K v) (fun _ _ ↦ locInf_add) (locInf_zero v) ?_
    intro j _
    exact locInf_mul (h j) (locInf_basis v j)

end VerifiedRisch.R2
