import VerifiedRisch.R2StepNext
import Mathlib.RingTheory.Noetherian.Defs

/-!
# Round 2: the loop (milestone 2, step 4)

`Inv o Ō`: `o` is a good order whose span is the subalgebra `Ō`, which contains `θ` and is
integral over `K[t]`.

* `inv_step`: a step that does not stop keeps the invariant and strictly enlarges `Ō`.
* `loop_spec`: whatever `loop` returns is a good order spanning a `p`-maximal `Ō* ⊇ Ō`.
* `loop_halts`: when the integral closure of `K[t]` in `L` is Noetherian, enough fuel makes
  `loop` return.
-/

open Polynomial

set_option linter.unusedSectionVars false

namespace VerifiedRisch.R2

open GPoly Ech Round2

variable {α K : Type*} [Field K] [Differential K] {O : COps α} {M : CField α K O}
variable {L : Type*} [Field L] [Algebra K[X] L] [NoZeroSMulDivisors K[X] L] {θ : L} {k : ℕ}

variable (M θ k) in
/-- The invariant of Round 2. -/
structure Inv (o : Ord α) (Ob : Subalgebra K[X] L) : Prop where
  good : Good M k o
  span : ∀ x, x ∈ Ob ↔ x ∈ ordOf M θ k o
  hθ : θ ∈ Ob
  int : ∀ x ∈ Ob, IsIntegral K[X] x

variable {fs : Row α} (S : Setup M θ k fs)

include S in
lemma Inv.finite {o : Ord α} {Ob : Subalgebra K[X] L} (I : Inv M θ k o Ob) : Module.Finite K[X] Ob :=
  Module.Finite.of_basis (obasis S I.good Ob I.span)

/-- `loop` with one more unit of fuel. -/
lemma loop_succ_eq_none (pc : GPoly α) {fuel : ℕ} {o : Ord α} (h : loop O (k + 1) fs pc (fuel + 1) o = none) :
    ∃ o₁, step O (k + 1) fs pc o = some o₁ ∧ loop O (k + 1) fs pc fuel o₁ = none := by
  rw [loop] at h
  cases hs : step O (k + 1) fs pc o with
  | none => rw [hs] at h; simp at h
  | some o₁ => rw [hs] at h; exact ⟨o₁, rfl, h⟩

variable (p : K[X]) [IsReduced (K[X] ⧸ Ideal.span {p})] [Algebra ℚ (K[X] ⧸ Ideal.span {p})]
  (hp : p ≠ 0) (pc : GPoly α) (hpc : toPoly M pc = p)
include S hp hpc

/-- **One step keeps the invariant** and strictly enlarges the order. -/
theorem inv_step {o o' : Ord α} {Ob : Subalgebra K[X] L} (I : Inv M θ k o Ob)
    (h : step O (k + 1) fs pc o = some o') : Inv M θ k o' (mult Ob p) ∧ Ob < mult Ob p := by
  have := Inv.finite S I
  obtain ⟨G', hO'⟩ := step_eq_some_spec S I.good Ob I.span p hp pc hpc I.hθ h
  refine ⟨⟨G', hO', le_mult Ob p I.hθ, fun x hx ↦
    isIntegral_of_mem_mult Ob (algebraMap_ne_zero hp) hx⟩, lt_of_le_of_ne (le_mult Ob p) ?_⟩
  intro heq
  have := (step_eq_none_iff_le S I.good Ob I.span p hp pc hpc).2 heq.ge
  rw [this] at h
  simp at h

/-- **What the loop returns** is a good order spanning a `p`-maximal order. -/
theorem loop_spec (fuel : ℕ) {o o' : Ord α} {Ob : Subalgebra K[X] L} (I : Inv M θ k o Ob)
    (h : loop O (k + 1) fs pc fuel o = some o') :
    ∃ Ob' : Subalgebra K[X] L, Inv M θ k o' Ob' ∧ Ob ≤ Ob' ∧ PMax Ob' p := by
  induction fuel generalizing o Ob with
  | zero => simp [loop] at h
  | succ fuel ih =>
    rw [loop] at h
    cases hs : step O (k + 1) fs pc o with
    | none =>
      rw [hs] at h
      obtain rfl := Option.some.inj h
      have := Inv.finite S I
      exact ⟨Ob, I, le_rfl, pMax_of_mult_le Ob I.int p
        ((step_eq_none_iff_le S I.good Ob I.span p hp pc hpc).1 hs)⟩
    | some o₁ =>
      rw [hs] at h
      obtain ⟨I₁, hlt⟩ := inv_step S p hp pc hpc I hs
      obtain ⟨Ob', I', hle, hP⟩ := ih I₁ h
      exact ⟨Ob', I', hlt.le.trans hle, hP⟩

/-- **The loop halts**: with the integral closure Noetherian, an infinite run would give a
strictly increasing chain of orders inside it. -/
theorem loop_halts [IsNoetherian K[X] (integralClosure K[X] L)] {o : Ord α}
    {Ob : Subalgebra K[X] L} (I : Inv M θ k o Ob) :
    ∃ fuel o', loop O (k + 1) fs pc fuel o = some o' := by
  by_contra hne
  simp only [not_exists] at hne
  have hnone : ∀ fuel, loop O (k + 1) fs pc fuel o = none := fun fuel ↦
    Option.eq_none_iff_forall_ne_some.2 (hne fuel)
  -- the run of orders and subalgebras
  let os : ℕ → Ord α := fun j ↦ Nat.rec o (fun _ o ↦ (step O (k + 1) fs pc o).getD o) j
  let Obs : ℕ → Subalgebra K[X] L := fun j ↦ Nat.rec Ob (fun _ B ↦ mult B p) j
  have run : ∀ j, (∀ fuel, loop O (k + 1) fs pc fuel (os j) = none) ∧ Inv M θ k (os j) (Obs j) ∧
      Obs j < Obs (j + 1) := by
    intro j
    induction j with
    | zero =>
      obtain ⟨o₁, hs, -⟩ := loop_succ_eq_none (k := k) (fs := fs) pc (hnone 1)
      exact ⟨hnone, I, (inv_step S p hp pc hpc I hs).2⟩
    | succ j ih =>
      obtain ⟨hn, Ij, -⟩ := ih
      obtain ⟨o₁, hs, -⟩ := loop_succ_eq_none (k := k) (fs := fs) pc (hn 1)
      have ho : os (j + 1) = o₁ := by simp only [os]; rw [hs]; rfl
      have hn' : ∀ fuel, loop O (k + 1) fs pc fuel (os (j + 1)) = none := by
        intro fuel
        obtain ⟨o₂, hs2, h2⟩ := loop_succ_eq_none (k := k) (fs := fs) pc (hn (fuel + 1))
        rw [hs] at hs2
        rw [ho, Option.some.inj hs2]; exact h2
      have Ij' : Inv M θ k (os (j + 1)) (Obs (j + 1)) := by
        rw [ho]; exact (inv_step S p hp pc hpc Ij hs).1
      obtain ⟨o₃, hs3, -⟩ := loop_succ_eq_none (k := k) (fs := fs) pc (hn' 1)
      exact ⟨hn', Ij', (inv_step S p hp pc hpc Ij' hs3).2⟩
  -- inside the integral closure
  let C := integralClosure K[X] L
  let P : ℕ → Submodule K[X] C := fun j ↦
    (Subalgebra.toSubmodule (Obs j)).comap C.val.toLinearMap
  have hle : ∀ j, Obs j ≤ C := fun j x hx ↦ (run j).2.1.int x hx
  have hlt : ∀ j, P j < P (j + 1) := by
    intro j
    obtain ⟨hl, x, hx1, hx2⟩ := SetLike.lt_iff_le_and_exists.1 (run j).2.2
    refine SetLike.lt_iff_le_and_exists.2 ⟨fun y hy ↦ hl hy, ⟨x, hle (j + 1) hx1⟩, hx1, hx2⟩
  obtain ⟨n, hn⟩ := monotone_stabilizes_iff_noetherian.2 (inferInstance : IsNoetherian K[X] C)
    ⟨P, monotone_nat_of_le_succ fun j ↦ (hlt j).le⟩
  exact (hlt n).ne (hn (n + 1) (Nat.le_succ n))

end VerifiedRisch.R2
