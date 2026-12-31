import VerifiedRisch.R2IdealLat
import VerifiedRisch.R2NormFinal
import VerifiedRisch.R2InfDeg

/-!
# Riemann–Roch spaces of an ideal (milestone 2, step 6c)

For a fractional ideal `I` of the integral closure (basis `w` from `intBasisT`), `rrLat` makes a
basis `w'` of `I` normal at infinity, with exponents `e_i` (`normLat` on `idLat w I` and the order
at infinity from `infBasis`). `rrLat_spec`: the elements of `I` with no pole at infinity are
exactly the `Σ p_i w'_i` with polynomials `p_i` of degree at most `e_i` (`p_i = 0` when `e_i < 0`).

For the divisor `D` that `I` codes (`I = {x : div x ≥ -D}` at the finite places), these are the
elements of `L(D)`; so `D` (of degree `0`) is principal exactly when some `e_i = 0`, with `w'_i` a
generator. That reading needs the bridge from ideals to valuations, not proved yet; a generator
found this way is checked by differentiation in the integrator.
-/

open Polynomial

set_option linter.unusedSectionVars false

namespace VerifiedRisch.R2

open GPoly Ech Round2

variable {α : Type*} (O : COps α)

/-- A basis of the ideal `I` normal at infinity, with its exponents. -/
def rrLat (n : ℕ) (fs : Row α) (oW oI : Ord α) (I : Idl α) : Option (Ord α × List ℤ) :=
  normLat O n (mC n fs) (idLat O n oW I) oI

variable {K : Type*} [Field K] [Differential K] [CharZero K] {O} {M : CField α K O}
variable {L : Type*} [Field L] [Algebra K[X] L] [FaithfulSMul K[X] L]
  [NoZeroSMulDivisors K[X] L] {θ : L} {k : ℕ}
variable (F : Type*) [Field F] [Algebra K[X] F] [IsFractionRing K[X] F] [Algebra F L]
  [IsScalarTower K[X] F L] [Algebra.IsSeparable F L]
variable {fs : Row α} (S : Setup M θ k fs)
  (hsp : ⊤ ≤ Submodule.span F (Set.range fun i : Fin (k + 1) ↦ θ ^ (i : ℕ)))
  {oW : Ord α} (G : Good M k oW) (Ob : Subalgebra K[X] L) (hO : ∀ x, x ∈ Ob ↔ x ∈ ordOf M θ k oW)

include S G in
/-- **The Riemann–Roch space of an ideal, for any lattice at infinity.** `oJ` is a lattice at
infinity whose basis `v_j` is independent over `K(t)` (`hli`), and `Q` holds on `Σ c_j v_j`
exactly when no `c_j` has a pole at infinity (`hv`). Then the elements `x` of `I` with `Q x` are
exactly the `Σ p_i w'_i` with polynomials `p_i` of degree at most `e_i`. With `oJ` the order at
infinity (`infBasis`) and `Q` "integral at infinity" this is `rrLat_spec`; with an ideal of that
order, `Q` bounds the pole orders at the places over infinity. -/
theorem rrLat_spec_of {oJ : Ord α} (hJd : toPoly M oJ.1 ≠ 0)
    (hli : ∀ g : Fin (k + 1) → F,
      ∑ j, algebraMap F L (g j) * vInf (M := M) (θ := θ) (k := k) (fs := fs) oJ j = 0 →
        ∀ j, g j = 0)
    (Q : L → Prop) (hv : ∀ c : Fin (k + 1) → F,
      Q (∑ j, algebraMap F L (c j) * vInf (M := M) (θ := θ) (k := k) (fs := fs) oJ j) ↔
        ∀ j, c j ∈ infRing K F) {I : Idl α}
    (hIr : RowsOK M (k + 1) I) (hl : I.2.length = k + 1) (hd : toPoly M I.1 ≠ 0)
    (hq : (matOf M (k + 1) I.2).det ≠ 0) :
    ∃ o es, rrLat O (k + 1) fs oW oJ I = some (o, es) ∧ es.length = k + 1 ∧
      (toPoly M o.1 ≠ 0 ∧ o.2.length = k + 1 ∧ ∀ r ∈ o.2, rsem M r ∈ supp (k + 1)) ∧
      ordOf M θ k o = fracI M S G Ob hO I ∧
      LinearIndependent K[X] (fun i : Fin (k + 1) ↦ wv M θ k o i) ∧
      ∀ x, (x ∈ fracI M S G Ob hO I ∧ Q x) ↔
        ∃ p : Fin (k + 1) → K[X], (∀ i, p i = 0 ∨ ((p i).natDegree : ℤ) ≤ es.getD i 0) ∧
          x = ∑ i, algebraMap K[X] L (p i) * wv M θ k o i := by
  have := nzUnit_of_tower (K := K) (L := L) F
  have hWd : toPoly M (idLat O (k + 1) oW I).1 ≠ 0 := by
    simp only [idLat, toPoly_mul]; exact mul_ne_zero hd G.d0
  obtain ⟨o, es, ho, ho1, hlen, hrows, hspan, hli, hnorm⟩ := normLat_spec (fs := fs) F
    (idLat O (k + 1) oW I) oJ hWd hJd (li_idLat S G Ob hO hIr hd hq) hli Q hv
  have hsp' : ordOf M θ k o = fracI M S G Ob hO I := by rw [hspan, ordOf_idLat S G Ob hO I hl]
  refine ⟨o, es, ho, hlen, ⟨by rw [ho1]; exact hWd, hrows⟩, hsp', hli, fun x ↦ ?_⟩
  have hcoe : ∀ c : K[X], algebraMap F L (algebraMap K[X] F c) = algebraMap K[X] L c :=
    fun c ↦ (IsScalarTower.algebraMap_apply K[X] F L c).symm
  have hdeg : ∀ p : Fin (k + 1) → K[X],
      Q (∑ i, algebraMap K[X] L (p i) * wv M θ k o i) ↔
        ∀ i, p i = 0 ∨ ((p i).natDegree : ℤ) ≤ es.getD i 0 := by
    intro p
    have := hnorm fun i ↦ algebraMap K[X] F (p i)
    simp only [hcoe] at this
    rw [this]
    exact forall_congr' fun i ↦ poly_mul_mem_infRing_iff (p i) _
  rw [← hsp']
  constructor
  · rintro ⟨hx, hinf⟩
    obtain ⟨c, rfl⟩ := (mem_ordOf_iff o x).1 hx
    refine ⟨fun i ↦ c i, ?_, ?_⟩
    · have : ∑ m ∈ Finset.range (k + 1), c m • wv M θ k o m =
          ∑ i : Fin (k + 1), algebraMap K[X] L (c i) * wv M θ k o i := by
        rw [← Fin.sum_univ_eq_sum_range (fun m ↦ c m • wv M θ k o m)]
        simp [Algebra.smul_def]
      rw [this] at hinf
      exact (hdeg _).1 hinf
    · rw [← Fin.sum_univ_eq_sum_range (fun m ↦ c m • wv M θ k o m)]
      simp [Algebra.smul_def]
  · rintro ⟨p, hp, rfl⟩
    refine ⟨Submodule.sum_mem _ fun i _ ↦ ?_, (hdeg p).2 hp⟩
    rw [← Algebra.smul_def]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

include hsp in
/-- **The Riemann–Roch space of an ideal.** -/
theorem rrLat_spec {oI : Ord α} (hI : infBasis O (k + 1) fs = some oI) {I : Idl α}
    (hIr : RowsOK M (k + 1) I) (hl : I.2.length = k + 1) (hd : toPoly M I.1 ≠ 0)
    (hq : (matOf M (k + 1) I.2).det ≠ 0) :
    ∃ o es, rrLat O (k + 1) fs oW oI I = some (o, es) ∧ es.length = k + 1 ∧
      (toPoly M o.1 ≠ 0 ∧ o.2.length = k + 1 ∧ ∀ r ∈ o.2, rsem M r ∈ supp (k + 1)) ∧
      ordOf M θ k o = fracI M S G Ob hO I ∧
      LinearIndependent K[X] (fun i : Fin (k + 1) ↦ wv M θ k o i) ∧
      ∀ x, (x ∈ fracI M S G Ob hO I ∧ IntInf K L x) ↔
        ∃ p : Fin (k + 1) → K[X], (∀ i, p i = 0 ∨ ((p i).natDegree : ℤ) ≤ es.getD i 0) ∧
          x = ∑ i, algebraMap K[X] L (p i) * wv M θ k o i := by
  obtain ⟨oI', hI', ObI, II, hPI⟩ := infBasis_spec M F S hsp
  rw [hI, Option.some.injEq] at hI'
  subst hI'
  exact rrLat_spec_of F S G Ob hO II.good.d0 (fun g h j ↦ vInf_li F S hsp II g h j) (IntInf K L)
    (intInf_coord_iff F S hsp II hPI) hIr hl hd hq

end VerifiedRisch.R2
