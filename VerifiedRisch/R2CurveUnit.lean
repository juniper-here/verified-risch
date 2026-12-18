import VerifiedRisch.R2CurveSetup
import VerifiedRisch.R2InvOk
import VerifiedRisch.R2DerivMat

/-!
# `F_Y(θ)` is a unit, so `invOk` holds (milestone H6)

`F_Y(θ) = Lⁿ⁻¹ m′(Z)`, a unit as `m` is squarefree; `inner_invOk` is the check
`invOk … ([1], fYRow …) = true` that `rdeAuto_complete_nb_red` needs.
-/

set_option linter.unusedSectionVars false

open Polynomial Differential

namespace VerifiedRisch.R2

open GPoly Ech

section Unit

variable {β : Type*} {Pi : RischOps β} {O : COps (GFrac β)} {κ : Type*} [Field κ] [Differential κ]
  [CharZero κ] (R : RischField κ Pi) [Differential (RatFunc κ)]
  (M : CField (GFrac β) (RatFunc κ) O) {A : Type*} [CommRing A] [Algebra (RatFunc κ) A]
  [Algebra κ[X] A] [IsScalarTower κ[X] (RatFunc κ) A] {n : ℕ}
  (b : Module.Basis (Fin n) (RatFunc κ) A) [CharZero (RatFunc κ)]
  {c : List (List (List (GFrac β)))} {cand : List (List (GFrac β))}
  {v : List (GFrac β)} {m : GPoly (GFrac β)}

/-- `F_Y(θ) = n θⁿ⁻¹ + Σ (j + 1) f_{j+1} θʲ`, as a sum over `ev`. -/
lemma ev_fYRow {L : Type*} [CommRing L] [Algebra κ[X] L] (θ : L) (k : ℕ) (fs : Row β)
    (hfs : rsem R.M fs ∈ supp (k + 1)) :
    ev R.M θ (k + 1) (fYRow Pi.O (k + 1) fs) =
      ∑ j ∈ Finset.range k, ((j + 1 : ℕ) : L) * algebraMap κ[X] L (rsem R.M fs (j + 1)) * θ ^ j +
        ((k + 1 : ℕ) : L) * θ ^ k := by
  have hFY : ev R.M θ (k + 1) (fYRow Pi.O (k + 1) fs) =
      ev R.M θ (k + 1) (rowY Pi.O k fs) + ((k + 1 : ℕ) : L) * θ ^ k := by
    simp only [ev]
    rw [Finset.sum_congr rfl fun j hj ↦ by rw [rsem_fYRow R.M k (O := Pi.O) fs hfs j
      (Finset.mem_range.mp hj)], ]
    simp only [map_add, add_mul, Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_eq_single k (fun j _ hj ↦ by simp [hj]) (by simp)]
    simp
  rw [hFY]
  congr 1
  simp only [ev]
  rw [Finset.sum_range_succ]
  have h0 : rsem R.M fs (k + 1) = 0 := hfs (k + 1) le_rfl
  rw [rsem_rowY R.M k fs k]
  simp only [show k < k + 1 by omega, ↓reduceIte, h0, mul_zero, map_zero, zero_mul, add_zero]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  simp only [Finset.mem_range] at hj
  rw [rsem_rowY R.M k fs j]
  simp only [show j < k + 1 by omega, ↓reduceIte, map_mul, map_natCast]

/-- The derivative of the characteristic polynomial at the primitive element. -/
lemma aeval_derivative_primElt (k : ℕ) (hn : n = k + 1) (hc : IsTable M n b c)
    (hp : primEltC n O c cand (n ^ 3) = some (v, m)) :
    aeval (eltB M n b v) (derivative (GPoly.toPoly M m)) =
      ∑ j ∈ Finset.range k, ((j + 1 : ℕ) : A) *
          algebraMap (RatFunc κ) A ((GPoly.toPoly M m).coeff (j + 1)) * eltB M n b v ^ j +
        ((k + 1 : ℕ) : A) * eltB M n b v ^ k := by
  obtain ⟨hmon, hdeg⟩ := primElt_monic n M b hc hp
  subst hn
  have hP := hmon.as_sum
  rw [hdeg] at hP
  conv_lhs => rw [hP]
  simp only [derivative_X_pow, derivative_sum, derivative_C_mul_X_pow, map_add,
    map_sum, Nat.add_sub_cancel]
  rw [Finset.sum_range_succ']
  simp only [aeval_C, aeval_X, aeval_X_pow, map_mul, map_pow, map_natCast, map_sub, map_one,
    algebraMap_int_eq, eq_intCast, Nat.cast_zero, mul_zero, zero_mul, add_zero, map_add]
  simp only [map_zero, zero_mul, add_zero, Nat.add_sub_cancel]
  rw [add_comm]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- **`F_Y(θ)` is a unit** (`m` is squarefree). -/
theorem isUnit_fY (k : ℕ) (hsem : ∀ q, M.sem q = GFrac.sem R.M q) (hn : n = k + 1)
    (hc : IsTable M n b c) (hp : primEltC n O c cand (n ^ 3) = some (v, m)) (L : GPoly β)
    (hL : L = (List.range n).foldl (fun l i ↦ lcmP Pi.O l (fixDen Pi (m.getD i O.zero)).2)
        [Pi.O.one]) (fs : Row β)
    (hfs : fs = (List.range n).map (fun i ↦ GPoly.trim Pi.O (GPoly.mul Pi.O (GPoly.mul Pi.O
        (fixDen Pi (m.getD i O.zero)).1 (GPoly.div Pi.O L (fixDen Pi (m.getD i O.zero)).2))
        (gpow Pi.O L (n - i - 1))))) :
    IsUnit (ev R.M (algebraMap κ[X] A (GPoly.toPoly R.M L) * eltB M n b v) (k + 1)
      (fYRow Pi.O (k + 1) fs)) := by
  have S := inner_setup Pi n R M b k hsem hn hc hp L hL fs hfs
  subst hn
  obtain ⟨hL0, hLd⟩ := tp_foldl_lcm Pi (k + 1) R (fun i ↦ (fixDen Pi (m.getD i O.zero)).2)
    (fun i ↦ toPoly_fixDen_snd_ne Pi R.M _)
  rw [← hL] at hL0 hLd
  haveI := Module.Finite.of_basis b
  have ha : algebraMap κ[X] (RatFunc κ) (GPoly.toPoly R.M L) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective κ[X] (RatFunc κ))).2 hL0
  have hℓ : IsUnit (algebraMap κ[X] A (GPoly.toPoly R.M L)) := by
    rw [alg_eq]
    exact (isUnit_iff_ne_zero.2 ha).map _
  rw [ev_fYRow R _ k fs S.hfs]
  have hsum : ∑ j ∈ Finset.range k, ((j + 1 : ℕ) : A) * algebraMap κ[X] A (rsem R.M fs (j + 1)) *
        (algebraMap κ[X] A (GPoly.toPoly R.M L) * eltB M (k + 1) b v) ^ j +
      ((k + 1 : ℕ) : A) * (algebraMap κ[X] A (GPoly.toPoly R.M L) * eltB M (k + 1) b v) ^ k =
      algebraMap κ[X] A (GPoly.toPoly R.M L) ^ k *
        aeval (eltB M (k + 1) b v) (derivative (GPoly.toPoly M m)) := by
    rw [aeval_derivative_primElt M b k rfl hc hp, mul_add, Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj := Finset.mem_range.1 hj
      rw [alg_rsem_fs Pi R M k hsem L fs hLd hfs (j := j + 1) (by omega)]
      have : algebraMap κ[X] A (GPoly.toPoly R.M L) ^ k =
          algebraMap κ[X] A (GPoly.toPoly R.M L) ^ (k + 1 - (j + 1)) *
            algebraMap κ[X] A (GPoly.toPoly R.M L) ^ j := by
        rw [← pow_add]; congr 1; omega
      rw [mul_pow]
      linear_combination (-(↑(j + 1) * algebraMap (RatFunc κ) A ((GPoly.toPoly M m).coeff (j + 1)) *
        eltB M (k + 1) b v ^ j)) * this
    · rw [mul_pow]; ring
  rw [hsum]
  refine (hℓ.pow k).mul ?_
  obtain ⟨h1, h2⟩ := charpoly_of_primEltC M (k + 1) b hc hp
  have hsep : (GPoly.toPoly M m).Separable := PerfectField.separable_iff_squarefree.2 h2
  obtain ⟨u, w, huw⟩ := hsep
  have h0 := aeval_eq_zero_of_charpoly (eltB M (k + 1) b v) h1
  have := congrArg (aeval (eltB M (k + 1) b v)) huw
  simp only [map_add, map_mul, map_one, h0, mul_zero, zero_add] at this
  exact IsUnit.of_mul_eq_one (aeval (eltB M (k + 1) b v) w) (by rw [mul_comm]; exact this)

/-- **The inverse check passes for the inner curve.** -/
theorem inner_invOk [FaithfulSMul κ[X] A] [NzUnit κ A] (k : ℕ)
    (hsem : ∀ q, M.sem q = GFrac.sem R.M q) (hn : n = k + 1)
    (hc : IsTable M n b c) (hp : primEltC n O c cand (n ^ 3) = some (v, m)) (L : GPoly β)
    (hL : L = (List.range n).foldl (fun l i ↦ lcmP Pi.O l (fixDen Pi (m.getD i O.zero)).2)
        [Pi.O.one]) (fs : Row β)
    (hfs : fs = (List.range n).map (fun i ↦ GPoly.trim Pi.O (GPoly.mul Pi.O (GPoly.mul Pi.O
        (fixDen Pi (m.getD i O.zero)).1 (GPoly.div Pi.O L (fixDen Pi (m.getD i O.zero)).2))
        (gpow Pi.O L (n - i - 1))))) :
    invOk Pi.O (k + 1) fs ([Pi.O.one], fYRow Pi.O (k + 1) fs) = true := by
  have S := inner_setup Pi n R M b k hsem hn hc hp L hL fs hfs
  have hu := isUnit_fY R M b k hsem hn hc hp L hL fs hfs
  exact invOk_of_isUnit R.M S _ ⟨by simp [R.M.sem_one], mkRow_supp R.M k _⟩ hu

/-- The powers of `θ` span `A` over `K`. -/
theorem theta_span (k : ℕ) (hn : n = k + 1) (hc : IsTable M n b c)
    (hp : primEltC n O c cand (n ^ 3) = some (v, m)) {L : GPoly β}
    (hL0 : GPoly.toPoly R.M L ≠ 0) :
    ⊤ ≤ Submodule.span (RatFunc κ) (Set.range fun i : Fin (k + 1) ↦
      (algebraMap κ[X] A (GPoly.toPoly R.M L) * eltB M n b v) ^ (i : ℕ)) := by
  subst hn
  haveI := Module.Finite.of_basis b
  have := (theta_li Pi (k + 1) R M b hc hp hL0).span_eq_top_of_card_eq_finrank'
    (by simp [Module.finrank_eq_card_basis b])
  rw [this]

end Unit




end VerifiedRisch.R2
