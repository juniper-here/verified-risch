import VerifiedRisch.R2CurveUnit
import VerifiedRisch.R2ElSpec

/-!
# Semantics of `toInner` and `ofInner` (milestone H6)

On the inner curve `θ = L Z` over `A`: `toInner L u` denotes `Σ uₗ Zˡ` (`esem_toInner`) and
`ofInner L z` has coordinates `uₗ` with `Σ uₗ Zˡ = esem z` (`sum_ofInner`).
-/

set_option linter.unusedSectionVars false

open Polynomial Differential

namespace VerifiedRisch.R2

open GPoly Ech

section Code

variable {β : Type*} {Pi : RischOps β} {O : COps (GFrac β)} {κ : Type*} [Field κ] [Differential κ]
  [CharZero κ] (R : RischField κ Pi) [Differential (RatFunc κ)]
  {A : Type*} [CommRing A] [Algebra (RatFunc κ) A] [Algebra κ[X] A]
  [IsScalarTower κ[X] (RatFunc κ) A]

local notation "tp" => GPoly.toPoly R.M
local notation "aK" => algebraMap κ[X] (RatFunc κ)

omit [CharZero κ] in
lemma alg_eq' (p : κ[X]) : algebraMap κ[X] A p = algebraMap (RatFunc κ) A (aK p) :=
  IsScalarTower.algebraMap_apply κ[X] (RatFunc κ) A p

omit [CharZero κ] in
/-- The inverse of a nonzero polynomial acting on `A` is the image of the inverse in `K`. -/
lemma inverse_alg {p : κ[X]} (hp : p ≠ 0) :
    Ring.inverse (algebraMap κ[X] A p) = algebraMap (RatFunc κ) A (aK p)⁻¹ := by
  have ha : aK p ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective κ[X] (RatFunc κ))).2 hp
  have hu : IsUnit (algebraMap κ[X] A p) := by
    rw [alg_eq']; exact (isUnit_iff_ne_zero.2 ha).map _
  calc Ring.inverse (algebraMap κ[X] A p)
      = Ring.inverse (algebraMap κ[X] A p) * (algebraMap κ[X] A p *
          algebraMap (RatFunc κ) A (aK p)⁻¹) := by
        rw [alg_eq', ← map_mul, mul_inv_cancel₀ ha, map_one, mul_one]
    _ = algebraMap (RatFunc κ) A (aK p)⁻¹ := by
        rw [← mul_assoc, Ring.inverse_mul_cancel _ hu, one_mul]

/-- The folded `lcmP` of the denominators of `toInner`. -/
lemma toInner_den (k : ℕ) (L : GPoly β) (hL : tp L ≠ 0) (u : List (GFrac β)) :
    let ds := (List.range (k + 1)).map fun l ↦
      GPoly.mul Pi.O (fixDen Pi (u.getD l O.zero)).2 (gpow Pi.O L l)
    tp (ds.foldl (lcmP Pi.O) [Pi.O.one]) ≠ 0 ∧ ∀ l < k + 1, tp (ds.getD l []) ∣
      tp (ds.foldl (lcmP Pi.O) [Pi.O.one]) := by
  intro ds
  have hd0 : ∀ d ∈ ds, tp d ≠ 0 := by
    intro d hd
    obtain ⟨l, -, rfl⟩ := List.mem_map.1 hd
    rw [GPoly.toPoly_mul, toPoly_gpow R.M]
    exact mul_ne_zero (toPoly_fixDen_snd_ne Pi R.M _) (pow_ne_zero _ hL)
  obtain ⟨h0, -, h2⟩ := foldl_lcmP R.M (ds.map fun x ↦ (x, ([] : Row β))) [Pi.O.one]
    (by simp [R.M.sem_one]) (by
      intro c hc
      obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hc
      exact hd0 d hd)
  rw [List.foldl_map] at h0 h2
  refine ⟨h0, fun l hl ↦ ?_⟩
  have hmem : ds.getD l [] ∈ ds := by
    rw [List.getD_eq_getElem _ _ (by simpa [ds] using hl)]; exact List.getElem_mem _
  have := h2 (ds.getD l [], ([] : Row β)) (List.mem_map.2 ⟨_, hmem, rfl⟩)
  exact this

/-- **`toInner L u` denotes `Σ uₗ Zˡ`.** -/
theorem esem_toInner [FaithfulSMul κ[X] A] [NzUnit κ A] (k : ℕ) (L : GPoly β) (hL : tp L ≠ 0)
    (V : A) (u : List (GFrac β)) :
    esem R.M (algebraMap κ[X] A (tp L) * V) k (toInner (k + 1) Pi O L u) =
      ∑ l ∈ Finset.range (k + 1),
        algebraMap (RatFunc κ) A (GFrac.sem R.M (u.getD l O.zero)) * V ^ l := by
  obtain ⟨hD0, hDd⟩ := toInner_den R k L hL u
  simp only [toInner] at hD0 hDd ⊢
  set ds := (List.range (k + 1)).map fun l ↦
    GPoly.mul Pi.O (fixDen Pi (u.getD l O.zero)).2 (gpow Pi.O L l) with hds
  set D := ds.foldl (lcmP Pi.O) [Pi.O.one] with hD
  rw [esem, ev, inverse_alg hD0, Finset.sum_mul]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  have hl := Finset.mem_range.1 hl
  have hdl : ds.getD l [] = GPoly.mul Pi.O (fixDen Pi (u.getD l O.zero)).2 (gpow Pi.O L l) := by
    rw [List.getD_eq_getElem _ _ (by simpa [ds] using hl)]
    simp [ds]
  have hdl0 : tp (ds.getD l []) ≠ 0 := by
    rw [hdl, GPoly.toPoly_mul, toPoly_gpow R.M]
    exact mul_ne_zero (toPoly_fixDen_snd_ne Pi R.M _) (pow_ne_zero _ hL)
  have hlen : l < ds.length := by simpa [ds] using hl
  have hdd : ds.getD l [Pi.O.one] = ds.getD l [] := by
    rw [List.getD_eq_getElem _ _ hlen, List.getD_eq_getElem _ _ hlen]
  set q := GPoly.div Pi.O D (ds.getD l []) with hq
  have e1 : tp D = tp q * tp (ds.getD l []) :=
    GPoly.div_mul_of_dvd R.M D (ds.getD l []) hdl0 (hDd l hl)
  have e : tp D = tp q * (tp (fixDen Pi (u.getD l O.zero)).2 * tp L ^ l) := by
    rw [e1, hdl, GPoly.toPoly_mul, toPoly_gpow R.M]
  have hrs : rsem R.M ((List.range (k + 1)).map fun k ↦ GPoly.mul Pi.O
      (fixDen Pi (u.getD k O.zero)).1 (GPoly.div Pi.O D (ds.getD k [Pi.O.one]))) l =
      tp (fixDen Pi (u.getD l O.zero)).1 * tp q := by
    rw [rsem, ent, getD_fs (k + 1) _ hl, GPoly.toPoly_mul, hdd]
  have hb0 : aK (tp (fixDen Pi (u.getD l O.zero)).2) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective κ[X] (RatFunc κ))).2
      (toPoly_fixDen_snd_ne Pi R.M _)
  have hL0 : aK (tp L) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective κ[X] (RatFunc κ))).2 hL
  have hq0 : aK (tp q) ≠ 0 := by
    intro h0
    have := congrArg aK e
    simp only [map_mul, map_pow] at this
    rw [h0, zero_mul] at this
    exact (map_ne_zero_iff _ (IsFractionRing.injective κ[X] (RatFunc κ))).2 hD0 this
  have key : aK (tp (fixDen Pi (u.getD l O.zero)).1) * aK (tp q) *
      aK (tp L) ^ l * (aK (tp D))⁻¹ = GFrac.sem R.M (u.getD l O.zero) := by
    have e' := congrArg aK e
    simp only [map_mul, map_pow] at e'
    rw [← sem_fixDen Pi R.M, GFrac.sem, e']
    field_simp
  rw [hrs, alg_eq' (A := A), alg_eq' (A := A) (tp L), ← key]
  simp only [map_mul, map_pow, map_inv₀, GPoly.toPoly_mul]
  ring

/-- **`ofInner L z` has the coordinates of `z` in the powers of `Z`.** -/
theorem sum_ofInner [FaithfulSMul κ[X] A] [NzUnit κ A] (M : CField (GFrac β) (RatFunc κ) O)
    (hsem : ∀ q, M.sem q = GFrac.sem R.M q) (k : ℕ) (L : GPoly β) (hL : tp L ≠ 0) (V : A)
    (z : El β) (hz : tp z.1 ≠ 0) :
    ∑ l ∈ Finset.range (k + 1), algebraMap (RatFunc κ) A
        (M.sem ((ofInner (k + 1) Pi O L z).getD l O.zero)) * V ^ l =
      esem R.M (algebraMap κ[X] A (tp L) * V) k z := by
  rw [esem, ev, inverse_alg hz, Finset.sum_mul]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  have hl := Finset.mem_range.1 hl
  have h1 : tp ([Pi.O.one] : GPoly β) = 1 := by simp [R.M.sem_one]
  have hget : (ofInner (k + 1) Pi O L z).getD l O.zero =
      O.mul (GPoly.mul Pi.O (ent l z.2) (gpow Pi.O L l), [Pi.O.one])
        (O.inv (z.1, [Pi.O.one])) := by
    rw [ofInner, List.getD_eq_getElem _ _ (by simpa using hl)]
    simp
  have hLa : aK (tp L) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective κ[X] (RatFunc κ))).2 hL
  rw [hget, M.sem_mul, M.sem_inv, hsem, hsem]
  simp only [GFrac.sem, GPoly.toPoly_mul, toPoly_gpow R.M, h1, map_one, div_one, map_mul,
    map_pow]
  rw [rsem, alg_eq' (A := A), alg_eq' (A := A) (tp L)]
  rw [mul_pow]
  ring

end Code

end VerifiedRisch.R2
