import VerifiedRisch.NfCoord
import VerifiedRisch.KtRat

/-!
# Rational null spaces and rational roots over a number field

Both come from `ℚ`'s through the coordinates of `NfCoord`:

* `nfRatNull N rows`: each row over `NF f` becomes `f.length` rows over `ℚ`, one per coordinate
  (`coordRows`); a rational vector solves the row exactly when it solves all of them
  (`ratApp_eq_zero_iff`), so `ℚ`'s null space is the answer (`nfRatNull_spec`);
* `nfRatRoots p`: at a rational `r`, `p(r)` is a rational combination of `p`'s coefficients, so
  `r` is a root of every coordinate polynomial `Σ coord_k(pᵢ) Xⁱ`, one of which is nonzero.
  The candidates are those polynomials' rational roots, kept when `p(r) = 0`
  (`nfRatRoots_spec`).
-/

open Polynomial CPoly

namespace VerifiedRisch.Nf

variable (f : CPoly ℚ) [hf : Fact (Irreducible (toPoly f))]

/-- The coordinate rows of a matrix over `NF f`. -/
def coordRows (N : ℕ) (rows : List (List (NFK.NF f))) : List (List ℚ) :=
  rows.flatMap fun ρ ↦ (List.range f.length).map fun k ↦
    (List.range N).map fun j ↦ coord f k (ρ.getD j 0)

/-- **Rational null space over `NF f`.** -/
def nfRatNull (N : ℕ) (rows : List (List (NFK.NF f))) : List (List ℚ) :=
  ratOps.ratNull N (coordRows f N rows)

/-- **Rational roots over `NF f`.** -/
def nfRatRoots (p : List (NFK.NF f)) : List ℚ :=
  ((List.range f.length).flatMap fun k ↦ ratOps.ratRoots (p.map (coord f k))).filter
    fun r ↦ Kron.evalC p (r : NFK.NF f) = 0

/-- A row over `NF f` vanishes at a rational vector exactly when its coordinate rows do. -/
lemma ratApp_eq_zero_iff (N : ℕ) (ρ : List (NFK.NF f)) (x : ℕ → ℚ) :
    ratApp N ρ x = 0 ↔ ∀ k < f.length,
      ratApp N ((List.range N).map fun j ↦ coord f k (ρ.getD j 0)) x = 0 := by
  have e : ratApp N ρ x = ∑ j ∈ Finset.range N, (x j : NFK.NF f) * ρ.getD j 0 :=
    Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  rw [e, ratLin_eq_zero_iff]
  refine forall₂_congr fun k _ ↦ ?_
  rw [ratApp]
  refine Eq.congr_left (Finset.sum_congr rfl fun j hj ↦ ?_)
  rw [getD_range_map' N j _ 0 (Finset.mem_range.mp hj), Rat.cast_id, mul_comm]

/-- **`nfRatNull` meets the specification.** -/
theorem nfRatNull_spec (N : ℕ) (rows : List (List (NFK.NF f))) :
    RatNullSpec N (rows.map fun ρ ↦ ρ.map id) (nfRatNull f N rows) := by
  have hs := ratRischField.ratNull_spec N (coordRows f N rows)
  have hiff : ∀ x : ℕ → ℚ, (∀ ρ ∈ rows, ratApp N ρ x = 0) ↔
      ∀ ρ' ∈ coordRows f N rows, ratApp N ρ' x = 0 := by
    intro x
    simp only [coordRows, List.mem_flatMap, List.mem_map, List.mem_range]
    constructor
    · rintro h ρ' ⟨ρ, hρ, k, hk, rfl⟩
      exact (ratApp_eq_zero_iff f N ρ x).mp (h ρ hρ) k hk
    · intro h ρ hρ
      exact (ratApp_eq_zero_iff f N ρ x).mpr fun k hk ↦ h _ ⟨ρ, hρ, k, hk, rfl⟩
  have e1 : (coordRows f N rows).map (fun ρ ↦ ρ.map ratRischField.M.sem) = coordRows f N rows := by
    simp [ratRischField, CField.ofDecidableField]
  have e2 : rows.map (fun ρ ↦ ρ.map id) = rows := by simp
  rw [e1] at hs
  rw [e2]
  refine ⟨fun v hv ↦ (hiff _).mpr (hs.1 v hv), fun x hx ↦ hs.2 x ((hiff x).mp hx)⟩

lemma eval_toPoly_sum {R : Type*} [CommRing R] (p : CPoly R) (c : R) :
    (toPoly p).eval c = ∑ i ∈ Finset.range p.length, p.getD i 0 * c ^ i := by
  induction p with
  | nil => simp
  | cons a p ih =>
    rw [toPoly_cons, eval_add, eval_C, eval_mul, eval_X, ih, List.length_cons,
      Finset.sum_range_succ', Finset.mul_sum]
    simp only [List.getD_cons_succ, List.getD_cons_zero, pow_zero, mul_one, pow_succ]
    rw [add_comm]
    exact congrArg₂ _ (Finset.sum_congr rfl fun _ _ ↦ by ring) rfl

lemma getD_map_coord (p : List (NFK.NF f)) (k i : ℕ) :
    (p.map (coord f k)).getD i 0 = coord f k (p.getD i 0) := by
  rw [← coord_zero f k, List.getD_map]

/-- At a rational `r`, `p(r) = 0` exactly when every coordinate polynomial vanishes at `r`. -/
lemma eval_rat_iff (p : List (NFK.NF f)) (r : ℚ) :
    (toPoly p).eval (r : NFK.NF f) = 0 ↔
      ∀ k < f.length, (toPoly (p.map (coord f k))).eval r = 0 := by
  have e : (toPoly p).eval (r : NFK.NF f) =
      ∑ i ∈ Finset.range p.length, ((r ^ i : ℚ) : NFK.NF f) * p.getD i 0 := by
    rw [eval_toPoly_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by push_cast; ring
  rw [e, ratLin_eq_zero_iff]
  refine forall₂_congr fun k _ ↦ ?_
  rw [eval_toPoly_sum, List.length_map]
  refine Eq.congr_left (Finset.sum_congr rfl fun i _ ↦ ?_)
  rw [getD_map_coord, mul_comm]

/-- **`nfRatRoots` meets the specification.** -/
theorem nfRatRoots_spec (p : List (NFK.NF f)) (hp : toPoly p ≠ 0) (r : ℚ) :
    r ∈ nfRatRoots f p ↔ (toPoly p).eval (r : NFK.NF f) = 0 := by
  unfold nfRatRoots
  rw [List.mem_filter, decide_eq_true_iff, Kron.evalC_eq]
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨?_, h⟩⟩
  have hall := (eval_rat_iff f p r).mp h
  -- some coordinate polynomial is nonzero
  obtain ⟨k, hk, hk0⟩ : ∃ k < f.length, toPoly (p.map (coord f k)) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    apply hp
    ext i
    rw [coeff_toPoly, Polynomial.coeff_zero, eq_zero_iff_coord]
    intro k hk
    have := congrArg (fun P ↦ Polynomial.coeff P i) (hcon k hk)
    rw [coeff_toPoly, getD_map_coord, Polynomial.coeff_zero] at this
    exact this
  refine List.mem_flatMap.mpr ⟨k, List.mem_range.mpr hk, ?_⟩
  have e := toPoly_ofDecidableField (p.map (coord f k))
  rw [ratOps_ratRoots_spec _ (by rw [e]; exact hk0), e]
  simpa using hall k hk

end VerifiedRisch.Nf
