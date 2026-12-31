import VerifiedRisch.FactorAlg
import VerifiedRisch.FactorScale
import VerifiedRisch.FactorZLift

/-!
# Factors over `ℚ`, found by modular factoring and certified

`facRat` factors with Kronecker's search, whose cost grows with the divisors of the values of the polynomial: for the
norms of degree `16` to `32` that Trager's method produces over a number field it does not finish. `facRatZ` gives the
same kind of answer (`FacCl`) faster: on the squarefree part, after a change of the variable that makes it monic with small integral coefficients
(`FactorScale`), it takes the certified factors of `Lift.facMonic`, and `facRat` only when that search fails.

`facRatZ_spec`: `facRatZ` is a factoriser over `ℚ`. The list it returns is monic and without repetitions, like `facRat`.
-/

open Polynomial

namespace VerifiedRisch

/-- The irreducible factors of a monic polynomial with integral coefficients or of degree one. -/
def liftFactors (p : CPoly ℚ) : Option (List (CPoly ℚ)) :=
  if p.length = 2 then some [p] else
  if p.all (·.den = 1) then (Lift.facMonic p.length (p.map Rat.num)).map (·.map fun f ↦ f.map ((↑) : ℤ → ℚ)) else none

/-- Factors over `ℚ` by modular factoring, certified; `facRat` when the search fails, as it does when `p` has a repeated factor. -/
def facRatCert (p : GPoly ℚ) : List (GPoly ℚ) :=
  let p := GPoly.trim ratOps.O p
  if 1 < p.length then match liftFactors p with
    | some l => (l.map monQ).dedup
    | none => facRat p
  else []

/-- **Factors over `ℚ`**: `facRatCert` on the squarefree part, after a change of the variable that makes the coefficients small. -/
def facRatZ : GPoly ℚ → List (GPoly ℚ) := facScaled scaling (facSqfree ratOps.O facRatCert)

lemma liftFactors_spec {p : CPoly ℚ} {l : List (CPoly ℚ)} (hp : p.length = 2 → (CPoly.toPoly p).natDegree = 1) (h : liftFactors p = some l) :
    (l.map CPoly.toPoly).prod = CPoly.toPoly p ∧ ∀ f ∈ l, Irreducible (CPoly.toPoly f) := by
  unfold liftFactors at h
  split_ifs at h with h1 h2
  · obtain rfl := Option.some.inj h
    simpa using irreducible_of_degree_eq_one ((degree_eq_iff_natDegree_eq_of_pos one_pos).2 (hp h1))
  · obtain ⟨m, hm, rfl⟩ := Option.map_eq_some_iff.1 h
    obtain ⟨a, b⟩ := Lift.facMonic_spec hm
    have e : ∀ f : CPoly ℤ, CPoly.toPoly (f.map ((↑) : ℤ → ℚ)) = (CPoly.toPoly f).map (algebraMap ℤ ℚ) := fun f ↦ CPoly.DegCert.toPoly_mapL (Int.castRingHom ℚ) f
    constructor
    · have : p = (p.map Rat.num).map ((↑) : ℤ → ℚ) := by
        rw [List.map_map]
        refine (List.map_id p).symm.trans (List.map_congr_left fun x hx ↦ ?_)
        exact ((Rat.den_eq_one_iff x).1 (of_decide_eq_true (List.all_eq_true.1 h2 x hx))).symm
      rw [this, e, ← a, Polynomial.map_list_prod, List.map_map, List.map_map]
      exact congrArg _ (List.map_congr_left fun f _ ↦ e f)
    · intro f hf
      obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hf
      rw [e]
      exact ((b g hg).1.irreducible_iff_irreducible_map_fraction_map).1 (b g hg).2

/-- The monic forms of irreducible factors whose product is `p`. -/
lemma monQ_facCl {p : GPoly ℚ} {l : List (CPoly ℚ)} (hirr : ∀ f ∈ l, Irreducible (CPoly.toPoly f))
    (hp : (l.map CPoly.toPoly).prod = CPoly.toPoly p) :
    (∀ q ∈ (l.map monQ).dedup, (CPoly.toPoly q).Monic ∧ Irreducible (CPoly.toPoly q) ∧ CPoly.toPoly q ∣ CPoly.toPoly p) ∧
      ∀ g : ℚ[X], g.Monic → Irreducible g → g ∣ CPoly.toPoly p → ∃ q ∈ (l.map monQ).dedup, CPoly.toPoly q = g := by
  classical
  refine ⟨fun q hq ↦ ?_, fun g hgm hgi hgd ↦ ?_⟩
  · obtain ⟨f, hf, rfl⟩ := List.mem_map.1 (List.mem_dedup.1 hq)
    have hi := hirr f hf
    have hmq := toPoly_monQ hi.ne_zero
    have hu : IsUnit (C (CPoly.toPoly f).leadingCoeff⁻¹) :=
      isUnit_C.2 (inv_ne_zero (leadingCoeff_ne_zero.2 hi.ne_zero)).isUnit
    refine ⟨hmq.2, ?_, ?_⟩
    · rw [hmq.1]; exact (irreducible_isUnit_mul hu).2 hi
    rw [hmq.1, ← hp]
    exact (hu.mul_left_dvd).2 (List.dvd_prod (List.mem_map_of_mem hf))
  · rw [← hp] at hgd
    obtain ⟨a, ha, hga⟩ := hgi.prime.exists_mem_multiset_dvd (s := ((l.map CPoly.toPoly : List ℚ[X]) :
      Multiset ℚ[X])) (by rwa [Multiset.prod_coe])
    obtain ⟨f, hf, rfl⟩ := List.mem_map.1 (Multiset.mem_coe.1 ha)
    have hi := hirr f hf
    have hmq := toPoly_monQ hi.ne_zero
    refine ⟨monQ f, List.mem_dedup.2 (List.mem_map_of_mem hf), ?_⟩
    refine eq_of_monic_of_associated hmq.2 hgm ?_
    rw [hmq.1]
    exact (associated_isUnit_mul_left_iff (isUnit_C.2
      (inv_ne_zero (leadingCoeff_ne_zero.2 hi.ne_zero)).isUnit)).2 (hgi.associated_of_dvd hi hga).symm

lemma facRatCert_spec : FacCl ratRischField.M facRatCert := by
  classical
  have hF := facRat_spec
  have hT : ∀ p : GPoly ℚ, CPoly.toPoly (GPoly.trim ratOps.O p) = CPoly.toPoly p := fun p ↦ by rw [← toPoly_rat, ← toPoly_rat, GPoly.toPoly_trim]
  -- the case split: a constant, the certified factors, or `facRat`
  have hcase : ∀ p : GPoly ℚ, facRatCert p = facRat (GPoly.trim ratOps.O p) ∨ ∃ l : List (CPoly ℚ), (∀ f ∈ l, Irreducible (CPoly.toPoly f)) ∧
      (l.map CPoly.toPoly).prod = CPoly.toPoly p ∧ facRatCert p = (l.map monQ).dedup := by
    intro p
    unfold facRatCert
    dsimp only
    split_ifs with h1
    · split
      · rename_i l hl
        obtain ⟨a, b⟩ := liftFactors_spec (fun h2 ↦ by
          rw [hT, ← toPoly_rat, (GPoly.natDegree_toPoly_of_trim_ne_nil ratRischField.M fun h ↦ by simp [h] at h2).1, h2]) hl
        exact Or.inr ⟨l, b, a.trans (hT p), rfl⟩
      · exact Or.inl rfl
    · refine Or.inl ?_
      have : GPoly.trim ratOps.O (GPoly.trim ratOps.O p) = GPoly.trim ratOps.O p := GPoly.trim_trim ..
      simp [facRat, h1, this]
  refine ⟨fun p q hq ↦ ?_, fun p q hq ↦ ?_, fun p q hq ↦ ?_, fun p hp0 g hgm hgi hgd ↦ ?_⟩
  all_goals rw [toPoly_rat] at *
  · rcases hcase p with h | ⟨l, hl, hpl, h⟩ <;> rw [h] at hq
    · simpa only [toPoly_rat] using hF.monic _ q hq
    · exact ((monQ_facCl hl hpl).1 q hq).1
  · rcases hcase p with h | ⟨l, hl, hpl, h⟩ <;> rw [h] at hq
    · simpa only [toPoly_rat] using hF.irr _ q hq
    · exact ((monQ_facCl hl hpl).1 q hq).2.1
  · rw [toPoly_rat]
    rcases hcase p with h | ⟨l, hl, hpl, h⟩ <;> rw [h] at hq
    · simpa only [toPoly_rat, hT] using hF.dvd _ q hq
    · exact ((monQ_facCl hl hpl).1 q hq).2.2
  · rcases hcase p with h | ⟨l, hl, hpl, h⟩ <;> rw [h]
    · exact hF.complete _ (by rwa [toPoly_rat, hT]) g hgm hgi (by rwa [toPoly_rat, hT])
    · simpa only [toPoly_rat] using (monQ_facCl hl hpl).2 g hgm hgi hgd

/-- **`facRatZ` is a factoriser over `ℚ`.** -/
theorem facRatZ_spec : FacCl ratRischField.M facRatZ := facScaled_spec _ (facSqfree_spec _ facRatCert_spec)

end VerifiedRisch
