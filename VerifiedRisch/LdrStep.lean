import VerifiedRisch.LdrInK

/-!
# The residue step lands in `K` (DESIGN D7)

Let `f = B / R + c` with `R` squarefree, every factor of `R` normal, `deg B < deg R`, and let `r`
be a residue polynomial: `R ∣ r R′ - B`. If `f` is of the form `G′ + q v′ / v` (`IsE`), then

* every irreducible `p ∣ R` divides `r - q_p` for a rational `q_p`, the residue of `f` at `p`
  (`res_rat_of_isE`);
* if `roots` lists every such `q_p` (without repeats), `m qᵢ = eᵢ` are integers and `g q` is a
  gcd of `r - q` and `R`, then `m f - V′ / V ∈ K` for `V = Π g(qᵢ) ^ eᵢ` (`res_step_const`).
-/

set_option linter.unusedSectionVars false

open Polynomial Differential

namespace VerifiedRisch

variable {K : Type*} [Field K] [Differential K] [Differential K[X]]
variable [Differential (RatFunc K)] [DifferentialAlgebra K[X] (RatFunc K)]

local notation "φ" => algebraMap K[X] (RatFunc K)
local notation "O" => regularAt (RatFunc K)

lemma mem_of_res_zero {p : K[X]} {hp : Prime p} {h : RatFunc K} (e : Res p hp h 0) :
    h ∈ O p hp := by
  simpa [Res] using e

lemma not_dvd_cofactor {p R₁ : K[X]} (hp : Irreducible p) (hsq : Squarefree (p * R₁)) :
    ¬p ∣ R₁ := fun ⟨s, hs⟩ ↦ hp.not_isUnit (hsq p ⟨s, by rw [hs]; ring⟩)

/-- **Residues are rational.** -/
theorem res_rat_of_isE [CharZero K] {B R r : K[X]} (hsq : Squarefree R)
    (hnorm : ∀ p : K[X], Irreducible p → p ∣ R → ¬p ∣ p′) (hr : R ∣ r * R′ - B) (c : K)
    (hE : IsE (RatFunc K) (φ B / φ R + φ (C c))) {p : K[X]} (hp : Irreducible p) (hpR : p ∣ R) :
    ∃ q : ℚ, Res p hp.prime (φ B / φ R) q ∧ p ∣ r - C (q : K) := by
  obtain ⟨R₁, rfl⟩ := hpR
  have hR₁ := not_dvd_cofactor hp hsq
  have hs : φ p * (φ B / φ (p * R₁) + φ (C c)) ∈ O p hp.prime := by
    have hp0 : φ p ≠ 0 := phi_ne_zero hp.ne_zero
    rw [mul_add, map_mul, show φ p * (φ B / (φ p * φ R₁)) = φ B / φ R₁ by field_simp, ← map_mul]
    exact add_mem (phi_div_mem hp.prime hR₁) (algebraMap_mem_regularAt _ _)
  obtain ⟨q, hq⟩ := res_isE hp.prime (hnorm p hp (dvd_mul_right p R₁)) hE hs
  have e := res_sub hp.prime hq (res_of_mem hp.prime (algebraMap_mem_regularAt hp.prime (C c)))
  rw [add_sub_cancel_right, sub_zero] at e
  exact ⟨q, e, res_dvd_sub hp.prime (hnorm p hp (dvd_mul_right p R₁)) hR₁ hr e⟩

/-- **A rational residue is a root of the residue polynomial.** -/
theorem res_rat_dvd {B R r : K[X]} (hsq : Squarefree R)
    (hnorm : ∀ p : K[X], Irreducible p → p ∣ R → ¬p ∣ p′) (hr : R ∣ r * R′ - B)
    (hrat : ∀ p : K[X], (hp : Irreducible p) → p ∣ R → ∃ q : ℚ, Res p hp.prime (φ B / φ R) q)
    {p : K[X]} (hp : Irreducible p) (hpR : p ∣ R) :
    ∃ q : ℚ, Res p hp.prime (φ B / φ R) q ∧ p ∣ r - C (q : K) := by
  obtain ⟨q, e⟩ := hrat p hp hpR
  obtain ⟨R₁, rfl⟩ := hpR
  exact ⟨q, e, res_dvd_sub hp.prime (hnorm p hp (dvd_mul_right p R₁)) (not_dvd_cofactor hp hsq)
    hr e⟩

/-- An element `G′ + q v′ / v` of the form `B / R + c` has rational residues. -/
theorem hrat_of_isE [CharZero K] {B R : K[X]} (hsq : Squarefree R)
    (hnorm : ∀ p : K[X], Irreducible p → p ∣ R → ¬p ∣ p′) (c : K)
    (hE : IsE (RatFunc K) (φ B / φ R + φ (C c))) :
    ∀ p : K[X], (hp : Irreducible p) → p ∣ R → ∃ q : ℚ, Res p hp.prime (φ B / φ R) q := by
  intro p hp hpR
  obtain ⟨R₁, rfl⟩ := hpR
  have hR₁ := not_dvd_cofactor hp hsq
  have hs : φ p * (φ B / φ (p * R₁) + φ (C c)) ∈ O p hp.prime := by
    have hp0 : φ p ≠ 0 := phi_ne_zero hp.ne_zero
    rw [mul_add, map_mul, show φ p * (φ B / (φ p * φ R₁)) = φ B / φ R₁ by field_simp, ← map_mul]
    exact add_mem (phi_div_mem hp.prime hR₁) (algebraMap_mem_regularAt _ _)
  obtain ⟨q, hq⟩ := res_isE hp.prime (hnorm p hp (dvd_mul_right p R₁)) hE hs
  have e := res_sub hp.prime hq (res_of_mem hp.prime (algebraMap_mem_regularAt hp.prime (C c)))
  rw [add_sub_cancel_right, sub_zero] at e
  exact ⟨q, e⟩

open Classical in
/-- The residues of `V′ / V` at a factor `p` of `R`, when `p` matches exactly one listed root. -/
lemma sum_indicator_roots {p R r : K[X]} (hp : Irreducible p) (roots : List ℚ)
    (hnd : roots.Nodup) (g : ℚ → K[X]) (e : ℚ → ℤ) (hg1 : ∀ q : ℚ, g q ∣ r - C (q : K))
    (hg3 : ∀ (q : ℚ) (d : K[X]), d ∣ r - C (q : K) → d ∣ R → d ∣ g q) (hpR : p ∣ R) {q : ℚ}
    (hq : q ∈ roots) (hpq : p ∣ r - C (q : K)) [CharZero K] :
    ((roots.map fun q ↦ (g q, e q)).map fun x ↦ (x.2 : K) * if p ∣ x.1 then 1 else 0).sum =
      e q := by
  have hiff : ∀ q', p ∣ g q' ↔ q' = q := fun q' ↦ ⟨fun h ↦ by
    by_contra hne
    have h1 : p ∣ C ((q : K) - q') := by
      have := dvd_sub (h.trans (hg1 q')) hpq
      rwa [sub_sub_sub_cancel_left, ← C_sub] at this
    exact hp.not_isUnit (isUnit_of_dvd_unit h1 (isUnit_C.mpr (Ne.isUnit (sub_ne_zero.mpr
      (fun h' ↦ hne (Rat.cast_injective h').symm))))),
    fun h ↦ h ▸ hg3 q p hpq hpR⟩
  rw [List.map_map]
  simp only [Function.comp_def, hiff, mul_ite, mul_one, mul_zero]
  rw [← List.sum_toFinset _ hnd, Finset.sum_ite_eq' roots.toFinset q]
  simp [List.mem_toFinset.mpr hq]

open Classical in
/-- **After the log part is removed, the element lies in `K`.** -/
theorem res_step_const [CharZero K]
    (hP : ∀ u : RatFunc K, u ≠ 0 → ∃ κ : K, IsProperFrac K (logDeriv u - φ (C κ)))
    {B R r : K[X]} (hR0 : R ≠ 0) (hsq : Squarefree R)
    (hnorm : ∀ p : K[X], Irreducible p → p ∣ R → ¬p ∣ p′) (hdeg : B.degree < R.degree)
    (hr : R ∣ r * R′ - B) (c : K)
    (hrat : ∀ p : K[X], (hp : Irreducible p) → p ∣ R → ∃ q : ℚ, Res p hp.prime (φ B / φ R) q)
    (roots : List ℚ) (hnd : roots.Nodup)
    (hroots : ∀ p : K[X], Irreducible p → p ∣ R → ∀ q : ℚ, p ∣ r - C (q : K) → q ∈ roots)
    (m : ℕ) (e : ℚ → ℤ) (he : ∀ q ∈ roots, (e q : K) = m * q)
    (g : ℚ → K[X]) (hg1 : ∀ q : ℚ, g q ∣ r - C (q : K)) (hg2 : ∀ q : ℚ, g q ∣ R)
    (hg3 : ∀ (q : ℚ) (d : K[X]), d ∣ r - C (q : K) → d ∣ R → d ∣ g q) :
    ∃ κ : K, (m : RatFunc K) * (φ B / φ R + φ (C c)) -
      logDeriv (zprodPhi (roots.map fun q ↦ (g q, e q))) = φ (C κ) := by
  set l := roots.map fun q ↦ (g q, e q)
  have hl0 : ∀ x ∈ l, x.1 ≠ 0 := fun x hx ↦ by
    obtain ⟨q, -, rfl⟩ := List.mem_map.mp hx
    exact fun h ↦ hR0 (zero_dvd_iff.mp (h ▸ hg2 q))
  have hV := zprodPhi_ne_zero l hl0
  have hmC : (m : RatFunc K) = φ (C (m : K)) := by simp
  obtain ⟨κ, hκ⟩ := eq_const_of_regular hP hR0 hdeg (m : K) _ hV fun p _ hp ↦ by
    have hpp : ∀ x ∈ l, ¬p * p ∣ x.1 := fun x hx h ↦ by
      obtain ⟨q, -, rfl⟩ := List.mem_map.mp hx
      exact hp.not_isUnit (hsq p (h.trans (hg2 q)))
    have eV := res_zprodPhi hp.prime l hl0 hpp
    by_cases hpR : p ∣ R
    · obtain ⟨q, eq, hpq⟩ := res_rat_dvd hsq hnorm hr hrat hp hpR
      have hq := hroots p hp hpR q hpq
      rw [sum_indicator_roots hp roots hnd g e hg1 hg3 hpR hq hpq, he q hq] at eV
      have := res_sub hp.prime (res_smul hp.prime (m : K) eq) eV
      exact mem_of_res_zero (res_congr hp.prime this (sub_self _))
    · have hz : (l.map fun x ↦ (x.2 : K) * if p ∣ x.1 then 1 else 0).sum = 0 := by
        refine List.sum_eq_zero fun y hy ↦ ?_
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
        obtain ⟨q, -, rfl⟩ := List.mem_map.mp hx
        simp only
        simp [show ¬p ∣ g q from fun h ↦ hpR (h.trans (hg2 q))]
      rw [hz] at eV
      exact sub_mem (mul_mem (algebraMap_mem_regularAt _ _) (phi_div_mem hp.prime hpR))
        (mem_of_res_zero eV)
  refine ⟨κ + m * c, ?_⟩
  rw [hmC, mul_add, sub_eq_add_neg, add_right_comm, ← sub_eq_add_neg, hκ, ← map_mul, ← C_mul,
    ← map_add, ← C_add]
