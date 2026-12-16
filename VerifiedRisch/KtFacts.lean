import VerifiedRisch.KtCode
import VerifiedRisch.ExpIntegrate

/-!
# Facts about the pieces of `prdeKt`

What the parametric Risch equation over `K(t)` needs about its own pieces: `t′`, powers and
common denominators of codes, constants of `K(t)` (images of constants of `K`), and how the
linear forms of `prdeKt` read over `K(t)`.
-/

universe u

open Polynomial Differential

namespace VerifiedRisch

variable {α : Type*} {O : COps α} {K : Type u} [Field K] [Differential K] (M : CField α K O)

local notation "tp" => GPoly.toPoly M
local notation "φ" => algebraMap K[X] (RatFunc K)
local notation "ι" => algebraMap K (RatFunc K)

lemma toPoly_ktW (exp : Bool) (η : α) :
    tp (ktW O exp η) = C (M.sem (ktW0 O exp η)) + C (M.sem (ktW1 O exp η)) * X := by
  cases exp <;> simp [ktW, ktW0, ktW1, M.sem_zero]

lemma toPoly_gpow (p : GPoly α) (k : ℕ) : tp (gpow O p k) = tp p ^ k := by
  induction k with
  | zero => simp [gpow, M.sem_one]
  | succ k ih => simp [gpow, ih, pow_succ]

omit [Differential K] in
lemma φ_C (a : K) : φ (C a) = ι a := by
  simp [RatFunc.algebraMap_C, RatFunc.algebraMap_eq_C]

/-- One step of `comDen`: `H' = u g`, `d = v g` with `g = gcd(d, H') ≠ 0`. -/
lemma comDen_step (d H : GPoly α) (hd : tp d ≠ 0) :
    tp (GPoly.gcd O d H) ≠ 0 ∧ tp H = tp (GPoly.div O H (GPoly.gcd O d H)) * tp (GPoly.gcd O d H) ∧
      tp d = tp (GPoly.div O d (GPoly.gcd O d H)) * tp (GPoly.gcd O d H) := by
  have hg := GPoly.egcd_dvd M d H
  rw [← GPoly.toPoly_gcd] at hg
  have hg0 : tp (GPoly.gcd O d H) ≠ 0 := fun h ↦ hd (zero_dvd_iff.1 (h ▸ hg.1))
  exact ⟨hg0, GPoly.div_mul_of_dvd M H _ hg0 hg.2, GPoly.div_mul_of_dvd M d _ hg0 hg.1⟩

/-- **A common denominator.** -/
lemma comDen_spec (bs : List (GFrac α)) (hd : ∀ b ∈ bs, tp b.2 ≠ 0) :
    tp (comDen O bs).1 ≠ 0 ∧ (comDen O bs).2.length = bs.length ∧
      bs.map (GFrac.sem M) = (comDen O bs).2.map fun G ↦ φ (tp G) / φ (tp (comDen O bs).1) := by
  induction bs with
  | nil => simp [comDen, M.sem_one]
  | cons b bs ih =>
    obtain ⟨h0, hl, hm⟩ := ih fun c hc ↦ hd c (List.mem_cons_of_mem _ hc)
    have hb := hd b List.mem_cons_self
    obtain ⟨hg0, hu, hv⟩ := comDen_step M b.2 (comDen O bs).1 hb
    set g := GPoly.gcd O b.2 (comDen O bs).1
    set u := GPoly.div O (comDen O bs).1 g
    set v := GPoly.div O b.2 g
    have hu0 : tp u ≠ 0 := fun h ↦ h0 (by rw [hu, h, zero_mul])
    have hv0 : tp v ≠ 0 := fun h ↦ hb (by rw [hv, h, zero_mul])
    have hφb : φ (tp b.2) ≠ 0 := RatFunc.algebraMap_ne_zero hb
    have hφu : φ (tp u) ≠ 0 := RatFunc.algebraMap_ne_zero hu0
    have hφv : φ (tp v) ≠ 0 := RatFunc.algebraMap_ne_zero hv0
    have hφH : φ (tp (comDen O bs).1) ≠ 0 := RatFunc.algebraMap_ne_zero h0
    have hL : φ (tp b.2) * φ (tp u) = φ (tp v) * φ (tp (comDen O bs).1) := by
      rw [← map_mul, ← map_mul, hu, hv]; ring_nf
    refine ⟨?_, ?_, ?_⟩
    · simp only [comDen, GPoly.toPoly_mul]; exact mul_ne_zero hb hu0
    · simp [comDen, hl]
    · rw [List.map_cons, hm]
      simp only [comDen, List.map_cons, List.map_map, GFrac.sem, GPoly.toPoly_mul, map_mul,
        List.cons.injEq]
      refine ⟨(mul_div_mul_right _ _ hφu).symm, List.map_congr_left fun G _ ↦ ?_⟩
      simp only [Function.comp, GPoly.toPoly_mul, map_mul]
      change _ = φ (tp v) * φ (tp G) / (φ (tp b.2) * φ (tp u))
      rw [hL, mul_div_mul_left _ _ hφv]

/-- **Constants of `K(t)`** come from constants of `K`, when `K(t)` has no new constants. -/
lemma const_preimage (v : K[X])
    (hconst : letI := ratFuncOfDeriv v
      ∀ a : RatFunc K, a′ = 0 → a ∈ Set.range (algebraMap K (RatFunc K))) :
    letI := ratFuncOfDeriv v
    ∀ c : RatFunc K, c′ = 0 → ∃ κ : K, κ′ = 0 ∧ c = ι κ := by
  let _ := ratFuncOfDeriv v
  have _ := differentialAlgebra_ratFuncOfDeriv v
  intro c hc
  obtain ⟨κ, rfl⟩ := hconst c hc
  refine ⟨κ, ?_, rfl⟩
  rw [DifferentialAlgebra.deriv_algebraMap] at hc
  exact (algebraMap K (RatFunc K)).injective (hc.trans (map_zero _).symm)

lemma const_preimage_list (v : K[X])
    (hconst : letI := ratFuncOfDeriv v
      ∀ a : RatFunc K, a′ = 0 → a ∈ Set.range (algebraMap K (RatFunc K))) :
    letI := ratFuncOfDeriv v
    ∀ cs : List (RatFunc K), (∀ c ∈ cs, c′ = 0) →
      ∃ κ : ℕ → K, (∀ p, (κ p)′ = 0) ∧ ∀ p, cs.getD p 0 = ι (κ p) := by
  let _ := ratFuncOfDeriv v
  intro cs hcs
  choose κ hκ using fun p ↦ const_preimage v hconst (cs.getD p 0) (deriv_getD_eq_zero cs hcs p)
  exact ⟨κ, fun p ↦ (hκ p).1, fun p ↦ (hκ p).2⟩

omit [Differential K] in
/-- A combination of fractions over one denominator `D`. -/
lemma combo_frac (Ps : List K[X]) (D : K[X]) (xs : List (RatFunc K)) (κ : ℕ → K)
    (hκ : ∀ i < Ps.length, xs.getD i 0 = ι (κ i)) :
    combo xs (Ps.map fun P ↦ φ P / φ D) =
      φ (∑ i ∈ Finset.range Ps.length, C (κ i) * Ps.getD i 0) / φ D := by
  rw [combo_eq_dotN _ _ Ps.length (by simp), dotN, map_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Finset.mem_range] at hi
  rw [hκ i hi, List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map,
    List.getD_eq_getElem _ _ hi, map_mul, φ_C]
  ring

lemma getD_map_ι_sem (ρ : List α) (k : ℕ) :
    (ρ.map fun a ↦ ι (M.sem a)).getD k 0 = ι (M.sem (ρ.getD k O.zero)) := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getD_eq_getElem?_getD]
  cases ρ[k]? <;> simp [M.sem_zero]

/-- A linear form over `K`, read over `K(t)` at constant arguments. -/
lemma combo_map_sem (ρ : List α) (xs : List (RatFunc K)) (κ : ℕ → K)
    (hκ : ∀ p, xs.getD p 0 = ι (κ p)) :
    combo (ρ.map fun a ↦ ι (M.sem a)) xs = ι (ev M ρ κ) := by
  rw [combo_eq_dotN _ _ (max xs.length ρ.length) (le_max_left _ _), dotN,
    ev_eq_sum M ρ κ _ (le_max_right _ _), map_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [getD_map_ι_sem, hκ, map_mul]

/-- The `p`-th solution polynomial `Wₚ`: the `p`-th coordinates of the coefficient forms. -/
lemma polyOf_eq_sum (qs : List (List α)) (π : ℕ → K) (L : ℕ) (hL : ∀ ρ ∈ qs, ρ.length ≤ L) :
    polyOf M qs π = ∑ q ∈ Finset.range L, C (π q) * tp (qs.map fun ρ ↦ ρ.getD q O.zero) := by
  ext l
  rw [coeff_polyOf, finsetSum_coeff]
  have hlen : (qs.getD l []).length ≤ L := by
    rw [List.getD_eq_getElem?_getD]
    cases h : qs[l]? with
    | none => simp
    | some ρ => exact hL ρ (List.mem_of_getElem? h)
  rw [ev_eq_sum M _ π L hlen]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [coeff_C_mul, coeff_toPoly_sem, mul_comm]
  congr 2
  rw [List.getD_eq_getElem?_getD (l := List.map _ qs), List.getElem?_map,
    List.getD_eq_getElem?_getD (l := qs)]
  cases qs[l]? <;> simp

end VerifiedRisch
