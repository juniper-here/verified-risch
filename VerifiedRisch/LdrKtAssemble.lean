import VerifiedRisch.LdrKtCode
import VerifiedRisch.LdrLift

/-!
# The log-derivative test over `K(t)`: the pieces of soundness (DESIGN D7)

* `ldrQR_spec`: `D = R Q` with `Q = gcd(D, D′)`, both nonzero;
* `ldrOk_of_isEC`: an element of `K` of the form `G′ + Σ cᵢ vᵢ′ / vᵢ` (constant `cᵢ`) over `K(t)`
  is in `K`'s class, when `t`'s own `η` is (Liouville, `ekc_prim`, `ekc_exp`);
* `ldrAssemble_sem`: the answer assembled from the residue steps and `K`'s answer is a relation.
-/

open Polynomial Differential

namespace VerifiedRisch

variable {α : Type*} {O : COps α} {K : Type*} [Field K] [Differential K] (M : CField α K O)

local notation "tp" => GPoly.toPoly M
local notation "φ" => algebraMap K[X] (RatFunc K)
local notation "ι" => algebraMap K (RatFunc K)

lemma ldrQR_spec (D : GPoly α) (hD : tp D ≠ 0) :
    tp (ldrQ O D) ≠ 0 ∧ tp (ldrR O D) ≠ 0 ∧ tp D = tp (ldrR O D) * tp (ldrQ O D) := by
  have hQd : tp (ldrQ O D) ∣ tp D := by
    rw [ldrQ, GPoly.toPoly_gcd]; exact (GPoly.egcd_dvd M _ _).1
  have hQ : tp (ldrQ O D) ≠ 0 := fun h ↦ hD (by rwa [h, zero_dvd_iff] at hQd)
  have hRQ := GPoly.div_mul_of_dvd M D (ldrQ O D) hQ hQd
  refine ⟨hQ, fun h ↦ hD ?_, hRQ⟩
  rw [hRQ]; exact mul_eq_zero_of_left h _

/-- The `t′` polynomial of a level, at a primitive level. -/
lemma toPoly_ktW_prim (η : α) : tp (ktW O false η) = C (M.sem η) := by
  simp [ktW]

/-- The `t′` polynomial of a level, at an exponential level. -/
lemma toPoly_ktW_exp (η : α) : tp (ktW O true η) = C (M.sem η) * X := by
  simp [ktW, M.sem_zero]

/-- The polynomials and exponents of a product code. -/
noncomputable def tpl (l : List (GPoly α × ℤ)) : List (K[X] × ℤ) := l.map fun x ↦ (tp x.1, x.2)

lemma tpl_zscale (k : ℤ) (l : List (GPoly α × ℤ)) :
    tpl M (zscale k l) = (tpl M l).map fun x ↦ (x.1, k * x.2) := by
  simp [tpl, zscale]

lemma tpl_append (l₁ l₂ : List (GPoly α × ℤ)) : tpl M (l₁ ++ l₂) = tpl M l₁ ++ tpl M l₂ := by
  simp [tpl]

lemma tpl_flatMap (k : ℕ) (g : ℕ → List (GPoly α × ℤ)) :
    tpl M ((List.range k).flatMap g) = (List.range k).flatMap fun l ↦ tpl M (g l) := by
  simp [tpl, List.map_flatMap]

variable [CharZero K]

omit [CharZero K] in
lemma ldSum_eq [Differential (RatFunc K)] (l : List (K[X] × ℤ)) (h : ∀ x ∈ l, x.1 ≠ 0) :
    ldSum l = logDeriv (zprodPhi l) := (logDeriv_zprodPhi l h).symm


/-- `ldrOk` is closed under finite sums. -/
lemma ldrOk_sum {P : RischOps α} (RF : RischField K P) {γ : Type*} (s : Finset γ) (f : γ → K)
    (h : ∀ i ∈ s, RF.ldrOk (f i)) : RF.ldrOk (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using RF.ldrOk_deriv 0
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact RF.ldrOk_add _ _ (h a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

/-- **Down to `K`'s class.** -/
lemma ldrOk_of_isEC {P : RischOps α} (RF : RischField K P) (exp : Bool) (η : α)
    (hconst : letI := ratFuncOfDeriv (GPoly.toPoly RF.M (ktW P.O exp η))
      ∀ a : RatFunc K, a′ = 0 → a ∈ Set.range (algebraMap K (RatFunc K)))
    (hη : RF.ldrOk (RF.M.sem η)) (a : K)
    (h : letI := ratFuncOfDeriv (GPoly.toPoly RF.M (ktW P.O exp η))
      IsEC (RatFunc K) (algebraMap K (RatFunc K) a)) : RF.ldrOk a := by
  have hsum : ∀ (n : ℕ) (κ e : Fin n → K), (∀ i, (κ i)′ = 0) →
      RF.ldrOk (∑ i, κ i * logDeriv (e i)) := fun n κ e hκ ↦
    ldrOk_sum RF _ _ fun i _ ↦ RF.ldrOk_csmul _ _ (hκ i) (RF.ldrOk_logDeriv _)
  cases exp with
  | false =>
    obtain ⟨n, κ, e, c₀, d, hκ, -, hc₀, rfl⟩ :=
      ekc_prim (RF.M.sem η) _ (toPoly_ktW_prim RF.M η) hconst a h
    exact RF.ldrOk_add _ _ (RF.ldrOk_add _ _ (hsum n κ e hκ) (RF.ldrOk_csmul _ _ hc₀ hη))
      (RF.ldrOk_deriv d)
  | true =>
    obtain ⟨n, κ, e, c₀, d, hκ, -, hc₀, rfl⟩ :=
      ekc_exp (RF.M.sem η) _ (toPoly_ktW_exp RF.M η) hconst a h
    exact RF.ldrOk_add _ _ (RF.ldrOk_add _ _ (hsum n κ e hκ) (RF.ldrOk_csmul _ _ hc₀ hη))
      (RF.ldrOk_deriv d)

section Assemble

variable [Differential (RatFunc K)] [DifferentialAlgebra K (RatFunc K)]

/-- **The assembled answer is a relation**, given the residue steps and `K`'s relation. -/
theorem ldrAssemble_sem (exp : Bool) (η : α) (nws : ℕ) (y0 : List ℚ) (bls : List (List ℚ))
    (r0 : α × ℕ × List (GPoly α × ℤ)) (rs : List (α × ℕ × List (GPoly α × ℤ)))
    (n' : ℤ) (cs' : List ℚ) (v' : α) (f' : RatFunc K) (w' : ℕ → RatFunc K)
    (hX : exp = true → logDeriv (φ X) = ι (M.sem η))
    (hm0 : r0.2.1 ≠ 0) (hge0 : ∀ x ∈ r0.2.2, tp x.1 ≠ 0)
    (hgel : ∀ l < rs.length, ∀ x ∈ (rs.getD l (O.zero, 1, [])).2.2, tp x.1 ≠ 0)
    (hv' : M.sem v' ≠ 0) (hn' : n' ≠ 0) (hlen : rs.length + (if exp then 1 else 0) ≤ cs'.length)
    (h0 : ι (M.sem r0.1) = r0.2.1 * (f' + ∑ i ∈ Finset.range nws,
      (y0.getD (i + 1) 0 : RatFunc K) * w' i) - logDeriv (zprodPhi (tpl M r0.2.2)))
    (hl : ∀ l < rs.length, ι (M.sem (rs.getD l (O.zero, 1, [])).1) =
      (rs.getD l (O.zero, 1, [])).2.1 * ∑ i ∈ Finset.range nws,
        ((bls.getD l []).getD (i + 1) 0 : RatFunc K) * w' i -
        logDeriv (zprodPhi (tpl M (rs.getD l (O.zero, 1, [])).2.2)))
    (hrel : (n' : K) * M.sem r0.1 = logDeriv (M.sem v') + ∑ l ∈ Finset.range rs.length,
      (cs'.getD l 0 : K) * M.sem (rs.getD l (O.zero, 1, [])).1 +
      (if exp then (cs'.getD rs.length 0 : K) * M.sem η else 0)) :
    (ldrAssemble O exp nws y0 bls r0 rs n' cs' v').1 ≠ 0 ∧ (ldrAssemble O exp nws y0 bls r0 rs n' cs' v').2.1.length = nws ∧ GFrac.sem M (ldrAssemble O exp nws y0 bls r0 rs n' cs' v').2.2 ≠ 0 ∧
      ((ldrAssemble O exp nws y0 bls r0 rs n' cs' v').1 : RatFunc K) * f' = logDeriv (GFrac.sem M (ldrAssemble O exp nws y0 bls r0 rs n' cs' v').2.2) +
        ∑ i ∈ Finset.range nws, (((ldrAssemble O exp nws y0 bls r0 rs n' cs' v').2.1.getD i 0 : ℚ) : RatFunc K) * w' i := by
  set dflt : α × ℕ × List (GPoly α × ℤ) := (O.zero, 1, [])
  set L := denLcm cs' with hLdef
  set k := rs.length with hk
  have hden : ∀ l < k + (if exp then 1 else 0), (cs'.getD l 0).den ∣ L := fun l hl' ↦ by
    rw [List.getD_eq_getElem _ _ (by omega)]
    exact den_dvd_denLcm (List.getElem_mem _)
  have hnum : ∀ l < k + (if exp then 1 else 0), ((((L : ℚ) * cs'.getD l 0).num : ℤ) : RatFunc K) =
      (L : RatFunc K) * (cs'.getD l 0 : RatFunc K) := fun l hl' ↦ num_mul_eq (hden l hl')
  set big := zscale (L * n') r0.2.2 ++
    (List.range k).flatMap (fun l ↦ zscale (-((L : ℚ) * cs'.getD l 0).num) (rs.getD l dflt).2.2) ++
    [([v'], (L : ℤ))] ++
    (if exp then [([O.zero, O.one], ((L : ℚ) * cs'.getD k 0).num)] else []) with hbig
  have hA : (ldrAssemble O exp nws y0 bls r0 rs n' cs' v') = ((L : ℤ) * n' * r0.2.1, (List.range nws).map fun i ↦ (L : ℚ) *
      (∑ l ∈ Finset.range k, cs'.getD l 0 * (rs.getD l dflt).2.1 * (bls.getD l []).getD (i + 1) 0 -
        n' * r0.2.1 * y0.getD (i + 1) 0), zcode O big) := rfl
  have hv'p : tp [v'] = C (M.sem v') := by simp
  have hXp : tp [O.zero, O.one] = X := by simp [M.sem_zero, M.sem_one]
  have hnz : ∀ x ∈ tpl M big, x.1 ≠ 0 := by
    intro x hx
    simp only [hbig, tpl_append, tpl_zscale, tpl_flatMap, List.mem_append, List.mem_map,
      List.mem_flatMap, List.mem_range] at hx
    rcases hx with ((⟨y, hy, rfl⟩ | ⟨l, hl', y, hy, rfl⟩) | hx) | hx
    · obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy; exact hge0 z hz
    · obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy; exact hgel l hl' z hz
    · simp [tpl] at hx; rw [hx]; simpa using hv'
    · cases exp <;> simp [tpl] at hx; rw [hx]; simp [M.sem_zero, M.sem_one]
  have hsem : GFrac.sem M (ldrAssemble O exp nws y0 bls r0 rs n' cs' v').2.2 = zprodPhi (tpl M big) := by rw [hA]; exact sem_zcode M big
  refine ⟨?_, by rw [hA]; simp, ?_, ?_⟩
  · rw [hA]; exact mul_ne_zero (mul_ne_zero (by exact_mod_cast denLcm_ne_zero cs') hn')
      (by exact_mod_cast hm0)
  · rw [hsem]; exact zprodPhi_ne_zero _ hnz
  have hge0' : ∀ x ∈ tpl M r0.2.2, x.1 ≠ 0 := fun x hx ↦ by
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hx; exact hge0 z hz
  have hgel' : ∀ l < k, ∀ x ∈ tpl M (rs.getD l dflt).2.2, x.1 ≠ 0 := fun l hl' x hx ↦ by
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hx; exact hgel l hl' z hz
  have hld : ldSum (tpl M big) =
      ((L * n' : ℤ) : RatFunc K) * logDeriv (zprodPhi (tpl M r0.2.2)) +
      ∑ l ∈ Finset.range k, (-((L : ℚ) * cs'.getD l 0) : RatFunc K) *
        logDeriv (zprodPhi (tpl M (rs.getD l dflt).2.2)) +
      (L : RatFunc K) * ι (logDeriv (M.sem v')) +
      (((L : ℚ) * (if exp then cs'.getD k 0 else 0) : ℚ) : RatFunc K) * ι (M.sem η) := by
    simp only [hbig, tpl_append, tpl_zscale, tpl_flatMap, ldSum_append, ldSum_scale,
      ldSum_flatMap, ldSum_eq _ hge0']
    congr 1
    · congr 1
      · congr 1
        refine Finset.sum_congr rfl fun l hl' ↦ ?_
        have hl'' := Finset.mem_range.mp hl'
        rw [ldSum_eq _ (hgel' l hl''), Int.cast_neg, hnum l (by omega)]
        push_cast; ring
      · simp only [ldSum, tpl, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
          hv'p, phi_C, Differential.logDeriv_algebraMap, Int.cast_natCast]
    · cases exp
      · simp [ldSum, tpl]
      · simp only [ite_true, ldSum, tpl, List.map_cons, List.map_nil, List.sum_cons,
          List.sum_nil, add_zero, hXp, hX rfl, hnum k (by simp)]
        push_cast; ring
  have hrel' : (n' : RatFunc K) * ι (M.sem r0.1) = ι (logDeriv (M.sem v')) +
      ∑ l ∈ Finset.range k, (cs'.getD l 0 : RatFunc K) * ι (M.sem (rs.getD l dflt).1) +
      ((if exp then cs'.getD k 0 else 0 : ℚ) : RatFunc K) * ι (M.sem η) := by
    have h2 := congrArg ι hrel
    simp only [map_add, map_mul, map_intCast, map_sum, map_ratCast] at h2
    rw [h2]
    cases exp <;> simp
  have key := assemble_eq nws k f' w' (fun j ↦ y0.getD j 0) (fun l j ↦ (bls.getD l []).getD j 0)
    r0.2.1 (fun l ↦ (rs.getD l dflt).2.1) (ι (M.sem r0.1)) (logDeriv (zprodPhi (tpl M r0.2.2)))
    (ι (logDeriv (M.sem v'))) (ι (M.sem η)) (fun l ↦ ι (M.sem (rs.getD l dflt).1))
    (fun l ↦ logDeriv (zprodPhi (tpl M (rs.getD l dflt).2.2))) (fun l ↦ cs'.getD l 0)
    (if exp then cs'.getD k 0 else 0) n' L h0 hl hrel'
  rw [hsem, hA]
  dsimp only
  rw [logDeriv_zprodPhi _ hnz]
  change _ = ldSum (tpl M big) + _
  have hcs : ∑ i ∈ Finset.range nws, ((((List.range nws).map fun i ↦ (L : ℚ) *
      (∑ l ∈ Finset.range k, cs'.getD l 0 * (rs.getD l dflt).2.1 * (bls.getD l []).getD (i + 1) 0 -
        n' * r0.2.1 * y0.getD (i + 1) 0)).getD i 0 : ℚ) : RatFunc K) * w' i =
      ∑ i ∈ Finset.range nws, ((((L : ℚ) * (∑ l ∈ Finset.range k, cs'.getD l 0 *
        (rs.getD l dflt).2.1 * (bls.getD l []).getD (i + 1) 0 - n' * r0.2.1 * y0.getD (i + 1) 0))
          : ℚ) : RatFunc K) * w' i :=
    Finset.sum_congr rfl fun i hi ↦ by rw [getD_range_map' nws i _ 0 (Finset.mem_range.mp hi)]
  rw [hld, hcs]
  linear_combination key

end Assemble

end VerifiedRisch
