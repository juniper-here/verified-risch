import VerifiedRisch.Base
import VerifiedRisch.PolyPrdeSpec
import VerifiedRisch.KtRat

/-!
# Fields of constants as `RischField`s

Over a field `F` whose derivation is zero, integration, the parametric Risch equation, the
log-derivative test and integer roots need nothing but three operations on `F`: rational null
spaces (`rn`), rational roots (`rr`) and roots in `F` (`cr`). `constOps` builds the procedures
from them, and `constRischField` proves the procedures correct from the specifications of the
three operations.

* `integrate f`: `f` has an elementary antiderivative only when `f = 0`;
* `prde a bs`: `y′ + a y = Σ cᵢ bᵢ` is the linear equation `a y = Σ cᵢ bᵢ`;
* `logDerivRel f ws`: `n f = v′ / v + Σ cᵢ wᵢ` is `n f = Σ cᵢ wᵢ`, a rational null space;
* `intRoots`: the integers among the rational roots.
-/

universe u

open Polynomial Differential

namespace VerifiedRisch

set_option linter.unusedSectionVars false

variable {F : Type u} [Field F] [DecidableEq F] [CharZero F]

/-- The log-derivative test over a field of constants: a rational null vector of
`(f, -w₁, …, -wₖ)` with a nonzero first entry. -/
def constLdr (rn : ℕ → List (List F) → List (List ℚ)) (f : F) (ws : List F) :
    Option (ℤ × List ℚ × F) :=
  match (rn (ws.length + 1) [f :: ws.map Neg.neg]).find? (fun v ↦ v.getD 0 0 ≠ 0) with
  | some v => some (1, (List.range ws.length).map fun i ↦ v.getD (i + 1) 0 / v.getD 0 0, 1)
  | none => none

/-- The procedures over a field of constants. -/
def constOps (rn : ℕ → List (List F) → List (List ℚ)) (rr : List F → List ℚ)
    (cr : List F → List F) : RischOps F where
  O := COps.ofDecidableField F
  integrate f := if f = 0 then .elem 0 [] else .nonElem
  prde a bs := ([1], [bs.map Neg.neg ++ [a]])
  logDerivRel := constLdr rn
  intRoots p := (rr p).filterMap fun q ↦ if q.den = 1 then some q.num else none
  ratRoots := rr
  ratNull := rn
  cRoots := cr

variable [Differential F] (h0 : ∀ a : F, a′ = 0)

lemma toPoly_ofDecidableField' (p : List F) :
    GPoly.toPoly (CField.ofDecidableField F h0) p = CPoly.toPoly p := by
  induction p with
  | nil => rfl
  | cons a p ih => simp only [GPoly.toPoly_cons, CPoly.toPoly_cons, ih]; rfl

lemma ratApp_cons (N : ℕ) (a : F) (ρ : List F) (x : ℕ → ℚ) :
    ratApp (N + 1) (a :: ρ) x = a * (x 0 : F) + ratApp N ρ (fun j ↦ x (j + 1)) := by
  rw [ratApp, Finset.sum_range_succ', add_comm]
  simp [ratApp]

lemma ratApp_neg_ws (ws : List F) (x : ℕ → ℚ) :
    ratApp ws.length (ws.map Neg.neg) x = -∑ i ∈ Finset.range ws.length, (x i : F) * ws.getD i 0 := by
  rw [ratApp, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [List.getD_eq_getElem _ _ (by simpa using Finset.mem_range.mp hi),
    List.getD_eq_getElem _ _ (Finset.mem_range.mp hi)]
  simp only [List.getElem_map]; ring

variable (rn : ℕ → List (List F) → List (List ℚ)) (rr : List F → List ℚ) (cr : List F → List F)

include h0 in
/-- The log-derivative test over a field of constants meets its specification. -/
theorem constLdr_spec
    (hrn : ∀ N rows, RatNullSpec N (rows.map fun ρ ↦ ρ.map id) (rn N rows)) (f : F) (ws : List F) :
    LogDerivRelSpec f ws ((constLdr rn f ws).map fun r ↦ (r.1, r.2.1, r.2.2)) := by
  have hr := hrn (ws.length + 1) [f :: ws.map Neg.neg]
  simp only [List.map_id_fun, id, List.map_cons, List.map_nil] at hr
  obtain ⟨hsol, hspan⟩ := hr
  unfold constLdr
  split
  · rename_i v hv
    have hmem := List.mem_of_find?_eq_some hv
    have hv0 := List.find?_some hv
    have hv0' : v.getD 0 0 ≠ 0 := by simpa using hv0
    have h := hsol v hmem _ List.mem_cons_self
    rw [ratApp_cons, ratApp_neg_ws] at h
    refine ⟨one_ne_zero, by simp, one_ne_zero, ?_⟩
    rw [logDeriv_one, zero_add, Int.cast_one, one_mul, combo_eq_sum, List.map_map]
    try simp only [List.length_map, List.length_range]
    have e : ∀ i ∈ Finset.range ws.length,
        ((List.range ws.length).map ((fun c : ℚ ↦ (c : F)) ∘
          fun i ↦ v.getD (i + 1) 0 / v.getD 0 0)).getD i 0 * ws.getD i 0 =
        ((v.getD (i + 1) 0 : ℚ) : F) * ws.getD i 0 / ((v.getD 0 0 : ℚ) : F) := fun i hi ↦ by
      rw [getD_range_map' _ i _ 0 (Finset.mem_range.mp hi)]
      simp only [Function.comp_apply]; push_cast; ring
    rw [Finset.sum_congr rfl e, ← Finset.sum_div]
    have hc : ((v.getD 0 0 : ℚ) : F) ≠ 0 := by exact_mod_cast hv0'
    rw [eq_div_iff hc]
    linear_combination h
  · rename_i hnone
    rintro n cs v ⟨hn, hlen, -, hrel⟩
    rw [(logDeriv_eq_zero _).2 (h0 v), zero_add, combo_eq_sum] at hrel
    try simp only [List.length_map] at hrel
    let x : ℕ → ℚ := fun j ↦ if j = 0 then n else cs.getD (j - 1) 0
    have hx : ratApp (ws.length + 1) (f :: ws.map Neg.neg) x = 0 := by
      rw [ratApp_cons, ratApp_neg_ws]
      show f * ((n : ℚ) : F) + -∑ i ∈ Finset.range ws.length, ((cs.getD i 0 : ℚ) : F) * ws.getD i 0 = 0
      rw [mul_comm, Rat.cast_intCast, hrel, ← sub_eq_add_neg, sub_eq_zero]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi' : i < cs.length := hlen ▸ Finset.mem_range.mp hi
      rw [List.getD_eq_getElem _ _ (by simpa using hi'), List.getD_eq_getElem _ _ hi']
      simp
    obtain ⟨z, hz⟩ := hspan x (by simpa using hx)
    have h0x : (n : ℚ) = _ := hz 0 (Nat.succ_pos _)
    have hne : ∑ l ∈ Finset.range (rn (ws.length + 1) [f :: ws.map Neg.neg]).length,
        z l * ((rn (ws.length + 1) [f :: ws.map Neg.neg]).getD l []).getD 0 0 ≠ 0 := by
      rw [← h0x]; exact_mod_cast hn
    obtain ⟨l, hl, hl0⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    have hmem : (rn (ws.length + 1) [f :: ws.map Neg.neg]).getD l [] ∈
        rn (ws.length + 1) [f :: ws.map Neg.neg] := by
      rw [List.getD_eq_getElem _ _ (Finset.mem_range.mp hl)]; exact List.getElem_mem _
    have := List.find?_eq_none.mp hnone _ hmem
    simp only [ne_eq, decide_eq_true_eq, not_not] at this
    exact hl0 (by rw [this, mul_zero])

include h0 in
/-- Integer roots over a field of constants: the integers among the rational roots. -/
theorem constIntRoots_spec (p : List F)
    (hrr : ∀ r : ℚ, r ∈ rr p ↔ (CPoly.toPoly p).eval (r : F) = 0) (n : ℤ) :
    n ∈ (rr p).filterMap (fun q ↦ if q.den = 1 then some q.num else none) ↔
      (CPoly.toPoly p).eval (n : F) = 0 := by
  rw [List.mem_filterMap, ← Rat.cast_intCast (α := F), ← hrr]
  constructor
  · rintro ⟨q, hq, hqn⟩
    split_ifs at hqn with hd
    cases hqn
    rwa [← Rat.den_eq_one_iff q |>.mp hd] at hq
  · intro h
    exact ⟨n, h, by simp⟩

include h0 in
/-- **A field of constants is a `RischField`**, given rational null spaces, rational roots and
roots in the field. -/
def constRischField
    (hrn : ∀ N rows, RatNullSpec N (rows.map fun ρ ↦ ρ.map id) (rn N rows))
    (hrr : ∀ p : List F, CPoly.toPoly p ≠ 0 → ∀ r : ℚ, r ∈ rr p ↔ (CPoly.toPoly p).eval (r : F) = 0)
    (hcr : ∀ p : List F, CPoly.toPoly p ≠ 0 → ∀ c : F, c ∈ cr p ↔ (CPoly.toPoly p).eval c = 0) :
    RischField F (constOps rn rr cr) where
  M := CField.ofDecidableField F h0
  integrate_spec f := by
    simp only [constOps, CField.ofDecidableField, id]
    split_ifs with hf
    · simp only [IntSpec, List.map_nil, holds_nil_iff, h0, hf]
    · exact not_hasElementaryIntegral_of_deriv_eq_zero h0 hf
  prde_spec a bs := by
    intro y cs hlen _
    simp only [constOps, CField.ofDecidableField, List.map_id, List.map_cons, List.map_nil,
      List.mem_singleton, forall_eq] at hlen ⊢
    have hl : (bs.map Neg.neg).length = cs.length := by simpa using hlen.symm
    constructor
    · intro h
      refine ⟨[y], rfl, by simp [h0], by simp, ?_⟩
      rw [combo_append _ _ hl, combo_map_neg, combo_comm bs cs, ← h, h0]
      simp
    · rintro ⟨ds, hds, -, hy, hrow⟩
      obtain ⟨d, rfl⟩ : ∃ d, ds = [d] := by
        match ds, hds with
        | [d], _ => exact ⟨d, rfl⟩
      rw [combo_append _ _ hl, combo_map_neg, combo_comm bs cs] at hrow
      simp only [combo_cons, id, mul_one, combo_nil_left, add_zero] at hy hrow
      rw [h0, hy]
      simp only [id]
      linear_combination hrow
  ldrOk _ := True
  ldrOk_add _ _ _ _ := trivial
  ldrOk_csmul _ _ _ _ := trivial
  ldrOk_deriv _ := trivial
  ldrOk_logDeriv _ := trivial
  logDerivRel_spec f ws _ := by
    have := constLdr_spec h0 rn hrn f ws
    simpa [constOps, CField.ofDecidableField] using this
  intRoots_spec p _ hp n := by
    dsimp only [constOps] at hp ⊢
    rw [toPoly_ofDecidableField' h0] at hp ⊢
    exact constIntRoots_spec h0 rr p (hrr p hp) n
  ratRoots_spec p hp r := by
    dsimp only [constOps] at hp ⊢
    rw [toPoly_ofDecidableField' h0] at hp ⊢
    exact hrr p hp r
  ratNull_spec N rows := hrn N rows
  cRoots_spec p _ hp := by
    dsimp only [constOps] at hp ⊢
    rw [toPoly_ofDecidableField' h0] at hp ⊢
    exact ⟨fun u hu ↦ ⟨h0 _, (hcr p hp u).mp hu⟩, fun c _ hc ↦ ⟨c, (hcr p hp c).mpr hc, rfl⟩⟩

end VerifiedRisch
