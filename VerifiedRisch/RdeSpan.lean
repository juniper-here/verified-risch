import VerifiedRisch.RdeDescent

/-!
# The ansatz as a combination of the basis `hsCode`

`y · Den(x) = Σ_{i<n} qᵢ(x) yⁱ` with `deg qᵢ ≤ E` says `y = Σ d_{ie} xᵉ yⁱ / Den` with
`d_{ie}` the coefficients of the `qᵢ` (`span_hs`), the combination of `hsCode` with constants
`dsOf q`.
-/

open Polynomial CPoly Differential

set_option linter.unusedSectionVars false

namespace VerifiedRisch

lemma toPoly_repl_one {α K : Type*} [Field K] [Differential K] {O : COps α} (M : CField α K O)
    (c : α) : ∀ i : ℕ, GPoly.toPoly M (List.replicate i O.zero ++ [c]) = C (M.sem c) * X ^ i
  | 0 => by simp
  | i + 1 => by
    rw [List.replicate_succ, List.cons_append, GPoly.toPoly_cons, toPoly_repl_one M c i, M.sem_zero, C_0, zero_add]
    ring

lemma combo_map_map {β R : Type*} [CommSemiring R] (c b : β → R) :
    ∀ l : List β, combo (l.map c) (l.map b) = (l.map fun x ↦ c x * b x).sum
  | [] => by simp
  | x :: l => by simp [combo_map_map c b l]

lemma combo_flatMap {β R : Type*} [CommSemiring R] (F G : β → List R)
    (hFG : ∀ x, (F x).length = (G x).length) :
    ∀ l : List β, combo (l.flatMap F) (l.flatMap G) = (l.map fun x ↦ combo (F x) (G x)).sum
  | [] => by simp
  | x :: l => by
    rw [List.flatMap_cons, List.flatMap_cons, combo_append _ _ (hFG x), combo_flatMap F G hFG l,
      List.map_cons, List.sum_cons]

lemma sum_range_list {R : Type*} [AddCommMonoid R] (g : ℕ → R) :
    ∀ n, ((List.range n).map g).sum = ∑ i ∈ Finset.range n, g i
  | 0 => by simp
  | n + 1 => by
    rw [List.range_succ, List.map_append, List.sum_append, sum_range_list g n,
      Finset.sum_range_succ]
    simp

namespace CurveBar

open Nf

variable {f : CPoly ℚ} [Fact (Irreducible (toPoly f))] {C0 : Curves.CurveProb (NFC.NF f)}

/-- The constants of the ansatz, from the numerators `qᵢ`. -/
def dsOf (hS : C0.shapeOK = true) (a : GPoly (GFrac (NFK.NF f)))
    (bs : List (GPoly (GFrac (NFK.NF f)))) (q : ℕ → (NFK.NF f)[X]) : List (NFK.NF f) :=
  (List.range C0.n).flatMap fun i ↦ (List.range (degE f C0 hS a bs + 1)).map fun e ↦ (q i).coeff e

lemma length_dsOf (hS : C0.shapeOK = true) (a : GPoly (GFrac (NFK.NF f)))
    (bs : List (GPoly (GFrac (NFK.NF f)))) (q : ℕ → (NFK.NF f)[X]) :
    (dsOf hS a bs q).length = (hsCode f C0 hS a bs).length := by
  simp [dsOf, hsCode, List.length_flatMap]

variable [Fact (Irreducible (FX f C0))] [Fact (FX f C0).Monic]

local notation "φ" => algebraMap (NFK.NF f)[X] (RatFunc (NFK.NF f))

lemma sem_basisCode (i e : ℕ) (den : GPoly (NFK.NF f)) :
    (ML f C0).sem (basisCode f i e den) =
      AdjoinRoot.of _ (φ (X ^ e) / φ (CPoly.toPoly den)) * AdjoinRoot.root _ ^ i := by
  rw [ML_sem, basisCode, toPoly_repl_one (MX f), map_mul, map_pow, AdjoinRoot.mk_C,
    AdjoinRoot.mk_X]
  congr 2
  change GFrac.sem (nfRischField f).M _ = _
  rw [GFrac.sem, toPoly_repl_one, toPoly_nfM, (nfRischField f).M.sem_one, C_1, one_mul]

lemma algebraMap_LC (c : NFK.NF f) :
    algebraMap (NFK.NF f) (LC f C0) c = AdjoinRoot.of _ (φ (C c)) := by
  rw [IsScalarTower.algebraMap_apply (NFK.NF f) (RatFunc (NFK.NF f)) (LC f C0),
    AdjoinRoot.algebraMap_eq, RatFunc.algebraMap_C, RatFunc.algebraMap_eq_C]

/-- **The ansatz is a combination of the basis.** -/
theorem span_hs (hS : C0.shapeOK = true) (a : GPoly (GFrac (NFK.NF f)))
    (bs : List (GPoly (GFrac (NFK.NF f)))) (y : LC f C0) (q : ℕ → (NFK.NF f)[X])
    (hq : ∀ i, (q i).natDegree ≤ degE f C0 hS a bs)
    (hD : CPoly.toPoly (denCode f C0 hS a bs) ≠ 0)
    (h : y * AdjoinRoot.of _ (φ (CPoly.toPoly (denCode f C0 hS a bs))) =
      ∑ i ∈ Finset.range C0.n, AdjoinRoot.of _ (φ (q i)) * AdjoinRoot.root _ ^ i) :
    y = combo ((dsOf hS a bs q).map (algebraMap (NFK.NF f) (LC f C0)))
      ((hsCode f C0 hS a bs).map (ML f C0).sem) := by
  set E := degE f C0 hS a bs
  set D := CPoly.toPoly (denCode f C0 hS a bs)
  have hd : AdjoinRoot.of (FX f C0) (φ D) ≠ 0 :=
    (map_ne_zero_iff _ (AdjoinRoot.of (FX f C0)).injective).2
      ((map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 hD)
  rw [dsOf, hsCode, List.map_flatMap, List.map_flatMap,
    combo_flatMap _ _ (fun i ↦ by simp), sum_range_list (fun i ↦ combo _ _)]
  rw [← mul_div_cancel_right₀ y hd, h, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [List.map_map, List.map_map, combo_map_map, sum_range_list]
  conv_lhs => rw [as_sum_range' (q i) (E + 1) (Nat.lt_succ_of_le (hq i))]
  rw [map_sum, map_sum, Finset.sum_mul, Finset.sum_div]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  simp only [Function.comp_apply]
  rw [sem_basisCode, algebraMap_LC, ← C_mul_X_pow_eq_monomial, map_mul, map_mul, map_div₀]
  change _ = _ * (_ / AdjoinRoot.of _ (φ D) * _)
  ring

lemma qbCode_ne (bs : List (GPoly (GFrac (NFK.NF f)))) : CPoly.toPoly (qbCode f bs) ≠ 0 := by
  rw [tp_qbCode]
  refine List.prod_ne_zero fun h ↦ ?_
  obtain ⟨b, -, hb⟩ := List.mem_map.1 h
  exact (comDen_probOf_ne f b).1 hb

variable (hS : C0.shapeOK = true) (habs : AbsIrr f C0)
  [Fact (Irreducible (FbarX f C0))] [Fact (FbarX f C0).Monic]

attribute [local instance] ρAlg

include habs in
lemma denCode_ne (a : GPoly (GFrac (NFK.NF f))) (bs : List (GPoly (GFrac (NFK.NF f)))) :
    CPoly.toPoly (denCode f C0 hS a bs) ≠ 0 := by
  intro h0
  have h1 := congrArg (Polynomial.map (algebraMap (NFK.NF f) (Kbar f))) h0
  rw [tp_denCode, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_pow, tp_discK_bar hS habs,
    tp_ddK_bar hS habs, Polynomial.map_zero] at h1
  have hQ : (CPoly.toPoly (qbCode f bs)).map (algebraMap (NFK.NF f) (Kbar f)) ≠ 0 :=
    (Polynomial.map_ne_zero_iff (algebraMap (NFK.NF f) (Kbar f)).injective).2 (qbCode_ne bs)
  have hR := (curveBar hS habs).discR_ne_zero
  exact mul_ne_zero hR (mul_ne_zero hQ (pow_ne_zero _ (mul_ne_zero (toPoly_D_ne a) hR))) h1

include habs in
/-- **Every solution of `y′ + a y = Σ cⱼ bⱼ` is a constant combination of the basis.** -/
theorem ansatz_LC (a : GPoly (GFrac (NFK.NF f))) (bs : List (GPoly (GFrac (NFK.NF f))))
    (cs : List (NFK.NF f)) (y : LC f C0)
    (hy : y′ + (ML f C0).sem a * y =
      combo (cs.map (algebraMap (NFK.NF f) (LC f C0))) (bs.map (ML f C0).sem)) :
    ∃ ds : List (NFK.NF f), ds.length = (hsCode f C0 hS a bs).length ∧
      y = combo (ds.map (algebraMap (NFK.NF f) (LC f C0))) ((hsCode f C0 hS a bs).map (ML f C0).sem) := by
  obtain ⟨Wz, hWn, hWd, heq⟩ := ansatz_bar hS habs a bs cs y hy
  obtain ⟨q, hq, hsum⟩ := descent_curve hS habs y _ Wz hWn heq
  refine ⟨dsOf hS a bs q, length_dsOf hS a bs q, span_hs hS a bs y q (fun i ↦ ?_)
    (denCode_ne hS habs a bs) hsum⟩
  rw [← natDegree_map_eq_of_injective (algebraMap (NFK.NF f) (Kbar f)).injective, hq]
  exact hWd i

end CurveBar

end VerifiedRisch
