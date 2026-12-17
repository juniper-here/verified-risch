import VerifiedRisch.R2AnsCode
import VerifiedRisch.R2ToW
import VerifiedRisch.R2InfDeg
import VerifiedRisch.WDeg

/-!
# The right-hand side at infinity

`intInf_rhs`: for `G = Σ cₘ gₘ` (`cₘ ∈ K`), `t^{-wg} G` is integral at infinity, `wg` the weighted
degree `rdeBounds` computes from the coordinates `toW` gives, as soon as each `t^{eᵢ} wᵢ` is
(`intInf_basis`).
-/

open Polynomial Differential

set_option linter.unusedSectionVars false

namespace VerifiedRisch.R2

open GPoly Ech

section Sum

variable {K : Type*} [Field K] {E : Type*} [Field E] [Algebra K[X] E] [FaithfulSMul K[X] E]

/-- `t^{deg q} / q` has no pole at infinity. -/
lemma pow_div_mem_infRing {q : K[X]} (hq : q ≠ 0) :
    tE K E ^ q.natDegree / algebraMap K[X] E q ∈ infRing K E := by
  have hc : (reflect q.natDegree q).coeff 0 ≠ 0 := by
    rw [coeff_reflect, revAt_le (Nat.zero_le _), Nat.sub_zero]
    exact leadingCoeff_ne_zero.2 hq
  have h := inv_zMap_mem_infRing (K := K) (E := E) hc
  rwa [← zMap_reflect q.natDegree q le_rfl, div_mul_cancel_right₀ (pow_ne_zero _ tE_ne_zero)]

end Sum

variable {α K : Type*} [Field K] [Differential K] {O : COps α} (M : CField α K O)
variable {L : Type*} [Field L] [Algebra K[X] L] [FaithfulSMul K[X] L] {θ : L} {k : ℕ}

local notation "tp" => GPoly.toPoly M
local notation "alg" => algebraMap K[X] L

/-- **One right-hand side at infinity**: `x = Σ (pᵢ / q) wᵢ` with `deg pᵢ − eᵢ − deg q ≤ w`
has `t^{-w} x` integral at infinity. -/
lemma intInf_esem (o : Ord α) (es : List ℤ)
    (hw : ∀ i < k + 1, IntInf K L (tE K L ^ es.getD i 0 * wv M θ k o i))
    (q : El α) (hq : tp q.1 ≠ 0) (x : L)
    (hx : x * alg (tp q.1) = ∑ i ∈ Finset.range (k + 1), alg (rsem M q.2 i) * wv M θ k o i)
    (w : ℕ) (hle : ∀ i < k + 1, tp (ent i q.2) ≠ 0 →
      ((tp (ent i q.2)).natDegree : ℤ) - es.getD i 0 - (tp q.1).natDegree ≤ w) :
    IntInf K L (zMap K L X ^ w * x) := by
  have h0 : tE K L ≠ 0 := tE_ne_zero
  have hq0 : alg (tp q.1) ≠ 0 := (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective K[X] L)).2 hq
  set d := (tp q.1).natDegree
  have hx' : x = ∑ i ∈ Finset.range (k + 1), alg (rsem M q.2 i) / alg (tp q.1) * wv M θ k o i := by
    rw [eq_div_of_mul_eq hq0 hx, Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hx', Finset.mul_sum]
  refine intInf_sum _ _ fun i hi ↦ ?_
  have hi' := Finset.mem_range.1 hi
  set e := es.getD i 0
  have key : tE K L ^ (-((w : ℤ) + e + d)) * tE K L ^ d * tE K L ^ e = zMap K L X ^ w := by
    rw [zMap_X, Ring.inverse_eq_inv', ← zpow_natCast (tE K L) d, ← zpow_add₀ h0,
      ← zpow_add₀ h0, inv_pow,
      ← zpow_natCast, ← zpow_neg]
    congr 1; ring
  have heq : zMap K L X ^ w * (alg (rsem M q.2 i) / alg (tp q.1) * wv M θ k o i) =
      (alg (rsem M q.2 i) * tE K L ^ (-((w : ℤ) + e + d)) * (tE K L ^ d / alg (tp q.1))) *
        (tE K L ^ e * wv M θ k o i) := by
    rw [← key]; field_simp
  rw [heq]
  refine intInf_mul (Subring.mul_mem _ ?_ (pow_div_mem_infRing hq)) (hw i hi')
  rw [poly_mul_mem_infRing_iff]
  by_cases hp : tp (ent i q.2) = 0
  · exact Or.inl hp
  · right
    have := hle i hi' hp
    show ((tp (ent i q.2)).natDegree : ℤ) ≤ _
    omega

/-- **The right-hand side at infinity**: `t^{-w} Σ cₘ gₘ` is integral at infinity for `w` at least
the weighted degree `wg` that `rdeBounds` computes. -/
lemma intInf_rhs (o : Ord α) (es : List ℤ)
    (hw : ∀ i < k + 1, IntInf K L (tE K L ^ es.getD i 0 * wv M θ k o i))
    (hl : o.2.length = k + 1) (hs : ∀ r ∈ o.2, rsem M r ∈ supp (k + 1)) (hd : tp o.1 ≠ 0)
    (hdet : (matOf M (k + 1) o.2).det ≠ 0) (gs : List (El α)) (hgs : ∀ g ∈ gs, ElOk M k g)
    (c : ℕ → K) (w : ℕ)
    (hwg : (gs.map (toW O (k + 1) o)).foldl (fun m q ↦ max m (wdegEl O (k + 1) es q)) 0 ≤ w) :
    IntInf K L (zMap K L X ^ w * ∑ m ∈ Finset.range gs.length,
      alg (C (c m)) * esem M θ k (gs.getD m ([], []))) := by
  rw [Finset.mul_sum]
  refine intInf_sum _ _ fun m hm ↦ ?_
  have hg : gs.getD m ([], []) ∈ gs := by
    rw [List.getD_eq_getElem _ _ (Finset.mem_range.1 hm)]; exact List.getElem_mem _
  set g := gs.getD m ([], [])
  obtain ⟨hh, hv⟩ := toW_spec' M (θ := θ) hl hs hd hdet g (hgs g hg)
  have he := intInf_esem M o es hw _ hh _ hv w fun i hi hp ↦
    ((le_wdegEl M (k + 1) es _ hh i hi hp).trans
      ((le_foldl_max _ _ 0).2 _ (List.mem_map.2 ⟨g, hg, rfl⟩))).trans hwg
  rw [mul_left_comm]
  refine intInf_mul ?_ he
  rw [← zMap_C]
  exact zMap_mem_infRing _

/-- `t^{-d} Q` has no pole at infinity for `deg Q ≤ d`. -/
lemma zpow_mul_mem_infRing (Q : K[X]) :
    zMap K L X ^ Q.natDegree * alg Q ∈ infRing K L := by
  rw [← zMap_reflect Q.natDegree Q le_rfl, zMap_X, Ring.inverse_eq_inv', mul_comm,
    mul_assoc, ← mul_pow,
    mul_inv_cancel₀ tE_ne_zero, one_pow, mul_one]
  exact zMap_mem_infRing _

/-- **Degrees from integrality at infinity**: in a basis normal at infinity with exponents `eᵢ`,
`t^{-D} Σ yᵢ wᵢ` integral at infinity bounds `deg yᵢ ≤ D + eᵢ`. -/
lemma degLe_of_intInf (F : Type*) [Field F] [Algebra K[X] F] [Algebra F L]
    [IsScalarTower K[X] F L] [FaithfulSMul K[X] F] (o : Ord α) (es : List ℤ)
    (hnorm : ∀ y : Fin (k + 1) → F, IntInf K L (∑ i, algebraMap F L (y i) * wv M θ k o i) ↔
      ∀ i : Fin (k + 1), y i * tE K F ^ (-es.getD i 0) ∈ infRing K F)
    (y : ℕ → K[X]) (D : ℕ)
    (h : IntInf K L (zMap K L X ^ D * ∑ i ∈ Finset.range (k + 1), alg (y i) * wv M θ k o i)) :
    ∀ i < k + 1, DegLe (y i) (D + es.getD i 0) := by
  have h0 : tE K F ≠ 0 := tE_ne_zero
  have hs := (hnorm fun i ↦ algebraMap K[X] F (y i) * tE K F ^ (-(D : ℤ))).1 (by
    convert h using 1
    rw [Finset.mul_sum, ← Fin.sum_univ_eq_sum_range (fun i ↦ zMap K L X ^ D * (alg (y i) *
      wv M θ k o i))]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_mul, map_zpow₀, tE_tower, ← IsScalarTower.algebraMap_apply,
      zMap_X, Ring.inverse_eq_inv',
      zpow_neg, zpow_natCast, inv_pow]
    ring)
  intro i hi
  have := hs ⟨i, hi⟩
  rw [mul_assoc, ← zpow_add₀ h0, ← neg_add, poly_mul_mem_infRing_iff] at this
  intro l hl
  rcases this with h1 | h1
  · rw [h1, coeff_zero]
  · have h1' : ((y i).natDegree : ℤ) ≤ D + es.getD i 0 := h1
    exact coeff_eq_zero_of_natDegree_lt (by omega)

end VerifiedRisch.R2
