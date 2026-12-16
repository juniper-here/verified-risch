import VerifiedRisch.R2PrincComplete
import VerifiedRisch.R2IdealInv

/-!
# Ideals and branch orders (milestone 2, step 6e, bridge T2a)

`OrdIs β I c`: the least order along the finite branch `β` of a nonzero element of `I` is `c`.
For an ideal coded by `I`:

* `ordIs_mul`: orders of a product add up (`fracI_idMul`);
* `mem_idInv_iff`: if `J` has order `f β` along every finite branch, then `(Ō : J)` is exactly
  the set of `x` with `ord_β x ≥ −f β` for every finite branch `β` (from `mem_fracI_idInv` and
  "integral ⇔ order `≥ 0` along every finite branch").

So an ideal of the form `(Ō : J)` is determined by orders along branches, with no appeal to the
theory of Dedekind domains; the torsion test (`logPart`) will test such ideals.
-/

open Polynomial HahnSeries Curves Differential IntermediateField

namespace VerifiedRisch.R2

set_option linter.unusedSectionVars false

open GPoly Ech Round2

variable {α K : Type*} [Field K] [CharZero K] [Differential K] {O : COps α} {M : CField α K O}
variable {L : Type*} [Field L] [CharZero L] [Algebra K[X] L] [FaithfulSMul K[X] L]
  [NoZeroSMulDivisors K[X] L] [Algebra K L] [IsScalarTower K K[X] L] {θ : L} {k : ℕ}
  {fs : Row α} (S : Setup M θ k fs)

/-- The function field `K(t, θ)`, as a `K[t]`-submodule of `L`. -/
noncomputable def Setup.ffSub : Submodule K[X] L where
  carrier := {y | y ∈ K⟮(S.curve fs).x⟯⟮(S.curve fs).y⟯}
  add_mem' {a b} ha hb := by
    change a ∈ K⟮(S.curve fs).x⟯⟮(S.curve fs).y⟯ at ha
    change b ∈ K⟮(S.curve fs).x⟯⟮(S.curve fs).y⟯ at hb
    exact add_mem ha hb
  zero_mem' := zero_mem (K⟮(S.curve fs).x⟯⟮(S.curve fs).y⟯)
  smul_mem' c y hy := by
    change y ∈ K⟮(S.curve fs).x⟯⟮(S.curve fs).y⟯ at hy
    change c • y ∈ K⟮(S.curve fs).x⟯⟮(S.curve fs).y⟯
    rw [Algebra.smul_def]; exact mul_mem (S.alg_mem fs c) hy

lemma Setup.mem_ffSub {y : L} : y ∈ S.ffSub ↔ y ∈ K⟮(S.curve fs).x⟯⟮(S.curve fs).y⟯ := Iff.rfl

lemma Setup.ordOf_le_ffSub (o : Ord α) : ordOf M θ k o ≤ S.ffSub :=
  Submodule.span_le.2 fun _ ⟨i, hi⟩ ↦ hi ▸ S.wv_mem fs o i

variable {K' : Type*} [Field K'] [Algebra K K']

/-- **The order of `I` along `β` is `c`**: every nonzero element has order `≥ c` there, and one
has order `c`. -/
def OrdIs (β : Br (S.curve fs) K') (I : Submodule K[X] L) (c : ℤ) : Prop :=
  (∀ y : K⟮(S.curve fs).x⟯⟮(S.curve fs).y⟯, (y : L) ∈ I → y ≠ 0 → c ≤ β.ord y) ∧
    ∃ y : K⟮(S.curve fs).x⟯⟮(S.curve fs).y⟯, (y : L) ∈ I ∧ y ≠ 0 ∧ β.ord y = c

/-- **Orders of a product add up.** -/
theorem ordIs_mul (β : Br (S.curve fs) K') {I J : Submodule K[X] L} (hI : I ≤ S.ffSub)
    (hJ : J ≤ S.ffSub) {c d : ℤ} (hc : OrdIs S β I c) (hd : OrdIs S β J d) :
    OrdIs S β (I * J) (c + d) := by
  refine ⟨fun y hy hy0 ↦ ?_, ?_⟩
  · have key : ∀ z ∈ I * J, z ∈ K⟮(S.curve fs).x⟯⟮(S.curve fs).y⟯ ∧
        ∀ hz : z ∈ K⟮(S.curve fs).x⟯⟮(S.curve fs).y⟯,
        (⟨z, hz⟩ : K⟮(S.curve fs).x⟯⟮(S.curve fs).y⟯) ≠ 0 → c + d ≤ β.ord ⟨z, hz⟩ := by
      intro z hz
      refine Submodule.mul_induction_on hz (fun a ha b hb ↦ ?_) (fun u v hu hv ↦ ?_)
      · have ha' : a ∈ K⟮(S.curve fs).x⟯⟮(S.curve fs).y⟯ := hI ha
        have hb' : b ∈ K⟮(S.curve fs).x⟯⟮(S.curve fs).y⟯ := hJ hb
        refine ⟨mul_mem ha' hb', fun hz h0 ↦ ?_⟩
        have hab : (⟨a * b, hz⟩ : K⟮(S.curve fs).x⟯⟮(S.curve fs).y⟯) = ⟨a, ha'⟩ * ⟨b, hb'⟩ := rfl
        rw [hab] at h0 ⊢
        have ha0 := left_ne_zero_of_mul h0
        have hb0 := right_ne_zero_of_mul h0
        rw [β.ord_mul ha0 hb0]
        exact add_le_add (hc.1 _ ha ha0) (hd.1 _ hb hb0)
      · refine ⟨add_mem hu.1 hv.1, fun hz h0 ↦ ?_⟩
        have hsum : (⟨u + v, hz⟩ : K⟮(S.curve fs).x⟯⟮(S.curve fs).y⟯) = ⟨u, hu.1⟩ + ⟨v, hv.1⟩ :=
          rfl
        rw [hsum] at h0 ⊢
        by_cases hu0 : (⟨u, hu.1⟩ : K⟮(S.curve fs).x⟯⟮(S.curve fs).y⟯) = 0
        · rw [hu0, zero_add] at h0 ⊢; exact hv.2 hv.1 h0
        by_cases hv0 : (⟨v, hv.1⟩ : K⟮(S.curve fs).x⟯⟮(S.curve fs).y⟯) = 0
        · rw [hv0, add_zero] at h0 ⊢; exact hu.2 hu.1 hu0
        exact le_trans (le_min (hu.2 hu.1 hu0) (hv.2 hv.1 hv0)) (β.ord_add h0)
    exact (key _ hy).2 y.2 hy0
  · obtain ⟨a, ha, ha0, hac⟩ := hc.2
    obtain ⟨b, hb, hb0, hbd⟩ := hd.2
    exact ⟨a * b, Submodule.mul_mem_mul ha hb, mul_ne_zero ha0 hb0,
      by rw [β.ord_mul ha0 hb0, hac, hbd]⟩

variable {oW : Ord α} (G : Good M k oW) (Ob : Subalgebra K[X] L)
  (hO : ∀ x, x ∈ Ob ↔ x ∈ ordOf M θ k oW)

/-- Ideals lie in the function field. -/
lemma fracI_le_ffSub (I : Idl α) : fracI M S G Ob hO I ≤ S.ffSub := by
  rintro _ ⟨c, -, rfl⟩
  rw [fsem_apply]
  change _ ∈ K⟮(S.curve fs).x⟯⟮(S.curve fs).y⟯
  refine mul_mem (inv_mem (S.alg_mem fs _)) ?_
  exact S.ordOf_le_ffSub oW ((hO _).1 (elt S G Ob hO c).2)

include hO in
/-- **`(Ō : J)` by orders.** If `Ō` is the ring of functions without finite poles and `J` has
order `f β` along every finite branch `β`, then `x ∈ (Ō : J)` exactly when `ord_β x ≥ −f β`
for every finite branch. -/
theorem mem_idInv_iff
    (hreg : ∀ v : K⟮(S.curve fs).x⟯⟮(S.curve fs).y⟯, (v : L) ∈ Ob ↔ RegAll K' v)
    {J : Idl α} (hJ : RowsOK M (k + 1) J) (hl : J.2.length = k + 1) (hd : toPoly M J.1 ≠ 0)
    (hq : toPoly M (detL O (k + 1) J.2) ≠ 0) (f : Br (S.curve fs) K' → ℤ)
    (hf : ∀ β, OrdIs S β (fracI M S G Ob hO J) (f β)) (x : K⟮(S.curve fs).x⟯⟮(S.curve fs).y⟯) :
    (x : L) ∈ fracI M S G Ob hO (idInv O (k + 1) (table O (k + 1) fs oW) J) ↔
      ∀ β : Br (S.curve fs) K', x ≠ 0 → -f β ≤ β.ord x := by
  rw [mem_fracI_idInv S G Ob hO hJ hl hd hq]
  constructor
  · intro h β hx0
    obtain ⟨y, hy, hy0, hyf⟩ := (hf β).2
    have := (hreg (x * y)).1 (h _ hy) β
    rw [β.ord_mul hx0 hy0, hyf] at this
    omega
  · intro h z hz
    have hzF : z ∈ K⟮(S.curve fs).x⟯⟮(S.curve fs).y⟯ := fracI_le_ffSub S G Ob hO J hz
    show ((x * ⟨z, hzF⟩ : K⟮(S.curve fs).x⟯⟮(S.curve fs).y⟯) : L) ∈ Ob
    refine (hreg _).2 fun β ↦ ?_
    by_cases hx0 : x = 0
    · rw [hx0, zero_mul, Br.ord, map_zero, order_zero]
    by_cases hz0 : (⟨z, hzF⟩ : K⟮(S.curve fs).x⟯⟮(S.curve fs).y⟯) = 0
    · rw [hz0, mul_zero, Br.ord, map_zero, order_zero]
    rw [β.ord_mul hx0 hz0]
    have := (hf β).1 _ hz hz0
    have := h β hx0
    omega

end VerifiedRisch.R2
