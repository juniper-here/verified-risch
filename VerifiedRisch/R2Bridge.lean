import VerifiedRisch.R2ElSpec
import VerifiedRisch.R2Sem
import VerifiedRisch.R2Bound
import VerifiedRisch.R2Places

/-!
# From our curve data to RTB's curves and branches (milestone 2, bridge)

Our setting (`Setup`): a field `L` over `K[t]` with `θ^(k+1) = -(f_0 + ⋯ + f_k θ^k)` and
`1, θ, …, θ^k` independent over `K[t]`. This is a plane curve `F(x, θ) = 0` in RTB's sense
(`Curves.CurveData`), with `x = t` and `F = Y^(k+1) + Σ f_j Yʲ` (`Setup.curve`). Through it:

* every element `esem a` of our representation lies in `K(x)(θ)` (`esem_mem`);
* an element of `K(x)(θ)` is integral over `K[t]` exactly when it has no pole along any branch
  above any finite point (`isIntegral_iff_regular`, RTB's `integral_of_regular` and
  `regularFinite_of_integral`);
* the same with orders along branches (`isIntegral_iff_regAll`, `R2Places`);
* so the order that Round 2 returns is exactly the set of elements with no finite pole
  (`intBasisT_regular`).
-/

open Polynomial IntermediateField Curves

set_option linter.unusedSectionVars false

namespace VerifiedRisch.R2

open GPoly Ech

variable {α K : Type*} [Field K] [Differential K] {O : COps α} {M : CField α K O}
variable {L : Type*} [Field L] [Algebra K[X] L] [FaithfulSMul K[X] L] [Algebra K L]
  [IsScalarTower K K[X] L] {θ : L} {k : ℕ}

variable (M k) in
/-- The curve polynomial `F = Y^(k+1) + Σ_{j ≤ k} f_j Yʲ`. -/
noncomputable def curveF (fs : Row α) : K[X][X] :=
  X ^ (k + 1) + ∑ j ∈ Finset.range (k + 1), C (rsem M fs j) * X ^ j

lemma curveF_low_degree (fs : Row α) :
    (∑ j ∈ Finset.range (k + 1), C (rsem M fs j) * X ^ j : K[X][X]).degree < (k + 1 : ℕ) := by
  refine (degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff (WithBot.bot_lt_coe _)).2 fun j hj ↦ ?_)
  refine (degree_C_mul_X_pow_le _ _).trans_lt ?_
  exact_mod_cast Finset.mem_range.1 hj

lemma curveF_monic (fs : Row α) : (curveF M k fs).Monic :=
  monic_X_pow_add (curveF_low_degree fs)

lemma curveF_natDegree (fs : Row α) : (curveF M k fs).natDegree = k + 1 := by
  rw [curveF, natDegree_add_eq_left_of_degree_lt, natDegree_X_pow]
  rw [degree_X_pow]; exact curveF_low_degree fs

/-- `t` evaluates polynomials as the algebra map does. -/
lemma aeval_t (p : K[X]) : aeval (algebraMap K[X] L X) p = algebraMap K[X] L p := by
  rw [show algebraMap K[X] L X = IsScalarTower.toAlgHom K K[X] L X from rfl,
    aeval_algHom_apply, aeval_X_left_apply]; rfl

lemma eval_curveF (fs : Row α) (y : L) :
    ((curveF M k fs).map (aeval (algebraMap K[X] L X)).toRingHom).eval y =
      y ^ (k + 1) + ∑ j ∈ Finset.range (k + 1), algebraMap K[X] L (rsem M fs j) * y ^ j := by
  simp [curveF, Polynomial.map_sum, eval_finsetSum, aeval_t]

variable (fs : Row α) (S : Setup M θ k fs)

/-- **Our curve as an RTB curve**: `x = t`, `y = θ`, `F = Y^(k+1) + Σ f_j Yʲ`. -/
noncomputable def Setup.curve : CurveData K L where
  x := algebraMap K[X] L X
  y := θ
  F := curveF M k fs
  htr := by
    rw [transcendental_iff_injective]
    intro p q h
    simp only [aeval_t] at h
    exact FaithfulSMul.algebraMap_injective K[X] L h
  monic := curveF_monic fs
  irr := by
    intro G hG hev
    rw [curveF_natDegree] at hG
    rw [eval_eq_sum_range' (n := k + 1) ((natDegree_map_le).trans_lt hG)] at hev
    simp only [coeff_map, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_t] at hev
    have hs : (fun i ↦ G.coeff i) ∈ supp (k + 1) := fun i hi ↦
      coeff_eq_zero_of_natDegree_lt (by omega)
    have := S.evF_eq_zero hs (by simpa [evF] using hev)
    exact Polynomial.ext fun i ↦ by simpa using congrFun this i
  root := by
    rw [eval_curveF, S.hθ]; ring

@[simp] lemma Setup.curve_x : (S.curve fs).x = algebraMap K[X] L X := rfl
@[simp] lemma Setup.curve_y : (S.curve fs).y = θ := rfl
@[simp] lemma Setup.curve_F : (S.curve fs).F = curveF M k fs := rfl

/-- `K[t]` lies in the function field. -/
lemma Setup.alg_mem (p : K[X]) : algebraMap K[X] L p ∈ K⟮(S.curve fs).x⟯⟮(S.curve fs).y⟯ := by
  rw [← aeval_t]; exact (S.curve fs).aeval_mem p

lemma Setup.theta_mem : θ ∈ K⟮(S.curve fs).x⟯⟮(S.curve fs).y⟯ :=
  mem_adjoin_simple_self _ _

/-- **Every `El` denotes an element of the function field `K(x)(θ)`.** -/
lemma Setup.esem_mem (a : El α) : esem M θ k a ∈ K⟮(S.curve fs).x⟯⟮(S.curve fs).y⟯ := by
  rw [esem_eq_div]
  refine div_mem (sum_mem fun j _ ↦ mul_mem (S.alg_mem fs _) (pow_mem (S.theta_mem fs) _))
    (S.alg_mem fs _)

lemma map_aeval_t (P : K[X][X]) (v : L) :
    (P.map (aeval (algebraMap K[X] L X)).toRingHom).eval v = P.eval₂ (algebraMap K[X] L) v := by
  rw [eval_map]; congr 1; exact RingHom.ext aeval_t

variable [CharZero K] [CharZero L] (K' : Type*) [Field K'] [Algebra K K'] [IsAlgClosed K']
  [CharZero K']

/-- **Integral over `K[t]` ⇔ no pole along any finite branch** (branches with coefficients in any
algebraically closed `K' ⊇ K`). -/
theorem Setup.isIntegral_iff_regular (v : K⟮(S.curve fs).x⟯⟮(S.curve fs).y⟯) :
    IsIntegral K[X] (v : L) ↔ (S.curve fs).RegularFinite K' v := by
  classical
  constructor
  · rintro ⟨P, hP, hev⟩
    exact (S.curve fs).regularFinite_of_integral v P hP ((map_aeval_t P _).trans hev)
  · intro h
    obtain ⟨P, hP, hev⟩ := (S.curve fs).integral_of_regular v h
    exact ⟨P, hP, (map_aeval_t P _).symm.trans hev⟩

/-- **Integral over `K[t]` ⇔ order `≥ 0` along every finite branch** (`Curves.Br`: any Laurent
series root of `F(a + Tᴺ, Y)`). -/
theorem Setup.isIntegral_iff_regAll (v : K⟮(S.curve fs).x⟯⟮(S.curve fs).y⟯) :
    IsIntegral K[X] (v : L) ↔ RegAll K' v := by
  classical
  rw [← Curves.isIntegral_iff_regAll K' v]
  exact ⟨fun ⟨P, hP, hev⟩ ↦ ⟨P, hP, (map_aeval_t P _).trans hev⟩,
    fun ⟨P, hP, hev⟩ ↦ ⟨P, hP, (map_aeval_t P _).symm.trans hev⟩⟩

/-- The same for the elements our code computes with. -/
theorem Setup.esem_isIntegral_iff (a : El α) :
    IsIntegral K[X] (esem M θ k a) ↔
      (S.curve fs).RegularFinite K' ⟨esem M θ k a, S.esem_mem fs a⟩ :=
  S.isIntegral_iff_regular fs K' ⟨_, S.esem_mem fs a⟩

variable [NoZeroSMulDivisors K[X] L] (F : Type*) [Field F] [Algebra K[X] F] [IsFractionRing K[X] F]
  [Algebra F L] [IsScalarTower K[X] F L] [Algebra.IsSeparable F L]

/-- **Round 2 computes the functions with no finite pole**: `intBasisT` returns an order whose
span is the set of elements of `K(x)(θ)` regular along every branch above every finite point. -/
theorem Setup.intBasisT_regular
    (hsp : ⊤ ≤ Submodule.span F (Set.range fun i : Fin (k + 1) ↦ θ ^ (i : ℕ))) :
    ∃ o, intBasisT O (k + 1) fs = some o ∧ Good M k o ∧
      ∀ v : K⟮(S.curve fs).x⟯⟮(S.curve fs).y⟯,
        (v : L) ∈ ordOf M θ k o ↔ RegAll K' v := by
  obtain ⟨o, ho, hg, hmem⟩ := intBasisT_spec F S hsp
  exact ⟨o, ho, hg, fun v ↦ (hmem v).trans (S.isIntegral_iff_regAll fs K' v)⟩

end VerifiedRisch.R2
