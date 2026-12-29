import VerifiedRisch.R2CoverExists

/-!
# Codes of the covering logarithms

`exists_constCovers`: when every element of `K` has a code, the covering logarithms of `exists_constCover` have codes, so `ConstCovers` can be met for
every curve and every `e ≠ 0`. `constCovers_congr`: it depends only on the equation of the curve.
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false

namespace VerifiedRisch

section Surj

variable {α K : Type*} [Field K] [Differential K] {O : COps α} {M : CField α K O} (hM : Function.Surjective M.sem)
include hM

lemma toPoly_surjective : Function.Surjective (GPoly.toPoly M) := fun p ↦ by
  obtain ⟨l, hl⟩ := List.map_surjective_iff.2 hM ((List.range (p.natDegree + 1)).map p.coeff)
  refine ⟨l, Polynomial.ext fun i ↦ ?_⟩
  rw [GPoly.coeff_toPoly, hl]
  rcases lt_or_ge i (p.natDegree + 1) with hi | hi
  · simp [List.getD_eq_getElem?_getD, hi]
  · rw [coeff_eq_zero_of_natDegree_lt hi, List.getD_eq_default _ _ (by simpa using hi)]

lemma gfrac_surjective : Function.Surjective (GFrac.sem M) := fun a ↦ by
  obtain ⟨p, hp⟩ := toPoly_surjective hM a.num
  obtain ⟨q, hq⟩ := toPoly_surjective hM a.denom
  refine ⟨(p, q), ?_⟩
  rw [GFrac.sem, hp, hq, RatFunc.num_div_denom]

lemma algM_surjective [CharZero K] (Fc : GPoly α) [Fact (Irreducible (GPoly.toPoly M Fc))] [Fact (GPoly.toPoly M Fc).Monic] :
    Function.Surjective (algM M Fc).sem := fun x ↦ by
  obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective x
  obtain ⟨a, rfl⟩ := toPoly_surjective hM p
  exact ⟨a, rfl⟩

end Surj

namespace R2

open GPoly Ech

variable {α K : Type} [Field K] [Differential K] [CharZero K] {O : COps α} {M : CField α K O} {L : Type} [Field L] [Differential L]
  [Algebra K[X] L] [FaithfulSMul K[X] L] [Algebra K L] [IsScalarTower K K[X] L] [Algebra (RatFunc K) L] [IsScalarTower K[X] (RatFunc K) L]
  {θ : L} {k : ℕ} {fs : Row α}

/-- Every element of the curve has a code. -/
lemma exists_el (hM : Function.Surjective M.sem) (S : Setup M θ k fs)
    (hsp : ⊤ ≤ Submodule.span (RatFunc K) (Set.range fun i : Fin (k + 1) ↦ θ ^ (i : ℕ))) (x : L) : ∃ a : El α, ElOk M k a ∧ esem M θ k a = x := by
  have : NzUnit K L := nzUnit_field
  have hx : x ∈ Submodule.span (RatFunc K) (Set.range fun i : Fin (k + 1) ↦ θ ^ (i : ℕ)) := hsp trivial
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    have hs : rsem M (eRow O (k + 1) i) ∈ supp (k + 1) := fun j hj ↦ by
      rw [rsem_eRow]; simp; omega
    refine ⟨([O.one], eRow O (k + 1) i), ⟨by simp [M.sem_one], hs⟩, ?_⟩
    rw [esem_eq_div, ← horner_eq_ev M θ _ hs, horner_eRow M i i.2]
    simp [M.sem_one]
  | zero => exact ⟨elPoly O (k + 1) [], (elPoly_spec M θ k []).1, by simp [(elPoly_spec M θ k _).2]⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, ha, rfl⟩ := hx
    obtain ⟨b, hb, rfl⟩ := hy
    exact ⟨_, elAdd_spec M θ k a b ha hb⟩
  | smul c x _ hx =>
    obtain ⟨a, ha, rfl⟩ := hx
    obtain ⟨q, rfl⟩ := gfrac_surjective hM c
    obtain ⟨h1, h2⟩ := elFrac_spec M (θ := θ) (k := k) q
    obtain ⟨h3, h4⟩ := elMul_spec M θ k fs S.hfs S.hθ _ _ h1 ha
    exact ⟨_, h3, by rw [h4, h2, Algebra.smul_def]⟩

/-- Every polynomial over the curve has a code. -/
lemma exists_elPoly (hM : Function.Surjective M.sem) (S : Setup M θ k fs)
    (hsp : ⊤ ≤ Submodule.span (RatFunc K) (Set.range fun i : Fin (k + 1) ↦ θ ^ (i : ℕ))) (q : L[X]) :
    ∃ p : List (El α), (∀ a ∈ p, ElOk M k a) ∧ elPolyL M θ k p = q := by
  obtain ⟨n, hn⟩ : ∃ n, q.natDegree < n := ⟨_, Nat.lt_succ_self _⟩
  induction n generalizing q with
  | zero => omega
  | succ n ih =>
    obtain ⟨a, ha, h⟩ := exists_el hM S hsp (q.coeff 0)
    by_cases h0 : q.natDegree = 0
    · refine ⟨[a], by simpa using ha, ?_⟩
      rw [eq_C_of_natDegree_eq_zero h0]
      simp [elPolyL, h]
    · obtain ⟨p, hp, hpq⟩ := ih q.divX (by rw [natDegree_divX_eq_natDegree_tsub_one]; omega)
      refine ⟨a :: p, List.forall_mem_cons.2 ⟨ha, hp⟩, ?_⟩
      rw [elPolyL, List.foldr_cons, ← elPolyL, hpq, h, add_comm]
      exact X_mul_divX_add q

/-- **`ConstCovers` can always be met.** -/
theorem exists_constCovers [FiniteDimensional (RatFunc K) L] (hM : Function.Surjective M.sem) (S : Setup M θ k fs)
    (hsp : ⊤ ≤ Submodule.span (RatFunc K) (Set.range fun i : Fin (k + 1) ↦ θ ^ (i : ℕ))) (w : K[X]) (hconst : NoNewConst w)
    (hD : ∀ p : K[X], (algebraMap K[X] L p)′ = algebraMap K[X] L (implicitDeriv w p))
    (hcl : ∀ x : L, IsIntegral K x → ∃ c : K, x = algebraMap K[X] L (C c)) {e : GPoly α} (he : toPoly M e ≠ 0) :
    ∃ us : GPoly α × List (List (El α)), ConstCovers M θ k e us.1 us.2 := by
  classical
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap (RatFunc K) L).injective
  let _ : Differential (RatFunc K) := ratFuncOfDeriv w
  have hDA : DifferentialAlgebra (RatFunc K) L := differentialAlgebra_ratFunc _ hD
  have hKL : ∀ c : K, algebraMap K L c = algebraMap K[X] L (C c) := fun c ↦ IsScalarTower.algebraMap_apply K K[X] L c
  have : DifferentialAlgebra K L := ⟨fun c ↦ by rw [hKL, hKL, hD, implicitDeriv_C]⟩
  obtain ⟨E, _, _, _, _, γ, hγ, hγi, htop, r, us, hus⟩ := exists_constCover (F := RatFunc K) (L := L) (const_ratFunc hconst) he
  -- the minimal polynomial of `γ` has coefficients in `K`
  choose c hc _ using fun j ↦ const_mem_base (F := RatFunc K) w hD (const_ratFunc hconst) hcl (minpoly_const hγ hγi j)
  obtain ⟨H, hH⟩ := toPoly_surjective hM (∑ j ∈ Finset.range ((minpoly L γ).natDegree + 1), monomial j (c j))
  have hmin : (toPoly M H).map (algebraMap K L) = minpoly L γ := by
    rw [hH, Polynomial.map_sum]
    simp only [map_monomial, hKL, ← hc]
    exact ((minpoly L γ).as_sum_range).symm
  -- the logarithms are polynomials in `γ`
  have hq : ∀ i, ∃ q : List (El α), (∀ a ∈ q, ElOk M k a) ∧ aeval γ (elPolyL M θ k q) = us i := fun i ↦ by
    obtain ⟨q, hq⟩ := ((adjoin.powerBasis hγi).map ((equivOfEq htop).trans topEquiv)).exists_eq_aeval' (us i)
    obtain ⟨p, hp, rfl⟩ := exists_elPoly hM S hsp q
    exact ⟨p, hp, hq.symm⟩
  choose q hq hqu using hq
  refine ⟨(H, (List.range r).map q), ?_, ?_, ?_, E, inferInstance, inferInstance, inferInstance, inferInstance, γ, hγ, ?_, htop, ?_⟩
  · intro p hp
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hp
    exact hq i
  · rw [hmin]; exact minpoly.monic hγi
  · rw [hmin]; exact minpoly.irreducible hγi
  · rw [hmin]; exact minpoly.aeval L γ
  · have hu : ∀ i < r, aeval γ (elPolyL M θ k ((H, (List.range r).map q).2.getD i [])) = us i := fun i hi ↦ by
      show aeval γ (elPolyL M θ k (((List.range r).map q).getD i [])) = us i
      rw [← hqu i, List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map, List.getElem_range]
    rw [List.length_map, List.length_range]
    refine ⟨fun i hi h ↦ hus.1 i hi ((hu i hi).symm.trans h), fun E' _ _ _ _ _ hgen u h ↦ ?_⟩
    obtain ⟨n, hn, a, ha, hai, m, h⟩ := hus.2 E' hgen u h
    exact ⟨n, hn, a, ha, hai, m, h.trans (congrArg _ (Finset.prod_congr rfl fun i hi ↦
      congrArg (algebraMap E E' · ^ m i) (hu i (Finset.mem_range.1 hi)).symm))⟩

/-- **Two curves with the same equation** are isomorphic. -/
lemma exists_equiv_of_setup {L' : Type} [Field L'] [Algebra K[X] L'] [FaithfulSMul K[X] L'] [Algebra (RatFunc K) L'] [IsScalarTower K[X] (RatFunc K) L']
    {θ' : L'} (S : Setup M θ k fs) (S' : Setup M θ' k fs) (hsp : ⊤ ≤ Submodule.span (RatFunc K) (Set.range fun i : Fin (k + 1) ↦ θ ^ (i : ℕ)))
    (hsp' : ⊤ ≤ Submodule.span (RatFunc K) (Set.range fun i : Fin (k + 1) ↦ θ' ^ (i : ℕ))) : ∃ i : L ≃ₐ[RatFunc K] L', i θ = θ' := by
  let p : (RatFunc K)[X] := X ^ (k + 1) + ∑ j ∈ Finset.range (k + 1), C (algebraMap K[X] (RatFunc K) (rsem M fs j)) * X ^ j
  have key : ∀ {L : Type} [Field L] [Algebra K[X] L] [FaithfulSMul K[X] L] [Algebra (RatFunc K) L] [IsScalarTower K[X] (RatFunc K) L] {θ : L}
      (_ : Setup M θ k fs) (_ : ⊤ ≤ Submodule.span (RatFunc K) (Set.range fun i : Fin (k + 1) ↦ θ ^ (i : ℕ))),
      ∃ B : PowerBasis (RatFunc K) L, B.gen = θ ∧ minpoly (RatFunc K) θ = p := by
    intro L _ _ _ _ _ θ S hsp
    let B : PowerBasis (RatFunc K) L :=
      { gen := θ, dim := k + 1, basis := Module.Basis.mk (S.hli.localization (RatFunc K) (nonZeroDivisors K[X])) hsp, basis_eq_pow := fun i ↦ by simp }
    have hd : (∑ j ∈ Finset.range (k + 1), C (algebraMap K[X] (RatFunc K) (rsem M fs j)) * X ^ j).degree < ((k + 1 : ℕ) : WithBot ℕ) :=
      (degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff (WithBot.bot_lt_coe _)).2 fun j hj ↦
        (degree_C_mul_X_pow_le _ _).trans_lt (by exact_mod_cast Finset.mem_range.1 hj))
    have hp : aeval θ p = 0 := by
      simp only [p, map_add, map_pow, aeval_X, map_sum, map_mul, aeval_C, ← IsScalarTower.algebraMap_apply, S.hθ, neg_add_cancel]
    have hint : IsIntegral (RatFunc K) θ := ⟨p, monic_X_pow_add hd, hp⟩
    refine ⟨B, rfl, (eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hint) (monic_X_pow_add hd) (minpoly.dvd _ _ hp) ?_).symm⟩
    rw [show (minpoly (RatFunc K) θ).natDegree = k + 1 from B.natDegree_minpoly,
      natDegree_add_eq_left_of_degree_lt (by rwa [degree_X_pow]), natDegree_X_pow]
  obtain ⟨B, hB, h⟩ := key S hsp
  obtain ⟨B', hB', h'⟩ := key S' hsp'
  refine ⟨B.equivOfMinpoly B' (by rw [hB, hB', h, h']), ?_⟩
  exact (congrArg _ hB.symm).trans ((B.equivOfMinpoly_gen B' _).trans hB')

/-- **`ConstCovers` depends only on the equation of the curve.** -/
theorem constCovers_congr {L' : Type} [Field L'] [Differential L'] [Algebra K[X] L'] [FaithfulSMul K[X] L'] [Algebra K L'] [IsScalarTower K K[X] L']
    [Algebra (RatFunc K) L'] [IsScalarTower K[X] (RatFunc K) L'] {θ' : L'} (i : L ≃ₐ[RatFunc K] L') (hi : ∀ x, i x′ = (i x)′) (hθ : i θ = θ')
    {e H : GPoly α} {us : List (List (El α))} (h : ConstCovers M θ' k e H us) : ConstCovers M θ k e H us := by
  have hiX : ∀ p : K[X], i (algebraMap K[X] L p) = algebraMap K[X] L' p := fun p ↦ by
    rw [IsScalarTower.algebraMap_apply K[X] (RatFunc K) L, i.commutes, ← IsScalarTower.algebraMap_apply]
  have hiK : (i : L →+* L').comp (algebraMap K L) = algebraMap K L' := RingHom.ext fun c ↦ by
    rw [IsScalarTower.algebraMap_apply K K[X] L', ← hiX, ← IsScalarTower.algebraMap_apply K K[X] L]; rfl
  have hel : ∀ a : El α, i (esem M θ k a) = esem M θ' k a := fun a ↦ by
    rw [esem_eq_div, esem_eq_div, map_div₀, hiX, ev, ev, map_sum]
    simp only [map_mul, map_pow, hiX, hθ]
  have hep : ∀ q : List (El α), (elPolyL M θ k q).map (i : L →+* L') = elPolyL M θ' k q := fun q ↦ by
    induction q with
    | nil => simp [elPolyL]
    | cons a q ih =>
      rw [elPolyL, List.foldr_cons, ← elPolyL, Polynomial.map_add, Polynomial.map_mul, ih, map_C, map_X]
      exact congrArg (C · + _) (hel a)
  have hH : ((toPoly M H).map (algebraMap K L)).map (i : L →+* L') = (toPoly M H).map (algebraMap K L') := by rw [Polynomial.map_map, hiK]
  obtain ⟨h1, h2, h3, E, _, _, A, _, γ, hγ, hγ0, htop, hlog⟩ := h
  let _ : Algebra L L' := (i : L →+* L').toAlgebra
  let _ : Algebra L E := ((algebraMap L' E).comp (i : L →+* L')).toAlgebra
  have : IsScalarTower L L' E := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : DifferentialAlgebra L E := ⟨fun x ↦ by
    show (algebraMap L' E (i x))′ = algebraMap L' E (i x′)
    rw [deriv_algebraMap, hi]⟩
  have hae : ∀ q : L[X], aeval γ q = aeval γ (q.map (i : L →+* L')) := fun q ↦ (aeval_map_algebraMap L' γ q).symm
  refine ⟨h1, monic_of_injective (f := (i : L →+* L')) i.injective (hH ▸ h2), ?_, E, inferInstance, inferInstance, inferInstance, inferInstance, γ, hγ,
    by rw [hae, hH]; exact hγ0, ?_, ?_⟩
  · refine ((MulEquiv.irreducible_iff (Polynomial.mapEquiv (i : L ≃+* L'))).1 ?_)
    show Irreducible (((toPoly M H).map (algebraMap K L)).map (i : L →+* L'))
    exact hH.symm ▸ h3
  · refine eq_top_iff.2 fun x _ ↦ ?_
    have hx : x ∈ L'⟮γ⟯ := htop ▸ mem_top
    induction hx using adjoin_induction with
    | mem x hx => exact subset_adjoin L _ hx
    | algebraMap y =>
      obtain ⟨y, rfl⟩ := i.surjective y
      exact (L⟮γ⟯).algebraMap_mem y
    | add x y _ _ hx hy => exact add_mem (hx trivial) (hy trivial)
    | inv x _ hx => exact inv_mem (hx trivial)
    | mul x y _ _ hx hy => exact mul_mem (hx trivial) (hy trivial)
  · have hA : (algebraMap L E).comp (algebraMap K[X] L) = (algebraMap L' E).comp (algebraMap K[X] L') :=
      RingHom.ext fun p ↦ congrArg (algebraMap L' E) (hiX p)
    simp only [hae, hep]
    rw [hA]
    exact hlog

end R2

end VerifiedRisch
