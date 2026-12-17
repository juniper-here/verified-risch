import VerifiedRisch.R2RedBounds
import VerifiedRisch.R2AutoInf
import VerifiedRisch.R2AutoPrim
import VerifiedRisch.R2AnsExists

/-!
# `rdeAuto`'s bound at infinity for a reduced curve algebra (milestone H4)

`rdeAuto_intInf_exp_red` and `rdeAuto_intInf_prim_red`: the field-case bounds at infinity, applied
in every factor field `Fac L 𝔪`. The hypothesis on the basis is the normality `hnorm` over `F`
that `normBasis_spec` provides; it gives the integrality of every `t^{eᵢ} wᵢ` at infinity in
`L`, hence in each factor (`mk_wv`, `mk_esem` carry the semantics to the factors).
-/

open Polynomial Differential

set_option linter.unusedSectionVars false

namespace VerifiedRisch.R2

open GPoly Ech IsDedekindDomain

variable {K : Type*} [Field K] [Differential K] [CharZero K] {L : Type*} [CommRing L] [IsReduced L]
  [Algebra K[X] L] [Differential L] [IsArtinianRing L] [FaithfulSMul K[X] L] [NzUnit K L]
  (F : Type*) [Field F] [Algebra K[X] F] [FaithfulSMul K[X] F] [IsFractionRing K[X] F]
  [Algebra F L] [IsScalarTower K[X] F L] [FiniteDimensional F L] [Algebra.IsSeparable F L]

section Mk

variable {α : Type*} {O : COps α} (M : CField α K O) {θ : L} {k : ℕ} (I : MaximalSpectrum L)

omit [CharZero K] [Differential L] [IsArtinianRing L] [FaithfulSMul K[X] L] [NzUnit K L]
  [FiniteDimensional F L] [Algebra.IsSeparable F L] in
lemma mk_ev (n : ℕ) (r : Row α) :
    Fac.mk I (ev M θ n r) = ev M (Fac.mk I θ) n r := by
  simp only [ev, map_sum, map_mul, map_pow]
  rfl

omit [CharZero K] [FaithfulSMul K[X] L]
  [FiniteDimensional F L] [Algebra.IsSeparable F L] in
lemma mk_wv (o : Ord α) (hd : toPoly M o.1 ≠ 0) (i : ℕ) :
    Fac.mk I (wv M θ k o i) = wv M (Fac.mk I θ) k o i := by
  rw [wv, wv, map_mul, mk_ringInverse I (NzUnit.isUnit_algebraMap hd), mk_ev M,
    Ring.inverse_eq_inv']
  rfl

omit [CharZero K] [FaithfulSMul K[X] L] [FiniteDimensional F L] [Algebra.IsSeparable F L] in
lemma mk_esem (a : El α) (ha : toPoly M a.1 ≠ 0) :
    Fac.mk I (esem M θ k a) = esem M (Fac.mk I θ) k a := by
  rw [esem, esem, map_mul, mk_ringInverse I (NzUnit.isUnit_algebraMap ha), mk_ev M,
    Ring.inverse_eq_inv']
  rfl

include F in
/-- The basis `wᵢ`, normal at infinity over `F`, is integral at infinity after scaling by
`t^{eᵢ}`, in every factor. -/
lemma intInf_basis_fac (o : Ord α) (hd : toPoly M o.1 ≠ 0) (es : List ℤ)
    (hnorm : ∀ y : Fin (k + 1) → F, IntInf K L (∑ i, algebraMap F L (y i) * wv M θ k o i) ↔
      ∀ i : Fin (k + 1), y i * tE K F ^ (-es.getD i 0) ∈ infRing K F) (i : ℕ) (hi : i < k + 1) :
    IntInf K (Fac L I) (tE K (Fac L I) ^ es.getD i 0 * wv M (Fac.mk I θ) k o i) := by
  classical
  have h := (hnorm (Pi.single ⟨i, hi⟩ (tE K F ^ es.getD i 0))).2 fun j ↦ by
    by_cases hj : j = ⟨i, hi⟩
    · subst hj
      rw [Pi.single_eq_same, ← zpow_add₀ (tE_ne_zero (K := K) (E := F)), add_neg_cancel,
        zpow_zero]
      exact one_mem _
    · rw [Pi.single_eq_of_ne hj, zero_mul]; exact zero_mem _
  rw [Finset.sum_eq_single ⟨i, hi⟩ (fun j _ hj ↦ by rw [Pi.single_eq_of_ne hj, map_zero,
    zero_mul]) (by simp), Pi.single_eq_same] at h
  have := (intInf_iff_forall_factor _).1 h I
  rw [map_mul, mk_wv M I o hd, show Fac.mk I (algebraMap F L (tE K F ^ es.getD i 0)) =
    algebraMap F (Fac L I) (tE K F ^ es.getD i 0) from rfl, map_zpow₀, tE_tower] at this
  exact this

end Mk

omit [IsReduced L] [Algebra K[X] L] [IsArtinianRing L] [FaithfulSMul K[X] L] [NzUnit K L]
  [Differential L] [FiniteDimensional F L] [Algebra.IsSeparable F L] [Algebra F L]
  [IsScalarTower K[X] F L] in
include F in
/-- The Dedekind instances `rdeAuto_intInf_exp` needs at infinity, for any finite separable
field extension of `F`. -/
lemma atInf_inst {E : Type*} [Field E] [Algebra K[X] E] [FaithfulSMul K[X] E] [Algebra F E]
    [IsScalarTower K[X] F E] [FiniteDimensional F E] [Algebra.IsSeparable F E] :
    IsDedekindDomain (integralClosure K[X] (AtInf E)) ∧
    IsFractionRing (integralClosure K[X] (AtInf E)) (AtInf E) ∧
    Module.Finite K[X] (integralClosure K[X] (AtInf E)) := by
  have : FiniteDimensional (AtInf F) (AtInf E) := inferInstanceAs (FiniteDimensional F E)
  exact ⟨integralClosure.isDedekindDomain K[X] (AtInf F) (AtInf E),
    integralClosure.isFractionRing_of_finite_extension (AtInf F) (AtInf E),
    IsIntegralClosure.finite K[X] (AtInf F) (AtInf E) _⟩

section Inf

variable {α : Type*} {P : RischOps α} (R : RischField K P) {θ : L} {k : ℕ}

local notation "alg" => algebraMap K[X] L
local notation "tp" => GPoly.toPoly R.M

/-- The equation `Z′ + (a / b) Z = Σ cₘ gₘ` in a factor, from the one in `L`. -/
lemma hZ_fac (I : MaximalSpectrum L) (a b : GPoly α) (hb : tp b ≠ 0) (gs : List (El α))
    (hgs : ∀ g ∈ gs, tp g.1 ≠ 0) (c : ℕ → K) {Z : L}
    (hZ : Z′ + alg (tp a) * Ring.inverse (alg (tp b)) * Z =
      ∑ m ∈ Finset.range gs.length, alg (C (c m)) * esem R.M θ k (gs.getD m ([], []))) :
    (Fac.mk I Z)′ + algebraMap K[X] (Fac L I) (tp a) / algebraMap K[X] (Fac L I) (tp b) *
        Fac.mk I Z =
      ∑ m ∈ Finset.range gs.length, algebraMap K[X] (Fac L I) (C (c m)) *
        esem R.M (Fac.mk I θ) k (gs.getD m ([], [])) := by
  have h := congrArg (Fac.mk I) hZ
  have hu := NzUnit.isUnit_algebraMap (K := K) (L := L) hb
  have hs : Fac.mk I (∑ m ∈ Finset.range gs.length, alg (C (c m)) *
      esem R.M θ k (gs.getD m ([], []))) = ∑ m ∈ Finset.range gs.length,
      algebraMap K[X] (Fac L I) (C (c m)) * esem R.M (Fac.mk I θ) k (gs.getD m ([], [])) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hg : gs.getD m ([], []) ∈ gs := by
      rw [List.getD_eq_getElem _ _ (Finset.mem_range.1 hm)]; exact List.getElem_mem _
    rw [map_mul, mk_esem R.M I _ (hgs _ hg)]
    rfl
  rw [hs, map_add, map_mul, map_mul, mk_ringInverse I hu, ← Fac.deriv_mk] at h
  rw [div_eq_mul_inv]
  exact h

include F in
/-- **`rdeAuto`'s bound at infinity at an exponential level, for a reduced `L`.** -/
theorem rdeAuto_intInf_exp_red (η : α) (o : Ord α) (e : List ℤ) (fr : GPoly α × GPoly α)
    (gs : List (El α)) (hηok : R.ldrOk (R.M.sem η))
    (hD : ∀ p : K[X], (alg p)′ = alg (implicitDeriv (C (R.M.sem η) * X) p))
    (hW : NoNewConst (C (R.M.sem η) * X))
    (hnorm : ∀ y : Fin (k + 1) → F, IntInf K L (∑ i, algebraMap F L (y i) * wv R.M θ k o i) ↔
      ∀ i : Fin (k + 1), y i * tE K F ^ (-e.getD i 0) ∈ infRing K F)
    (hl : o.2.length = k + 1) (hs : ∀ r ∈ o.2, rsem R.M r ∈ supp (k + 1)) (hd : tp o.1 ≠ 0)
    (hdet : (matOf R.M (k + 1) o.2).det ≠ 0) (hgs : ∀ g ∈ gs, ElOk R.M k g) (c : ℕ → K)
    {Z : L} (hZ : Z′ + alg (tp (fracF P.O true fr).1) *
        Ring.inverse (alg (tp (fracF P.O true fr).2.1)) * Z =
      ∑ m ∈ Finset.range gs.length, alg (C (c m)) * esem R.M θ k (gs.getD m ([], []))) :
    IntInf K L (zMap K L X ^ (rdeBounds (k + 1) P true η o e fr gs).1.toNat * Z) := by
  refine (intInf_iff_forall_factor _).2 fun I ↦ ?_
  have := Fac.faithfulSMul I F K[X]
  obtain ⟨h1, h2, h3⟩ := atInf_inst (K := K) F (E := Fac L I)
  have hq : tp (fracF P.O true fr).2.1 ≠ 0 := (normFrac_spec R.M fr).2.1.ne_zero
  rw [map_mul, map_pow, zMap_mk]
  exact rdeAuto_intInf_exp R η o e fr gs hηok (hD_fac _ hD I) hW
    (fun i hi ↦ intInf_basis_fac F R.M I o hd e hnorm i hi) hl hs hd hdet hgs c
    (hZ_fac R I _ _ hq gs (fun g hg ↦ (hgs g hg).1) c hZ)

include F in
/-- **`rdeAuto`'s bound at infinity at an primitive level, for a reduced `L`.** -/
theorem rdeAuto_intInf_prim_red (η : α) (o : Ord α) (e : List ℤ) (fr : GPoly α × GPoly α)
    (gs : List (El α))
    (hD : ∀ p : K[X], (alg p)′ = alg (implicitDeriv (C (R.M.sem η)) p))
    (hW : NoNewConst (C (R.M.sem η)))
    (hnorm : ∀ y : Fin (k + 1) → F, IntInf K L (∑ i, algebraMap F L (y i) * wv R.M θ k o i) ↔
      ∀ i : Fin (k + 1), y i * tE K F ^ (-e.getD i 0) ∈ infRing K F)
    (hl : o.2.length = k + 1) (hs : ∀ r ∈ o.2, rsem R.M r ∈ supp (k + 1)) (hd : tp o.1 ≠ 0)
    (hdet : (matOf R.M (k + 1) o.2).det ≠ 0) (hgs : ∀ g ∈ gs, ElOk R.M k g) (c : ℕ → K)
    {Z : L} (hZ : Z′ + alg (tp (fracF P.O false fr).1) *
        Ring.inverse (alg (tp (fracF P.O false fr).2.1)) * Z =
      ∑ m ∈ Finset.range gs.length, alg (C (c m)) * esem R.M θ k (gs.getD m ([], []))) :
    IntInf K L (zMap K L X ^ (rdeBounds (k + 1) P false η o e fr gs).1.toNat * Z) := by
  refine (intInf_iff_forall_factor _).2 fun I ↦ ?_
  have := Fac.faithfulSMul I F K[X]
  obtain ⟨h1, h2, h3⟩ := atInf_inst (K := K) F (E := Fac L I)
  have hq : tp (fracF P.O false fr).2.1 ≠ 0 := (normFrac_spec R.M fr).2.1.ne_zero
  rw [map_mul, map_pow, zMap_mk]
  exact rdeAuto_intInf_prim R η o e fr gs (hD_fac _ hD I) hW
    (fun i hi ↦ intInf_basis_fac F R.M I o hd e hnorm i hi) hl hs hd hdet hgs c
    (hZ_fac R I _ _ hq gs (fun g hg ↦ (hgs g hg).1) c hZ)

end Inf

end VerifiedRisch.R2
