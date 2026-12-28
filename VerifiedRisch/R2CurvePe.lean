import VerifiedRisch.R2DerivSpan
import VerifiedRisch.R2Decide
import VerifiedRisch.ParLevel

/-!
# Integrands with unknown constants on a curve over a level

`curvePe` follows `decideL` with several integrands `gⱼ` at once: `derivSpan` on the traceless parts of the `gⱼ` and of the
logarithmic derivatives of the covering logarithms, then the level below (`peF`) on what is left of their traces.
-/

open Polynomial Differential

set_option linter.unusedSectionVars false

namespace VerifiedRisch.R2

open GPoly Ech

section Away

variable {R A : Type*} [CommRing R] [CommRing A] (φ : R →+* A) (e : R)


lemma awayInt_zero : AwayInt φ e (0 : A) := ⟨0, by simpa using φ.isIntegralElem_zero⟩

lemma AwayInt.add {x y : A} (hx : AwayInt φ e x) (hy : AwayInt φ e y) : AwayInt φ e (x + y) := by
  obtain ⟨N, hN⟩ := hx
  obtain ⟨M, hM⟩ := hy
  have hp : ∀ M, φ.IsIntegralElem (φ e ^ M) := fun M ↦ by rw [← map_pow]; exact φ.isIntegralElem_map
  refine ⟨N + M, ?_⟩
  have h1 : φ e ^ (N + M) * x = φ e ^ M * (φ e ^ N * x) := by ring
  have h2 : φ e ^ (N + M) * y = φ e ^ N * (φ e ^ M * y) := by ring
  rw [mul_add, h1, h2]
  exact RingHom.IsIntegralElem.add φ (RingHom.IsIntegralElem.mul φ ((hp M)) hN)
    (RingHom.IsIntegralElem.mul φ ((hp N)) hM)

lemma AwayInt.mul_map {x : A} (hx : AwayInt φ e x) (c : R) : AwayInt φ e (φ c * x) := by
  obtain ⟨N, hN⟩ := hx
  refine ⟨N, ?_⟩
  rw [show φ e ^ N * (φ c * x) = φ c * (φ e ^ N * x) by ring]
  exact RingHom.IsIntegralElem.mul φ φ.isIntegralElem_map hN

lemma awayInt_sum (n : ℕ) (c : ℕ → R) (g : ℕ → A) (hg : ∀ j < n, AwayInt φ e (g j)) :
    AwayInt φ e (∑ j ∈ Finset.range n, φ (c j) * g j) := by
  induction n with
  | zero => simpa using awayInt_zero φ e
  | succ n ih =>
    rw [Finset.sum_range_succ]
    exact AwayInt.add φ e (ih fun j hj ↦ hg j (by omega)) (AwayInt.mul_map φ e (hg n (by omega)) _)

end Away


section Core

variable {K : Type} [Field K] [Differential K] [CharZero K] {F L : Type} [Field F] [Differential F]
  [CharZero F] [Field L] [Differential L] [Algebra F L] [DifferentialAlgebra F L]
  [FiniteDimensional F L]

omit [Differential F] [Differential L] [CharZero F] [DifferentialAlgebra F L] in
lemma ntr_alg_mul (a : F) (y : L) : ntr F (algebraMap F L a * y) = a * ntr F y := by
  rw [ntr, ntr, ← Algebra.smul_def, map_smul, smul_eq_mul]; ring

omit [Differential F] [Differential L] [CharZero F] [DifferentialAlgebra F L] in
lemma ntr_add (x y : L) : ntr F (x + y) = ntr F x + ntr F y := by
  rw [ntr, ntr, ntr, map_add, mul_add]

omit [Differential F] [Differential L] [CharZero F] [DifferentialAlgebra F L] in
lemma ntr_sum {ι : Type*} (s : Finset ι) (f : ι → L) :
    ntr F (∑ i ∈ s, f i) = ∑ i ∈ s, ntr F (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ntr]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ntr_add, ih]

omit [Differential F] [Differential L] [CharZero F] [DifferentialAlgebra F L] in
lemma ntr_neg (x : L) : ntr F (-x) = -ntr F x := by rw [ntr, ntr, map_neg, mul_neg]

end Core

section Split

variable {K : Type} [Field K] [Differential K] [CharZero K] {F L : Type} [Field F] [Differential F]
  [CharZero F] [Field L] [Differential L] [Algebra F L] [DifferentialAlgebra F L]
  [FiniteDimensional F L] [Algebra K[X] L] [FaithfulSMul K[X] L] [Algebra K L]
  [IsScalarTower K K[X] L] [Algebra K[X] F] [IsFractionRing K[X] F] [IsScalarTower K[X] F L]

/-- **An integrand `Σ xⱼ gⱼ` with constant `xⱼ` is elementary** exactly when, for some constants `cᵢ`, its traceless part is a
derivative plus `Σ cᵢ` times the traceless logarithmic derivatives of the covering logarithms, and what is left of the traces is
elementary below. -/
theorem elem_split (w : K[X])
    (hD : ∀ p : K[X], (algebraMap K[X] L p)′ = algebraMap K[X] L (implicitDeriv w p))
    (hconst : ∀ a : F, a′ = 0 → ∃ c : K, a = algebraMap K[X] F (C c))
    (hcF : ∀ c : K, c′ = 0 → (algebraMap K[X] F (C c))′ = 0)
    (hcl : ∀ x : L, IsIntegral K x → ∃ c : K, x = algebraMap K[X] L (C c))
    {e : K[X]} (he : e ≠ 0) (hnorm : ∀ p : K[X], Irreducible p → ¬ p ∣ e → ¬ p ∣ implicitDeriv w p)
    {r : ℕ} {us : ℕ → L} (hus : LogCover K e r us) (n : ℕ) (g : ℕ → L)
    (hg : ∀ j < n, AwayInt (algebraMap K[X] L) e (g j)) (x : ℕ → K) (hx : ∀ j < n, (x j)′ = 0) :
    HasElementaryIntegral (∑ j ∈ Finset.range n, algebraMap K[X] L (C (x j)) * g j) ↔
      ∃ c : ℕ → K, (∀ i < r, (c i)′ = 0) ∧
        (∃ Z : L, Z′ = ∑ j ∈ Finset.range n, algebraMap K[X] L (C (x j)) * traceless F (g j) -
          ∑ i ∈ Finset.range r, algebraMap K[X] L (C (c i)) *
            traceless F (Differential.logDeriv (us i))) ∧
        HasElementaryIntegral (∑ j ∈ Finset.range n, algebraMap K[X] F (C (x j)) * ntr F (g j) -
          ∑ i ∈ Finset.range r, algebraMap K[X] F (C (c i)) *
            ntr F (Differential.logDeriv (us i))) := by
  have hAF : ∀ c : K, algebraMap K[X] L (C c) = algebraMap F L (algebraMap K[X] F (C c)) :=
    fun c ↦ IsScalarTower.algebraMap_apply _ _ _ _
  set f : L := ∑ j ∈ Finset.range n, algebraMap K[X] L (C (x j)) * g j with hf
  have htl : traceless F f = ∑ j ∈ Finset.range n, algebraMap K[X] L (C (x j)) *
      traceless F (g j) := by
    rw [hf, traceless_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [hAF, traceless_mul]
  have hnt : ntr F f = ∑ j ∈ Finset.range n, algebraMap K[X] F (C (x j)) * ntr F (g j) := by
    rw [hf, ntr_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [hAF, ntr_alg_mul]
  have hus0 : ∀ i < r, us i ≠ 0 := hus.1
  constructor
  · intro hel
    have haway : AwayInt (algebraMap K[X] L) e f := awayInt_sum _ e n _ g hg
    obtain ⟨Z, c, hc, hZ⟩ := exists_primitive (F := F) w hD hconst hcl he hnorm hus haway hel
    refine ⟨c, hc, ⟨Z, ?_⟩, ?_⟩
    · rw [← htl, hZ]; ring
    · have := hasElementaryIntegral_rest hel r (fun i ↦ algebraMap K[X] F (C (c i))) us
        (fun i hi ↦ hcF _ (hc i hi)) hus0
      rwa [hnt] at this
  · rintro ⟨c, hc, ⟨Z, hZ⟩, hrest⟩
    have hcL : ∀ i < r, (algebraMap K[X] L (C (c i)))′ = 0 := fun i hi ↦ by
      rw [hD, implicitDeriv_C, hc i hi, C_0, map_zero]
    have key : f = Z′ + ∑ i ∈ Finset.range r, algebraMap K[X] L (C (c i)) *
          Differential.logDeriv (us i) +
        algebraMap F L (ntr F f - ∑ i ∈ Finset.range r, algebraMap K[X] F (C (c i)) *
          ntr F (Differential.logDeriv (us i))) := by
      have e1 : f = traceless F f + algebraMap F L (ntr F f) := by rw [traceless_eq]; ring
      have e2 : traceless F f = Z′ + ∑ i ∈ Finset.range r, algebraMap K[X] L (C (c i)) *
          traceless F (Differential.logDeriv (us i)) := by rw [htl, hZ]; ring
      rw [map_sub, map_sum]
      simp only [map_mul, ← hAF]
      conv_lhs => rw [e1, e2]
      simp only [traceless_eq, mul_sub, Finset.sum_sub_distrib]
      ring
    have : CharZero L := charZero_of_injective_algebraMap (algebraMap F L).injective
    rw [key]
    refine ((hasElementaryIntegral_of_deriv Z).add (HasElementaryIntegral.sum _ _ fun i hi ↦ ?_)).add
      (by rw [hnt]; exact hrest.over_ext L)
    have hi' := Finset.mem_range.1 hi
    exact (hasElementaryIntegral_logDeriv (hus0 i hi')).const_mul _ (hcL i hi')

end Split

section Aux

lemma lin_eq_sum {β V K : Type*} [Field K] [AddCommGroup V] [Module K V] (f : β → V) (l : List β)
    (d : β) (x : ℕ → K) :
    lin f l x = ∑ i ∈ Finset.range l.length, x i • f (l.getD i d) := by
  induction l generalizing x with
  | nil => simp
  | cons b l ih =>
    rw [lin_cons, ih, List.length_cons, Finset.sum_range_succ']
    simp [add_comm]

lemma getD_map' {β γ : Type*} (f : β → γ) (l : List β) (d : β) (d' : γ) (j : ℕ)
    (hj : j < l.length) : (l.map f).getD j d' = f (l.getD j d) := by
  rw [List.getD_eq_getElem _ _ hj, List.getD_eq_getElem _ _ (by simpa using hj), List.getElem_map]

lemma traceless_neg' {F L : Type*} [Field F] [Field L] [Algebra F L] (x : L) :
    traceless F (-x) = -traceless F x := by
  simp only [traceless, map_neg, mul_neg]; ring

lemma take_of_len {α K : Type*} {O : COps α} [Field K] [Differential K] {M : CField α K O} {m n : ℕ}
    (h : n ≤ m) {adm : (ℕ → K) → Prop} {Bs : List (List α)} (hs : SpanSpec M m adm Bs) :
    SpanSpec M n (fun x ↦ ∃ y : ℕ → K, (∀ j, (y j)′ = 0) ∧
      adm fun j ↦ if j < n then x j else y (j - n)) (Bs.map (List.take n)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  exact spanSpec_take hs

end Aux

section Code

variable {α : Type*}

/-- `Σ bⱼ eⱼ` over the field of fractions, `bⱼ` constants of the base (codes of `α`) and `eⱼ` the elements. -/
def lcFrac (O : COps α) (Q : COps (GFrac α)) (es : List (GFrac α)) (b : List α) : GFrac α :=
  CodeEval.sumC Q ((List.range es.length).map fun j ↦ Q.mul ([b.getD j O.zero], [O.one]) (es.getD j ([], [O.one])))

/-- A basis of the constants `x` for which `Σ xⱼ gⱼ` has an elementary integral, given the logarithms `us` and the procedure `peF`
for the level `K(t)` below. -/
def curvePe (n : ℕ) (fs : Row α) (P : RischOps α)
    (orc : ℕ → Row α → Ord α → List ℤ → α → List (List α) → List (List α) × List (List α))
    (peF : List (GFrac α) → List (List α)) (exp : Bool) (η : α) (us : List (El α))
    (gs : List (El α)) : List (List α) :=
  let es := gs ++ (us.map (elLd P.O n fs (ktW P.O exp η))).map (negEl P.O)
  let Bs := derivSpan n fs P orc exp η (es.map (elTl P.O n fs))
  let tr := es.map (elTr P.O n fs)
  ((peF (Bs.map (lcFrac P.O (P.O.nmonomial (ktW P.O exp η)) tr))).map
    (vcomb P.O es.length Bs)).map (List.take gs.length)

end Code

section SemCode

variable {α : Type*} {K : Type*} {O : COps α} [Field K] [Differential K] [CharZero K] (M : CField α K O)

/-- `lcFrac` is the combination `Σⱼ bⱼ eⱼ`. -/
lemma sem_lcFrac (w : GPoly α) (es : List (GFrac α)) (b : List α) :
    GFrac.sem M (lcFrac O (O.nmonomial w) es b) = ∑ j ∈ Finset.range es.length,
      algebraMap K (RatFunc K) (M.sem (b.getD j O.zero)) *
        GFrac.sem M (es.getD j ([], [O.one])) := by
  unfold lcFrac
  letI : Differential (RatFunc K) := ratFuncOfDeriv (GPoly.toPoly M w)
  have := CodeEval.sem_sumC_range (O.nmonomial w) (CField.nmonomial M w) es.length
    fun j ↦ (O.nmonomial w).mul ([b.getD j O.zero], [O.one]) (es.getD j ([], [O.one]))
  refine this.trans (Finset.sum_congr rfl fun j _ ↦ ?_)
  rw [(CField.nmonomial M w).sem_mul]
  exact congrArg (· * _) (sem_liftC M _)

end SemCode

theorem curvePe_spec (T : XLevel) {L : Type} [Field L] [Differential L] [Algebra T.K[X] L]
    [FaithfulSMul T.K[X] L] [Algebra T.K L] [IsScalarTower T.K T.K[X] L]
    [Algebra (RatFunc T.K) L] [IsScalarTower T.K[X] (RatFunc T.K) L]
    [FiniteDimensional (RatFunc T.K) L] {θ : L} {k : ℕ} {fs : Row T.α}
    (exp : Bool) (u : T.α) (hu : exp = false → T.R.M.sem u ≠ 0)
    (hconst : letI := ratFuncOfDeriv (GPoly.toPoly T.R.M (ktW T.P.O exp (ktEta T.P.O exp u)))
      ∀ a : RatFunc T.K, a′ = 0 → a ∈ Set.range (algebraMap T.K (RatFunc T.K)))
    (S : Setup T.R.M θ k fs)
    (hsp : ⊤ ≤ Submodule.span (RatFunc T.K) (Set.range fun i : Fin (k + 1) ↦ θ ^ (i : ℕ)))
    (hD : ∀ p : T.K[X], (algebraMap T.K[X] L p)′ = algebraMap T.K[X] L
      (implicitDeriv (GPoly.toPoly T.R.M (ktW T.P.O exp (ktEta T.P.O exp u))) p))
    (hcl : ∀ x : L, IsIntegral T.K x → ∃ c : T.K, x = algebraMap T.K[X] L (C c))
    (peF : List (GFrac T.α) → List (List T.α))
    (hpeF : letI := ratFuncOfDeriv (GPoly.toPoly T.R.M (ktW T.P.O exp (ktEta T.P.O exp u)))
      ∀ qs : List (GFrac T.α), SpanSpec T.R.M qs.length
        (fun x ↦ HasElementaryIntegral (lin (GFrac.sem T.R.M) qs x)) (peF qs))
    (gs : List (El T.α)) (hgs : ∀ g ∈ gs, ElOk T.R.M k g) (us : List (El T.α))
    (e : GPoly T.α) (he : GPoly.toPoly T.R.M e ≠ 0) (heX : exp = true → X ∣ GPoly.toPoly T.R.M e)
    (heg : ∀ g ∈ gs, GPoly.toPoly T.R.M g.1 ∣ GPoly.toPoly T.R.M e) (hcover : Covers T θ k e us) :
    SpanSpec T.R.M gs.length (fun x ↦ HasElementaryIntegral (∑ m ∈ Finset.range gs.length,
        algebraMap T.K[X] L (C (x m)) * esem T.R.M θ k (gs.getD m ([], []))))
      (curvePe (k + 1) fs T.P (T.orc exp (ktEta T.P.O exp u)) peF exp (ktEta T.P.O exp u) us gs) := by
  classical
  have : NzUnit T.K L := nzUnit_field
  set η := ktEta T.P.O exp u with hη
  let _ : Differential (RatFunc T.K) := ratFuncOfDeriv (GPoly.toPoly T.R.M (ktW T.P.O exp η))
  have hDA : DifferentialAlgebra (RatFunc T.K) L := differentialAlgebra_ratFunc _ hD
  have hinv := invOk_of_sep T.R.M (RatFunc T.K) S
  obtain ⟨hus, hcov⟩ := hcover
  obtain ⟨hvok, htok, hval⟩ := logs_spec T.R.M S hsp _ hD hinv us hus hcov.1
  have hnorm : ∀ p : T.K[X], Irreducible p → ¬ p ∣ GPoly.toPoly T.R.M e →
      ¬ p ∣ implicitDeriv (GPoly.toPoly T.R.M (ktW T.P.O exp η)) p := fun p hp hpe ↦
    normal_of_not_X T.R.M exp η hconst p hp fun h hX ↦
      hpe ((irreducible_X.associated_of_dvd hp hX).symm.dvd.trans (heX h))
  have hconst' : ∀ a : RatFunc T.K, a′ = 0 →
      ∃ c : T.K, a = algebraMap T.K[X] (RatFunc T.K) (C c) := fun a ha ↦ by
    obtain ⟨c, rfl⟩ := hconst a ha
    exact ⟨c, (RatFunc.algebraMap_C c).symm⟩
  have hcF : ∀ c : T.K, c′ = 0 → (algebraMap T.K[X] (RatFunc T.K) (C c))′ = 0 := fun c hc ↦ by
    rw [ratFuncOfDeriv_algebraMap, implicitDeriv_C, hc, C_0, map_zero]
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap (RatFunc T.K) L).injective
  have hAway : ∀ g ∈ gs, AwayInt (algebraMap T.K[X] L) (GPoly.toPoly T.R.M e)
      (esem T.R.M θ k g) := by
    intro f hfg
    have hf := hgs f hfg
    obtain ⟨q, hq⟩ := heg f hfg
    have hf0 : algebraMap T.K[X] L (GPoly.toPoly T.R.M f.1) ≠ 0 :=
      (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective T.K[X] L)).2 hf.1
    refine ⟨1, ?_⟩
    have h1 : algebraMap T.K[X] L (GPoly.toPoly T.R.M e) ^ 1 * esem T.R.M θ k f =
        algebraMap T.K[X] L q * ev T.R.M θ (k + 1) f.2 := by
      rw [esem_eq_div, hq, map_mul]; field_simp
    rw [h1]
    have := NzUnit.noZeroSMulDivisors (K := T.K) (L := L)
    have hθi : IsIntegral T.K[X] θ := S.isIntegral_theta fs
    exact (isIntegral_algebraMap (R := T.K[X])).mul
      (IsIntegral.sum _ fun j _ ↦ (isIntegral_algebraMap (R := T.K[X])).mul (hθi.pow j))
  set vs := us.map (elLd T.P.O (k + 1) fs (ktW T.P.O exp η)) with hvs
  set cu : ℕ → L := fun i ↦ esem T.R.M θ k (us.getD i ([], [])) with hcu
  set es := gs ++ vs.map (negEl T.P.O) with hes
  have hr : vs.length = us.length := by simp [hvs]
  have hN : es.length = gs.length + us.length := by simp [hes, hr]
  have hesok : ∀ g ∈ es, ElOk T.R.M k g := by
    intro g hg
    rcases List.mem_append.1 hg with h | h
    · exact hgs g h
    · obtain ⟨v, hv, rfl⟩ := List.mem_map.1 h
      exact (negEl_spec T.R.M θ k v (hvok v hv)).1
  have hEg : ∀ j < gs.length, esem T.R.M θ k (es.getD j ([], [])) =
      esem T.R.M θ k (gs.getD j ([], [])) := by
    intro j hj
    rw [hes, List.getD_append _ _ _ _ hj]
  have hEu : ∀ i < us.length, esem T.R.M θ k (es.getD (gs.length + i) ([], [])) =
      -Differential.logDeriv (cu i) := by
    intro i hi
    have hi' : i < vs.length := hr ▸ hi
    rw [hes, List.getD_append_right _ _ _ _ (by omega), Nat.add_sub_cancel_left,
      getD_map' _ vs ([], []) _ i hi', (negEl_spec T.R.M θ k _ (hvok _ (by rw [List.getD_eq_getElem _ _ hi']; exact List.getElem_mem hi'))).2,
      (hval i hi).1]
  have hlenTl : (es.map (elTl T.P.O (k + 1) fs)).length = es.length := List.length_map _
  have hesm : ∀ j < es.length, esem T.R.M θ k ((es.map (elTl T.P.O (k + 1) fs)).getD j ([], [])) =
      traceless (RatFunc T.K) (esem T.R.M θ k (es.getD j ([], []))) := by
    intro j hj
    rw [getD_map' _ es ([], []) _ j hj]
    exact (elTl_spec T.R.M S hsp _ (hesok _ (by
      rw [List.getD_eq_getElem _ _ hj]; exact List.getElem_mem hj))).2
  have hB := derivSpan_spec T (RatFunc T.K) S hsp exp η hD hconst (fun _ ↦ ktEta_ok T.R exp u)
    (es.map (elTl T.P.O (k + 1) fs)) (by
      intro g hg
      obtain ⟨g0, hg0, rfl⟩ := List.mem_map.1 hg
      exact (elTl_spec T.R.M S hsp g0 (hesok g0 hg0)).1)
  set Bs := derivSpan (k + 1) fs T.P (T.orc exp η) exp η (es.map (elTl T.P.O (k + 1) fs)) with hBs
  set tr := es.map (elTr T.P.O (k + 1) fs) with htr
  have hlentr : tr.length = es.length := List.length_map _
  have hsemtr : ∀ j < es.length, GFrac.sem T.R.M (tr.getD j ([], [T.P.O.one])) =
      ntr (RatFunc T.K) (esem T.R.M θ k (es.getD j ([], []))) := by
    intro j hj
    rw [htr, getD_map' _ es ([], []) _ j hj]
    exact elTr_spec T.R.M S hsp _ (hesok _ (by
      rw [List.getD_eq_getElem _ _ hj]; exact List.getElem_mem hj))
  rw [hlenTl] at hB
  set Pr : (ℕ → T.K) → Prop := fun x ↦ HasElementaryIntegral (lin (GFrac.sem T.R.M) tr x) with hPr
  have hPcong : ∀ x y : ℕ → T.K, (∀ j < es.length, x j = y j) → (Pr x ↔ Pr y) := fun x y hxy ↦ by
    simp only [hPr]
    rw [lin_congr (fun _ _ ↦ rfl) (fun j hj ↦ hxy j (hlentr ▸ hj))]
  set qs := Bs.map (lcFrac T.P.O (T.P.O.nmonomial (ktW T.P.O exp η)) tr) with hqs
  have hlcF : ∀ v : List T.α, GFrac.sem T.R.M (lcFrac T.P.O (T.P.O.nmonomial (ktW T.P.O exp η)) tr v) =
      lin (GFrac.sem T.R.M) tr (vec T.R.M v) := by
    intro v
    rw [sem_lcFrac, lin_eq_sum _ tr ([], [T.P.O.one]), hlentr]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [Algebra.smul_def]; rfl
  have hCs : SpanSpec T.R.M Bs.length (fun z ↦ Pr (bval T.R.M Bs z)) (peF qs) := by
    have h0 := hpeF qs
    have hl : qs.length = Bs.length := List.length_map _
    rw [hl] at h0
    refine h0.congr fun z _ ↦ ?_
    simp only [hPr]
    rw [lin_bval T.R.M, hqs, lin_map]
    simp only [hlcF]
  have hcomb := spanSpec_comp hB hPcong hCs
  have hT := take_of_len (n := gs.length) (by omega) hcomb
  have hus0 : ∀ i < us.length, cu i ≠ 0 := hcov.1
  have hNsplit : ∀ (h : ℕ → L), ∑ m ∈ Finset.range es.length, h m =
      ∑ m ∈ Finset.range gs.length, h m + ∑ i ∈ Finset.range us.length, h (gs.length + i) := by
    intro h; rw [hN, Finset.sum_range_add]
  have hC : ∀ c : T.K, algebraMap T.K[X] L (C c) =
      algebraMap (RatFunc T.K) L (algebraMap T.K[X] (RatFunc T.K) (C c)) := fun c ↦
    IsScalarTower.algebraMap_apply _ _ _ _
  have S1 : ∀ (x y : ℕ → T.K), ∑ m ∈ Finset.range es.length, algebraMap T.K[X] L
        (C ((fun j ↦ if j < gs.length then x j else y (j - gs.length)) m)) *
        esem T.R.M θ k ((es.map (elTl T.P.O (k + 1) fs)).getD m ([], [])) =
      ∑ m ∈ Finset.range gs.length, algebraMap T.K[X] L (C (x m)) *
        traceless (RatFunc T.K) (esem T.R.M θ k (gs.getD m ([], []))) -
      ∑ i ∈ Finset.range us.length, algebraMap T.K[X] L (C (y i)) *
        traceless (RatFunc T.K) (Differential.logDeriv (cu i)) := by
    intro x y
    rw [hNsplit, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hm' := Finset.mem_range.1 hm
      beta_reduce
      rw [if_pos hm', hesm m (by omega), hEg m hm']
    · refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi' := Finset.mem_range.1 hi
      beta_reduce
      rw [if_neg (by omega), Nat.add_sub_cancel_left, hesm _ (by omega), hEu i hi',
        traceless_neg', mul_neg]
  have S2 : ∀ (x y : ℕ → T.K), lin (GFrac.sem T.R.M) tr
        (fun j ↦ if j < gs.length then x j else y (j - gs.length)) =
      ∑ m ∈ Finset.range gs.length, algebraMap T.K[X] (RatFunc T.K) (C (x m)) *
        ntr (RatFunc T.K) (esem T.R.M θ k (gs.getD m ([], []))) -
      ∑ i ∈ Finset.range us.length, algebraMap T.K[X] (RatFunc T.K) (C (y i)) *
        ntr (RatFunc T.K) (Differential.logDeriv (cu i)) := by
    intro x y
    rw [lin_eq_sum _ tr ([], [T.P.O.one]), hlentr, hN, Finset.sum_range_add, sub_eq_add_neg,
      ← Finset.sum_neg_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hm' := Finset.mem_range.1 hm
      rw [if_pos hm', hsemtr m (by omega), hEg m hm', Algebra.smul_def, RatFunc.algebraMap_C, RatFunc.algebraMap_eq_C]
    · refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi' := Finset.mem_range.1 hi
      rw [if_neg (by omega), Nat.add_sub_cancel_left, hsemtr _ (by omega), hEu i hi', ntr_neg,
        Algebra.smul_def, RatFunc.algebraMap_C, RatFunc.algebraMap_eq_C, mul_neg]
  refine hT.congr fun x hx ↦ ?_
  have hES := elem_split (F := RatFunc T.K) (GPoly.toPoly T.R.M (ktW T.P.O exp η)) hD hconst' hcF
    hcl he hnorm hcov gs.length (fun j ↦ esem T.R.M θ k (gs.getD j ([], [])))
    (fun j hj ↦ hAway _ (by rw [List.getD_eq_getElem _ _ hj]; exact List.getElem_mem hj)) x hx
  rw [hES]
  constructor
  · rintro ⟨c, hc, ⟨Z, hZ⟩, hrest⟩
    set y : ℕ → T.K := fun i ↦ if i < us.length then c i else 0 with hy
    have hyc : ∀ i < us.length, y i = c i := fun i hi ↦ by simp [hy, hi]
    have hycon : ∀ j, (y j)′ = 0 := fun j ↦ by
      by_cases hj : j < us.length
      · rw [hyc j hj]; exact hc j hj
      · simp [hy, hj]
    have e1 := S1 x y
    have e2 := S2 x y
    have s1 : ∑ i ∈ Finset.range us.length, algebraMap T.K[X] L (C (y i)) *
        traceless (RatFunc T.K) (Differential.logDeriv (cu i)) =
        ∑ i ∈ Finset.range us.length, algebraMap T.K[X] L (C (c i)) *
        traceless (RatFunc T.K) (Differential.logDeriv (cu i)) :=
      Finset.sum_congr rfl fun i hi ↦ by rw [hyc i (Finset.mem_range.1 hi)]
    have s2 : ∑ i ∈ Finset.range us.length, algebraMap T.K[X] (RatFunc T.K) (C (y i)) *
        ntr (RatFunc T.K) (Differential.logDeriv (cu i)) =
        ∑ i ∈ Finset.range us.length, algebraMap T.K[X] (RatFunc T.K) (C (c i)) *
        ntr (RatFunc T.K) (Differential.logDeriv (cu i)) :=
      Finset.sum_congr rfl fun i hi ↦ by rw [hyc i (Finset.mem_range.1 hi)]
    rw [s1] at e1
    rw [s2] at e2
    refine ⟨y, hycon, ⟨Z, ?_⟩, ?_⟩
    · beta_reduce
      rw [e1]; exact hZ
    · simp only [hPr]
      rw [e2]; exact hrest
  · rintro ⟨y, hy, ⟨Z, hZ⟩, hP⟩
    have e1 := S1 x y
    have e2 := S2 x y
    refine ⟨y, fun i _ ↦ hy i, ⟨Z, ?_⟩, ?_⟩
    · rw [← e1]; exact hZ
    · rw [← e2]; exact hP

end VerifiedRisch.R2
