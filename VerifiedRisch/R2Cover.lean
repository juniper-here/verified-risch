import VerifiedRisch.R2Away
import VerifiedRisch.R2AlgConst
import VerifiedRisch.R2IntL
import RischTragerBronstein.Elementary.TraceDeriv

/-!
# Which logarithms are enough on a curve over a level

Let `L` be a curve over a level `K(t)`: a finite extension of `F = K(t)` in which `K` is
algebraically closed. Let `e ∈ K[t]` contain the poles of the integrand and the special
irreducibles, and let `us` be elements of `L` with `LogCover e us`: over every finite extension of
`L` by constants, a unit away from `e` is, up to a power and a factor algebraic over `K`, a product
of integer powers of the `us`. Such `us` are what the integer relations between the points over
`e` and over infinity give (the torsion test is the case of one point of degree zero).

`exists_primitive_of_trace_zero`: if `f ∈ L` has trace `0` over `F`, is integral away from `e` and
has an elementary integral, then `f = Z′ + Σ cₖ vₖ` with `Z ∈ L`, constants `cₖ ∈ K` and
`vₖ = usₖ′/usₖ − Tr(usₖ′/usₖ)/[L : F]`. So for an integrand of trace zero `integrateL` with these
`vₖ` decides, and the trace itself is an integrand of the level `F`.

Taking traces first is what makes the statement this short: subtracting `Tr/[L : F]` kills every
integrand that comes from `K` or from `F`, so nothing is left to integrate over `K`.
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false

namespace VerifiedRisch.R2

/-! ### Elements algebraic over the base -/

section Alg

variable {K E : Type*} [Field K] [Differential K] [CharZero K] [Field E] [Differential E]
  [Algebra K E] [DifferentialAlgebra K E]

/-- The derivative of an element algebraic over `K` is algebraic over `K`. -/
lemma isIntegral_deriv {a : E} (ha : IsIntegral K a) : IsIntegral K a′ := by
  set p := minpoly K a with hp
  have h1 : aeval a (derivative p) ≠ 0 :=
    (minpoly.irreducible ha).separable.aeval_derivative_ne_zero (minpoly.aeval K a)
  have h2 := deriv_aeval_eq (A := K) a p
  rw [hp, minpoly.aeval, map_zero, ← hp] at h2
  have h3 : a′ = -(aeval a (mapCoeffs p)) * (aeval a (derivative p))⁻¹ := by
    field_simp; linear_combination -h2
  rw [h3]
  have hK : ∀ q : K[X], IsIntegral K (aeval a q) := fun q ↦
    IsIntegral.of_mem_of_fg _ ha.fg_adjoin_singleton _ (aeval_mem_adjoin_singleton K a)
  exact (hK _).neg.mul (hK _).inv

lemma isIntegral_logDeriv {a : E} (ha : IsIntegral K a) :
    IsIntegral K (Differential.logDeriv a) := by
  rw [Differential.logDeriv, div_eq_mul_inv]
  exact (isIntegral_deriv ha).mul ha.inv

/-- The minimal polynomial of a constant has constant coefficients. -/
lemma minpoly_const {F E : Type*} [Field F] [Differential F] [Field E] [Differential E] [Algebra F E] [DifferentialAlgebra F E] {c : E} (hc : c′ = 0)
    (hi : IsIntegral F c) (j : ℕ) : ((minpoly F c).coeff j)′ = 0 := by
  set p := minpoly F c with hp
  have h2 := deriv_aeval_eq (A := F) c p
  rw [hp, minpoly.aeval, map_zero, ← hp, hc, mul_zero, add_zero] at h2
  have hmon := minpoly.monic hi
  have hz : mapCoeffs p = 0 := by
    by_contra hne
    have h3 := minpoly.degree_le_of_ne_zero F c hne h2.symm
    refine absurd h3 (not_le.2 ?_)
    rw [← hp, degree_eq_natDegree hmon.ne_zero, degree_lt_iff_coeff_zero]
    intro n hn
    rcases hn.eq_or_lt with rfl | hn
    · rw [coeff_mapCoeffs, hmon.coeff_natDegree, Derivation.map_one_eq_zero]
    · rw [coeff_mapCoeffs, coeff_eq_zero_of_natDegree_lt hn, map_zero]
  simpa using congrArg (coeff · j) hz

/-- A constant that is algebraic over `F` is algebraic over `K` when all constants of `F` lie
in `K`. -/
lemma isIntegral_of_const {F : Type*} [Field F] [Differential F] [CharZero F] [Algebra F E]
    [DifferentialAlgebra F E] [Algebra K F] [IsScalarTower K F E]
    (hconst : ∀ a : F, a′ = 0 → a ∈ Set.range (algebraMap K F))
    {c : E} (hc : c′ = 0) (hi : IsIntegral F c) : IsIntegral K c := by
  set p := minpoly F c with hp
  have hmon := minpoly.monic hi
  obtain ⟨q, hq⟩ : ∃ q : K[X], q.map (algebraMap K F) = p := by
    refine (mem_lifts p).1 ((lifts_iff_coeff_lifts p).2 fun n ↦ hconst _ (minpoly_const hc hi n))
  have hqm : q.Monic := by
    refine Polynomial.monic_of_injective (algebraMap K F).injective ?_
    rw [hq]; exact hmon
  exact ⟨q, hqm, by
    rw [← aeval_def, ← aeval_map_algebraMap F, hq]; exact minpoly.aeval F c⟩

end Alg

/-! ### Making the coefficients independent over `ℤ` -/

/-- A sum `Σ cᵢ uᵢ′/uᵢ` is a sum of the same kind whose constants are independent over `ℤ`. -/
lemma exists_indep_logs {E : Type*} [Field E] [Differential E] [CharZero E]
    (l : List (E × E)) (hl : ∀ p ∈ l, p.1′ = 0 ∧ p.2 ≠ 0) :
    ∃ (n : ℕ) (b U : Fin n → E), (∀ j, (b j)′ = 0) ∧ (∀ j, U j ≠ 0) ∧ LinearIndependent ℤ b ∧
      (l.map fun p : E × E ↦ p.1 * Differential.logDeriv p.2).sum = ∑ j, b j * Differential.logDeriv (U j) := by
  classical
  set M : Submodule ℤ E := Submodule.span ℤ (Set.range fun i : Fin l.length ↦ (l.get i).1)
    with hM
  have : Module.Finite ℤ M := Module.Finite.span_of_finite ℤ (Set.finite_range _)
  have : Module.IsTorsionFree ℤ M := inferInstance
  have hcM : ∀ i : Fin l.length, (l.get i).1 ∈ M := fun i ↦ Submodule.subset_span ⟨i, rfl⟩
  have hMc : ∀ x ∈ M, x′ = 0 := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx => obtain ⟨i, rfl⟩ := hx; exact (hl _ (l.get_mem i)).1
    | zero => exact map_zero _
    | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
    | smul a x _ hx => rw [map_zsmul, hx, smul_zero]
  let B := Module.finBasis ℤ M
  let m : Fin l.length → Fin (Module.finrank ℤ M) → ℤ := fun i j ↦ B.repr ⟨_, hcM i⟩ j
  have hu : ∀ i : Fin l.length, (l.get i).2 ≠ 0 := fun i ↦ (hl _ (l.get_mem i)).2
  refine ⟨_, fun j ↦ (B j : E), fun j ↦ ∏ i, (l.get i).2 ^ m i j, fun j ↦ hMc _ (B j).2,
    fun j ↦ Finset.prod_ne_zero_iff.2 fun i _ ↦ zpow_ne_zero _ (hu i),
    B.linearIndependent.map' M.subtype (by simp), ?_⟩
  have hci : ∀ i, (l.get i).1 = ∑ j, (m i j : E) * (B j : E) := fun i ↦ by
    have h := congrArg M.subtype (B.sum_repr ⟨_, hcM i⟩)
    rw [map_sum] at h
    refine h.symm.trans (Finset.sum_congr rfl fun j _ ↦ ?_)
    rw [map_zsmul, zsmul_eq_mul]; rfl
  calc (l.map fun p : E × E ↦ p.1 * Differential.logDeriv p.2).sum
      = ∑ i : Fin l.length, (l.get i).1 * Differential.logDeriv (l.get i).2 := by
        rw [← List.sum_ofFn]; congr 1
        refine List.ext_getElem (by simp) fun n _ _ ↦ by simp
    _ = ∑ i : Fin l.length, ∑ j, (m i j : E) * (B j : E) * Differential.logDeriv (l.get i).2 :=
        Finset.sum_congr rfl fun i _ ↦ by rw [← Finset.sum_mul, ← hci i]
    _ = _ := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Differential.logDeriv_prod _ _ _ fun i _ ↦ zpow_ne_zero _ (hu i), Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [R2.logDeriv_zpow' (hu i)]; ring

/-- **An elementary integral over finitely many algebraic constants**, with coefficients
independent over `ℤ`. -/
theorem exists_liouville_finConst {L : Type} [Field L] [Differential L] [CharZero L] {f : L}
    (h : HasElementaryIntegral f) :
    ∃ (E : Type) (_ : Field E) (_ : Differential E) (_ : Algebra L E)
      (_ : DifferentialAlgebra L E) (_ : FiniteDimensional L E),
      adjoin L {c : E | c′ = 0} = ⊤ ∧
      ∃ (n : ℕ) (b U : Fin n → E) (v : E), (∀ j, (b j)′ = 0) ∧ (∀ j, U j ≠ 0) ∧
        LinearIndependent ℤ b ∧
        algebraMap L E f = v′ + ∑ j, b j * Differential.logDeriv (U j) := by
  classical
  obtain ⟨v, l, hv, hl, heq⟩ := exists_liouville_algConst h
  -- finitely many constants
  have hfin : ∀ x ∈ adjoin L {c : AlgebraicClosure L | c′ = 0},
      ∃ T : Finset (AlgebraicClosure L), (∀ t ∈ T, t′ = 0) ∧
        x ∈ adjoin L (T : Set (AlgebraicClosure L)) := fun x hx ↦ by
    obtain ⟨T, hT, hxT⟩ := exists_finset_of_mem_adjoin hx
    exact ⟨T, fun t ht ↦ hT ht, hxT⟩
  obtain ⟨T, hT, hvT, hlT⟩ : ∃ T : Finset (AlgebraicClosure L), (∀ t ∈ T, t′ = 0) ∧
      v ∈ adjoin L (T : Set (AlgebraicClosure L)) ∧
      ∀ p ∈ l, p.1 ∈ adjoin L (T : Set (AlgebraicClosure L)) ∧
        p.2 ∈ adjoin L (T : Set (AlgebraicClosure L)) := by
    clear heq
    induction l with
    | nil =>
      obtain ⟨T, hT, hvT⟩ := hfin v hv
      exact ⟨T, hT, hvT, by simp⟩
    | cons p l ih =>
      obtain ⟨T, hT, hvT, hlT⟩ := ih fun q hq ↦ hl q (List.mem_cons_of_mem _ hq)
      obtain ⟨hp1, -, hp2⟩ := hl p List.mem_cons_self
      obtain ⟨T', hT', hpT'⟩ := hfin _ hp2
      have hle : adjoin L (T : Set (AlgebraicClosure L)) ≤
          adjoin L ((insert p.1 (T ∪ T') : Finset _) : Set (AlgebraicClosure L)) :=
        adjoin.mono L _ _ fun x hx ↦ by simp [Finset.mem_coe.1 hx]
      refine ⟨insert p.1 (T ∪ T'), fun t ht ↦ ?_, hle hvT, fun q hq ↦ ?_⟩
      · rcases Finset.mem_insert.1 ht with rfl | ht
        · exact hp1
        · exact (Finset.mem_union.1 ht).elim (hT t) (hT' t)
      · rcases List.mem_cons.1 hq with rfl | hq
        · exact ⟨subset_adjoin L _ (by simp), adjoin.mono L _ _
            (fun x hx ↦ by simp [Finset.mem_coe.1 hx]) hpT'⟩
        · exact ⟨hle (hlT q hq).1, hle (hlT q hq).2⟩
  set E := adjoin L (T : Set (AlgebraicClosure L)) with hE
  have : FiniteDimensional L E := finiteDimensional_adjoin fun x _ ↦
    Algebra.IsIntegral.isIntegral x
  have hcl : DerivClosed E := by
    have := (derivClosed_bot (F := L) (K := AlgebraicClosure L)).adjoin_set
      (T : Set (AlgebraicClosure L)) (fun x hx ↦ by rw [hT x hx]; exact zero_mem _)
    rwa [bot_sup_eq] at this
  let _ : Differential E := differentialOfDerivClosed hcl
  have hder : ∀ z : E, ((z′ : E) : AlgebraicClosure L) = (z : AlgebraicClosure L)′ := fun _ ↦ rfl
  have : DifferentialAlgebra L E := ⟨fun a ↦ Subtype.ext (deriv_algebraMap a)⟩
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap L E).injective
  refine ⟨E, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, ?_, ?_⟩
  · apply map_injective E.val
    rw [adjoin_map, ← AlgHom.fieldRange_eq_map, fieldRange_val]
    refine le_antisymm (adjoin_le_iff.2 ?_) (adjoin.mono L _ _ fun x hx ↦ ?_)
    · rintro _ ⟨y, -, rfl⟩; exact y.2
    · exact ⟨⟨x, subset_adjoin L _ hx⟩, Subtype.ext (hT x hx), rfl⟩
  let lE : List (E × E) := l.attach.map fun p ↦ (⟨p.1.1, (hlT _ p.2).1⟩, ⟨p.1.2, (hlT _ p.2).2⟩)
  obtain ⟨n, b, U, hb, hU, hli, hsum⟩ := exists_indep_logs lE fun q hq ↦ by
    obtain ⟨p, -, rfl⟩ := List.mem_map.1 hq
    exact ⟨Subtype.ext (hl _ p.2).1, fun h0 ↦ (hl _ p.2).2.1 (congrArg Subtype.val h0)⟩
  refine ⟨n, b, U, ⟨v, hvT⟩, hb, hU, hli, ?_⟩
  rw [← hsum]
  have key : algebraMap L (AlgebraicClosure L) f = E.val ((⟨v, hvT⟩ : E)′ +
      (lE.map fun p : E × E ↦ p.1 * Differential.logDeriv p.2).sum) := by
    rw [heq, map_add, map_list_sum, List.map_map, List.map_map]
    congr 1
    conv_lhs => rw [← List.attach_map_subtype_val l, List.map_map]
    rfl
  exact Subtype.ext key

/-! ### The logarithms that are enough -/

/-- **The logarithms `us` cover the units away from `e`**: over every finite extension `E` of `L`
by constants, a power of a unit away from `e` is a product of integer powers of the `us`, up to a
factor that is algebraic over `K`. -/
def LogCover (K : Type) [Field K] {L : Type} [Field L] [Differential L] [Algebra K[X] L]
    (e : K[X]) (r : ℕ) (us : ℕ → L) : Prop :=
  (∀ i < r, us i ≠ 0) ∧
  ∀ (E : Type) [Field E] [Differential E] [Algebra L E] [DifferentialAlgebra L E]
    [FiniteDimensional L E], adjoin L {c : E | c′ = 0} = ⊤ →
    ∀ u : E, AwayUnit ((algebraMap L E).comp (algebraMap K[X] L)) e u →
      ∃ n : ℕ, n ≠ 0 ∧ ∃ a : E, a ≠ 0 ∧
        ((algebraMap L E).comp ((algebraMap K[X] L).comp C)).IsIntegralElem a ∧
        ∃ m : ℕ → ℤ, u ^ n = a * ∏ i ∈ Finset.range r, algebraMap L E (us i) ^ m i

/-- **A choice of units** over every extension `E` of `L`: the units to which a caller applies `LogCover`. -/
abbrev UnitSel (L : Type) [Field L] [Differential L] : Type 1 :=
  ∀ (E : Type) [Field E] [Differential E] [Algebra L E] [DifferentialAlgebra L E], E → Prop

/-- **`LogCover` on the chosen units only**: over every finite extension `E` of `L` by constants, a power of a unit away from `e`
that `S` chooses is a product of integer powers of the `us`, up to a factor that is algebraic over `K`. -/
def LogCoverOn (K : Type) [Field K] {L : Type} [Field L] [Differential L] [Algebra K[X] L]
    (e : K[X]) (r : ℕ) (us : ℕ → L) (S : UnitSel L) : Prop :=
  (∀ i < r, us i ≠ 0) ∧
  ∀ (E : Type) [Field E] [Differential E] [Algebra L E] [DifferentialAlgebra L E]
    [FiniteDimensional L E], adjoin L {c : E | c′ = 0} = ⊤ →
    ∀ u : E, S E u → AwayUnit ((algebraMap L E).comp (algebraMap K[X] L)) e u →
      ∃ n : ℕ, n ≠ 0 ∧ ∃ a : E, a ≠ 0 ∧
        ((algebraMap L E).comp ((algebraMap K[X] L).comp C)).IsIntegralElem a ∧
        ∃ m : ℕ → ℤ, u ^ n = a * ∏ i ∈ Finset.range r, algebraMap L E (us i) ^ m i

section On

variable {K : Type} [Field K] {L : Type} [Field L] [Differential L] [Algebra K[X] L] {e : K[X]} {r : ℕ} {us : ℕ → L}

/-- **Covering all units covers the chosen ones.** -/
lemma LogCover.on (h : LogCover K e r us) (S : UnitSel L) : LogCoverOn K e r us S :=
  ⟨h.1, fun E _ _ _ _ _ hE u _ hu ↦ h.2 E hE u hu⟩

/-- Fewer chosen units. -/
lemma LogCoverOn.mono {S T : UnitSel L} (h : LogCoverOn K e r us S)
    (hTS : ∀ (E : Type) [Field E] [Differential E] [Algebra L E] [DifferentialAlgebra L E] (u : E), T E u → S E u) :
    LogCoverOn K e r us T :=
  ⟨h.1, fun E _ _ _ _ _ hE u hu ↦ h.2 E hE u (hTS E u hu)⟩

end On

/-- **The logarithms of the Liouville forms of `f`**: over `E`, the `U j` of every `f = v′ + Σ bⱼ Uⱼ′/Uⱼ` in `E` with constants `bⱼ`
independent over `ℤ`. These are the units `exists_liouville_cover` uses. -/
def liouvSel {L : Type} [Field L] [Differential L] (f : L) : UnitSel L :=
  fun E _ _ _ _ u ↦ ∃ (n : ℕ) (b U : Fin n → E) (v : E), (∀ j, (b j)′ = 0) ∧ (∀ j, U j ≠ 0) ∧ LinearIndependent ℤ b ∧
    algebraMap L E f = v′ + ∑ j, b j * Differential.logDeriv (U j) ∧ ∃ j, u = U j

/-- **Choices of units over every extension `B` of `L`**; `ConstCoversOn` applies the choice at `B = L(γ)`. -/
abbrev LSel (L : Type) [Field L] [Differential L] : Type 1 :=
  ∀ (B : Type) [Field B] [Differential B] [Algebra L B] [DifferentialAlgebra L B], UnitSel B

/-- **The units of the integration of `f`**: over `B`, the logarithms of the Liouville forms of `f`. -/
def intSel {L : Type} [Field L] [Differential L] (f : L) : LSel L := fun B _ _ _ _ ↦ liouvSel (algebraMap L B f)

/-- **The units of the logarithmic derivative test of `f`, `ws`**: the `v ∈ L` of the relations `n f = v′/v + Σ cᵢ wᵢ`, `n ≠ 0`,
`cᵢ ∈ ℚ` (`IsLogDerivRel`, written out, so that no `CharZero` instance is needed here). -/
def ldrSel {L : Type} [Field L] [Differential L] (f : L) (ws : List L) : LSel L :=
  fun B _ _ _ _ E _ _ _ _ u ↦ ∃ (n : ℤ) (cs : List ℚ) (v : L),
    (n ≠ 0 ∧ cs.length = ws.length ∧ v ≠ 0 ∧ (n : L) * f = Differential.logDeriv v + combo (cs.map fun c : ℚ ↦ (c : L)) ws) ∧
      u = algebraMap B E (algebraMap L B v)

/-- **The units of one call with the elements `gs`**: those of the integration of the first element, and those of the logarithmic
derivative test of the first element against the others. Integration calls with `[f]`, the logarithmic derivative test with
`f :: ws`. -/
def useSel {L : Type} [Field L] [Differential L] (gs : List L) : LSel L :=
  fun B _ _ _ _ E _ _ _ _ u ↦ (∃ f, gs.head? = some f ∧ intSel f B E u) ∨ ∃ f ws, gs = f :: ws ∧ ldrSel f ws B E u

/-- The integration units of `[f]`. -/
lemma intSel_useSel {L : Type} [Field L] [Differential L] (f : L) (B : Type) [Field B] [Differential B] [Algebra L B]
    [DifferentialAlgebra L B] (E : Type) [Field E] [Differential E] [Algebra B E] [DifferentialAlgebra B E] (u : E)
    (h : intSel f B E u) : useSel [f] B E u :=
  .inl ⟨f, rfl, h⟩

/-- The relation units of `f :: ws`. -/
lemma ldrSel_useSel {L : Type} [Field L] [Differential L] (f : L) (ws : List L) (B : Type) [Field B] [Differential B] [Algebra L B]
    [DifferentialAlgebra L B] (E : Type) [Field E] [Differential E] [Algebra B E] [DifferentialAlgebra B E] (u : E)
    (h : ldrSel f ws B E u) : useSel (f :: ws) B E u :=
  .inr ⟨f, ws, rfl, h⟩

/-- A relation of `IsLogDerivRel` gives a unit of `ldrSel` in every extension. -/
lemma ldrSel_of_rel {L : Type} [Field L] [Differential L] [CharZero L] {f : L} {ws : List L} {n : ℤ} {cs : List ℚ} {v : L}
    (h : IsLogDerivRel f ws n cs v) (B : Type) [Field B] [Differential B] [Algebra L B] [DifferentialAlgebra L B] :
    ldrSel f ws B B (algebraMap L B v) :=
  ⟨n, cs, v, h, rfl⟩

/-- `x − Tr(x)/[L : F]`. -/
noncomputable def traceless (F : Type*) {L : Type*} [Field F] [Field L] [Algebra F L] (x : L) : L :=
  x - algebraMap F L ((Module.finrank F L : F)⁻¹ * Algebra.trace F L x)

section Main

variable {K L F : Type} [Field K] [Differential K] [CharZero K] [Field L] [Differential L]
  [Algebra K[X] L] [FaithfulSMul K[X] L] [Algebra K L] [IsScalarTower K K[X] L]
  [Field F] [Differential F] [Algebra K[X] F] [IsFractionRing K[X] F]
  [Algebra F L] [IsScalarTower K[X] F L] [DifferentialAlgebra F L] [FiniteDimensional F L]

section Traceless

variable [CharZero F]

omit [Differential F] [Differential L] [DifferentialAlgebra F L] in
lemma traceless_add (x y : L) : traceless F (x + y) = traceless F x + traceless F y := by
  simp only [traceless, map_add, mul_add]; ring

omit [Differential F] [Differential L] [DifferentialAlgebra F L] in
lemma traceless_neg (x : L) : traceless F (-x) = -traceless F x := by
  simp only [traceless, map_neg, mul_neg]; ring

omit [Differential F] [Differential L] [DifferentialAlgebra F L] in
lemma traceless_mul (a : F) (x : L) :
    traceless F (algebraMap F L a * x) = algebraMap F L a * traceless F x := by
  rw [traceless, traceless, ← Algebra.smul_def, map_smul, smul_eq_mul, mul_left_comm, map_mul,
    Algebra.smul_def, mul_sub]

omit [Differential F] [Differential L] [DifferentialAlgebra F L] in
lemma traceless_algebraMap (a : F) : traceless F (algebraMap F L a) = 0 := by
  have : (Module.finrank F L : F) ≠ 0 := by exact_mod_cast Module.finrank_pos.ne'
  rw [traceless, Algebra.trace_algebraMap, nsmul_eq_mul, inv_mul_cancel_left₀ this, sub_self]

omit [Differential F] [Differential L] [DifferentialAlgebra F L] in
lemma traceless_sum {ι : Type*} (s : Finset ι) (x : ι → L) :
    traceless F (∑ i ∈ s, x i) = ∑ i ∈ s, traceless F (x i) := by
  simp only [traceless, map_sum, Finset.mul_sum, Finset.sum_sub_distrib]

lemma traceless_deriv (x : L) : traceless F x′ = (traceless F x)′ := by
  have h : ((Module.finrank F L : F)⁻¹)′ = 0 := by
    rw [Derivation.leibniz_inv, Derivation.map_natCast, smul_zero]
  rw [traceless, traceless, map_sub, deriv_algebraMap, Derivation.leibniz, h, smul_zero,
    add_zero, smul_eq_mul, trace_deriv]

end Traceless

/-- An elementary `f ∈ L` without poles away from `e` is `v′ + ρ + Σ cᵢ uᵢ′/uᵢ` in `L`, with constants `cᵢ` and `ρ` algebraic over `K`, for
`uᵢ` that cover the logarithms of the Liouville forms of `f` (`liouvSel f`). -/
theorem exists_liouville_cover (w : K[X])
    (hD : ∀ p : K[X], (algebraMap K[X] L p)′ = algebraMap K[X] L (implicitDeriv w p))
    (hconst : ∀ a : F, a′ = 0 → ∃ c : K, a = algebraMap K[X] F (C c))
    {e : K[X]} (he : e ≠ 0) (hnorm : ∀ p : K[X], Irreducible p → ¬ p ∣ e → ¬ p ∣ implicitDeriv w p)
    {r : ℕ} {us : ℕ → L} {f : L} (hus : LogCoverOn K e r us (liouvSel f))
    (hf : AwayInt (algebraMap K[X] L) e f) (hel : HasElementaryIntegral f) :
    ∃ (v ρ : L) (c : ℕ → L), IsIntegral K ρ ∧ (∀ i, (c i)′ = 0) ∧ f = v′ + ρ + ∑ i ∈ Finset.range r, c i * Differential.logDeriv (us i) := by
  classical
  have : CharZero F := charZero_of_injective_algebraMap (R := K[X]) (IsFractionRing.injective _ _)
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap F L).injective
  obtain ⟨E, _, _, _, _, _, hgen, n, b, U, v, hb, hU, hli, heq⟩ := exists_liouville_finConst hel
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap L E).injective
  let _ : Algebra K[X] E := ((algebraMap L E).comp (algebraMap K[X] L)).toAlgebra
  have : IsScalarTower K[X] L E := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let _ : Algebra K E := ((algebraMap L E).comp ((algebraMap K[X] L).comp C)).toAlgebra
  have hKL : ∀ c : K, algebraMap K L c = algebraMap K[X] L (C c) := fun c ↦
    IsScalarTower.algebraMap_apply K K[X] L c
  have : IsScalarTower K L E := IsScalarTower.of_algebraMap_eq fun c ↦ by rw [hKL]; rfl
  let _ : Algebra F E := ((algebraMap L E).comp (algebraMap F L)).toAlgebra
  have : IsScalarTower F L E := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower K[X] F E := IsScalarTower.of_algebraMap_eq fun p ↦ by
    rw [IsScalarTower.algebraMap_apply F L E, ← IsScalarTower.algebraMap_apply K[X] F L]; rfl
  have : FiniteDimensional F E := FiniteDimensional.trans F L E
  have : FaithfulSMul K[X] E := (faithfulSMul_iff_algebraMap_injective _ _).2
    ((algebraMap L E).injective.comp (FaithfulSMul.algebraMap_injective K[X] L))
  let _ : Algebra K F := ((algebraMap K[X] F).comp C).toAlgebra
  have : IsScalarTower K F E := IsScalarTower.of_algebraMap_eq fun c ↦
    (IsScalarTower.algebraMap_apply K[X] F E (C c)) ▸ rfl
  have : DifferentialAlgebra K L := ⟨fun c ↦ by rw [hKL, hKL, hD, implicitDeriv_C]⟩
  have : DifferentialAlgebra K E := ⟨fun c ↦ by
    rw [IsScalarTower.algebraMap_apply K L E, deriv_algebraMap, deriv_algebraMap,
      ← IsScalarTower.algebraMap_apply]⟩
  have : DifferentialAlgebra F E := ⟨fun c ↦ by
    rw [IsScalarTower.algebraMap_apply F L E, deriv_algebraMap, deriv_algebraMap,
      ← IsScalarTower.algebraMap_apply]⟩
  have hconst' : ∀ a : F, a′ = 0 → a ∈ Set.range (algebraMap K F) := fun a ha ↦ by
    obtain ⟨c, rfl⟩ := hconst a ha; exact ⟨c, rfl⟩
  have hint : ∀ x : E, x′ = 0 → IsIntegral K x := fun x hx ↦
    isIntegral_of_const (F := F) hconst' hx (Algebra.IsIntegral.isIntegral x)
  -- the logarithms are units away from `e`
  have hDE : ∀ p : K[X], (algebraMap K[X] E p)′ = algebraMap K[X] E (implicitDeriv w p) :=
    fun p ↦ by
      rw [IsScalarTower.algebraMap_apply K[X] L E, deriv_algebraMap, hD,
        ← IsScalarTower.algebraMap_apply]
  obtain ⟨iD, iF, iFr⟩ := intClosure_insts (K := K) (L := E) F
  have hfE : AwayInt (algebraMap K[X] E) e (algebraMap L E f) := by
    obtain ⟨N, hN⟩ := hf
    refine ⟨N, ?_⟩
    have := hN.map (algebraMap L E)
    rw [map_mul, map_pow] at this
    exact this
  have hUu := awayUnit_of_liouville (E := E) w hDE he hnorm Finset.univ b U (fun j _ ↦ hb j)
    (fun j _ ↦ hU j) hfE heq fun m hm j _ ↦
      Fintype.linearIndependent_iff.1 hli m (by simpa [zsmul_eq_mul] using hm) j
  choose N hN0 a ha0 haK m hm using fun j ↦
    hus.2 E hgen (U j) ⟨n, b, U, v, hb, hU, hli, heq, j, rfl⟩ (hUu j (Finset.mem_univ j))
  have hlog : ∀ j, Differential.logDeriv (U j) = (N j : E)⁻¹ * Differential.logDeriv (a j) +
      ∑ i ∈ Finset.range r, (N j : E)⁻¹ * (m j i : E) *
        algebraMap L E (Differential.logDeriv (us i)) := fun j ↦ by
    have hu0 : ∀ i ∈ Finset.range r, algebraMap L E (us i) ^ m j i ≠ 0 := fun i hi ↦
      zpow_ne_zero _ ((_root_.map_ne_zero _).2 (hus.1 i (Finset.mem_range.1 hi)))
    have h1 := congrArg Differential.logDeriv (hm j)
    rw [Differential.logDeriv_pow, Differential.logDeriv_mul _ _ (ha0 j) (Finset.prod_ne_zero_iff.2 hu0),
      Differential.logDeriv_prod _ _ _ hu0] at h1
    have h2 : (N j : E) ≠ 0 := by exact_mod_cast hN0 j
    rw [← inv_mul_cancel_left₀ h2 (Differential.logDeriv (U j)), h1, mul_add, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [R2.logDeriv_zpow' ((_root_.map_ne_zero _).2 (hus.1 i (Finset.mem_range.1 hi))),
      ← logDeriv_algebraMap]
    ring
  -- collect the coefficients
  set d0 : ℕ → E := fun i ↦ ∑ j, b j * ((N j : E)⁻¹ * (m j i : E)) with hd0
  set r0 : E := ∑ j, b j * ((N j : E)⁻¹ * Differential.logDeriv (a j)) with hr0
  have hd0c : ∀ i, (d0 i)′ = 0 := fun i ↦ by
    rw [hd0, map_sum]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    simp [Derivation.leibniz, hb j, Derivation.leibniz_inv]
  have hr0i : IsIntegral K r0 := IsIntegral.sum _ fun j _ ↦ (hint _ (hb j)).mul
    ((hint _ (by simp [Derivation.leibniz_inv])).mul (isIntegral_logDeriv (haK j)))
  have heq' : algebraMap L E f = v′ + r0 +
      ∑ i ∈ Finset.range r, algebraMap L E (Differential.logDeriv (us i)) * d0 i := by
    rw [heq, add_assoc]
    congr 1
    rw [hr0, Finset.sum_congr rfl fun j _ ↦ by rw [hlog j, mul_add, Finset.mul_sum],
      Finset.sum_add_distrib, Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hd0, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  -- the trace down to `L`
  set D : L := (Module.finrank L E : L) with hDdef
  have hD0 : D ≠ 0 := by rw [hDdef]; exact_mod_cast Module.finrank_pos.ne'
  have hDc : (D⁻¹)′ = 0 := by
    rw [Derivation.leibniz_inv, hDdef, Derivation.map_natCast, smul_zero]
  have hDi : IsIntegral K D⁻¹ := by
    have : D⁻¹ = algebraMap K L (Module.finrank L E : K)⁻¹ := by simp [hDdef]
    rw [this]; exact isIntegral_algebraMap
  have ht := congrArg (fun z ↦ D⁻¹ * Algebra.trace L E z) heq'
  simp only [map_add, map_sum, ← Algebra.smul_def, map_smul, Algebra.trace_algebraMap,
    trace_deriv, smul_eq_mul, nsmul_eq_mul, mul_add, Finset.mul_sum] at ht
  rw [← hDdef, inv_mul_cancel_left₀ hD0] at ht
  refine ⟨D⁻¹ * Algebra.trace L E v, D⁻¹ * Algebra.trace L E r0, fun i ↦ D⁻¹ * Algebra.trace L E (d0 i),
    hDi.mul (Algebra.isIntegral_trace hr0i), fun i ↦ ?_, ?_⟩
  · rw [Derivation.leibniz, hDc, ← trace_deriv, hd0c, map_zero, smul_zero, smul_zero, add_zero]
  · rw [ht, Derivation.leibniz, hDc, smul_zero, add_zero, smul_eq_mul]
    congr 1
    exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- The constants of `L` lie in `K`, when `K` is algebraically closed in `L`. -/
lemma const_mem_base (w : K[X]) (hD : ∀ p : K[X], (algebraMap K[X] L p)′ = algebraMap K[X] L (implicitDeriv w p))
    (hconst : ∀ a : F, a′ = 0 → ∃ c : K, a = algebraMap K[X] F (C c))
    (hcl : ∀ x : L, IsIntegral K x → ∃ c : K, x = algebraMap K[X] L (C c)) {x : L} (hx : x′ = 0) :
    ∃ c : K, x = algebraMap K[X] L (C c) ∧ c′ = 0 := by
  have : CharZero F := charZero_of_injective_algebraMap (R := K[X]) (IsFractionRing.injective _ _)
  let _ : Algebra K F := ((algebraMap K[X] F).comp C).toAlgebra
  have : IsScalarTower K F L := IsScalarTower.of_algebraMap_eq fun c ↦ by
    rw [IsScalarTower.algebraMap_apply K K[X] L, IsScalarTower.algebraMap_apply K[X] F L]; rfl
  have : DifferentialAlgebra K L := ⟨fun c ↦ by rw [IsScalarTower.algebraMap_apply K K[X] L, IsScalarTower.algebraMap_apply K K[X] L, algebraMap_eq, hD, implicitDeriv_C]⟩
  obtain ⟨c, rfl⟩ := hcl x (isIntegral_of_const (F := F) (fun a ha ↦ by obtain ⟨c, rfl⟩ := hconst a ha; exact ⟨c, rfl⟩) hx
    (Algebra.IsIntegral.isIntegral x))
  rw [hD, implicitDeriv_C] at hx
  exact ⟨c, rfl, C_eq_zero.1 ((map_eq_zero_iff _ (FaithfulSMul.algebraMap_injective K[X] L)).1 hx)⟩

/-- **The logarithms that are enough.** See the head of the file. -/
theorem exists_primitive_of_trace_zero (w : K[X])
    (hD : ∀ p : K[X], (algebraMap K[X] L p)′ = algebraMap K[X] L (implicitDeriv w p))
    (hconst : ∀ a : F, a′ = 0 → ∃ c : K, a = algebraMap K[X] F (C c))
    (hcl : ∀ x : L, IsIntegral K x → ∃ c : K, x = algebraMap K[X] L (C c))
    {e : K[X]} (he : e ≠ 0) (hnorm : ∀ p : K[X], Irreducible p → ¬ p ∣ e → ¬ p ∣ implicitDeriv w p)
    {r : ℕ} {us : ℕ → L} (hus : LogCover K e r us) {f : L}
    (hf : AwayInt (algebraMap K[X] L) e f) (htr : Algebra.trace F L f = 0)
    (hel : HasElementaryIntegral f) :
    ∃ (Z : L) (c : ℕ → K), (∀ i < r, (c i)′ = 0) ∧
      f = Z′ + ∑ i ∈ Finset.range r, algebraMap K[X] L (C (c i)) *
        traceless F (Differential.logDeriv (us i)) := by
  have : CharZero F := charZero_of_injective_algebraMap (R := K[X]) (IsFractionRing.injective _ _)
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap F L).injective
  obtain ⟨v, ρ, c, hρ, hc, h⟩ := exists_liouville_cover (F := F) w hD hconst he hnorm (hus.on _) hf hel
  obtain ⟨ρ, rfl⟩ := hcl ρ hρ
  choose c' hc' using fun i ↦ const_mem_base (F := F) w hD hconst hcl (hc i)
  refine ⟨traceless F v, c', fun i _ ↦ (hc' i).2, ?_⟩
  have hf0 : traceless F f = f := by rw [traceless, htr, mul_zero, map_zero, sub_zero]
  rw [← hf0]
  conv_lhs => rw [h]
  rw [traceless_add, traceless_add, traceless_sum, traceless_deriv, IsScalarTower.algebraMap_apply K[X] F L (C ρ), traceless_algebraMap, add_zero]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [(hc' i).1, IsScalarTower.algebraMap_apply K[X] F L, traceless_mul]

end Main

end VerifiedRisch.R2
