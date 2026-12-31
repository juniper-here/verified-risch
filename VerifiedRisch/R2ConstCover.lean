import VerifiedRisch.CurveSol
import VerifiedRisch.FactorAlgNorm
import VerifiedRisch.HoldsTrace
import VerifiedRisch.IrrTransfer
import VerifiedRisch.R2Decide

/-!
# Covering logarithms over larger constants

If a point over the poles has a residue field with new constants, no elements of `L` cover the units (`Covers`): over `ℚ(t)` and `e = t² − 2`,
`t − √2` is a unit away from `e` over the constants `ℚ(√2)`, but no power of it is a constant times an element of `ℚ(t)`. Over
`L' = L(γ)`, `γ` a suitable constant, there are covering elements. `ConstCovers` asks for these.

`exists_primitive_trace`: then the derivatives of the logarithms needed on `L` itself are the traces of `γʲ uᵢ′/uᵢ`, and constants in `K` are enough.
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false

namespace VerifiedRisch.R2

/-- `L(γ)` is `L[y]/(p)`, for the minimal polynomial `p` of `γ`. -/
lemma exists_equiv_adjoin {L E : Type*} [Field L] [Field E] [Algebra L E] {γ : E} {p : L[X]} (hi : Irreducible p) (hm : p.Monic) (hγ : aeval γ p = 0)
    (htop : L⟮γ⟯ = ⊤) : ∃ i : AdjoinRoot p ≃ₐ[L] E, ∀ q : L[X], i (AdjoinRoot.mk p q) = aeval γ q := by
  have := Fact.mk hi
  let j : AdjoinRoot p →ₐ[L] E := AdjoinRoot.liftAlgHom _ (Algebra.ofId L E) γ hγ
  have hj : ∀ q : L[X], j (AdjoinRoot.mk _ q) = aeval γ q := fun q ↦ AdjoinRoot.liftAlgHom_mk ..
  refine ⟨AlgEquiv.ofBijective j ⟨j.toRingHom.injective, fun x ↦ ?_⟩, hj⟩
  obtain ⟨q, rfl⟩ := ((adjoin.powerBasis ⟨p, hm, hγ⟩).map ((equivOfEq htop).trans topEquiv)).exists_eq_aeval' x
  exact ⟨AdjoinRoot.mk _ q, hj q⟩

/-- A constant of `L(γ)`, `γ` a constant, is a polynomial in `γ` with constant coefficients. -/
lemma const_adjoin {L E : Type*} [Field L] [Differential L] [Field E] [Differential E] [Algebra L E] [DifferentialAlgebra L E] {γ : E}
    (hγ : γ′ = 0) (hint : IsIntegral L γ) (htop : L⟮γ⟯ = ⊤) {x : E} (hx : x′ = 0) :
    ∃ q : L[X], x = aeval γ q ∧ q.natDegree < (minpoly L γ).natDegree ∧ ∀ j, (q.coeff j)′ = 0 := by
  let pb : PowerBasis L E := (adjoin.powerBasis hint).map ((equivOfEq htop).trans topEquiv)
  have hgen : pb.gen = γ := rfl
  obtain ⟨q, hq, rfl⟩ := pb.exists_eq_aeval x
  rw [← pb.natDegree_minpoly, hgen] at hq
  rw [hgen] at hx ⊢
  refine ⟨q, rfl, hq, fun j ↦ ?_⟩
  rw [Differential.deriv_aeval_eq, hγ, mul_zero, add_zero] at hx
  have h0 : Differential.mapCoeffs q = 0 := by
    by_contra hne
    have h1 := natDegree_le_of_dvd (minpoly.dvd L γ hx) hne
    have h2 : (Differential.mapCoeffs q).natDegree ≤ q.natDegree := natDegree_le_iff_coeff_eq_zero.2 fun N hN ↦ by
      rw [Differential.coeff_mapCoeffs, coeff_eq_zero_of_natDegree_lt hN, map_zero]
    omega
  rw [← Differential.coeff_mapCoeffs, h0, coeff_zero]

section Main

variable {K L F E : Type} [Field K] [Differential K] [CharZero K] [Field L] [Differential L] [Algebra K[X] L] [FaithfulSMul K[X] L] [Algebra K L]
  [IsScalarTower K K[X] L] [Field F] [Differential F] [CharZero F] [Algebra K[X] F] [IsFractionRing K[X] F] [Algebra F L] [IsScalarTower K[X] F L]
  [DifferentialAlgebra F L] [FiniteDimensional F L] [Field E] [Differential E] [Algebra L E] [DifferentialAlgebra L E]

/-- **The logarithms over `L(γ)` that are enough on `L`.** -/
theorem exists_primitive_trace (w : K[X]) (hD : ∀ p : K[X], (algebraMap K[X] L p)′ = algebraMap K[X] L (implicitDeriv w p))
    (hconst : ∀ a : F, a′ = 0 → ∃ c : K, a = algebraMap K[X] F (C c)) (hcl : ∀ x : L, IsIntegral K x → ∃ c : K, x = algebraMap K[X] L (C c))
    {e : K[X]} (he : e ≠ 0) (hnorm : ∀ p : K[X], Irreducible p → ¬ p ∣ e → ¬ p ∣ implicitDeriv w p) {γ : E} (hγ : γ′ = 0) (hint : IsIntegral L γ)
    (htop : L⟮γ⟯ = ⊤) {r : ℕ} {us : ℕ → E} {f : L}
    (hus : letI : Algebra K[X] E := ((algebraMap L E).comp (algebraMap K[X] L)).toAlgebra
      LogCoverOn K e r us (liouvSel (algebraMap L E f)))
    (hf : AwayInt (algebraMap K[X] L) e f) (hel : HasElementaryIntegral f) :
    ∃ (Z : L) (d : ℕ → ℕ → K), (∀ i j, (d i j)′ = 0) ∧ traceless F f = Z′ + ∑ i ∈ Finset.range r, ∑ j ∈ Finset.range (minpoly L γ).natDegree,
      algebraMap K[X] L (C (d i j)) * traceless F (Algebra.trace L E (γ ^ j * Differential.logDeriv (us i))) := by
  classical
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap F L).injective
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap L E).injective
  have : FiniteDimensional L E := ((adjoin.powerBasis hint).map ((equivOfEq htop).trans topEquiv)).finite
  let _ : Algebra K[X] E := ((algebraMap L E).comp (algebraMap K[X] L)).toAlgebra
  have : IsScalarTower K[X] L E := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let _ : Algebra K E := ((algebraMap L E).comp (algebraMap K L)).toAlgebra
  have : IsScalarTower K L E := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower K K[X] E := IsScalarTower.of_algebraMap_eq fun c ↦ by
    rw [IsScalarTower.algebraMap_apply K L E, IsScalarTower.algebraMap_apply K K[X] L]; rfl
  let _ : Algebra F E := ((algebraMap L E).comp (algebraMap F L)).toAlgebra
  have : IsScalarTower F L E := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower K[X] F E := IsScalarTower.of_algebraMap_eq fun p ↦ by
    rw [IsScalarTower.algebraMap_apply F L E, ← IsScalarTower.algebraMap_apply K[X] F L]; rfl
  have : FiniteDimensional F E := FiniteDimensional.trans F L E
  have : FaithfulSMul K[X] E := (faithfulSMul_iff_algebraMap_injective _ _).2
    ((algebraMap L E).injective.comp (FaithfulSMul.algebraMap_injective K[X] L))
  have : DifferentialAlgebra F E := ⟨fun c ↦ by
    rw [IsScalarTower.algebraMap_apply F L E, deriv_algebraMap, deriv_algebraMap, ← IsScalarTower.algebraMap_apply]⟩
  have hDE : ∀ p : K[X], (algebraMap K[X] E p)′ = algebraMap K[X] E (implicitDeriv w p) := fun p ↦ by
    rw [IsScalarTower.algebraMap_apply K[X] L E, deriv_algebraMap, hD, ← IsScalarTower.algebraMap_apply]
  obtain ⟨v, ρ, c, hρ, hc, h⟩ := exists_liouville_cover (F := F) (L := E) w hDE hconst he hnorm hus (awayInt_map _ (algebraMap L E) e hf)
    (hel.over_ext E)
  -- the constants of `E`
  choose q hq hqd hqc using fun i ↦ const_adjoin hγ hint htop (hc i)
  choose d hd hdc using fun i j ↦ const_mem_base (F := F) w hD hconst hcl (hqc i j)
  set m := (minpoly L γ).natDegree with hm
  have hci : ∀ i, c i = ∑ j ∈ Finset.range m, algebraMap L E (algebraMap K[X] L (C (d i j))) * γ ^ j := fun i ↦ by
    rw [hq i, aeval_eq_sum_range' (hqd i)]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [Algebra.smul_def, hd i j]
  -- the trace down to `L`
  set D : L := (Module.finrank L E : L) with hDdef
  have hD0 : D ≠ 0 := by rw [hDdef]; exact_mod_cast Module.finrank_pos.ne'
  set D' : K := (Module.finrank L E : K)⁻¹ with hD'
  have hDD : D⁻¹ = algebraMap K[X] L (C D') := by
    rw [← algebraMap_eq, ← IsScalarTower.algebraMap_apply K K[X] L, hD', map_inv₀, map_natCast]
  have hDc : D'′ = 0 := by rw [hD', Derivation.leibniz_inv, Derivation.map_natCast, smul_zero]
  have hDL : (D⁻¹)′ = 0 := by rw [hDD, hD, implicitDeriv_C, hDc, C_0, map_zero]
  obtain ⟨ρ', hρ'⟩ := hcl (Algebra.trace L E ρ) (Algebra.isIntegral_trace hρ)
  have ht : f = (D⁻¹ * Algebra.trace L E v)′ + algebraMap K[X] L (C (D' * ρ')) + ∑ i ∈ Finset.range r, ∑ j ∈ Finset.range m,
      algebraMap K[X] L (C (D' * d i j)) * Algebra.trace L E (γ ^ j * Differential.logDeriv (us i)) := by
    have h1 := congrArg (Algebra.trace L E) h
    rw [Algebra.trace_algebraMap, nsmul_eq_mul, ← hDdef, map_add, map_add, trace_deriv, hρ', map_sum] at h1
    have h2 : ∀ i, Algebra.trace L E (c i * Differential.logDeriv (us i)) = ∑ j ∈ Finset.range m,
        algebraMap K[X] L (C (d i j)) * Algebra.trace L E (γ ^ j * Differential.logDeriv (us i)) := fun i ↦ by
      rw [hci, Finset.sum_mul, map_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [mul_assoc, ← Algebra.smul_def, map_smul, smul_eq_mul]
    simp only [h2] at h1
    rw [← inv_mul_cancel_left₀ hD0 f, h1, mul_add, mul_add, Derivation.leibniz, hDL, smul_zero, add_zero, smul_eq_mul, Finset.mul_sum, hDD]
    simp only [Finset.mul_sum, map_mul, mul_assoc]
  refine ⟨traceless F (D⁻¹ * Algebra.trace L E v), fun i j ↦ D' * d i j, fun i j ↦ by
    rw [Derivation.leibniz, hDc, hdc, smul_zero, smul_zero, add_zero], ?_⟩
  conv_lhs => rw [ht]
  rw [traceless_add, traceless_add, traceless_sum, traceless_deriv, IsScalarTower.algebraMap_apply K[X] F L, traceless_algebraMap, add_zero]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [traceless_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [IsScalarTower.algebraMap_apply K[X] F L, traceless_mul]

omit [CharZero K] [Differential K] [FaithfulSMul K[X] L] [Differential F] [CharZero F] [Algebra K[X] F] [IsFractionRing K[X] F] [Algebra F L]
  [IsScalarTower K[X] F L] [DifferentialAlgebra F L] [FiniteDimensional F L] in
/-- **The norms of the logarithms over a finite extension cover the chosen units of `L`.** -/
theorem exists_unit_norm [FiniteDimensional L E] {e : K[X]} {r : ℕ} {us : ℕ → E} {S : UnitSel E}
    (hus : letI : Algebra K[X] E := ((algebraMap L E).comp (algebraMap K[X] L)).toAlgebra
      LogCoverOn K e r us S) {v : L} (hS : S E (algebraMap L E v)) (hv : AwayUnit (algebraMap K[X] L) e v) :
    ∃ n : ℕ, n ≠ 0 ∧ ∃ a : L, a ≠ 0 ∧ IsIntegral K a ∧ ∃ m : ℕ → ℤ, v ^ n = a * ∏ i ∈ Finset.range r, Algebra.norm L (us i) ^ m i := by
  let _ : Algebra K[X] E := ((algebraMap L E).comp (algebraMap K[X] L)).toAlgebra
  let _ : Algebra K E := ((algebraMap L E).comp (algebraMap K L)).toAlgebra
  have : IsScalarTower K L E := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  obtain ⟨n, hn, a, ha, hai, m, h⟩ := hus.2 E (eq_top_iff.2 fun x _ ↦ IntermediateField.algebraMap_mem _ x) (algebraMap L E v) hS
    ⟨(_root_.map_ne_zero _).2 hv.1, awayInt_map _ (algebraMap L E) e hv.2.1, by rw [← map_inv₀]; exact awayInt_map _ (algebraMap L E) e hv.2.2⟩
  have hai : IsIntegral K a := by
    have : ((algebraMap E E).comp ((algebraMap K[X] E).comp C)) = algebraMap K E := RingHom.ext fun c ↦ by
      rw [IsScalarTower.algebraMap_apply K L E, IsScalarTower.algebraMap_apply K K[X] L]; rfl
    rwa [this] at hai
  refine ⟨Module.finrank L E * n, mul_ne_zero Module.finrank_pos.ne' hn, Algebra.norm L a, Algebra.norm_ne_zero_iff.2 ha,
    Algebra.isIntegral_norm L hai, m, ?_⟩
  rw [pow_mul, ← Algebra.norm_algebraMap, ← map_pow, h, map_mul, map_prod]
  simp only [map_zpow' (Algebra.norm L : E →* L) fun x ↦ Algebra.norm_inv x, Algebra.algebraMap_self, RingHom.id_apply]

end Main

/-! ### In codes -/

open GPoly Ech

section Code

variable {α β : Type*}

/-- The trace of `x ∈ L[y]/(H)`: the sum over the roots of `H`. -/
def traceC (Q : COps β) (H x : GPoly β) : β :=
  (algRed Q H (GPoly.mul Q x (derivX Q H))).getD (degOf Q H - 1) Q.zero

/-- The log terms `Σ γʲ log S(γ)` over the roots `γ` of `H`, for `S` in `us` and `j < deg H`. -/
def conjItems (E : LinOps α β) (T : ElCode α β) (H : GPoly α) (us : List (List (El α))) : List (LogItem α) :=
  let H' := H.map E.emb
  let A := E.Q.algExt H'
  us.flatMap fun S ↦
    let v := A.mul (A.deriv (S.map T.ofEl)) (A.inv (S.map T.ofEl))
    (List.range (degOf E.Q H')).map fun j ↦
      let x := monomial E.Q j E.Q.one
      (⟨H'.map T.toEl, x.map T.toEl, S⟩, T.toEl (traceC E.Q H' (A.mul x v)))

/-- The norms of `S(γ)`, `γ` a root of `H`, for `S` in `us`. -/
def conjUnits (E : LinOps α β) (T : ElCode α β) (H : GPoly α) (us : List (List (El α))) : List β :=
  let H' := H.map E.emb
  us.map fun S ↦ faNorm E.Q H' (degOf E.Q H') (S.map T.ofEl)

end Code

/-- A combination of the elements of a joined list. -/
lemma exists_flatMap_sum {ι κ K L : Type*} [Field K] [Differential K] [Field L] (φ : K → L) (F : ι → List κ) (g : κ → L) (i₀ : ι) (k₀ : κ)
    (us : List ι) : ∀ d : ℕ → ℕ → K, (∀ i j, (d i j)′ = 0) → ∃ c : ℕ → K, (∀ l, (c l)′ = 0) ∧
      ∑ l ∈ Finset.range (us.flatMap F).length, φ (c l) * g ((us.flatMap F).getD l k₀) =
        ∑ i ∈ Finset.range us.length, ∑ j ∈ Finset.range (F (us.getD i i₀)).length, φ (d i j) * g ((F (us.getD i i₀)).getD j k₀) := by
  induction us with
  | nil => exact fun d hd ↦ ⟨fun _ ↦ 0, by simp, by simp⟩
  | cons u us ih =>
    intro d hd
    obtain ⟨c, hc, h⟩ := ih (fun i j ↦ d (i + 1) j) fun i j ↦ hd _ _
    refine ⟨fun l ↦ if l < (F u).length then d 0 l else c (l - (F u).length), fun l ↦ by
      show (if l < (F u).length then d 0 l else c (l - (F u).length))′ = 0
      split_ifs
      exacts [hd _ _, hc _], ?_⟩
    rw [List.length_cons, Finset.sum_range_succ', add_comm, List.flatMap_cons, List.length_append, Finset.sum_range_add]
    congr 1
    · refine Finset.sum_congr rfl fun l hl ↦ ?_
      have hl : l < (F u).length := Finset.mem_range.1 hl
      show φ (if l < (F u).length then d 0 l else _) * _ = φ (d 0 l) * g ((F u).getD l k₀)
      rw [ite_eq_left hl, List.getD_append _ _ _ _ hl]
    · simp only [List.getD_cons_succ]
      rw [← h]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      simp only [ite_eq_right (show ¬ (F u).length + l < (F u).length by omega), Nat.add_sub_cancel_left]
      rw [List.getD_append_right _ _ _ _ (by omega), Nat.add_sub_cancel_left]

lemma traceC_spec {β L : Type*} [Field L] [Differential L] [CharZero L] {Q : COps β} (N : CField β L Q) (H : GPoly β)
    [h1 : Fact (Irreducible (GPoly.toPoly N H))] [h2 : Fact (GPoly.toPoly N H).Monic] (x : GPoly β) :
    N.sem (traceC Q H x) = Algebra.trace L (AL N H) ((algM N H).sem x) := by
  have h := trace_aeval (E := AL N H) h2.out h1.out (by rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self])
    (IntermediateField.adjoin_root_eq_top _) (GPoly.toPoly N x)
  rw [algM_sem, ← AdjoinRoot.aeval_eq, h, traceC, sem_algRed_coeff, toPoly_mul, toPoly_derivX, natDegree_eq_degOf N H h2.out.ne_zero]

section Spec

variable {α β K : Type} [Field K] [Differential K] [CharZero K] {O : COps α} (M : CField α K O) {L : Type} [Field L] [Differential L]
  [Algebra K[X] L] [FaithfulSMul K[X] L] [Algebra K L] [IsScalarTower K K[X] L] [Algebra (RatFunc K) L] [IsScalarTower K[X] (RatFunc K) L]

/-- **What makes a list usable at all**: the codes in `us` are elements of the curve, and `H` is monic and irreducible, with constant coefficients.
A list that covers is usable (`ConstCovers.usable`). -/
def ListOk (k : ℕ) (H : GPoly α) (us : List (List (El α))) : Prop :=
  (∀ S ∈ us, ∀ a ∈ S, ElOk M k a) ∧ (toPoly M H).Monic ∧ Irreducible (toPoly M H) ∧ ∀ i, ((toPoly M H).coeff i)′ = 0

/-- **What the logarithms have to do**: over `L(γ)`, `γ` a constant with minimal polynomial `H`, the elements `S(γ)`, `S` in `us`, cover the units
away from `e`. -/
def ConstCovers (θ : L) (k : ℕ) (e H : GPoly α) (us : List (List (El α))) : Prop :=
  (∀ S ∈ us, ∀ a ∈ S, ElOk M k a) ∧ ((toPoly M H).map (algebraMap K L)).Monic ∧ Irreducible ((toPoly M H).map (algebraMap K L)) ∧
    ∃ (E : Type) (_ : Field E) (_ : Differential E) (_ : Algebra L E) (_ : DifferentialAlgebra L E) (γ : E),
      γ′ = 0 ∧ aeval γ ((toPoly M H).map (algebraMap K L)) = 0 ∧ L⟮γ⟯ = ⊤ ∧
      letI : Algebra K[X] E := ((algebraMap L E).comp (algebraMap K[X] L)).toAlgebra
      LogCover K (toPoly M e) us.length fun i ↦ aeval γ (elPolyL M θ k (us.getD i []))

/-- **`ConstCovers` on the chosen units only**: as `ConstCovers`, with `LogCoverOn` for the units that `S` chooses over `L(γ)`. -/
def ConstCoversOn (θ : L) (k : ℕ) (e H : GPoly α) (us : List (List (El α))) (S : LSel L) : Prop :=
  (∀ S ∈ us, ∀ a ∈ S, ElOk M k a) ∧ ((toPoly M H).map (algebraMap K L)).Monic ∧ Irreducible ((toPoly M H).map (algebraMap K L)) ∧
    ∃ (E : Type) (_ : Field E) (_ : Differential E) (_ : Algebra L E) (_ : DifferentialAlgebra L E) (γ : E),
      γ′ = 0 ∧ aeval γ ((toPoly M H).map (algebraMap K L)) = 0 ∧ L⟮γ⟯ = ⊤ ∧
      letI : Algebra K[X] E := ((algebraMap L E).comp (algebraMap K[X] L)).toAlgebra
      LogCoverOn K (toPoly M e) us.length (fun i ↦ aeval γ (elPolyL M θ k (us.getD i []))) (S E)

variable {M} {E : LinOps α β} {N : CField β L E.Q} {T : ElCode α β} {θ : L} {k : ℕ}

/-- **Covering all units covers the chosen ones.** -/
lemma ConstCovers.on {e H : GPoly α} {us : List (List (El α))} (h : ConstCovers M θ k e H us) (S : LSel L) :
    ConstCoversOn M θ k e H us S := by
  obtain ⟨h1, h2, h3, E', i1, i2, i3, i4, γ, h4, h5, h6, h7⟩ := h
  exact ⟨h1, h2, h3, E', i1, i2, i3, i4, γ, h4, h5, h6,
    letI : Algebra K[X] E' := ((algebraMap L E').comp (algebraMap K[X] L)).toAlgebra
    h7.on _⟩

/-- Fewer chosen units. -/
lemma ConstCoversOn.mono {e H : GPoly α} {us : List (List (El α))} {S S' : LSel L} (h : ConstCoversOn M θ k e H us S)
    (hS : ∀ (B : Type) [Field B] [Differential B] [Algebra L B] [DifferentialAlgebra L B]
      (E' : Type) [Field E'] [Differential E'] [Algebra B E'] [DifferentialAlgebra B E'] (u : E'), S' B E' u → S B E' u) :
    ConstCoversOn M θ k e H us S' := by
  obtain ⟨h1, h2, h3, E', i1, i2, i3, i4, γ, h4, h5, h6, h7⟩ := h
  exact ⟨h1, h2, h3, E', i1, i2, i3, i4, γ, h4, h5, h6,
    letI : Algebra K[X] E' := ((algebraMap L E').comp (algebraMap K[X] L)).toAlgebra
    h7.mono fun E'' _ _ _ _ u hu ↦ hS E' E'' u hu⟩

lemma elPolyL_toEl (hT : ElModel M N θ k T) (p : GPoly β) : elPolyL M θ k (p.map T.toEl) = toPoly N p := by
  induction p with
  | nil => simp [elPolyL]
  | cons a p ih => rw [List.map_cons, elPolyL, List.foldr_cons, ← elPolyL, ih, hT.to_sem, toPoly_cons]

lemma toPoly_ofEl (hT : ElModel M N θ k T) {p : List (El α)} (hp : ∀ a ∈ p, ElOk M k a) : toPoly N (p.map T.ofEl) = elPolyL M θ k p := by
  induction p with
  | nil => simp [elPolyL]
  | cons a p ih =>
    rw [List.map_cons, toPoly_cons, ih fun b hb ↦ hp b (List.mem_cons_of_mem _ hb), hT.of_sem a (hp a List.mem_cons_self)]
    rfl

lemma ConstCoversOn.usable [CharZero L] [DifferentialAlgebra K L] {e H : GPoly α} {us : List (List (El α))} {S : LSel L}
    (h : ConstCoversOn M θ k e H us S) : ListOk M k H us := by
  obtain ⟨hus, hm, hi, E', _, _, _, _, γ, hγ, hγ0, -⟩ := h
  have hm' : (toPoly M H).Monic := monic_of_injective (algebraMap K L).injective hm
  refine ⟨hus, hm', hm'.irreducible_of_irreducible_map _ _ hi, fun i ↦ (algebraMap K L).injective ?_⟩
  rw [← deriv_algebraMap, ← coeff_map, minpoly.eq_of_irreducible_of_monic hi hγ0 hm, map_zero]
  exact minpoly_const hγ ⟨_, hm, hγ0⟩ i

lemma ConstCovers.usable [CharZero L] [DifferentialAlgebra K L] {e H : GPoly α} {us : List (List (El α))} (h : ConstCovers M θ k e H us) :
    ListOk M k H us :=
  (h.on (intSel 0)).usable

/-- **Logarithms on `L` itself** that cover are a list for `ConstCovers`, with `H = X`. -/
theorem constCovers_of_logCover {e : GPoly α} {us : List (El α)} (hus : ∀ u ∈ us, ElOk M k u)
    (h : LogCover K (toPoly M e) us.length fun i ↦ esem M θ k (us.getD i ([], []))) : ConstCovers M θ k e [O.zero, O.one] (us.map ([·])) := by
  have hX : (toPoly M [O.zero, O.one]).map (algebraMap K L) = X := by simp [M.sem_zero, M.sem_one]
  refine ⟨fun S hS a ha ↦ ?_, hX ▸ monic_X, hX ▸ irreducible_X, L, inferInstance, inferInstance, Algebra.id L, ⟨fun _ ↦ rfl⟩, 0, map_zero _,
    by rw [hX, aeval_X], top_le_iff.1 fun x _ ↦ IntermediateField.algebraMap_mem _ x, ?_⟩
  · obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hS
    rw [List.mem_singleton.1 ha]; exact hus u hu
  · convert h using 1
    · exact Algebra.algebra_ext _ _ fun _ ↦ rfl
    · rw [List.length_map]
    · funext i
      by_cases hi : i < us.length
      · rw [getD_map_lt us (fun u ↦ [u]) [] ([], []) hi]; simp [elPolyL]
      · rw [List.getD_eq_default _ _ (by simpa using hi), List.getD_eq_default _ _ (not_lt.1 hi)]; simp [elPolyL, esem]

/-- A root of a polynomial with constant coefficients is constant. -/
lemma deriv_root_zero {L E : Type*} [Field L] [Differential L] [CharZero L] [Field E] [Differential E] [Algebra L E] [DifferentialAlgebra L E] {p : L[X]}
    (hi : Irreducible p) (hc : ∀ i, (p.coeff i)′ = 0) {γ : E} (hγ : aeval γ p = 0) : γ′ = 0 := by
  have h := Differential.deriv_aeval_eq (A := L) γ p
  have h0 : Differential.mapCoeffs p = 0 := by ext i; rw [Differential.coeff_mapCoeffs, hc, coeff_zero]
  rw [hγ, map_zero, h0, map_zero, zero_add] at h
  exact (mul_eq_zero.1 h.symm).resolve_left (hi.separable.aeval_derivative_ne_zero hγ)

/-- The value of a trace in `conjItems`. -/
lemma conj_val [CharZero L] (hT : ElModel M N θ k T) {H' : GPoly β} [h1 : Fact (Irreducible (toPoly N H'))] [h2 : Fact (toPoly N H').Monic]
    {E' : Type} [Field E'] [Differential E'] [Algebra L E'] [DifferentialAlgebra L E'] {γ : E'} (hγ1 : aeval γ (toPoly N H') = 0) (htop : L⟮γ⟯ = ⊤)
    (p : GPoly β) {S : List (El α)} (hS : ∀ a ∈ S, ElOk M k a) :
    N.sem (traceC E.Q H' ((E.Q.algExt H').mul p ((E.Q.algExt H').mul ((E.Q.algExt H').deriv (S.map T.ofEl)) ((E.Q.algExt H').inv (S.map T.ofEl))))) =
      Algebra.trace L E' (aeval γ (toPoly N p) * Differential.logDeriv (aeval γ (elPolyL M θ k S))) := by
  obtain ⟨i, hij⟩ := exists_equiv_adjoin h1.out h2.out hγ1 htop
  have : FiniteDimensional L (AL N H') := (AdjoinRoot.powerBasis h2.out.ne_zero).finite
  have hid : ∀ x, i x′ = (i x)′ := fun x ↦ algHom_deriv' (i : AL N H' →ₐ[L] E') i.injective x
  rw [traceC_spec, (algM N H').sem_mul, (algM N H').sem_mul, (algM N H').sem_deriv, (algM N H').sem_inv, ← div_eq_mul_inv,
    ← Algebra.trace_eq_of_algEquiv i, map_mul, map_div₀, hid, algM_sem, algM_sem, hij, hij, toPoly_ofEl hT hS]
  rfl

/-- **The log terms of `conjItems`** are log terms, for every usable list. -/
theorem conjItems_ok [CharZero L] (hE : LinModel M E N) (hT : ElModel M N θ k T) [DifferentialAlgebra K L]
    (hcl : ∀ x : L, IsIntegral K x → ∃ c : K, x = algebraMap K[X] L (C c)) {H : GPoly α} {us : List (List (El α))} (hl : ListOk M k H us) : ∀ t ∈ conjItems E T H us, ItemOk M θ k t := by
  obtain ⟨hus, hm, hi, hc⟩ := hl
  have hKL : ∀ c : K, algebraMap K[X] L (C c) = algebraMap K L c := fun c ↦ (IsScalarTower.algebraMap_apply K K[X] L c).symm
  set H' := H.map E.emb with hH'
  have hHp : toPoly N H' = (toPoly M H).map (algebraMap K L) := toPoly_map_hom M N _ hE.emb H
  have h1 : Fact (Irreducible (toPoly N H')) := ⟨hHp ▸ irreducible_map_of_intClosed (fun a ha ↦ (hcl a ha).imp fun c hc ↦ by rw [hc, hKL]) _ hm hi⟩
  have h2 : Fact (toPoly N H').Monic := ⟨hHp ▸ hm.map _⟩
  set γ : AL N H' := AdjoinRoot.root _
  have hγ1 : aeval γ (toPoly N H') = 0 := by rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
  have htop : L⟮γ⟯ = ⊤ := IntermediateField.adjoin_root_eq_top _
  have hγ : γ′ = 0 := deriv_root_zero h1.out (fun i ↦ by rw [hHp, coeff_map, deriv_algebraMap, hc, map_zero]) hγ1
  intro t ht
  obtain ⟨S, hS, ht⟩ := List.mem_flatMap.1 ht
  obtain ⟨n, -, rfl⟩ := List.mem_map.1 ht
  refine ⟨hT.to_ok _, ⟨?_, ?_, hus S hS⟩, fun c hc ↦ ?_⟩
  · intro a ha; obtain ⟨b, -, rfl⟩ := List.mem_map.1 ha; exact hT.to_ok b
  · intro a ha; obtain ⟨b, -, rfl⟩ := List.mem_map.1 ha; exact hT.to_ok b
  · have h := holds_trace h2.out h1.out hγ1 htop (C (algebraMap K[X] L (C c)) * X ^ n) (elPolyL M θ k S) (by
      rw [map_mul, aeval_C, map_pow, aeval_X, Derivation.leibniz, Derivation.leibniz_pow, hγ, deriv_algebraMap, hKL, deriv_algebraMap, hc]; simp)
    have hmon : toPoly N (monomial E.Q n E.Q.one) = X ^ n := by simp [N.sem_one]
    simp only [elPolyL_toEl hT, hT.to_sem, ← hH', conj_val (E := E) hT hγ1 htop _ (hus S hS), hmon]
    convert h using 1
    rw [map_mul (aeval γ), aeval_C, mul_assoc, ← Algebra.smul_def (algebraMap K[X] L (C c)), map_smul, smul_eq_mul]

/-- **The log terms of `conjItems`** of a list that covers the integration units of `f` are enough for `f`, without poles away from `e`. -/
theorem conjItems_spec [FiniteDimensional (RatFunc K) L] (hE : LinModel M E N) (hT : ElModel M N θ k T) (w : K[X]) (hconst : NoNewConst w)
    (hD : ∀ p : K[X], (algebraMap K[X] L p)′ = algebraMap K[X] L (implicitDeriv w p))
    (hcl : ∀ x : L, IsIntegral K x → ∃ c : K, x = algebraMap K[X] L (C c)) {e H : GPoly α} (he : toPoly M e ≠ 0)
    (hnorm : ∀ p : K[X], Irreducible p → ¬ p ∣ toPoly M e → ¬ p ∣ implicitDeriv w p) {us : List (List (El α))} {f : L}
    (hcov : ConstCoversOn M θ k e H us (intSel f)) (hf : AwayInt (algebraMap K[X] L) (toPoly M e) f) (hel : HasElementaryIntegral f) :
      ∃ (Z : L) (c : ℕ → K), (∀ i, (c i)′ = 0) ∧
        traceless (RatFunc K) f = Z′ + ∑ i ∈ Finset.range (conjItems E T H us).length,
          algebraMap K[X] L (C (c i)) * traceless (RatFunc K) (esem M θ k ((conjItems E T H us).getD i (⟨[], [], []⟩, ([], []))).2) := by
  classical
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap (RatFunc K) L).injective
  let _ : Differential (RatFunc K) := ratFuncOfDeriv w
  have hDA : DifferentialAlgebra (RatFunc K) L := differentialAlgebra_ratFunc _ hD
  obtain ⟨hus, hm, hi, E', _, _, _, _, γ, hγ, hγ0, htop, hlog⟩ := hcov
  set H' := H.map E.emb with hH'
  have hHp : toPoly N H' = (toPoly M H).map (algebraMap K L) := toPoly_map_hom M N _ hE.emb H
  have h1 : Fact (Irreducible (toPoly N H')) := ⟨hHp ▸ hi⟩
  have h2 : Fact (toPoly N H').Monic := ⟨hHp ▸ hm⟩
  have hγ1 : aeval γ (toPoly N H') = 0 := hHp ▸ hγ0
  have hint : IsIntegral L γ := ⟨_, h2.out, hγ1⟩
  have hmin : minpoly L γ = toPoly N H' := (minpoly.eq_of_irreducible_of_monic h1.out hγ1 h2.out).symm
  have hmon : ∀ n : ℕ, toPoly N (monomial E.Q n E.Q.one) = X ^ n := fun n ↦ by simp [N.sem_one]
  obtain ⟨Z, d, hd, hZ⟩ := exists_primitive_trace (F := RatFunc K) w hD (const_ratFunc hconst) hcl he hnorm hγ hint htop hlog hf hel
  obtain ⟨c, hc, h⟩ := exists_flatMap_sum (fun c : K ↦ algebraMap K[X] L (C c)) (fun S : List (El α) ↦
    (List.range (degOf E.Q H')).map fun j ↦ ((⟨H'.map T.toEl, (monomial E.Q j E.Q.one).map T.toEl, S⟩ : LogTerm (El α)),
      T.toEl (traceC E.Q H' ((E.Q.algExt H').mul (monomial E.Q j E.Q.one)
        ((E.Q.algExt H').mul ((E.Q.algExt H').deriv (S.map T.ofEl)) ((E.Q.algExt H').inv (S.map T.ofEl)))))))
    (fun t ↦ traceless (RatFunc K) (esem M θ k t.2)) [] (⟨[], [], []⟩, ([], [])) us d hd
  refine ⟨Z, c, hc, ?_⟩
  rw [hZ]
  congr 1
  refine Eq.trans ?_ h.symm
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi := Finset.mem_range.1 hi
  rw [List.length_map, List.length_range, hmin, natDegree_eq_degOf N H' h2.out.ne_zero]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  rw [getD_map_lt _ _ _ 0 (by simpa using hn), List.getD_eq_getElem (List.range _) _ (by simpa using hn), List.getElem_range, hT.to_sem,
    conj_val hT hγ1 htop _ (hus _ (by rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi)), hmon, map_pow, aeval_X]

/-- **The norms of `conjUnits`** cover the units of `L` away from `e` of the relations of `f`, `ws`. -/
theorem conjUnits_spec [CharZero L] (hE : LinModel M E N) (hT : ElModel M N θ k T) {e H : GPoly α} {us : List (List (El α))} {f : L}
    {ws : List L} (hcov : ConstCoversOn M θ k e H us (ldrSel f ws)) : (∀ u ∈ conjUnits E T H us, N.sem u ≠ 0) ∧
      ∀ (n : ℤ) (cs : List ℚ) (v : L), IsLogDerivRel f ws n cs v → AwayUnit (algebraMap K[X] L) (toPoly M e) v →
      ∃ n : ℕ, n ≠ 0 ∧ ∃ a : L, a ≠ 0 ∧ IsIntegral K a ∧
        ∃ m : ℕ → ℤ, v ^ n = a * ∏ i ∈ Finset.range (conjUnits E T H us).length, N.sem ((conjUnits E T H us).getD i E.Q.zero) ^ m i := by
  obtain ⟨hus, hm, hi, E', _, _, _, _, γ, hγ, hγ0, htop, hlog⟩ := hcov
  set H' := H.map E.emb with hH'
  have hHp : toPoly N H' = (toPoly M H).map (algebraMap K L) := toPoly_map_hom M N _ hE.emb H
  have h1 : Fact (Irreducible (toPoly N H')) := ⟨hHp ▸ hi⟩
  have h2 : Fact (toPoly N H').Monic := ⟨hHp ▸ hm⟩
  have hγ1 : aeval γ (toPoly N H') = 0 := hHp ▸ hγ0
  obtain ⟨i, hij⟩ := exists_equiv_adjoin h1.out h2.out hγ1 htop
  have : FiniteDimensional L (AL N H') := (AdjoinRoot.powerBasis h2.out.ne_zero).finite
  have : FiniteDimensional L E' := i.toLinearEquiv.finiteDimensional
  have hval : ∀ j < us.length, N.sem ((conjUnits E T H us).getD j E.Q.zero) = Algebra.norm L (aeval γ (elPolyL M θ k (us.getD j []))) := fun j hj ↦ by
    have hS : us.getD j [] ∈ us := by rw [List.getD_eq_getElem _ _ hj]; exact List.getElem_mem hj
    rw [conjUnits, getD_map_lt us _ _ [] hj]
    refine (faNorm_spec N H' _).trans ?_
    rw [← Algebra.norm_eq_of_algEquiv i, algM_sem, hij, toPoly_ofEl hT (hus _ hS)]
  have hlen : (conjUnits E T H us).length = us.length := by simp [conjUnits]
  constructor
  · intro u hu
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hu
    rw [← List.getD_eq_getElem _ E.Q.zero hj, hval j (hlen ▸ hj)]
    exact Algebra.norm_ne_zero_iff.2 (hlog.1 j (hlen ▸ hj))
  · intro n' cs v hrel hv
    obtain ⟨n, hn, a, ha, hai, m, h⟩ := exists_unit_norm hlog (ldrSel_of_rel hrel E') hv
    refine ⟨n, hn, a, ha, hai, m, ?_⟩
    rw [h, hlen]
    exact congrArg _ (Finset.prod_congr rfl fun j hj ↦ by rw [hval j (Finset.mem_range.1 hj)])

end Spec

end VerifiedRisch.R2
