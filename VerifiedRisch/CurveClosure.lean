import VerifiedRisch.SolSpace
import VerifiedRisch.CurveInf
import VerifiedRisch.ResFields
import VerifiedRisch.R2InfDeg
import VerifiedRisch.R2ConstField

/-!
# The algebraic closure of `K` in a curve over `K(t)`

`isIntegral_iff_solSub`: an element of `L` is algebraic over `K` exactly when it is integral over `K[t]` and has no pole at infinity.
-/

open Polynomial Differential

set_option linter.unusedSectionVars false

namespace VerifiedRisch.R2

section Key

variable {K : Type*} [Field K] {L : Type*} [Field L] [Algebra K[X] L] [FaithfulSMul K[X] L] [NzUnit K L] [Algebra K L]
  [IsScalarTower K K[X] L] [Algebra (RatFunc K) L] [IsScalarTower K[X] (RatFunc K) L]

/-- **Integral over `K[t]` and integral at infinity gives integral over `K`.** -/
lemma isIntegral_of_intInf {x : L} (hx : IsIntegral K[X] x) (hxo : IntInf K L x) : IsIntegral K x := by
  obtain ⟨s, hs, hy⟩ := hxo
  set F := RatFunc K
  have hs0 : s ≠ 0 := ne_zero_of_coeff hs
  have hr0 : zMap K F s ≠ 0 := zMap_ne_zero hs0
  set r := zMap K F s with hr
  have hxF : IsIntegral F x := hx.tower_top
  -- the minimal polynomial over `F` of `x`, with coefficients in `K[t]`
  have hP : minpoly F x = (minpoly K[X] x).map (algebraMap K[X] F) :=
    minpoly.isIntegrallyClosed_eq_field_fractions' F hx
  -- the minimal polynomial of `r • x` over `F`, with coefficients in `K[z]`
  have hy' : IsIntegral K[X] (toInf (zMap K L s * x) : AtInf L) := hy
  have hrx : r • x = zMap K L s * x := by rw [Algebra.smul_def, hr, zMap_tower]
  have hPy : minpoly (AtInf F) (toInf (zMap K L s * x) : AtInf L) =
      (minpoly K[X] (toInf (zMap K L s * x) : AtInf L)).map (algebraMap K[X] (AtInf F)) :=
    minpoly.isIntegrallyClosed_eq_field_fractions' (AtInf F) hy'
  have hscale : minpoly F (r • x) = (minpoly F x).scaleRoots r := IsIntegrallyClosed.minpoly_smul hr0 hxF
  rw [hrx] at hscale
  have hcoef : ∀ i, (minpoly F x).coeff i ∈ infRing K F := fun i ↦ by
    have h1 : (minpoly F (zMap K L s * x)).coeff i = (minpoly F x).coeff i * r ^ ((minpoly F x).natDegree - i) := by
      rw [hscale, coeff_scaleRoots]
    have h2 : (minpoly F (zMap K L s * x)).coeff i ∈ infRing K F := by
      have := congrArg (fun p ↦ p.coeff i) hPy
      simp only [coeff_map] at this
      have h3 : (minpoly F (zMap K L s * x)).coeff i = algebraMap K[X] (AtInf F) ((minpoly K[X] (toInf (zMap K L s * x) : AtInf L)).coeff i) := this
      rw [h3, algebraMap_atInf]
      exact zMap_mem_infRing _
    have h4 : (minpoly F x).coeff i = (minpoly F (zMap K L s * x)).coeff i * (r ^ ((minpoly F x).natDegree - i))⁻¹ := by
      rw [h1, mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hr0), mul_one]
    rw [h4, ← inv_pow]
    exact (infRing K F).mul_mem h2 ((infRing K F).pow_mem (inv_zMap_mem_infRing hs) _)
  have hconst : ∀ i, ∃ c : K, (minpoly K[X] x).coeff i = C c := fun i ↦ by
    have h1 := hcoef i
    rw [hP, coeff_map] at h1
    have h2 := (poly_mul_mem_infRing_iff (E := F) ((minpoly K[X] x).coeff i) 0).1 (by simpa using h1)
    rcases h2 with h | h
    · exact ⟨0, by simp [h]⟩
    · exact ⟨_, eq_C_of_natDegree_le_zero (by exact_mod_cast h)⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : K[X], Q.map (C : K →+* K[X]) = minpoly K[X] x := by
    refine (mem_lifts _).1 ((lifts_iff_coeff_lifts _).2 fun n ↦ ?_)
    obtain ⟨c, hc⟩ := hconst n
    exact ⟨c, by simp [hc]⟩
  have hmon : Q.Monic := by
    have := minpoly.monic hx
    rw [← hQ] at this
    exact monic_map_iff.1 this
  refine ⟨Q, hmon, ?_⟩
  have h := minpoly.aeval K[X] x
  rw [← hQ, show (C : K →+* K[X]) = algebraMap K K[X] from rfl, aeval_map_algebraMap] at h
  exact h

variable [Differential K] [Differential L]

/-- **The functions integral over `K[t]` without a pole at infinity are those algebraic over `K`.** -/
lemma mem_solSub_one_zero {y : L} : y ∈ solSub K L 1 0 ↔ IsIntegral K y := by
  constructor
  · intro h
    have h1 : IsIntegral K[X] y := by simpa using h.1
    have h2 : IntInf K L y := mem_oInf.1 (by simpa using h.2)
    exact isIntegral_of_intInf h1 h2
  · intro h
    refine ⟨?_, ?_⟩
    · simpa using h.tower_top (A := K[X])
    · simpa using mem_oInf.2 (intInf_of_isIntegral_K h)

end Key

section Prog

variable {α β : Type*}

/-- The coordinates of `z` in the list `bs`, from a solution of the relation `Σ xⱼ bⱼ + x z = 0` with `x ≠ 0`. -/
def coordsOf (O : COps α) (E : LinOps α β) (bs : List β) (z : β) : List α :=
  match (linNull O (bs.length + 1) (E.rows (bs ++ [z]))).find? (fun v ↦ !O.isZero (v.getD bs.length O.zero)) with
  | none => List.replicate bs.length O.zero
  | some v => (List.range bs.length).map fun k ↦ O.neg (O.mul (v.getD k O.zero) (O.inv (v.getD bs.length O.zero)))

/-- The multiplication table of the span of `bs`. -/
def closTab (O : COps α) (E : LinOps α β) (bs : List β) : List (List (List α)) :=
  bs.map fun b ↦ bs.map fun b' ↦ coordsOf O E bs (E.Q.mul b b')

/-- The generator `γ` and its polynomial, from a list `bs` of elements spanning a field. -/
def closCore (O : COps α) (E : LinOps α β) (bs : List β) : GPoly α × β :=
  match primElt O bs.length (closTab O E bs) (bs.length ^ 3) with
  | none => ([], E.Q.zero)
  | some (v, m) => (m, E.comb O v bs)

section Spec

variable {O : COps α} {K : Type*} [Field K] [Differential K] [CharZero K] (M : CField α K O) {L : Type*} [Field L] [Differential L]
  [Algebra K L] {E : LinOps α β} {N : CField β L E.Q} (hE : LinModel M E N)

include hE in
/-- **`coordsOf` computes coordinates.** -/
lemma sem_coordsOf {bs : List β} {z : β} {x : ℕ → K} (hx : N.sem z = ysum N x bs) :
    N.sem z = ysum N (vec M (coordsOf O E bs z)) bs := by
  set m := bs.length with hm
  set vs := linNull O (m + 1) (E.rows (bs ++ [z])) with hvs
  have hlen : (bs ++ [z]).length = m + 1 := by simp [hm]
  have hgetD : ∀ j, j < m → (bs ++ [z]).getD j E.Q.zero = bs.getD j E.Q.zero := fun j hj ↦ by
    rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_left (by omega), List.getD_eq_getElem _ _ hj]
  have hgetD' : (bs ++ [z]).getD m E.Q.zero = z := by
    rw [List.getD_eq_getElem _ _ (by simp [hm]), List.getElem_append_right (by omega)]; simp [hm]
  -- the sum for a vector over `m + 1` entries
  have hsum : ∀ y : ℕ → K, ∑ j ∈ Finset.range (m + 1), y j • N.sem ((bs ++ [z]).getD j E.Q.zero) =
      ysum N y bs + y m • N.sem z := fun y ↦ by
    rw [Finset.sum_range_succ, hgetD', ysum, ← hm]
    congr 1
    exact Finset.sum_congr rfl fun j hj ↦ by rw [hgetD j (Finset.mem_range.1 hj)]
  obtain ⟨hs1, hs2⟩ := linNull_spec M (m + 1) (E.rows (bs ++ [z]))
  -- the true solution
  have hsol : ∀ ρ ∈ E.rows (bs ++ [z]), rapp M (m + 1) ρ (fun j ↦ if j < m then x j else -1) = 0 := by
    have key := (hE.rows (bs ++ [z]) (fun j ↦ if j < m then x j else -1)).1
    rw [hlen] at key
    refine key ?_
    rw [hsum]
    have : ysum N (fun j ↦ if j < m then x j else -1) bs = ysum N x bs :=
      ysum_congr fun j hj ↦ by have : j < m := hj; simp [this]
    rw [this]
    simp [hx]
  obtain ⟨zz, hzz⟩ := hs2 _ hsol
  have hm1 := hzz m (Nat.lt_succ_self m)
  simp only [lt_self_iff_false, ↓reduceIte] at hm1
  obtain ⟨l, hl, hne⟩ : ∃ l ∈ Finset.range vs.length, vec M (vs.getD l []) m ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have : bval M vs zz m = 0 := Finset.sum_eq_zero fun l hl ↦ by rw [hcon l hl, mul_zero]
    rw [← hm1] at this
    exact absurd this (by simp)
  have hvl : vs.getD l [] ∈ vs := by
    rw [List.getD_eq_getElem _ _ (Finset.mem_range.1 hl)]; exact List.getElem_mem _
  have hz : ∀ a, O.isZero a = false ↔ M.sem a ≠ 0 := fun a ↦ by rw [← Bool.not_eq_true, M.isZero_iff]
  have hfind : ((vs.find? (fun v ↦ !O.isZero (v.getD m O.zero))).isSome) = true := by
    rw [List.find?_isSome]
    exact ⟨_, hvl, by simp only [Bool.not_eq_true']; exact (hz _).2 hne⟩
  obtain ⟨v', hv'⟩ := Option.isSome_iff_exists.1 hfind
  have hv'mem : v' ∈ vs := List.mem_of_find?_eq_some hv'
  have hv'p := List.find?_some hv'
  have hc : vec M v' m ≠ 0 := by
    have := hv'p
    simp only [Bool.not_eq_true'] at this
    exact (hz _).1 this
  have hrel := (hE.rows (bs ++ [z]) (vec M v')).2 (by rw [hlen]; exact fun ρ hρ ↦ hs1 v' hv'mem ρ hρ)
  rw [hlen, hsum] at hrel
  have hco : coordsOf O E bs z = (List.range m).map fun k ↦ O.neg (O.mul (v'.getD k O.zero) (O.inv (v'.getD m O.zero))) := by
    simp only [coordsOf]
    rw [← hm, ← hvs, hv']
  have hcs : ∀ k < m, vec M (coordsOf O E bs z) k = -(vec M v' k * (vec M v' m)⁻¹) := fun k hk ↦ by
    rw [hco, vec, List.getD_eq_getElem _ _ (by simpa using hk)]
    simp [M.sem_neg, M.sem_mul, M.sem_inv, vec]
  have hy : ysum N (vec M (coordsOf O E bs z)) bs = -(vec M v' m)⁻¹ • ysum N (vec M v') bs := by
    rw [ysum, ysum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [hcs k (Finset.mem_range.1 hk), smul_smul]
    congr 1
    ring
  rw [hy]
  have : ysum N (vec M v') bs = -(vec M v' m • N.sem z) := eq_neg_of_add_eq_zero_left hrel
  rw [this, smul_neg, smul_smul, neg_mul, inv_mul_cancel₀ hc]
  simp

section Core

variable (A : Subalgebra K L) {bs : List β}
  (hb : ∀ j < bs.length, N.sem (bs.getD j E.Q.zero) ∈ A) (hsp : ∀ y ∈ A, ∃ x : ℕ → K, y = ysum N x bs)
  (hli : ∀ x : ℕ → K, ysum N x bs = 0 → ∀ l < bs.length, x l = 0)

/-- The basis of `A` listed by `bs`. -/
noncomputable def coreBasis : Module.Basis (Fin bs.length) K A :=
  Module.Basis.mk (v := fun i ↦ ⟨N.sem (bs.getD i E.Q.zero), hb i i.2⟩)
    (by
      rw [Fintype.linearIndependent_iff]
      intro g hg i
      have h1 : ysum N (fun j ↦ if h : j < bs.length then g ⟨j, h⟩ else 0) bs = 0 := by
        have := congrArg A.val hg
        simp only [map_sum, map_smul, map_zero, Subalgebra.val_apply] at this
        rw [ysum, Finset.sum_range]
        simpa using this
      have := hli _ h1 i i.2
      simpa using this)
    (by
      intro y _
      obtain ⟨x, hx⟩ := hsp y y.2
      have : y = ∑ j : Fin bs.length, x j • (⟨N.sem (bs.getD j E.Q.zero), hb j j.2⟩ : A) := by
        apply Subtype.ext
        change (y : L) = A.val _
        simp only [map_sum, map_smul, Subalgebra.val_apply]
        rw [hx, ysum, Finset.sum_range]
      rw [this]
      exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩))

include hE hb hsp hli in
/-- **The table of `closTab`.** -/
lemma isTable_core : IsTable M bs.length (coreBasis A hb hsp hli) (closTab O E bs) := by
  intro i j l
  have hi : (i : ℕ) < bs.length := i.2
  have hj : (j : ℕ) < bs.length := j.2
  set z := E.Q.mul (bs.getD i E.Q.zero) (bs.getD j E.Q.zero) with hz
  have hzA : N.sem z ∈ A := by
    rw [hz, N.sem_mul]; exact A.mul_mem (hb i hi) (hb j hj)
  obtain ⟨x, hx⟩ := hsp _ hzA
  have h1 := sem_coordsOf M hE hx
  have h2 : coreBasis A hb hsp hli i * coreBasis A hb hsp hli j =
      ∑ k : Fin bs.length, vec M (coordsOf O E bs z) k • coreBasis A hb hsp hli k := by
    apply Subtype.ext
    change _ = A.val _
    simp only [map_sum, map_smul, Subalgebra.val_apply, coreBasis, Module.Basis.mk_apply, Subalgebra.coe_mul]
    rw [← N.sem_mul, ← hz, h1, ysum, Finset.sum_range]
  rw [h2, Module.Basis.repr_sum_self]
  have e : ((closTab O E bs).getD i []).getD j [] = coordsOf O E bs z := by
    simp [closTab, List.getD_eq_getElem?_getD, hi, hj, hz]
  rw [e]; rfl

include hE hb hsp hli in
/-- **`closCore` computes a generator of a finite subalgebra that is a field.** -/
theorem closCore_spec :
    (GPoly.toPoly M (closCore O E bs).1).Monic ∧ Irreducible (GPoly.toPoly M (closCore O E bs).1) ∧
      aeval (N.sem (closCore O E bs).2) (GPoly.toPoly M (closCore O E bs).1) = 0 ∧
      ∀ x ∈ A, ∃ q : K[X], x = aeval (N.sem (closCore O E bs).2) q := by
  classical
  set bA := coreBasis A hb hsp hli with hbA
  have hcb := isTable_core M hE A hb hsp hli
  have : Module.Finite K A := Module.Finite.of_basis bA
  obtain ⟨⟨v, m⟩, hprim⟩ := Option.isSome_iff_exists.1 (primElt_isSome M bs.length bA (closTab O E bs) hcb)
  have hprimC : primEltC bs.length O (closTab O E bs) [] (bs.length ^ 3) = some (v, m) := by
    simpa [primEltC] using hprim
  have hdef : closCore O E bs = (m, E.comb O v bs) := by rw [closCore, hprim]
  rw [hdef]
  obtain ⟨hchar, hsq⟩ := charpoly_of_primEltC M _ bA hcb hprimC
  have hmon : (GPoly.toPoly M m).Monic := by rw [← hchar]; exact LinearMap.charpoly_monic _
  let e := presEquiv M _ bA hcb hprimC
  have hdom : IsDomain (AdjoinRoot (GPoly.toPoly M m)) := Function.Injective.isDomain (e.toRingEquiv : AdjoinRoot (GPoly.toPoly M m) →+* A) e.injective
  have hirr : Irreducible (GPoly.toPoly M m) := by
    have hp : (Ideal.span {GPoly.toPoly M m}).IsPrime := (Ideal.Quotient.isDomain_iff_prime _).1 hdom
    exact (Ideal.span_singleton_prime hmon.ne_zero).1 hp |>.irreducible
  have hγ : N.sem (E.comb O v bs) = ((eltB M _ bA v : A) : L) := by
    rw [sem_comb hE, ysum, Finset.sum_range, eltB]
    change _ = A.val _
    simp only [map_sum, map_smul, Subalgebra.val_apply, hbA, coreBasis, Module.Basis.mk_apply, vec]
  have hroot := presEquiv_root M _ bA hcb hprimC
  have hae : ∀ q : K[X], aeval (N.sem (E.comb O v bs)) q = A.val (e (AdjoinRoot.mk _ q)) := fun q ↦ by
    rw [hγ, ← hroot, ← AdjoinRoot.aeval_eq, ← aeval_algHom_apply, ← aeval_algHom_apply]
    rfl
  refine ⟨hmon, hirr, ?_, ?_⟩
  · rw [hae, AdjoinRoot.mk_self, map_zero, map_zero]
  · intro x hx
    obtain ⟨w, hw⟩ := e.surjective ⟨x, hx⟩
    obtain ⟨q, rfl⟩ := AdjoinRoot.mk_surjective w
    exact ⟨q, by rw [hae, hw]; rfl⟩

end Core

end Spec

section Flat

variable {β K : Type*} [Field K] [Differential K] {L : Type*} [Field L] [Differential L] [Algebra K L] {Q : COps β}
  (Nm : CField β L Q)

lemma ysum_append (x : ℕ → K) (l₁ l₂ : List β) :
    ysum Nm x (l₁ ++ l₂) = ysum Nm x l₁ + ysum Nm (fun j ↦ x (l₁.length + j)) l₂ := by
  rw [ysum, ysum, ysum, List.length_append, Finset.sum_range_add]
  congr 1
  · refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [List.getD_append _ _ _ _ (Finset.mem_range.1 hj)]
  · refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [List.getD_append_right _ _ _ _ (by omega), Nat.add_sub_cancel_left]

lemma ysum_map_range (x : ℕ → K) (len : ℕ) (h : ℕ → β) :
    ysum Nm x ((List.range len).map h) = ∑ j ∈ Finset.range len, x j • Nm.sem (h j) := by
  rw [ysum, List.length_map, List.length_range]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [List.getD_eq_getElem _ _ (by simpa using Finset.mem_range.1 hj), List.getElem_map, List.getElem_range]

/-- The sum over a block structure. -/
lemma ysum_flatMap (len : ℕ → ℕ) (h : ℕ → ℕ → β) (x : ℕ → K) (n : ℕ) :
    ((List.range n).flatMap fun i ↦ (List.range (len i)).map (h i)).length = ∑ i ∈ Finset.range n, len i ∧
    ysum Nm x ((List.range n).flatMap fun i ↦ (List.range (len i)).map (h i)) =
      ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range (len i), x (∑ i' ∈ Finset.range i, len i' + j) • Nm.sem (h i j) := by
  induction n generalizing x with
  | zero => simp [ysum]
  | succ n ih =>
    obtain ⟨ih1, ih2⟩ := ih x
    rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    refine ⟨by simp [ih1, Finset.sum_range_succ], ?_⟩
    rw [ysum_append, ih2, ih1, ysum_map_range, Finset.sum_range_succ]

lemma off_cover (len : ℕ → ℕ) (n : ℕ) : ∀ l, l < ∑ i ∈ Finset.range n, len i →
    ∃ i < n, ∃ j < len i, l = ∑ i' ∈ Finset.range i, len i' + j := by
  induction n with
  | zero => simp
  | succ n ih =>
    intro l hl
    rw [Finset.sum_range_succ] at hl
    by_cases h : l < ∑ i ∈ Finset.range n, len i
    · obtain ⟨i, hi, j, hj, rfl⟩ := ih l h
      exact ⟨i, by omega, j, hj, rfl⟩
    · exact ⟨n, by omega, l - ∑ i ∈ Finset.range n, len i, by omega, by omega⟩

end Flat

section Li

variable {α β : Type*} {K : Type*} [Field K] [Differential K] [CharZero K] {O : COps α} (M : CField α K O) {L : Type*} [Field L]
  [Differential L] [Algebra K[X] L] [FaithfulSMul K[X] L] [NzUnit K L] [Algebra K L] [IsScalarTower K K[X] L] [Algebra (RatFunc K) L]
  [IsScalarTower K[X] (RatFunc K) L] {E : LinOps α β} {N : CField β L E.Q} {T : ElCode α β} {θ : L} {k : ℕ} {o : Ord α} {es : List ℤ}
  {B : ND K (RatFunc K) L (k + 1)}

include M in
/-- **`solSpace` is independent over `K`.** -/
lemma solSpace_li (hT : ElModel M N θ k T) (hB : NBasis M θ k o es B) {D : GPoly α} (hD : GPoly.toPoly M D ≠ 0) (Nn : ℕ)
    (x : ℕ → K) (hx : ysum N x (solSpace O (k + 1) o es T D Nn) = 0) :
    ∀ l < (solSpace O (k + 1) o es T D Nn).length, x l = 0 := by
  set len : ℕ → ℕ := fun i ↦ (Nn + degZ O D + es.getD i 0 + 1).toNat with hlen
  set h : ℕ → ℕ → β := fun i j ↦ T.ofEl (GPoly.mul O D o.1, Ech.rSmul O (GPoly.monomial O j O.one) (o.2.getD i [])) with hh
  obtain ⟨hl, hs⟩ := ysum_flatMap N len h x (k + 1)
  have hsol : solSpace O (k + 1) o es T D Nn = (List.range (k + 1)).flatMap fun i ↦ (List.range (len i)).map (h i) := rfl
  rw [hsol] at hx ⊢
  rw [hs] at hx
  intro l hlt
  rw [hl] at hlt
  obtain ⟨i₀, hi₀, j₀, hj₀, rfl⟩ := off_cover len (k + 1) l hlt
  have hD0 : algebraMap K[X] L (GPoly.toPoly M D) ≠ 0 :=
    (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective K[X] L)).2 hD
  set u := (algebraMap K[X] L (GPoly.toPoly M D))⁻¹ with hu
  set P : ℕ → K[X] := fun i ↦ ∑ j ∈ Finset.range (len i), C (x (∑ i' ∈ Finset.range i, len i' + j)) * X ^ j with hP
  have hterm : ∀ i ∈ Finset.range (k + 1), ∑ j ∈ Finset.range (len i), x (∑ i' ∈ Finset.range i, len i' + j) • N.sem (h i j) =
      u * (algebraMap K[X] L (P i) * wv M θ k o i) := fun i hi ↦ by
    rw [hP, map_sum, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hh, sem_solSpace_elt hT hB hD i j (Finset.mem_range.1 hi), Algebra.smul_def,
      IsScalarTower.algebraMap_apply K K[X] L, Polynomial.algebraMap_eq]
    simp only [map_mul, hu]
    ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum] at hx
  have hsum0 : ∑ i ∈ Finset.range (k + 1), algebraMap K[X] L (P i) * wv M θ k o i = 0 :=
    (mul_eq_zero.1 hx).resolve_left (inv_ne_zero hD0)
  have hli := Fintype.linearIndependent_iff.1 B.b.linearIndependent (fun i ↦ algebraMap K[X] (RatFunc K) (P i)) (by
    rw [← hsum0, Finset.sum_range]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Algebra.smul_def, ← IsScalarTower.algebraMap_apply, hB.b]) ⟨i₀, hi₀⟩
  have hP0 : P i₀ = 0 := (IsFractionRing.injective K[X] (RatFunc K)) (by simpa using hli)
  have := congrArg (fun p ↦ p.coeff j₀) hP0
  simpa [hP, finsetSum_coeff, coeff_C_mul_X_pow, hj₀] using this

end Li

end Prog

open GPoly Ech

/-- **The algebraic closure of `K` in the function field `L` of the curve**: `(G, γ)`, a monic irreducible polynomial over `K` and a root of it in `L`
that generates the closure. -/
def closK {α β : Type*} (O : COps α) (n : ℕ) (fs : Row α) (E : LinOps α β) (T : ElCode α β) : GPoly α × β :=
  match normBasis O n fs with
  | none => ([], E.Q.zero)
  | some (o, es) => closCore O E (solSpace O n o es T [O.one] 0)

theorem closK_spec {α β K : Type*} [Field K] [Differential K] [CharZero K] {O : COps α} (M : CField α K O) {L : Type*} [Field L] [Differential L]
    [Algebra K[X] L] [FaithfulSMul K[X] L] [NzUnit K L] [Algebra K L] [IsScalarTower K K[X] L] [Algebra (RatFunc K) L]
    [IsScalarTower K[X] (RatFunc K) L] {E : LinOps α β} {N : CField β L E.Q} {T : ElCode α β} {θ : L} {k : ℕ} {fs : Row α}
    (hc : CurveOk M E N T θ k fs) :
    (GPoly.toPoly M (closK O (k + 1) fs E T).1).Monic ∧ Irreducible (GPoly.toPoly M (closK O (k + 1) fs E T).1) ∧
      aeval (N.sem (closK O (k + 1) fs E T).2) (GPoly.toPoly M (closK O (k + 1) fs E T).1) = 0 ∧
      ∀ x : L, IsIntegral K x → ∃ q : K[X], x = aeval (N.sem (closK O (k + 1) fs E T).2) q := by
  obtain ⟨o, es, hN, B, hB, -⟩ := curve_res hc
  have hdef : closK O (k + 1) fs E T = closCore O E (solSpace O (k + 1) o es T [O.one] 0) := by rw [closK, hN]
  rw [hdef]
  have hD : GPoly.toPoly M [O.one] ≠ 0 := by simp [GPoly.toPoly, M.sem_one]
  have hD1 : GPoly.toPoly M [O.one] = 1 := by simp [GPoly.toPoly, M.sem_one]
  obtain ⟨hs1, hs2⟩ := solSpace_spec hc.el hB hD (N := 0)
  rw [hD1] at hs1 hs2
  have key := closCore_spec M hc.lin (integralClosure K L) (bs := solSpace O (k + 1) o es T [O.one] 0)
    (fun j hj ↦ by
      rw [List.getD_eq_getElem _ _ hj]
      exact (mem_integralClosure_iff K L).2 (mem_solSub_one_zero.1 (hs1 _ (List.getElem_mem hj))))
    (fun y hy ↦ hs2 y (mem_solSub_one_zero.2 ((mem_integralClosure_iff K L).1 hy)))
    (fun x hx ↦ solSpace_li M hc.el hB hD 0 x hx)
  exact ⟨key.1, key.2.1, key.2.2.1, fun x hx ↦ key.2.2.2 x ((mem_integralClosure_iff K L).2 hx)⟩

end VerifiedRisch.R2
