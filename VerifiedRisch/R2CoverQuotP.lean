import VerifiedRisch.R2CoverPrime
import VerifiedRisch.StepTable

/-!
# The primes over an irreducible `p(t)` from the residue fields of `B / p B`

`B` has a basis `w` over `K[X]` and `p` is monic of degree `δ`. `QP B p = B / p B` is a `K`-algebra with
the basis `tˢ w̄ᵢ`, `s < δ` (`qpBasis`, index `δ i + s`); the coordinates of `x̄` are the coefficients of the
coordinates of `x` modulo `p` (`qpBasis_repr`). The table of `QP B p` is computed from that of `B` (`tabP`,
`oneP`), and `resFields` lists its residue fields `K[Y]/(mⱼ)`.

* **`primesP_of_resFields`**: the kernels `Pⱼ` of `φⱼ : B → QP B p → K[Y]/(mⱼ)` are distinct maximal ideals
  containing `p`, and every maximal ideal containing `p` is one of them;
* **`mem_primeP_iff`**: `Pⱼ` is the `K[X]`-span of the `p wᵢ` and of the lifts `Σ vᵢₛ tˢ wᵢ` of the vectors
  `v` of `linNull` for the linear conditions "`Σ v_N z_N ≡ 0` modulo `mⱼ`" (`kerRows`, `liftV`).
-/

open Polynomial

set_option linter.unusedSectionVars false

namespace VerifiedRisch.R2

open GPoly Ech

section Quot

variable {K : Type*} [Field K] (B : Type*) [CommRing B] [Algebra K[X] B]

/-- The ideal `p B`. -/
abbrev idP (p : K[X]) : Ideal B := Ideal.span {algebraMap K[X] B p}

/-- `B / p B`. -/
def QP (p : K[X]) : Type _ := B ⧸ idP B p

variable (p : K[X])

instance : CommRing (QP B p) := inferInstanceAs (CommRing (B ⧸ idP B p))

noncomputable instance : Algebra K[X] (QP B p) := inferInstanceAs (Algebra K[X] (B ⧸ idP B p))

noncomputable instance : Algebra K (QP B p) := Algebra.compHom _ (C : K →+* K[X])

instance : IsScalarTower K K[X] (QP B p) :=
  ⟨fun c q x ↦ by
    change (c • q) • x = (C c) • (q • x)
    rw [smul_eq_C_mul, mul_smul]⟩

/-- The quotient map. -/
noncomputable def qp : B →+* QP B p := Ideal.Quotient.mk (idP B p)

variable {B p}

lemma qp_surj : Function.Surjective (qp B p) := Ideal.Quotient.mk_surjective

lemma qp_eq_zero_iff {x : B} : qp B p x = 0 ↔ x ∈ idP B p := Ideal.Quotient.eq_zero_iff_mem

lemma qp_algebraMap (q : K[X]) : qp B p (algebraMap K[X] B q) = algebraMap K[X] (QP B p) q := rfl

lemma qp_smul (q : K[X]) (x : B) : qp B p (q • x) = q • qp B p x := by
  rw [Algebra.smul_def, map_mul, qp_algebraMap, ← Algebra.smul_def]

lemma algebraMap_K_qp (c : K) : algebraMap K (QP B p) c = algebraMap K[X] (QP B p) (C c) := rfl

lemma smul_K_qp (c : K) (y : QP B p) : c • y = (C c : K[X]) • y := rfl

lemma qp_p : algebraMap K[X] (QP B p) p = 0 := qp_eq_zero_iff.2 (Ideal.subset_span rfl)

/-- In `QP B p`, a polynomial acts by its remainder modulo `p`. -/
lemma smul_qp_mod (q : K[X]) (y : QP B p) : q • y = (q %ₘ p) • y := by
  conv_lhs => rw [← modByMonic_add_div q p]
  rw [add_smul, mul_smul, Algebra.smul_def p, qp_p, zero_mul, add_zero]

variable {n : ℕ} (bw : Module.Basis (Fin n) K[X] B) (hp : p.Monic)

/-- The vectors `tˢ w̄ᵢ`. -/
noncomputable def qpv : Fin n × Fin p.natDegree → QP B p := fun x ↦ (X ^ (x.2 : ℕ) : K[X]) • qp B p (bw x.1)

include hp in
lemma qp_eq_sum (x : B) : qp B p x = ∑ x' : Fin n × Fin p.natDegree, ((bw.repr x x'.1) %ₘ p).coeff x'.2 • qpv bw x' := by
  conv_lhs => rw [← bw.sum_repr x]
  rw [map_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [qp_smul, smul_qp_mod]
  by_cases hp1 : p = 1
  · subst hp1
    have : qp B 1 (bw i) = 0 := qp_eq_zero_iff.2 (by
      show bw i ∈ Ideal.span {algebraMap K[X] B 1}
      rw [map_one, Ideal.span_singleton_one]; trivial)
    rw [this, smul_zero]
    exact (Finset.sum_eq_zero fun s _ ↦ absurd s.2 (by simp)).symm
  conv_lhs => rw [as_sum_range' _ _ (natDegree_modByMonic_lt _ hp hp1), Finset.sum_smul]
  rw [← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [qpv, smul_K_qp, ← mul_smul, ← C_mul_X_pow_eq_monomial]

include hp in
lemma qpv_li : LinearIndependent K (qpv bw (p := p)) := by
  classical
  refine Fintype.linearIndependent_iff.2 fun g hg x ↦ ?_
  set q : Fin n → K[X] := fun i ↦ ∑ s : Fin p.natDegree, C (g (i, s)) * X ^ (s : ℕ) with hq
  have h0 : qp B p (∑ i, q i • bw i) = 0 := by
    rw [map_sum, ← hg, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [qp_smul, hq, Finset.sum_smul]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [mul_smul, ← smul_K_qp]; rfl
  obtain ⟨y, hy⟩ := Ideal.mem_span_singleton'.1 (qp_eq_zero_iff.1 h0)
  rw [mul_comm, ← Algebra.smul_def] at hy
  have hqi : ∀ i, q i = p * bw.repr y i := fun i ↦ by
    have h1 := congrArg (fun z ↦ bw.repr z i) hy
    simp only [map_smul, map_sum, Finsupp.smul_apply, smul_eq_mul, Finsupp.coe_finsetSum, Finset.sum_apply,
      Module.Basis.repr_self] at h1
    rw [Finset.sum_eq_single i (fun j _ hj ↦ by simp [hj]) (by simp)] at h1
    simpa using h1.symm
  have hdeg : ∀ i, q i = 0 := fun i ↦ by
    by_contra hne
    have h1 : (q i).natDegree < p.natDegree := by
      rw [hq]
      refine lt_of_le_of_lt (natDegree_sum_le_of_forall_le _ _ (n := p.natDegree - 1) fun s _ ↦ ?_) ?_
      · refine natDegree_C_mul_X_pow_le _ _ |>.trans ?_
        have := s.2; omega
      · have : 0 < p.natDegree := Fin.pos x.2
        omega
    rw [hqi i] at h1 hne
    have hr : bw.repr y i ≠ 0 := fun h ↦ hne (by rw [h, mul_zero])
    rw [hp.natDegree_mul' hr] at h1
    omega
  have := congrArg (fun r ↦ r.coeff x.2) (hdeg x.1)
  simp only [hq, finsetSum_coeff, coeff_C_mul_X_pow, coeff_zero] at this
  rw [Finset.sum_eq_single x.2 (fun s _ hs ↦ by simp [Fin.val_injective.ne hs.symm]) (by simp)] at this
  simpa using this

include hp in
lemma qpv_sp : ⊤ ≤ Submodule.span K (Set.range (qpv bw (p := p))) := by
  rintro y -
  obtain ⟨x, rfl⟩ := qp_surj y
  rw [qp_eq_sum bw hp x]
  exact Submodule.sum_mem _ fun x' _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨x', rfl⟩)

/-- **The basis `tˢ w̄ᵢ` of `QP B p` over `K`**, indexed by `δ i + s`. -/
noncomputable def qpBasis : Module.Basis (Fin (n * p.natDegree)) K (QP B p) :=
  (Module.Basis.mk (qpv_li bw hp) (qpv_sp bw hp)).reindex finProdFinEquiv

lemma qpBasis_apply (N : Fin (n * p.natDegree)) :
    qpBasis bw hp N = (X ^ (N.modNat : ℕ) : K[X]) • qp B p (bw N.divNat) := by
  simp [qpBasis, qpv, finProdFinEquiv]

lemma qpBasis_repr (x : B) (N : Fin (n * p.natDegree)) :
    (qpBasis bw hp).repr (qp B p x) N = ((bw.repr x N.divNat) %ₘ p).coeff N.modNat := by
  have h : qp B p x = ∑ x' : Fin n × Fin p.natDegree, ((bw.repr x x'.1) %ₘ p).coeff x'.2 •
      (Module.Basis.mk (qpv_li bw hp) (qpv_sp bw hp)) x' := by
    rw [qp_eq_sum bw hp x]; simp only [Module.Basis.mk_apply]
  rw [qpBasis, Module.Basis.repr_reindex, Finsupp.equivMapDomain_apply, h, Module.Basis.repr_sum_self]
  rfl

end Quot

/-! ### Codes -/

section Code

variable {α : Type*} (O : COps α) (n : ℕ)

/-- Coefficient `s` of `q` modulo `p`. -/
def modC (p q : GPoly α) (s : ℕ) : α := (GPoly.algRed O p q).getD s O.zero

/-- **The table of `B / p B`** in the basis `tˢ wᵢ`, index `δ i + s`. -/
def tabP (T : List (List (Row α))) (p : GPoly α) (δ : ℕ) : List (List (List α)) :=
  (List.range (n * δ)).map fun a ↦ (List.range (n * δ)).map fun b ↦ (List.range (n * δ)).map fun c ↦
    modC O p (GPoly.mul O (monomial O (a % δ + b % δ) O.one) (ent (c / δ) (tab T (a / δ) (b / δ)))) (c % δ)

/-- The coordinates of `1` in `B / p B`. -/
def oneP (o : Ord α) (p : GPoly α) (δ : ℕ) : List α :=
  (List.range (n * δ)).map fun c ↦ modC O p (ent (c / δ) (oneW O n o)) (c % δ)

/-- The conditions `Σ v_N z_N ≡ 0` modulo `m`, coefficient by coefficient. -/
def kerRows (m : GPoly α) (z : List (GPoly α)) (N : ℕ) : List (List α) :=
  (List.range (degOf O m)).map fun u ↦ (List.range N).map fun a ↦ modC O m (z.getD a []) u

/-- The row of `Σ vᵢₛ tˢ wᵢ`. -/
def liftV (δ : ℕ) (v : List α) : Row α := (List.range n).map fun i ↦ (List.range δ).map fun s ↦ v.getD (s + δ * i) O.zero

/-- **The rows of the prime of the residue field `(m, z, u)` over `p`**: the `p eᵢ` and the lifts of the kernel. -/
def primeRowsP (p : GPoly α) (δ : ℕ) (r : GPoly α × List (GPoly α) × List α) : List (Row α) :=
  (List.range n).map (fun i ↦ rSmul O p (unitRow (O := O) n i)) ++
    (linNull O (n * δ) (kerRows O r.1 r.2.1 (n * δ))).map (liftV O n δ)

end Code

section Spec

variable {α : Type*} {O : COps α} {K : Type*} [Field K] [Differential K] [CharZero K] (M : CField α K O)

local notation "tp" => GPoly.toPoly M

lemma toPoly_algRed {p : GPoly α} (hp : (tp p).Monic) (q : GPoly α) : tp (GPoly.algRed O p q) = tp q %ₘ tp p := by
  have h1 := GPoly.divMod_spec M q p
  have h2 := GPoly.divMod_degree_lt M q p hp.ne_zero
  exact ((div_modByMonic_unique _ _ hp ⟨by
    show tp (GPoly.divMod O q p).2 + tp p * tp (GPoly.divMod O q p).1 = tp q
    linear_combination h1.symm, h2⟩).2).symm

lemma sem_modC {p : GPoly α} (hp : (tp p).Monic) (q : GPoly α) (s : ℕ) : M.sem (modC O p q s) = (tp q %ₘ tp p).coeff s := by
  rw [modC, ← coeff_toPoly_sem, toPoly_algRed M hp]

variable {B : Type*} [CommRing B] [Algebra K[X] B] {n : ℕ} (bw : Module.Basis (Fin n) K[X] B) {p : GPoly α}

lemma getD_range_map' {β : Type*} (f : ℕ → β) (d : β) {N i : ℕ} (hi : i < N) : ((List.range N).map f).getD i d = f i := by
  rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map, List.getElem_range]

/-- `tabP` is the table of `B / p B`. -/
lemma isTable_tabP (hp : (tp p).Monic) (T : List (List (Row α))) (hT : ∀ i j l : Fin n, tp (ent l (tab T i j)) = bw.repr (bw i * bw j) l) :
    R2.IsTable M (n * (tp p).natDegree) (qpBasis bw hp) (tabP O n T p (tp p).natDegree) := by
  intro a b c
  rw [tabP, getD_range_map' _ _ a.2, getD_range_map' _ _ b.2, getD_range_map' _ _ c.2, sem_modC M hp, toPoly_mul,
    qpBasis_apply, qpBasis_apply, smul_mul_smul_comm, ← map_mul, ← qp_smul, qpBasis_repr, map_smul, Finsupp.smul_apply,
    smul_eq_mul, ← pow_add]
  have hd : ∀ x : Fin (n * (tp p).natDegree), (x.divNat : ℕ) = x / (tp p).natDegree := fun x ↦ rfl
  have hm : ∀ x : Fin (n * (tp p).natDegree), (x.modNat : ℕ) = x % (tp p).natDegree := fun x ↦ rfl
  rw [← hd, ← hd, ← hd, ← hm, ← hm, ← hm, hT]
  simp [toPoly_monomial, M.sem_one]

/-- `oneP` gives the coordinates of `1`. -/
lemma isOne_oneP (hp : (tp p).Monic) (o : Ord α) (h1 : ∀ i : Fin n, tp (ent i (oneW O n o)) = bw.repr 1 i) (x : Fin (n * (tp p).natDegree)) :
    M.sem ((oneP O n o p (tp p).natDegree).getD x O.zero) = (qpBasis bw hp).repr 1 x := by
  rw [oneP, getD_range_map' _ _ x.2, sem_modC M hp, ← map_one (qp B (tp p)), qpBasis_repr]
  have hd : (x.divNat : ℕ) = x / (tp p).natDegree := rfl
  have hm : (x.modNat : ℕ) = x % (tp p).natDegree := rfl
  rw [← hd, ← hm, h1]

end Spec

/-! ### The primes over `p` -/

section Primes

variable {α : Type*} {O : COps α} {K : Type*} [Field K] [Differential K] [CharZero K] (M : CField α K O)

local notation "tp" => GPoly.toPoly M

variable {B : Type*} [CommRing B] [Algebra K[X] B] {n : ℕ} (bw : Module.Basis (Fin n) K[X] B) {p : GPoly α}

/-- The element `Σ cᵢ wᵢ` of a row. -/
noncomputable def eltW (r : Row α) : B := ∑ i : Fin n, tp (ent i r) • bw i

/-- The lift of `v` has the coordinates `v` in `B / p B`. -/
lemma repr_qp_liftV (hp : (tp p).Monic) (v : List α) (N : Fin (n * (tp p).natDegree)) :
    (qpBasis bw hp).repr (qp B (tp p) (eltW M bw (liftV O n (tp p).natDegree v))) N = M.sem (v.getD N O.zero) := by
  rw [qpBasis_repr]
  have hrepr : bw.repr (eltW M bw (liftV O n (tp p).natDegree v)) N.divNat = tp (ent N.divNat (liftV O n (tp p).natDegree v)) := by
    rw [eltW, map_sum]; simp [Finsupp.single_apply]
  rw [hrepr]
  set q := tp (ent N.divNat (liftV O n (tp p).natDegree v)) with hq
  have hcoeff : ∀ s, q.coeff s = if s < (tp p).natDegree then M.sem (v.getD (s + (tp p).natDegree * N.divNat) O.zero) else 0 :=
    fun s ↦ by
      rw [hq, coeff_toPoly_sem, ent, liftV, getD_range_map' _ _ N.divNat.2]
      split_ifs with h
      · rw [getD_range_map' _ _ h]
      · rw [List.getD_eq_default _ _ (by simpa using h)]; exact M.sem_zero
  have hlt : q.degree < (tp p).degree := by
    rw [degree_eq_natDegree hp.ne_zero, degree_lt_iff_coeff_zero]
    intro s hs
    rw [hcoeff, if_neg (by exact_mod_cast not_lt.2 hs)]
  rw [(modByMonic_eq_self_iff hp).2 hlt, hcoeff, if_pos N.modNat.2]
  congr 2
  have := Nat.mod_add_div N (tp p).natDegree
  simp only [Fin.coe_modNat, Fin.coe_divNat]
  omega

variable {fac : GPoly α → List (GPoly α)}

/-- **The maximal ideals of `B` over `p`, from `resFields`.** -/
theorem primesP_of_resFields (hfac : FacCl M fac) (hp : (tp p).Monic) (c : List (List (List α))) (one : List α)
    (hc : R2.IsTable M (n * (tp p).natDegree) (qpBasis bw hp) c)
    (h1 : ∀ N : Fin (n * (tp p).natDegree), M.sem (one.getD N O.zero) = (qpBasis bw hp).repr 1 N) :
    ∃ φ : ∀ j : Fin (resFields O fac (n * (tp p).natDegree) c one).length,
        B →+* AdjoinRoot (tp ((resFields O fac (n * (tp p).natDegree) c one).get j).1),
      (∀ j, (tp ((resFields O fac (n * (tp p).natDegree) c one).get j).1).Monic ∧
        Irreducible (tp ((resFields O fac (n * (tp p).natDegree) c one).get j).1)) ∧
      (∀ j, Function.Surjective (φ j)) ∧ (∀ j, φ j (algebraMap K[X] B (tp p)) = 0) ∧
      (∀ j (d : K), φ j (algebraMap K[X] B (C d)) = algebraMap K _ d) ∧
      (∀ j x, φ j x = ∑ N, (qpBasis bw hp).repr (qp B (tp p) x) N •
        AdjoinRoot.mk _ (tp (((resFields O fac (n * (tp p).natDegree) c one).get j).2.1.getD N []))) ∧
      Function.Injective (fun j ↦ RingHom.ker (φ j)) ∧
      ∀ I : Ideal B, I.IsMaximal → algebraMap K[X] B (tp p) ∈ I → ∃ j, RingHom.ker (φ j) = I := by
  classical
  set R := resFields O fac (n * (tp p).natDegree) c one with hR
  obtain ⟨ρ, hρ, hall⟩ := resFields_spec M hfac (qpBasis bw hp) c hc one h1
  let φ : ∀ j, B →+* AdjoinRoot (tp (R.get j).1) := fun j ↦ (ρ j).toRingHom.comp (qp B (tp p))
  have hφs : ∀ j, Function.Surjective (φ j) := fun j ↦ (hρ j).2.2.1.comp qp_surj
  refine ⟨φ, fun j ↦ ⟨(hρ j).1, (hρ j).2.1⟩, hφs, fun j ↦ ?_, fun j d ↦ ?_, fun j x ↦ ?_, ?_, ?_⟩
  · change ρ j (qp B (tp p) _) = 0
    rw [qp_algebraMap, qp_p, map_zero]
  · change ρ j (qp B (tp p) _) = _
    rw [qp_algebraMap, ← algebraMap_K_qp, AlgHom.commutes]
  · change ρ j (qp B (tp p) x) = _
    conv_lhs => rw [← (qpBasis bw hp).sum_repr (qp B (tp p) x)]
    rw [map_sum]
    exact Finset.sum_congr rfl fun N _ ↦ by rw [map_smul, (hρ j).2.2.2.1 N]
  · intro j j' hjj
    haveI : Fact (Irreducible (tp (R.get j).1)) := ⟨(hρ j).2.1⟩
    by_contra hne
    obtain ⟨u, hu⟩ := qp_surj (p := tp p) (R2.eltB M _ (qpBasis bw hp) (R.get j).2.2)
    have h1 : φ j u = 1 := by
      change ρ j (qp B (tp p) u) = 1
      rw [hu, (hρ j).2.2.2.2 j, if_pos rfl]
    have h2 : φ j' u = 0 := by
      change ρ j' (qp B (tp p) u) = 0
      rw [hu, (hρ j).2.2.2.2 j', if_neg (Ne.symm hne)]
    have h3 : u ∈ RingHom.ker (φ j) := by
      change u ∈ (fun j ↦ RingHom.ker (φ j)) j
      rw [hjj]; exact h2
    rw [RingHom.mem_ker, h1] at h3
    exact one_ne_zero h3
  · intro I hI hpI
    have hker : RingHom.ker (qp B (tp p)) ≤ I := fun x hx ↦ by
      rw [RingHom.mem_ker, qp_eq_zero_iff] at hx
      exact (Ideal.span_le.2 (Set.singleton_subset_iff.2 hpI)) hx
    have hcm : (I.map (qp B (tp p))).comap (qp B (tp p)) = I := by
      rw [Ideal.comap_map_of_surjective _ qp_surj]
      refine le_antisymm (sup_le le_rfl fun x hx ↦ hker ?_) le_sup_left
      rw [Ideal.mem_comap, Ideal.mem_bot] at hx
      exact hx
    have hmax : (I.map (qp B (tp p))).IsMaximal :=
      (Ideal.map_eq_top_or_isMaximal_of_surjective _ qp_surj hI).resolve_left fun h ↦
        hI.ne_top (by rw [← hcm, h, Ideal.comap_top])
    obtain ⟨j, hj⟩ := hall _ hmax
    refine ⟨j, ?_⟩
    change RingHom.ker ((ρ j).toRingHom.comp (qp B (tp p))) = I
    rw [← RingHom.comap_ker, show RingHom.ker (ρ j).toRingHom = RingHom.ker (ρ j) from rfl, hj, hcm]

/-- `Σ c_N mk(z_N) = 0` in `K[Y]/(m)` exactly when `c` satisfies `kerRows`. -/
lemma sum_mk_eq_zero_iff {m : GPoly α} (hm : (tp m).Monic) (z : List (GPoly α)) (Nn : ℕ) (cN : Fin Nn → K) :
    ∑ N, cN N • AdjoinRoot.mk (tp m) (tp (z.getD N [])) = 0 ↔
      ∀ ρ ∈ kerRows O m z Nn, rapp M Nn ρ (fun N ↦ if h : N < Nn then cN ⟨N, h⟩ else 0) = 0 := by
  classical
  set q : K[X] := ∑ N, C (cN N) * (tp (z.getD N []) %ₘ tp m) with hq
  have hmk : ∑ N, cN N • AdjoinRoot.mk (tp m) (tp (z.getD N [])) = AdjoinRoot.mk (tp m) q := by
    rw [hq, map_sum]
    refine Finset.sum_congr rfl fun N _ ↦ ?_
    rw [map_mul, AdjoinRoot.mk_C, Algebra.smul_def, AdjoinRoot.algebraMap_eq]
    congr 1
    exact (AdjoinRoot.mk_eq_mk.2 ⟨-(tp (z.getD N []) /ₘ tp m), by
      have := modByMonic_add_div (tp (z.getD N [])) (tp m); linear_combination this⟩).symm
  have hcoeff : ∀ u, q.coeff u = ∑ N, cN N * (tp (z.getD N []) %ₘ tp m).coeff u := fun u ↦ by
    simp [hq, finsetSum_coeff, coeff_C_mul]
  have hdeg : q.degree < (tp m).degree := by
    rw [degree_eq_natDegree hm.ne_zero, degree_lt_iff_coeff_zero]
    intro u hu
    rw [hcoeff]
    refine Finset.sum_eq_zero fun N _ ↦ ?_
    rw [coeff_eq_zero_of_degree_lt, mul_zero]
    exact (degree_modByMonic_lt _ hm).trans_le (by rw [degree_eq_natDegree hm.ne_zero]; exact_mod_cast hu)
  have hdm : degOf O m = (tp m).natDegree := (natDegree_eq_degOf M m hm.ne_zero).symm
  rw [hmk, AdjoinRoot.mk_eq_zero]
  constructor
  · intro hdvd ρ hρ
    have hq0 : q = 0 := by
      by_contra hne
      exact absurd (degree_le_of_dvd hdvd hne) (not_le.2 hdeg)
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hρ
    rw [rapp, ← Fin.sum_univ_eq_sum_range]
    have := congrArg (·.coeff u) hq0
    simp only [hcoeff, coeff_zero] at this
    rw [← this]
    refine Finset.sum_congr rfl fun N _ ↦ ?_
    rw [getD_range_map' _ _ N.2, sem_modC M hm, dif_pos N.2, mul_comm]
  · intro hrows
    suffices q = 0 by rw [this]; exact dvd_zero _
    refine Polynomial.ext fun u ↦ ?_
    rw [coeff_zero]
    by_cases hu : u < (tp m).natDegree
    · have := hrows _ (List.mem_map.2 ⟨u, List.mem_range.2 (by rw [hdm]; exact hu), rfl⟩)
      rw [rapp, ← Fin.sum_univ_eq_sum_range] at this
      rw [hcoeff, ← this]
      refine Finset.sum_congr rfl fun N _ ↦ ?_
      rw [getD_range_map' _ _ N.2, sem_modC M hm, dif_pos N.2, mul_comm]
    · exact coeff_eq_zero_of_degree_lt (lt_of_lt_of_le hdeg (by
        rw [degree_eq_natDegree hm.ne_zero]; exact_mod_cast not_lt.1 hu))

/-- **The kernel of `φ : B → K[Y]/(m)`** is spanned over `K[X]` by the `p wᵢ` and the lifts of the vectors of
`linNull` for `kerRows`, when `φ x = Σ x̄_N mk(z_N)`. -/
theorem mem_ker_iff_span (hp : (tp p).Monic) {m : GPoly α} (hm : (tp m).Monic) (z : List (GPoly α))
    (φ : B →+* AdjoinRoot (tp m))
    (hφ : ∀ x, φ x = ∑ N, (qpBasis bw hp).repr (qp B (tp p) x) N • AdjoinRoot.mk (tp m) (tp (z.getD N []))) (x : B) :
    φ x = 0 ↔ x ∈ Submodule.span K[X] (Set.range (fun i : Fin n ↦ tp p • bw i) ∪
      (fun v ↦ eltW M bw (liftV O n (tp p).natDegree v)) ''
        {v | v ∈ linNull O (n * (tp p).natDegree) (kerRows O m z (n * (tp p).natDegree))}) := by
  classical
  set vs := linNull O (n * (tp p).natDegree) (kerRows O m z (n * (tp p).natDegree)) with hvs
  obtain ⟨hvs1, hvs2⟩ := linNull_spec M (n * (tp p).natDegree) (kerRows O m z (n * (tp p).natDegree))
  set V := Submodule.span K[X] (Set.range (fun i : Fin n ↦ tp p • bw i) ∪
    (fun v ↦ eltW M bw (liftV O n (tp p).natDegree v)) '' {v | v ∈ vs})
  have hext : ∀ cN : Fin (n * (tp p).natDegree) → K, (fun N ↦ if h : N < n * (tp p).natDegree then cN ⟨N, h⟩ else 0) = fun N ↦
      if h : N < n * (tp p).natDegree then cN ⟨N, h⟩ else 0 := fun _ ↦ rfl
  have hrapp : ∀ (ρ : List α) (f g : ℕ → K), (∀ N < n * (tp p).natDegree, f N = g N) → rapp M (n * (tp p).natDegree) ρ f = rapp M (n * (tp p).natDegree) ρ g :=
    fun ρ f g h ↦ Finset.sum_congr rfl fun N hN ↦ by rw [h N (Finset.mem_range.1 hN)]
  -- the lifted vectors are in the kernel
  have hlift : ∀ v ∈ vs, φ (eltW M bw (liftV O n (tp p).natDegree v)) = 0 := fun v hv ↦ by
    rw [hφ]
    simp only [repr_qp_liftV M bw hp]
    refine (sum_mk_eq_zero_iff M hm z (n * (tp p).natDegree) fun N ↦ M.sem (v.getD N O.zero)).2 fun ρ hρ ↦ ?_
    rw [← hvs1 v hv ρ hρ]
    exact hrapp ρ _ _ fun N hN ↦ by simp only [dif_pos hN]; rfl
  have hpb : ∀ i, φ (tp p • bw i) = 0 := fun i ↦ by
    rw [hφ, qp_smul, Algebra.smul_def, qp_p, zero_mul, map_zero]; simp
  constructor
  · intro hx
    set cN := (qpBasis bw hp).repr (qp B (tp p) x) with hcN
    have hrows := (sum_mk_eq_zero_iff M hm z (n * (tp p).natDegree) cN).1 (by rw [← hφ]; exact hx)
    obtain ⟨π, hπ⟩ := hvs2 _ hrows
    set y : B := ∑ l ∈ Finset.range vs.length, C (π l) • eltW M bw (liftV O n (tp p).natDegree (vs.getD l [])) with hy
    have hyV : y ∈ V := Submodule.sum_mem _ fun l hl ↦ Submodule.smul_mem _ _ (Submodule.subset_span (Or.inr
      ⟨_, by rw [Set.mem_setOf_eq, List.getD_eq_getElem _ _ (Finset.mem_range.1 hl)]; exact List.getElem_mem _, rfl⟩))
    have hqy : qp B (tp p) (x - y) = 0 := by
      refine (qpBasis bw hp).repr.injective (Finsupp.ext fun N ↦ ?_)
      rw [map_sub, map_sub, Finsupp.sub_apply, map_zero, Finsupp.coe_zero, Pi.zero_apply, hy, map_sum, map_sum,
        Finsupp.coe_finsetSum, Finset.sum_apply]
      simp only [qp_smul, ← smul_K_qp, map_smul, Finsupp.smul_apply, repr_qp_liftV M bw hp, smul_eq_mul]
      have := hπ N N.2
      rw [dif_pos N.2] at this
      simp only [Fin.eta] at this
      rw [this, bval, sub_eq_zero]
      exact Finset.sum_congr rfl fun l _ ↦ rfl
    obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.1 (qp_eq_zero_iff.1 hqy)
    have hx' : x = y + ∑ i, bw.repr b i • (tp p • bw i) := by
      have : x - y = ∑ i, bw.repr b i • (tp p • bw i) := by
        rw [← hb, mul_comm, ← Algebra.smul_def]
        conv_lhs => rw [← bw.sum_repr b]
        rw [Finset.smul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [smul_comm]
      rw [← this]; ring
    rw [hx']
    exact V.add_mem hyV (Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span (Or.inl ⟨i, rfl⟩)))
  · intro hx
    have hle : V ≤ (RingHom.ker φ).restrictScalars K[X] := by
      refine Submodule.span_le.2 ?_
      rintro _ (⟨i, rfl⟩ | ⟨v, hv, rfl⟩)
      · exact hpb i
      · exact hlift v hv
    exact hle hx

end Primes

end VerifiedRisch.R2
