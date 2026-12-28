import VerifiedRisch.FinExt
import VerifiedRisch.R2PrimEltSpec
import VerifiedRisch.R2CurveSem

/-!
# The table of `K[y]/(F)[z]/(G)` over `K`

For a monic `G` over `L = K[y]/(F)`, `E = L[z]/(G)` has the `K`-basis `yⁱ zʲ`, and `stepTab` is its multiplication table.
Elements of `E` are coded by `GPoly (GPoly α)`; the value of a code is `semE`, which makes sense for any monic `G`
(`E` need not be a field).
-/

open Polynomial Differential

namespace VerifiedRisch

/-- The degree of a (trimmed) polynomial. -/
def degOf {α : Type*} (O : COps α) (p : GPoly α) : ℕ := (GPoly.trim O p).length - 1

section Tower

variable {α : Type*} {O : COps α} {K : Type*} [Field K] [Differential K] [CharZero K] (M : CField α K O)
  (Fc : GPoly α) [Fact (Irreducible (GPoly.toPoly M Fc))] [Fact (GPoly.toPoly M Fc).Monic]
  (Gc : GPoly (GPoly α)) [Fact (GPoly.toPoly (algM M Fc) Gc).Monic]

local notation "tp" => GPoly.toPoly

/-- The value in `K[y]/(F)[z]/(G)` of a code. -/
noncomputable def semE (u : GPoly (GPoly α)) : AdjoinRoot (tp (algM M Fc) Gc) :=
  AdjoinRoot.mk _ (tp (algM M Fc) u)

lemma semE_algRed (u : GPoly (GPoly α)) :
    semE M Fc Gc (GPoly.algRed (O.algExt Fc) Gc u) = semE M Fc Gc u := by
  unfold semE
  rw [GPoly.algRed]
  conv_rhs => rw [GPoly.divMod_spec (algM M Fc) u Gc]
  rw [map_add, map_mul, AdjoinRoot.mk_self, mul_zero, zero_add]

lemma semE_mul (a b : GPoly (GPoly α)) :
    semE M Fc Gc (((O.algExt Fc).algExt Gc).mul a b) = semE M Fc Gc a * semE M Fc Gc b := by
  show semE M Fc Gc (GPoly.algRed (O.algExt Fc) Gc (GPoly.mul (O.algExt Fc) a b)) = _
  rw [semE_algRed]
  unfold semE
  rw [GPoly.toPoly_mul, map_mul]

lemma semE_one : semE M Fc Gc (((O.algExt Fc).algExt Gc).one) = 1 := by
  show AdjoinRoot.mk _ (tp (algM M Fc) [(O.algExt Fc).one]) = 1
  rw [GPoly.toPoly_cons, GPoly.toPoly_nil, mul_zero, add_zero, (algM M Fc).sem_one, map_one, map_one]

/-- `Gc` has positive degree or the ring is trivial: a remainder has degree below that of `G`, or is zero. -/
lemma algRed_zero_or_lt (u : GPoly (GPoly α)) :
    tp (algM M Fc) (GPoly.algRed (O.algExt Fc) Gc u) = 0 ∨
      (tp (algM M Fc) (GPoly.algRed (O.algExt Fc) Gc u)).natDegree < (tp (algM M Fc) Gc).natDegree := by
  have hF0 : tp (algM M Fc) Gc ≠ 0 := (Fact.out : (tp (algM M Fc) Gc).Monic).ne_zero
  have hlt := GPoly.divMod_degree_lt (algM M Fc) u Gc hF0
  by_cases h0 : tp (algM M Fc) (GPoly.algRed (O.algExt Fc) Gc u) = 0
  · exact Or.inl h0
  · right
    rw [GPoly.algRed, degree_eq_natDegree h0, degree_eq_natDegree hF0] at *
    exact_mod_cast hlt

/-- `K`-basis `yⁱ zʲ` of `K[y]/(F)[z]/(G)`, indexed by `i + m j`. -/
noncomputable def towerBasis (m d : ℕ) (hm : (tp M Fc).natDegree = m)
    (hd : (tp (algM M Fc) Gc).natDegree = d) :
    Module.Basis (Fin (d * m)) K (AdjoinRoot (tp (algM M Fc) Gc)) :=
  haveI h1 := (AdjoinRoot.powerBasis (Fact.out : (tp M Fc).Monic).ne_zero).basis
  haveI h2 := (AdjoinRoot.powerBasis (Fact.out : (tp (algM M Fc) Gc).Monic).ne_zero).basis
  ((h1.smulTower h2).reindex ((Equiv.prodComm _ _).trans finProdFinEquiv)).reindex
    (finCongr (by simp [hm, hd]))

lemma towerBasis_apply (m d : ℕ) (hm : (tp M Fc).natDegree = m)
    (hd : (tp (algM M Fc) Gc).natDegree = d) (k : Fin (d * m)) :
    towerBasis M Fc Gc m d hm hd k =
      algebraMap (AL M Fc) (AdjoinRoot (tp (algM M Fc) Gc)) (AdjoinRoot.root (tp M Fc) ^ ((k : ℕ) % m)) *
        AdjoinRoot.root (tp (algM M Fc) Gc) ^ ((k : ℕ) / m) := by
  subst hm hd
  simp [towerBasis, Module.Basis.smulTower_apply]
  rw [Algebra.smul_def, map_pow]
  rfl

omit [CharZero K] in
lemma toPoly_map_range {β : Type*} {Q : COps β} {F : Type*} [Field F] [Differential F] (N : CField β F Q)
    (f : ℕ → β) (n : ℕ) :
    tp N ((List.range n).map f) = ∑ i ∈ Finset.range n, C (N.sem (f i)) * X ^ i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, GPoly.toPoly_append, ih, Finset.sum_range_succ]
    simp

/-- The vector `v` as a polynomial in `z` with coefficients polynomials in `y`. -/
def vecDec (m d : ℕ) (v : List α) : GPoly (GPoly α) :=
  (List.range d).map fun j ↦ (List.range m).map fun i ↦ v.getD (i + m * j) O.zero

lemma sem_vecDec (m d : ℕ) (hm : (tp M Fc).natDegree = m) (hd : (tp (algM M Fc) Gc).natDegree = d)
    (v : List α) :
    semE M Fc Gc (vecDec (O := O) m d v) =
      ∑ k : Fin (d * m), M.sem (v.getD k O.zero) • towerBasis M Fc Gc m d hm hd k := by
  classical
  have hF : ∀ j : ℕ, (algM M Fc).sem ((List.range m).map fun i ↦ v.getD (i + m * j) O.zero) =
      ∑ i ∈ Finset.range m, algebraMap K (AL M Fc) (M.sem (v.getD (i + m * j) O.zero)) *
        AdjoinRoot.root (tp M Fc) ^ i := fun j ↦ by
    rw [algM_sem, toPoly_map_range, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_mul, map_pow, AdjoinRoot.mk_C, AdjoinRoot.mk_X]
    rfl
  unfold semE
  rw [vecDec, toPoly_map_range, map_sum]
  simp only [map_mul, map_pow, AdjoinRoot.mk_C, AdjoinRoot.mk_X, hF, map_sum]
  conv_rhs => rw [← Equiv.sum_comp ((Equiv.prodComm (Fin m) (Fin d)).trans finProdFinEquiv),
    Fintype.sum_prod_type_right]
  rw [← Fin.sum_univ_eq_sum_range (fun j ↦ (∑ x_1 ∈ Finset.range m, _) * _) d]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Fin.sum_univ_eq_sum_range (fun i ↦ _) m, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hk : (((Equiv.prodComm (Fin m) (Fin d)).trans finProdFinEquiv) (i, j) : ℕ) = i + m * j := by
    simp [finProdFinEquiv]
  rw [towerBasis_apply, hk, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt i.2,
    Nat.add_mul_div_left _ _ (by omega : 0 < m), Nat.div_eq_of_lt i.2, zero_add,
    Algebra.smul_def, map_pow]
  rw [mul_assoc]
  rfl

omit [CharZero K] in
/-- A list of codes is its polynomial's first `n` coefficients. -/
lemma toPoly_truncate {β : Type*} {Q : COps β} {F : Type*} [Field F] [Differential F] (N : CField β F Q)
    (p : GPoly β) (n : ℕ) (h : tp N p = 0 ∨ (tp N p).natDegree < n) :
    tp N ((List.range n).map fun i ↦ p.getD i Q.zero) = tp N p := by
  have hc : ∀ i, (tp N p).coeff i = N.sem (p.getD i Q.zero) := fun i ↦ by
    rw [GPoly.coeff_toPoly, getD_map_sem]
  rw [toPoly_map_range]
  rcases h with h0 | h
  · rw [h0]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [← hc, h0]
    simp
  · conv_rhs => rw [Polynomial.as_sum_range' (tp N p) n h]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Polynomial.C_mul_X_pow_eq_monomial, hc]

/-- The coordinates of an element of `K[y]/(F)[z]/(G)` in the basis `yⁱ zʲ`. -/
def vecCoord (O : COps α) (Fc : GPoly α) (Gc : GPoly (GPoly α)) (m d : ℕ) (u : GPoly (GPoly α)) : List α :=
  (List.range (d * m)).map fun k ↦
    (GPoly.algRed O Fc ((GPoly.algRed (O.algExt Fc) Gc u).getD (k / m) [])).getD (k % m) O.zero

lemma sem_vecDec_vecCoord (m d : ℕ) (hm : (tp M Fc).natDegree = m)
    (hd : (tp (algM M Fc) Gc).natDegree = d) (u : GPoly (GPoly α)) :
    semE M Fc Gc (vecDec (O := O) m d (vecCoord O Fc Gc m d u)) =
      semE M Fc Gc u := by
  set r := GPoly.algRed (O.algExt Fc) Gc u with hr
  have hrd : tp (algM M Fc) r = 0 ∨ (tp (algM M Fc) r).natDegree < d := hd ▸ algRed_zero_or_lt M Fc Gc u
  have hrr : ∀ j, (tp M (GPoly.algRed O Fc (r.getD j []))).natDegree < m := fun j ↦
    hm ▸ natDegree_algRed_lt M Fc _
  have hj : ∀ j < d, (algM M Fc).sem ((List.range m).map fun i ↦
      (vecCoord O Fc Gc m d u).getD (i + m * j) O.zero) = (algM M Fc).sem (r.getD j []) := by
    intro j hjd
    have hm0 : 0 < m := hm ▸ algDeg_pos M Fc
    have h1 : ((List.range m).map fun i ↦ (vecCoord O Fc Gc m d u).getD (i + m * j) O.zero) =
        (List.range m).map fun i ↦ (GPoly.algRed O Fc (r.getD j [])).getD i O.zero := by
      refine List.map_congr_left fun i hi ↦ ?_
      have hi' := List.mem_range.1 hi
      have hlt : i + m * j < d * m := by nlinarith
      rw [vecCoord, VerifiedRisch.R2.getD_map_range _ _ _ hlt, Nat.add_mul_div_left _ _ hm0,
        Nat.div_eq_of_lt hi', zero_add, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hi']
    rw [h1, algM_sem, toPoly_truncate M _ m (Or.inr (hrr j)), ← algM_sem, algM_sem_algRed]
  have h2 : tp (algM M Fc) (vecDec (O := O) m d (vecCoord O Fc Gc m d u)) = tp (algM M Fc) r := by
    rw [vecDec, toPoly_map_range, ← toPoly_truncate (algM M Fc) r d hrd, toPoly_map_range]
    refine Finset.sum_congr rfl fun j hjd ↦ ?_
    rw [hj j (Finset.mem_range.1 hjd)]
    rfl
  show AdjoinRoot.mk _ (tp (algM M Fc) (vecDec (O := O) m d (vecCoord O Fc Gc m d u))) = _
  rw [h2]
  exact semE_algRed M Fc Gc u

/-- The multiplication table of `K[y]/(F)[z]/(G)` over `K` in the basis `yⁱ zʲ`. -/
def towerTable (O : COps α) (Fc : GPoly α) (Gc : GPoly (GPoly α)) (m d : ℕ) : List (List (List α)) :=
  (List.range (d * m)).map fun i ↦ (List.range (d * m)).map fun j ↦
    vecCoord O Fc Gc m d (((O.algExt Fc).algExt Gc).mul (vecDec (O := O) m d (R2.unitK O (d * m) i))
      (vecDec (O := O) m d (R2.unitK O (d * m) j)))

variable (m d : ℕ) (hm : (tp M Fc).natDegree = m) (hd : (tp (algM M Fc) Gc).natDegree = d)

lemma eltB_eq_sem (v : List α) :
    R2.eltB M (d * m) (towerBasis M Fc Gc m d hm hd) v = semE M Fc Gc (vecDec (O := O) m d v) :=
  (sem_vecDec M Fc Gc m d hm hd v).symm

lemma eltB_vecCoord (u : GPoly (GPoly α)) :
    R2.eltB M (d * m) (towerBasis M Fc Gc m d hm hd) (vecCoord O Fc Gc m d u) = semE M Fc Gc u := by
  rw [eltB_eq_sem]
  exact sem_vecDec_vecCoord M Fc Gc m d hm hd u

lemma eltB_unitK (i : ℕ) (hi : i < d * m) :
    R2.eltB M (d * m) (towerBasis M Fc Gc m d hm hd) (R2.unitK O (d * m) i) = towerBasis M Fc Gc m d hm hd ⟨i, hi⟩ := by
  unfold R2.eltB
  have h : ∀ j : Fin (d * m), M.sem ((R2.unitK O (d * m) i).getD j O.zero) =
      if (j : ℕ) = i then 1 else 0 := fun j ↦ R2.sem_unitK M (d * m) i j j.2
  rw [Finset.sum_eq_single (⟨i, hi⟩ : Fin (d * m))]
  · rw [h, if_pos rfl, one_smul]
  · intro j _ hj
    rw [h, if_neg (fun e ↦ hj (Fin.ext e)), zero_smul]
  · simp

lemma repr_vecCoord (u : GPoly (GPoly α)) (l : Fin (d * m)) :
    (towerBasis M Fc Gc m d hm hd).repr (semE M Fc Gc u) l =
      M.sem ((vecCoord O Fc Gc m d u).getD l O.zero) := by
  rw [← eltB_vecCoord M Fc Gc m d hm hd u]
  unfold R2.eltB
  rw [Module.Basis.repr_sum_self]

lemma towerTable_isTable :
    R2.IsTable M (d * m) (towerBasis M Fc Gc m d hm hd) (towerTable O Fc Gc m d) := by
  intro i j l
  set b := towerBasis M Fc Gc m d hm hd with hb
  set w := ((O.algExt Fc).algExt Gc).mul (vecDec (O := O) m d (R2.unitK O (d * m) i))
    (vecDec (O := O) m d (R2.unitK O (d * m) j)) with hw
  have h1 : ((towerTable O Fc Gc m d).getD i []).getD j [] = vecCoord O Fc Gc m d w := by
    rw [towerTable, VerifiedRisch.R2.getD_map_range _ _ _ i.2, VerifiedRisch.R2.getD_map_range _ _ _ j.2]
  have h2 : b i * b j = semE M Fc Gc w := by
    rw [hw, semE_mul M Fc Gc, ← eltB_eq_sem M Fc Gc m d hm hd, ← eltB_eq_sem M Fc Gc m d hm hd,
      eltB_unitK M Fc Gc m d hm hd i i.2, eltB_unitK M Fc Gc m d hm hd j j.2]
  rw [h1, h2, repr_vecCoord]

end Tower

section Tab

variable {α : Type*} {O : COps α} {K : Type*} [Field K] [Differential K] [CharZero K] (M : CField α K O)

local notation "tp" => GPoly.toPoly

omit [CharZero K] in
lemma natDegree_eq_degOf (p : GPoly α) (hp : tp M p ≠ 0) : (tp M p).natDegree = degOf O p := by
  have : GPoly.trim O p ≠ [] := fun h ↦ hp (by rw [← GPoly.toPoly_trim, h]; rfl)
  exact (GPoly.natDegree_toPoly_of_trim_ne_nil M this).1

/-- The multiplication table of `K[y]/(F)[z]/(G)` over `K`, in the basis `yⁱ zʲ`, `yⁱ zʲ` at the index `i + n j`. -/
def stepTab (O : COps α) (Fc : GPoly α) (Gc : GPoly (GPoly α)) : List (List (List α)) :=
  towerTable O Fc Gc (degOf O Fc) (degOf (O.algExt Fc) Gc)

theorem stepTab_spec (M : CField α K O) (Fc : GPoly α) [Fact (Irreducible (GPoly.toPoly M Fc))]
    [Fact (GPoly.toPoly M Fc).Monic] (Gc : GPoly (GPoly α)) (hm : (GPoly.toPoly (algM M Fc) Gc).Monic) :
    ∃ b : Module.Basis (Fin ((GPoly.toPoly (algM M Fc) Gc).natDegree * (GPoly.toPoly M Fc).natDegree)) K
        (AdjoinRoot (GPoly.toPoly (algM M Fc) Gc)),
      (∀ (j : Fin (GPoly.toPoly (algM M Fc) Gc).natDegree) (i : Fin (GPoly.toPoly M Fc).natDegree),
        b (finProdFinEquiv (j, i)) =
          AdjoinRoot.of _ (AdjoinRoot.root (GPoly.toPoly M Fc) ^ (i : ℕ)) * AdjoinRoot.root _ ^ (j : ℕ)) ∧
      R2.IsTable M _ b (stepTab O Fc Gc) := by
  haveI : Fact (GPoly.toPoly (algM M Fc) Gc).Monic := ⟨hm⟩
  have hm' : (tp M Fc).natDegree = degOf O Fc :=
    natDegree_eq_degOf M Fc (Fact.out : (tp M Fc).Monic).ne_zero
  have hd' : (tp (algM M Fc) Gc).natDegree = degOf (O.algExt Fc) Gc :=
    natDegree_eq_degOf (algM M Fc) Gc hm.ne_zero
  have hs : stepTab O Fc Gc = towerTable O Fc Gc (tp M Fc).natDegree (tp (algM M Fc) Gc).natDegree := by
    unfold stepTab
    rw [hm', hd']
  refine ⟨towerBasis M Fc Gc _ _ rfl rfl, fun j i ↦ ?_, hs ▸ towerTable_isTable M Fc Gc _ _ rfl rfl⟩
  have hm0 : 0 < (tp M Fc).natDegree := (Fact.out : Irreducible (tp M Fc)).natDegree_pos
  rw [towerBasis_apply]
  have hk : ((finProdFinEquiv (j, i) : Fin _) : ℕ) = i + (tp M Fc).natDegree * j := by
    simp [finProdFinEquiv]
  rw [hk, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt i.2, Nat.add_mul_div_left _ _ hm0,
    Nat.div_eq_of_lt i.2, zero_add]
  rfl

end Tab

end VerifiedRisch
