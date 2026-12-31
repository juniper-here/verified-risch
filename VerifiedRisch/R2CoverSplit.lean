import VerifiedRisch.R2CoverG0Lift
import VerifiedRisch.R2CoverResCl
import VerifiedRisch.RootKind
import VerifiedRisch.CurveNoConst

/-!
# The constants `γ`: a splitting field of the residue constants

The residue fields `K[Y]/(m)` of the places of `L` over `e` and infinity (`resW` over `K`) have constants; `X.sol` lists a
basis of them over the constants of `K`. `cstPoly` is the product of their minimal polynomials over `K` (`minPolyC`).
`splitH` adjoins roots of `cstPoly` until it splits: while it has an irreducible factor `g` of degree `≥ 2` over
`K' = K[y]/(H)` (`bigFac`), `H` becomes the minimal polynomial of a primitive element of `K'[z]/(g)` (`towerPrim`).

* `splitChk` (no factor of degree `≥ 2`) makes every root of `cstPoly` in a field over `K'` lie in `K'` (`mem_range_of_split`).
* **Termination** (`splitH_spec`): each round adds a root of `cstPoly` in `K'` (`rootsCard`), and there are at most
  `deg cstPoly` of them, so `deg cstPoly + 1` rounds suffice. Each `H` is monic, irreducible, with constant coefficients:
  the primitive element of `towerPrim` (`z + c y`, or `Σ sⁱ bᵢ`) is a combination of the constants `yᵃ zᵇ` with integer
  coefficients (`towerPrim_const`).
-/

open Polynomial Differential

set_option linter.unusedSectionVars false

namespace VerifiedRisch.R2

open GPoly Ech

section Code

variable {α : Type} (O : COps α) (X : ExtOps α) (n : ℕ) (fs : Row α) (e : GPoly α)

/-- The integral basis over `K`. -/
def oW0 : Ord α := (intBasisT O n fs).getD ([], [])

/-- The minimal polynomials over `K` of the constants that `X.sol` lists over the residue fields `K[Y]/(m)` of the
places over `e` and infinity. -/
def cstPolys : List (GPoly α) :=
  (resW O n X.fac fs (oW0 O n fs) e).flatMap fun m ↦ (X.sol m [] []).map fun s ↦ minPolyC O X.fac m s.2

/-- **The residue constants**: the product of `cstPolys`. -/
def cstPoly : GPoly α := prodC O (cstPolys O X n fs e)

/-- A factor of degree `≥ 2` over `K' = K[y]/(H)` of one of the `Ps`, if any. -/
def bigFac (H : GPoly α) (Ps : List (GPoly α)) : Option (GPoly (GPoly α)) :=
  Ps.findSome? fun q ↦ ((X.alg O H).fac (liftK q)).find? fun g ↦ decide (2 < (GPoly.trim (O.algExt H) g).length)

/-- Adjoin roots of the `Ps` to `K[y]/(H)`, at most `f` times. -/
def splitH (Ps : List (GPoly α)) : ℕ → GPoly α → GPoly α
  | 0, H => H
  | f + 1, H =>
    match bigFac O X H Ps with
    | none => H
    | some g =>
      match towerPrim O H g with
      | none => H
      | some (_, H') => splitH Ps f H'

/-- The `Ps` split over `K[y]/(H)`: none has a factor of degree `≥ 2`. -/
def splitChk (H : GPoly α) (Ps : List (GPoly α)) : Bool := (bigFac O X H Ps).isNone

end Code

section Spec

variable {α K : Type} [Field K] [Differential K] [CharZero K] {O : COps α} (M : CField α K O)

local notation "tp" => GPoly.toPoly M

/-- A root of a product of the `Ps` is a root of one of them. -/
lemma exists_root_of_prod {E : Type*} [Field E] [Algebra K E] {Ps : List (GPoly α)} {x : E}
    (hx : aeval x (tp (prodC O Ps)) = 0) : ∃ q ∈ Ps, aeval x (tp q) = 0 := by
  rw [toPoly_foldr_mul, map_list_prod, List.prod_eq_zero_iff] at hx
  obtain ⟨a, ha, h0⟩ := List.mem_map.1 hx
  obtain ⟨q, hq, rfl⟩ := List.mem_map.1 ha
  exact ⟨q, hq, h0⟩

/-- Each of the `Ps` divides the product. -/
lemma dvd_prodC {Ps : List (GPoly α)} {q : GPoly α} (hq : q ∈ Ps) : tp q ∣ tp (prodC O Ps) := by
  rw [toPoly_foldr_mul]; exact List.dvd_prod (List.mem_map.2 ⟨q, hq, rfl⟩)

/-! ### Roots of a polynomial that splits -/

/-- **A root of the product of the `Ps` in a field over `K'` lies in `K'`** when `splitChk` passes. -/
theorem mem_range_of_split {X : ExtOps α} (hfac : FacCl M X.fac) (H : GPoly α) [Fact (Irreducible (tp H))]
    [Fact (tp H).Monic] {Ps : List (GPoly α)} (hPs : ∀ q ∈ Ps, tp q ≠ 0) (h : splitChk O X H Ps = true) {E : Type*}
    [Field E] [Algebra (AL M H) E] [Algebra K E] [IsScalarTower K (AL M H) E] {x : E}
    (hx : aeval x (tp (prodC O Ps)) = 0) : x ∈ Set.range (algebraMap (AL M H) E) := by
  obtain ⟨P, hPm, hx⟩ := exists_root_of_prod M hx
  have hP := hPs P hPm
  have hF := facAlg_spec M hfac H
  have hint : IsIntegral (AL M H) x :=
    (IsAlgebraic.isIntegral ⟨tp P, hP, hx⟩ : IsIntegral K x).tower_top
  have hdvd : minpoly (AL M H) x ∣ GPoly.toPoly (algM M H) (liftK P) := by
    rw [toPoly_liftK]
    exact minpoly.dvd _ _ (by rw [aeval_map_algebraMap, hx])
  have hP' : GPoly.toPoly (algM M H) (liftK P) ≠ 0 := by
    rw [toPoly_liftK]; exact (Polynomial.map_ne_zero_iff (algebraMap K (AL M H)).injective).2 hP
  obtain ⟨g, hg, hge⟩ := hF.complete _ hP' _ (minpoly.monic hint) (minpoly.irreducible hint) hdvd
  have hlen : (GPoly.trim (O.algExt H) g).length ≤ 2 := by
    have h' : bigFac O X H Ps = none := Option.isNone_iff_eq_none.1 h
    simp only [bigFac, List.findSome?_eq_none_iff, List.find?_eq_none, decide_eq_true_eq, not_lt] at h'
    exact h' P hPm g hg
  have hd := natDegree_toPoly_le (algM M H) (GPoly.trim (O.algExt H) g)
  rw [GPoly.toPoly_trim, hge] at hd
  have hpos := (minpoly.irreducible hint).natDegree_pos
  obtain ⟨c, hc⟩ := minpoly.mem_range_of_degree_eq_one (AL M H) x
    (by rw [degree_eq_natDegree (minpoly.ne_zero hint)]; norm_cast; omega)
  exact ⟨c, hc⟩

/-! ### The residue constants -/

/-- The factors of `cstPoly`: minimal polynomials of constants of the residue fields. -/
lemma cstPolys_spec {X : ExtOps α} (hfac : FacCl M X.fac) (hsol : PrdeCl M X.sol) {n : ℕ} {fs : Row α} {e : GPoly α}
    (hirr : ∀ m ∈ resW O n X.fac fs (oW0 O n fs) e, (tp m).Monic ∧ Irreducible (tp m)) :
    ∀ q ∈ cstPolys O X n fs e, ∃ m ∈ resW O n X.fac fs (oW0 O n fs) e, ∃ (_ : Fact (Irreducible (tp m)))
      (_ : Fact (tp m).Monic), ∃ s ∈ X.sol m [] [], tp q = minpoly K ((algM M m).sem s.2) ∧ ((algM M m).sem s.2)′ = 0 := by
  intro q hq
  obtain ⟨m, hm, hq⟩ := List.mem_flatMap.1 hq
  obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hq
  have : Fact (Irreducible (tp m)) := ⟨(hirr m hm).2⟩
  have : Fact (tp m).Monic := ⟨(hirr m hm).1⟩
  refine ⟨m, hm, ‹_›, ‹_›, s, hs, minPolyC_spec M m hfac s.2, ?_⟩
  have h := (hsol m [] []).sol hs
  simpa [algM_sem] using h

/-- The factors of `cstPoly` are nonzero. -/
lemma cstPolys_ne {X : ExtOps α} (hfac : FacCl M X.fac) (hsol : PrdeCl M X.sol) {n : ℕ} {fs : Row α} {e : GPoly α}
    (hirr : ∀ m ∈ resW O n X.fac fs (oW0 O n fs) e, (tp m).Monic ∧ Irreducible (tp m)) :
    ∀ q ∈ cstPolys O X n fs e, tp q ≠ 0 := fun q hq h0 ↦ by
  obtain ⟨m, -, _, _, s, -, hqm, -⟩ := cstPolys_spec M hfac hsol hirr q hq
  have := (AdjoinRoot.powerBasis (Fact.out : Irreducible (tp m)).ne_zero).finite
  exact minpoly.ne_zero (IsIntegral.of_finite K ((algM M m).sem s.2)) (hqm.symm.trans h0)

/-- **The residue constants**: `cstPoly ≠ 0`, its roots are constants, and the listed constants of the residue fields are
roots. -/
theorem cstPoly_spec {X : ExtOps α} (hfac : FacCl M X.fac) (hsol : PrdeCl M X.sol) {n : ℕ} {fs : Row α} {e : GPoly α}
    (hirr : ∀ m ∈ resW O n X.fac fs (oW0 O n fs) e, (tp m).Monic ∧ Irreducible (tp m)) :
    tp (cstPoly O X n fs e) ≠ 0 ∧
    (∀ {E : Type} [Field E] [Differential E] [Algebra K E] [DifferentialAlgebra K E] (x : E),
      aeval x (tp (cstPoly O X n fs e)) = 0 → x′ = 0) ∧
    ∀ m ∈ resW O n X.fac fs (oW0 O n fs) e, ∀ [Fact (Irreducible (tp m))] [Fact (tp m).Monic], ∀ s ∈ X.sol m [] [],
      aeval ((algM M m).sem s.2) (tp (cstPoly O X n fs e)) = 0 := by
  have hP : tp (cstPoly O X n fs e) = ((cstPolys O X n fs e).map tp).prod := toPoly_foldr_mul M _
  have hint : ∀ (m : GPoly α) [Fact (Irreducible (tp m))] [Fact (tp m).Monic] (x : AL M m), IsIntegral K x := by
    intro m _ _ x
    have := (AdjoinRoot.powerBasis (Fact.out : Irreducible (tp m)).ne_zero).finite
    exact IsIntegral.of_finite K x
  refine ⟨?_, fun {E} _ _ _ _ x hx ↦ ?_, fun m hm _ _ s hs ↦ ?_⟩
  · rw [hP]
    refine List.prod_ne_zero fun h0 ↦ ?_
    obtain ⟨q, hq, h0⟩ := List.mem_map.1 h0
    obtain ⟨m, -, _, _, s, -, hqm, -⟩ := cstPolys_spec M hfac hsol hirr q hq
    exact minpoly.ne_zero (hint m _) (hqm.symm.trans h0)
  · rw [hP, map_list_prod, List.prod_eq_zero_iff] at hx
    obtain ⟨a, ha, h0⟩ := List.mem_map.1 hx
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 ha
    obtain ⟨m, -, _, _, s, -, hqm, hc⟩ := cstPolys_spec M hfac hsol hirr q hq
    rw [hqm] at h0
    exact deriv_root_zero (minpoly.irreducible (hint m _))
      (minpoly_coeff_deriv (hint m _) hc) h0
  · have hq : minPolyC O X.fac m s.2 ∈ cstPolys O X n fs e :=
      List.mem_flatMap.2 ⟨m, hm, List.mem_map.2 ⟨s, hs, rfl⟩⟩
    rw [hP]
    refine Polynomial.aeval_eq_zero_of_dvd_aeval_eq_zero (List.dvd_prod (List.mem_map.2 ⟨_, hq, rfl⟩)) ?_
    rw [minPolyC_spec M m hfac s.2]
    exact minpoly.aeval K _

/-! ### Termination -/

/-- The number of distinct roots of `P` in `K[y]/(H)`. -/
noncomputable def rootsCard (H P : GPoly α) [Fact (Irreducible (tp H))] [Fact (tp H).Monic] : ℕ :=
  ((tp P).map (algebraMap K (AL M H))).roots.toFinset.card

lemma rootsCard_le (H P : GPoly α) [Fact (Irreducible (tp H))] [Fact (tp H).Monic] :
    rootsCard M H P ≤ (tp P).natDegree :=
  (Multiset.toFinset_card_le _).trans ((card_roots' _).trans (natDegree_map_le))

/-- The roots of `P` in `K[y]/(H)`. -/
lemma mem_roots_iff (H P : GPoly α) [Fact (Irreducible (tp H))] [Fact (tp H).Monic] (hP : tp P ≠ 0) (x : AL M H) :
    x ∈ ((tp P).map (algebraMap K (AL M H))).roots ↔ aeval x (tp P) = 0 := by
  rw [mem_roots_map_of_injective (algebraMap K (AL M H)).injective hP, aeval_def]

/-- The entries of the primitive element of `towerPrim` are integers, so constants. -/
lemma towerPrim_const {H : GPoly α} {g : GPoly (GPoly α)} {v : List α} {H' : GPoly α} (hp : towerPrim O H g = some (v, H')) :
    ∀ x ∈ v, (M.sem x)′ = 0 := by
  have hnat : ∀ n : ℕ, (M.sem (O.natCast n))′ = 0 := fun n ↦ by simp [M.sem_natCast]
  unfold towerPrim R2.primEltC at hp
  dsimp only at hp
  split at hp
  · rename_i p hfind
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 (List.mem_of_find?_eq_some hfind)
    obtain rfl : u = v := congrArg Prod.fst (Option.some.inj hp)
    unfold towerCands at hu
    split_ifs at hu
    · obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hu
      obtain ⟨n, -, hn⟩ := List.mem_flatMap.1 hc
      intro x hx
      obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx
      split_ifs
      · simp [M.sem_one]
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
        rcases hn with rfl | rfl
        · exact hnat n
        · rw [M.sem_neg, map_neg, hnat, neg_zero]
      · simp [M.sem_zero]
    · simp at hu
  · obtain ⟨s, -, hs⟩ := List.mem_map.1 (List.mem_of_find?_eq_some hp)
    obtain rfl := (Prod.mk.inj hs).1
    intro x hx
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx
    exact hnat _

/-- **One round adds a root**: `H'` (from `towerPrim` on a factor `g` of degree `≥ 2` of `P` over `K'`) is monic,
irreducible, with constant coefficients, and `P` has more roots in `K[y]/(H')` than in `K'`. `hPc`: the roots of `P` are
constants. -/
theorem split_step {X : ExtOps α} (hfac : FacCl M X.fac) (H : GPoly α) [Fact (Irreducible (tp H))] [Fact (tp H).Monic]
    (hHc : ∀ n, ((tp H).coeff n)′ = 0) {Ps : List (GPoly α)} (hP : tp (prodC O Ps) ≠ 0)
    (hPc : ∀ {E : Type} [Field E] [Differential E] [Algebra K E] [DifferentialAlgebra K E] (x : E),
      aeval x (tp (prodC O Ps)) = 0 → x′ = 0)
    {g : GPoly (GPoly α)} (hg : bigFac O X H Ps = some g) {v : List α} {H' : GPoly α}
    (hp : towerPrim O H g = some (v, H')) :
    ∃ (_ : Fact (Irreducible (tp H'))) (_ : Fact (tp H').Monic), (∀ n, ((tp H').coeff n)′ = 0) ∧
      rootsCard M H (prodC O Ps) < rootsCard M H' (prodC O Ps) := by
  classical
  set P := prodC O Ps
  have hF := facAlg_spec M hfac H
  obtain ⟨q, hq, hqg⟩ := List.exists_of_findSome?_eq_some hg
  have hgm : g ∈ (X.alg O H).fac (liftK q) := List.mem_of_find?_eq_some hqg
  have hg2 : 2 < (GPoly.trim (O.algExt H) g).length := by
    simpa using List.find?_some hqg
  have : Fact (Irreducible (GPoly.toPoly (algM M H) g)) := ⟨hF.irr _ g hgm⟩
  have : Fact (GPoly.toPoly (algM M H) g).Monic := ⟨hF.monic _ g hgm⟩
  obtain ⟨v', H'', hp', hi, hm, ι, hι, hup, -⟩ := tower_iso M H g
  rw [hp] at hp'
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hp')
  refine ⟨hi, hm, ?_⟩
  set T := AL (algM M H) g
  have : DifferentialAlgebra K T := ⟨fun k ↦ by
    rw [IsScalarTower.algebraMap_apply K (AL M H) T, deriv_algebraMap, deriv_algebraMap,
      ← IsScalarTower.algebraMap_apply]⟩
  -- the root `z` of `g` is a root of `P`, hence a constant
  have hgdeg : 2 ≤ (GPoly.toPoly (algM M H) g).natDegree := by
    rw [natDegree_eq_degOf (algM M H) g (Fact.out : (GPoly.toPoly (algM M H) g).Monic).ne_zero, degOf]; omega
  set z : T := AdjoinRoot.root (GPoly.toPoly (algM M H) g)
  have hzg : aeval z (GPoly.toPoly (algM M H) g) = 0 := AdjoinRoot.eval₂_root _
  have hz : aeval z (tp P) = 0 := by
    obtain ⟨c, hc⟩ := hF.dvd _ g hgm
    rw [toPoly_liftK] at hc
    have hzq : aeval z (tp q) = 0 := by rw [← aeval_map_algebraMap (AL M H), hc, map_mul, hzg, zero_mul]
    exact Polynomial.aeval_eq_zero_of_dvd_aeval_eq_zero (dvd_prodC M hq) hzq
  have hz' : z′ = 0 := hPc z hz
  -- the root `y` of `H` is a constant
  set y0 : AL M H := AdjoinRoot.root (tp H)
  have hy0 : y0′ = 0 := deriv_root_zero (Fact.out : Irreducible (tp H)) hHc (AdjoinRoot.eval₂_root _)
  -- the primitive element is a combination of `yᵃ zᵇ` with integer coefficients
  have hv0 := towerPrim_const M hp
  set m := degOf O H
  set d := degOf (O.algExt H) g
  have hmd : (tp H).natDegree = m := natDegree_eq_degOf M H (Fact.out : (tp H).Monic).ne_zero
  have hdd : (GPoly.toPoly (algM M H) g).natDegree = d :=
    natDegree_eq_degOf (algM M H) g (Fact.out : (GPoly.toPoly (algM M H) g).Monic).ne_zero
  have hN : ∀ a : α, (algM (algM M H) g).sem [[a]] = algebraMap K T (M.sem a) := fun a ↦ by
    rw [IsScalarTower.algebraMap_apply K (AL M H) T]
    simp [algM_sem, GPoly.toPoly_cons, GPoly.toPoly_nil]
    rfl
  have hroot : ι (AdjoinRoot.root (tp H')) = semE M H g (vecDec (O := O) m d v) := by
    rw [← sem_tPoly M H', ← hup]
    show (algM (algM M H) g).sem (((O.algExt H).algExt g).add [[O.zero]] (((O.algExt H).algExt g).mul
      (vecDec (O := O) m d v) (((O.algExt H).algExt g).add [[O.one]]
        (((O.algExt H).algExt g).mul (vecDec (O := O) m d v) [])))) = _
    rw [(algM (algM M H) g).sem_add, (algM (algM M H) g).sem_mul, (algM (algM M H) g).sem_add,
      (algM (algM M H) g).sem_mul, hN, hN, M.sem_zero, M.sem_one, map_zero, map_one,
      show (algM (algM M H) g).sem [] = 0 from (algM (algM M H) g).sem_zero]
    simp only [zero_add, mul_zero, add_zero, mul_one]
    rfl
  have hv : ∀ k, (M.sem (v.getD k O.zero))′ = 0 := fun k ↦ by
    rcases lt_or_ge k v.length with hk | hk
    · rw [List.getD_eq_getElem _ _ hk]; exact hv0 _ (List.getElem_mem hk)
    · rw [List.getD_eq_default _ _ hk, M.sem_zero, map_zero]
  have hρ : (ι (AdjoinRoot.root (tp H')))′ = 0 := by
    rw [hroot, sem_vecDec M H g m d hmd hdd, map_sum]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    have hB : ∀ a b : ℕ, (algebraMap (AL M H) T (y0 ^ a) * z ^ b)′ = 0 := fun a b ↦ by
      rw [Derivation.leibniz, Derivation.leibniz_pow, hz', deriv_algebraMap, Derivation.leibniz_pow, hy0]
      simp
    rw [towerBasis_apply, Algebra.smul_def, Derivation.leibniz, deriv_algebraMap, hv k, hB]
    simp
  have hroot' : (AdjoinRoot.root (tp H'))′ = 0 := by
    rw [← hι] at hρ; exact ι.injective (by rw [hρ, map_zero])
  have hrH : aeval (AdjoinRoot.root (tp H')) (tp H') = 0 := AdjoinRoot.eval₂_root _
  have hmin : minpoly K (AdjoinRoot.root (tp H')) = tp H' :=
    (minpoly.eq_of_irreducible_of_monic hi.out hrH hm.out).symm
  refine ⟨fun n ↦ by rw [← hmin]; exact minpoly_coeff_deriv ⟨tp H', hm.out, hrH⟩ hroot' n, ?_⟩
  -- the roots
  set φ : AL M H →ₐ[K] AL M H' := (ι.symm : T →ₐ[K] AL M H').comp (IsScalarTower.toAlgHom K (AL M H) T)
  have hφ : Function.Injective φ := φ.toRingHom.injective
  set S := ((tp P).map (algebraMap K (AL M H))).roots.toFinset
  set S' := ((tp P).map (algebraMap K (AL M H'))).roots.toFinset
  have hsub : insert (ι.symm z) (S.image φ) ⊆ S' := by
    intro x hx
    rw [Multiset.mem_toFinset, mem_roots_iff M H' P hP]
    rcases Finset.mem_insert.1 hx with rfl | hx
    · rw [aeval_algHom_apply, hz, map_zero]
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hx
      rw [Multiset.mem_toFinset, mem_roots_iff M H P hP] at ha
      rw [aeval_algHom_apply, ha, map_zero]
  have hnot : ι.symm z ∉ S.image φ := by
    intro hx
    obtain ⟨a, -, ha⟩ := Finset.mem_image.1 hx
    have hza : z = algebraMap (AL M H) T a := by
      rw [← ι.apply_symm_apply z, ← ha]; simp [φ]
    have hr : (GPoly.toPoly (algM M H) g).IsRoot a := by
      rw [hza, aeval_algebraMap_apply] at hzg
      exact (map_eq_zero_iff _ (algebraMap (AL M H) T).injective).1 hzg
    have := Polynomial.degree_eq_one_of_irreducible_of_root (Fact.out : Irreducible (GPoly.toPoly (algM M H) g)) hr
    rw [degree_eq_natDegree (Fact.out : (GPoly.toPoly (algM M H) g).Monic).ne_zero] at this
    norm_cast at this; omega
  have hc := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem hnot, Finset.card_image_of_injective _ hφ] at hc
  exact hc

/-- **`splitH` ends with `P` split**, if the rounds exceed the roots still missing: the result is monic, irreducible, with
constant coefficients, and passes `splitChk`. -/
theorem splitH_spec {X : ExtOps α} (hfac : FacCl M X.fac) {Ps : List (GPoly α)} (hP : tp (prodC O Ps) ≠ 0)
    (hPc : ∀ {E : Type} [Field E] [Differential E] [Algebra K E] [DifferentialAlgebra K E] (x : E),
      aeval x (tp (prodC O Ps)) = 0 → x′ = 0) :
    ∀ (N : ℕ) (H : GPoly α) [Fact (Irreducible (tp H))] [Fact (tp H).Monic], (∀ n, ((tp H).coeff n)′ = 0) →
      (tp (prodC O Ps)).natDegree < rootsCard M H (prodC O Ps) + N →
      Irreducible (tp (splitH O X Ps N H)) ∧ (tp (splitH O X Ps N H)).Monic ∧
        (∀ n, ((tp (splitH O X Ps N H)).coeff n)′ = 0) ∧ splitChk O X (splitH O X Ps N H) Ps = true := by
  intro N
  induction N with
  | zero =>
    intro H _ _ _ h
    exact absurd (rootsCard_le M H (prodC O Ps)) (by omega)
  | succ N ih =>
    intro H _ _ hHc h
    rcases hb : bigFac O X H Ps with _ | g
    · simp only [splitH, hb]
      exact ⟨Fact.out, Fact.out, hHc, by simp [splitChk, hb]⟩
    · obtain ⟨q, -, hqg⟩ := List.exists_of_findSome?_eq_some hb
      have hgm : g ∈ (X.alg O H).fac (liftK q) := List.mem_of_find?_eq_some hqg
      have hF := facAlg_spec M hfac H
      have : Fact (Irreducible (GPoly.toPoly (algM M H) g)) := ⟨hF.irr _ g hgm⟩
      have : Fact (GPoly.toPoly (algM M H) g).Monic := ⟨hF.monic _ g hgm⟩
      obtain ⟨v, H', hp, -⟩ := tower_iso M H g
      obtain ⟨_, _, hc, hlt⟩ := split_step M hfac H hHc hP hPc hb hp
      simp only [splitH, hb, hp]
      exact ih H' hc (by omega)

/-- `y` over `K`: `K[y]/(y) = K`. -/
lemma toPoly_tPoly' : tp (R2.tPoly O) = X := R2.toPoly_tPoly M

end Spec

end VerifiedRisch.R2
