import VerifiedRisch.FinExt
import VerifiedRisch.R2PrimEltSpec
import VerifiedRisch.StepTable

/-!
# The equation over a finite extension of a finite extension

`SolSpan` moves along a differential `K`-algebra isomorphism `A ≃ E` (`solSpan_transport`). A finite extension of a finite
extension of `K` is one of `K` with one generator, by a primitive element, so the procedure for `K` applies (`algSol`, `algSol_spec`).
-/

open Polynomial Differential

namespace VerifiedRisch

section Transport

variable {α β γ δ : Type*} {O : COps α} {Q : COps β} {R : COps γ} {R0 : COps δ}
  {K L E A : Type*} [Field K] [Differential K] [Field L] [Differential L] [Field E] [Differential E]
  [Field A] [Differential A] [Algebra K L] [Algebra L E] [Algebra K E] [IsScalarTower K L E]
  [Algebra K A]

/-- **`SolSpan` along an isomorphism.** `A` is a `K`-algebra with the model `N0`, `E` an extension of `L ⊇ K`
with the model `N`, and `e : A ≃ E` a `K`-isomorphism that commutes with the derivations. -/
theorem solSpan_transport (M : CField α K O) (M' : CField β L Q) (N : CField γ E R)
    (N0 : CField δ A R0) (e : A ≃ₐ[K] E) (he : ∀ x, e x′ = (e x)′)
    (hK : ∀ k : K, (algebraMap K L k)′ = algebraMap K L k′)
    (hconst : ∀ a : L, a′ = 0 → a ∈ Set.range (algebraMap K L))
    (sing : α → β) (hsing : ∀ x, M'.sem (sing x) = algebraMap K L (M.sem x))
    (zc : δ → γ) (hzc : ∀ w, N.sem (zc w) = e (N0.sem w))
    {a' : δ} {bs' : List δ} {S0 : List (List α × δ)} (h0 : SolSpan M N0 a' bs' S0)
    {a0 : γ} {bs0 : List γ} (ha : N0.sem a' = e.symm (N.sem a0)) (hlen : bs'.length = bs0.length)
    (hbs : ∀ j < bs0.length, N0.sem (bs'.getD j R0.zero) = e.symm (N.sem (bs0.getD j R.zero))) :
    SolSpan M' N a0 bs0 (S0.map fun p ↦ (p.1.map sing, zc p.2)) := by
  classical
  have hsem : ∀ (s : List α × δ) (j : ℕ), M'.sem ((s.1.map sing).getD j Q.zero) =
      algebraMap K L (M.sem (s.1.getD j O.zero)) := by
    intro s j
    by_cases hj : j < s.1.length
    · rw [List.getD_eq_getElem _ _ (by simpa using hj), List.getD_eq_getElem _ _ hj,
        List.getElem_map, hsing]
    · rw [List.getD_eq_default _ _ (by simpa using hj), List.getD_eq_default _ _ (not_lt.1 hj),
        M'.sem_zero, M.sem_zero, map_zero]
  refine ⟨?_, ?_⟩
  · intro s hs j
    obtain ⟨s0, hs0, rfl⟩ := List.mem_map.1 hs
    show (M'.sem ((s0.1.map sing).getD j Q.zero))′ = 0
    rw [hsem, hK, h0.1 s0 hs0 j, map_zero]
  obtain ⟨-, h0⟩ := h0
  intro c z hc
  have hcK : ∀ a : L, a′ = 0 → ∃ k : K, algebraMap K L k = a ∧ k′ = 0 := by
    intro a ha0
    obtain ⟨k, rfl⟩ := hconst a ha0
    refine ⟨k, rfl, ?_⟩
    apply (algebraMap K L).injective
    rw [← hK, ha0, map_zero]
  let c0 : ℕ → K := fun j ↦ if h : (c j)′ = 0 then (hcK _ h).choose else 0
  have hc0 : ∀ j < bs0.length, algebraMap K L (c0 j) = c j ∧ (c0 j)′ = 0 := by
    intro j hj
    have h := hc j hj
    simp only [c0, h, dite_true]
    exact (hcK _ h).choose_spec
  have he' : ∀ y, (e.symm y)′ = e.symm y′ := fun y ↦ by
    apply e.injective
    rw [he, AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply]
  have hcE : ∀ j < bs0.length, e.symm (algebraMap L E (c j)) = algebraMap K A (c0 j) := by
    intro j hj
    rw [← (hc0 j hj).1, ← IsScalarTower.algebraMap_apply, AlgEquiv.commutes]
  have key : (z′ + N.sem a0 * z = ∑ j ∈ Finset.range bs0.length,
        algebraMap L E (c j) * N.sem (bs0.getD j R.zero)) ↔
      ((e.symm z)′ + N0.sem a' * e.symm z = ∑ j ∈ Finset.range bs'.length,
        algebraMap K A (c0 j) * N0.sem (bs'.getD j R0.zero)) := by
    rw [← e.symm.injective.eq_iff, map_add, map_mul, map_sum, he', ← ha, hlen]
    refine Eq.congr_right ?_ |>.trans Iff.rfl
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj' := Finset.mem_range.1 hj
    rw [map_mul, hcE j hj', hbs j hj']
  have hlS : (S0.map fun p ↦ (p.1.map sing, zc p.2)).length = S0.length := List.length_map _
  rw [hlS, key, hlen]
  have hS0 := h0 c0 (e.symm z) (fun j hj ↦ (hc0 j (hlen ▸ hj)).2)
  rw [hlen] at hS0
  rw [hS0]
  have hget : ∀ p < S0.length, ∀ d d0, (S0.map fun p ↦ (p.1.map sing, zc p.2)).getD p d =
      ((S0.getD p d0).1.map sing, zc (S0.getD p d0).2) := by
    intro p hp d d0
    rw [List.getD_eq_getElem _ _ (by simpa using hp), List.getD_eq_getElem _ _ hp, List.getElem_map]
  have hsem : ∀ (s : List α × δ) (j : ℕ), M'.sem ((s.1.map sing).getD j Q.zero) =
      algebraMap K L (M.sem (s.1.getD j O.zero)) := by
    intro s j
    by_cases hj : j < s.1.length
    · rw [List.getD_eq_getElem _ _ (by simpa using hj), List.getD_eq_getElem _ _ hj,
        List.getElem_map, hsing]
    · rw [List.getD_eq_default _ _ (by simpa using hj), List.getD_eq_default _ _ (not_lt.1 hj),
        M'.sem_zero, M.sem_zero, map_zero]
  have hAK : ∀ k : K, e (algebraMap K A k) = algebraMap L E (algebraMap K L k) := fun k ↦ by
    rw [AlgEquiv.commutes, IsScalarTower.algebraMap_apply K L E]
  constructor
  · rintro ⟨π0, hπ0, hcc, hz⟩
    refine ⟨fun p ↦ algebraMap K L (π0 p), fun p ↦ by rw [hK, hπ0, map_zero], fun j hj ↦ ?_, ?_⟩
    · rw [← (hc0 j hj).1, hcc j hj, map_sum]
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      rw [hget p (Finset.mem_range.1 hp) _ ([], R0.zero), hsem, map_mul]
    · rw [← e.apply_symm_apply z, hz, map_sum]
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      rw [hget p (Finset.mem_range.1 hp) _ ([], R0.zero), map_mul, hAK, hzc]
  · rintro ⟨π, hπ, hcc, hz⟩
    let π0 : ℕ → K := fun p ↦ if h : (π p)′ = 0 then (hcK _ h).choose else 0
    have hπ0 : ∀ p, algebraMap K L (π0 p) = π p ∧ (π0 p)′ = 0 := fun p ↦ by
      simp only [π0, hπ p, dite_true]
      exact (hcK _ (hπ p)).choose_spec
    refine ⟨π0, fun p ↦ (hπ0 p).2, fun j hj ↦ ?_, ?_⟩
    · apply (algebraMap K L).injective
      rw [(hc0 j hj).1, hcc j hj, map_sum]
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      rw [hget p (Finset.mem_range.1 hp) _ ([], R0.zero), hsem, map_mul, (hπ0 p).1]
    · apply e.injective
      rw [AlgEquiv.apply_symm_apply, hz, map_sum]
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      rw [hget p (Finset.mem_range.1 hp) _ ([], R0.zero), map_mul, hAK, hzc, (hπ0 p).1]

end Transport

section Def

variable {α : Type*}

/-- `Σ wₖ vᵏ` in `K[y]/(F)[z]/(G)`, for a vector `v` and `w ∈ K[Y]`. -/
def vecEval (O : COps α) (Fc : GPoly α) (Gc : GPoly (GPoly α)) (m d : ℕ) (v : List α) (w : GPoly α) :
    GPoly (GPoly α) :=
  w.foldr (fun x acc ↦ ((O.algExt Fc).algExt Gc).add [[x]]
    (((O.algExt Fc).algExt Gc).mul (vecDec (O := O) m d v) acc)) []

/-- The candidates `z + c y` (`c = 0, ±1, …, ±N²`) for a primitive element of `K[y]/(F)[z]/(G)` (`m = deg F`, `N = m deg G`),
as vectors in the basis `yⁱ zʲ` (index `i + m j`): their minimal polynomials have small coefficients. For `deg F = 1`
they are all `z`; none when `deg G = 1`. -/
def towerCands (O : COps α) (m N : ℕ) : List (List α) :=
  if m < N then
    ((List.range (N ^ 2 + 1)).flatMap fun s ↦ [O.natCast s, O.neg (O.natCast s)]).map fun c ↦
      (List.range N).map fun i ↦ if i = m then O.one else if i = 1 then c else O.zero
  else []

/-- A primitive element of `K[y]/(F)[z]/(G)` over `K`, as a vector, and its minimal polynomial: the first `z + c y`
(`towerCands`) with a squarefree characteristic polynomial, else the first `Σ sⁱ bᵢ`. -/
def towerPrim (O : COps α) (Fc : GPoly α) (Gc : GPoly (GPoly α)) : Option (List α × GPoly α) :=
  let N := degOf (O.algExt Fc) Gc * degOf O Fc
  R2.primEltC N O (towerTable O Fc Gc (degOf O Fc) (degOf (O.algExt Fc) Gc)) (towerCands O (degOf O Fc) N) (N ^ 3)

/-- An element of `K[y]/(F)[z]/(G)` as a polynomial in the primitive element `v`. -/
def towerDown (O : COps α) (Fc : GPoly α) (Gc : GPoly (GPoly α)) (v : List α) (u : GPoly (GPoly α)) : GPoly α :=
  let m := degOf O Fc
  let d := degOf (O.algExt Fc) Gc
  R2.toPowers O (d * m) (towerTable O Fc Gc m d) (vecCoord O Fc Gc m d ((O.algExt Fc).algExt Gc).one) v (vecCoord O Fc Gc m d u)

/-- A polynomial in the primitive element `v` as an element of `K[y]/(F)[z]/(G)`. -/
def towerUp (O : COps α) (Fc : GPoly α) (Gc : GPoly (GPoly α)) (v : List α) (w : GPoly α) : GPoly (GPoly α) :=
  vecEval O Fc Gc (degOf O Fc) (degOf (O.algExt Fc) Gc) v w

/-- The equation over `K[y]/(F)[z]/(G)`, solved over `K[Y]/(H)` for a primitive element `v` of
`K[y]/(F)[z]/(G)` over `K` with minimal polynomial `H`. -/
def algSol (O : COps α) (sol : GPoly α → GPoly α → List (GPoly α) → List (List α × GPoly α)) (Fc : GPoly α)
    (Gc a : GPoly (GPoly α)) (bs : List (GPoly (GPoly α))) :
    List (List (GPoly α) × GPoly (GPoly α)) :=
  match towerPrim O Fc Gc with
  | none => []
  | some (v, H) => (sol H (towerDown O Fc Gc v a) (bs.map (towerDown O Fc Gc v))).map fun p ↦ (p.1.map fun x ↦ [x], towerUp O Fc Gc v p.2)

end Def

section Spec

variable {α : Type*} {O : COps α} {K : Type*} [Field K] [Differential K] [CharZero K] (M : CField α K O)

local notation "tp" => GPoly.toPoly

/-- **`K[y]/(F)[z]/(G)` as `K[Y]/(H)`**, for the primitive element of `towerPrim`. -/
theorem tower_iso (Fc : GPoly α) [Fact (Irreducible (GPoly.toPoly M Fc))] [Fact (GPoly.toPoly M Fc).Monic] (Gc : GPoly (GPoly α))
    [Fact (Irreducible (GPoly.toPoly (algM M Fc) Gc))] [Fact (GPoly.toPoly (algM M Fc) Gc).Monic] :
    ∃ v H, towerPrim O Fc Gc = some (v, H) ∧ ∃ (_ : Fact (Irreducible (tp M H))) (_ : Fact (tp M H).Monic) (e : AL M H ≃ₐ[K] AL (algM M Fc) Gc),
      (∀ x, e x′ = (e x)′) ∧ (∀ w, (algM (algM M Fc) Gc).sem (towerUp O Fc Gc v w) = e ((algM M H).sem w)) ∧
      ∀ u, e ((algM M H).sem (towerDown O Fc Gc v u)) = (algM (algM M Fc) Gc).sem u := by
  have hm : (tp M Fc).natDegree = degOf O Fc :=
    natDegree_eq_degOf M Fc (Fact.out : (tp M Fc).Monic).ne_zero
  have hd : (tp (algM M Fc) Gc).natDegree = degOf (O.algExt Fc) Gc :=
    natDegree_eq_degOf (algM M Fc) Gc (Fact.out : (tp (algM M Fc) Gc).Monic).ne_zero
  set m := degOf O Fc with hmdef
  set d := degOf (O.algExt Fc) Gc with hddef
  set b := towerBasis M Fc Gc m d hm hd with hbdef
  set c := towerTable O Fc Gc m d with hcdef
  have hc : R2.IsTable M (d * m) b c := towerTable_isTable M Fc Gc m d hm hd
  have : Module.Finite K (AL (algM M Fc) Gc) := Module.Finite.of_basis b
  have hsome := R2.primEltC_isSome M (d * m) b c hc (towerCands O m (d * m))
  obtain ⟨⟨v, H⟩, hp⟩ := Option.isSome_iff_exists.1 hsome
  obtain ⟨hch, hsq⟩ := R2.charpoly_of_primEltC M (d * m) b hc hp
  have hHmon : (tp M H).Monic := hch ▸ LinearMap.charpoly_monic _
  let e := R2.presEquiv M (d * m) b hc hp
  have hirr : Irreducible (tp M H) := by
    have hF : IsField (AdjoinRoot (tp M H)) := MulEquiv.isField (Field.toIsField _) e.toRingEquiv.toMulEquiv
    have hmax : (Ideal.span {tp M H}).IsMaximal := Ideal.Quotient.maximal_of_isField _ hF
    exact ((Ideal.span_singleton_prime hHmon.ne_zero).1 hmax.isPrime).irreducible
  have : Fact (Irreducible (tp M H)) := ⟨hirr⟩
  have : Fact (tp M H).Monic := ⟨hHmon⟩
  have : FiniteDimensional K (AL M H) := (AdjoinRoot.powerBasis hHmon.ne_zero).finite
  have : DifferentialAlgebra K (AL (algM M Fc) Gc) := ⟨fun k ↦ by
    rw [IsScalarTower.algebraMap_apply K (AL M Fc) (AL (algM M Fc) Gc),
      DifferentialAlgebra.deriv_algebraMap, DifferentialAlgebra.deriv_algebraMap,
      ← IsScalarTower.algebraMap_apply]⟩
  have he : ∀ x, e x′ = (e x)′ := Differential.algEquiv_deriv' e
  have hroot : e (AdjoinRoot.root (tp M H)) = R2.eltB M (d * m) b v := R2.presEquiv_root M (d * m) b hc hp
  set N := algM (algM M Fc) Gc with hN
  have hNs : ∀ u, N.sem u = semE M Fc Gc u := fun u ↦ rfl
  have hKE : ∀ x : α, N.sem [[x]] = algebraMap K (AL (algM M Fc) Gc) (M.sem x) := fun x ↦ by
    rw [hN, algM_sem, GPoly.toPoly_cons, GPoly.toPoly_nil, mul_zero, add_zero, AdjoinRoot.mk_C,
      sem_singleton]
    rfl
  have hzc : ∀ w : GPoly α, N.sem (vecEval O Fc Gc m d v w) = e ((algM M H).sem w) := by
    intro w
    induction w with
    | nil =>
      have h0 : N.sem (vecEval O Fc Gc m d v []) = 0 := N.sem_zero
      rw [h0, algM_sem]
      simp
    | cons x w ih =>
      have h1 : vecEval O Fc Gc m d v (x :: w) = ((O.algExt Fc).algExt Gc).add [[x]]
          (((O.algExt Fc).algExt Gc).mul (vecDec (O := O) m d v) (vecEval O Fc Gc m d v w)) := rfl
      have hcons : (algM M H).sem (x :: w) = algebraMap K (AL M H) (M.sem x) +
          AdjoinRoot.root (tp M H) * (algM M H).sem w := by
        rw [algM_sem, algM_sem, GPoly.toPoly_cons, map_add, map_mul, AdjoinRoot.mk_C, AdjoinRoot.mk_X]
        rfl
      rw [h1, N.sem_add, N.sem_mul, hKE, ih, hNs (vecDec (O := O) m d v), ← eltB_eq_sem M Fc Gc m d hm hd, ← hroot, hcons, map_add,
        map_mul, AlgEquiv.commutes]
  set one := vecCoord O Fc Gc m d ((O.algExt Fc).algExt Gc).one with hone
  have hone' : ∀ l : Fin (d * m), M.sem (one.getD l O.zero) = b.repr 1 l := fun l ↦ by
    rw [hone, ← repr_vecCoord M Fc Gc m d hm hd, semE_one]
  have hli := R2.powers_linearIndependent M (d * m) b hc hp
  have hcoord : ∀ u : GPoly (GPoly α), e ((algM M H).sem
      (R2.toPowers O (d * m) c one v (vecCoord O Fc Gc m d u))) = N.sem u := by
    intro u
    rw [hNs u]
    have h := R2.eltB_toPowers M (d * m) b hc hone' v hli (vecCoord O Fc Gc m d u)
    rw [eltB_vecCoord M Fc Gc m d hm hd u] at h
    have hlen : (R2.toPowers O (d * m) c one v (vecCoord O Fc Gc m d u)).length = d * m := by
      simp [R2.toPowers]
    rw [h, algM_sem, GPoly.toPoly_eq_sum_range M (R2.toPowers O (d * m) c one v (vecCoord O Fc Gc m d u)) O.zero, hlen,
      map_sum, map_sum, Fin.sum_univ_eq_sum_range
      (fun k ↦ M.sem ((R2.toPowers O (d * m) c one v (vecCoord O Fc Gc m d u)).getD k O.zero) •
        R2.eltB M (d * m) b v ^ k) (d * m)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_mul, map_pow, AdjoinRoot.mk_C, AdjoinRoot.mk_X, map_mul, map_pow, hroot, Algebra.smul_def]
    exact congrArg (· * _) (e.commutes _)
  exact ⟨v, H, hp, ‹_›, ‹_›, e, he, hzc, hcoord⟩

/-- **The equation over all finite extensions of `K` gives it over all finite extensions of `K[y]/(F)`.** -/
theorem algSol_spec {sol : GPoly α → GPoly α → List (GPoly α) → List (List α × GPoly α)}
    (hsol : PrdeCl M sol) (Fc : GPoly α) [Fact (Irreducible (GPoly.toPoly M Fc))]
    [Fact (GPoly.toPoly M Fc).Monic]
    (hconst : ∀ a : AL M Fc, a′ = 0 → a ∈ Set.range (algebraMap K (AL M Fc))) :
    PrdeCl (algM M Fc) (algSol O sol Fc) := by
  intro Gc _ _ a bs
  obtain ⟨v, H, hp, h1, h2, e, he, hzc, hcoord⟩ := tower_iso M Fc Gc
  have : FiniteDimensional K (AL M H) := (AdjoinRoot.powerBasis h2.out.ne_zero).finite
  have hdef : algSol O sol Fc Gc a bs = (sol H (towerDown O Fc Gc v a) (bs.map (towerDown O Fc Gc v))).map fun p ↦
      (p.1.map fun x ↦ [x], towerUp O Fc Gc v p.2) := by
    rw [algSol, hp]
  rw [hdef]
  refine solSpan_transport M (algM M Fc) (algM (algM M Fc) Gc) (algM M H) e he
    (fun k ↦ DifferentialAlgebra.deriv_algebraMap k) hconst (fun x ↦ [x]) (sem_singleton M Fc)
    (towerUp O Fc Gc v) hzc (hsol H _ _) ((e.eq_symm_apply).2 (hcoord a)) (List.length_map _) ?_
  intro j hj
  rw [List.getD_eq_getElem _ _ (by simpa using hj), List.getD_eq_getElem _ _ hj, List.getElem_map]
  exact (e.eq_symm_apply).2 (hcoord _)

end Spec

end VerifiedRisch
