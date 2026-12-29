import VerifiedRisch.ConstBase
import VerifiedRisch.CurveNoConst
import VerifiedRisch.KerGen

/-!
# Is a root new?

A root of a polynomial `p` over a level `K` need not be a new level. `rootKind` decides for each monic irreducible factor `q` of `p`:

* `old r`: `q = y − r`, the root is the element `r` of `K`;
* `new`: `K[y]/(q)` has no constants besides those of `K`, so the root can be adjoined (`RootLevel.alg`);
* `const z m`: `z ∈ K[y]/(q)` is a constant that is not in `K`, and `m` is its minimal polynomial over `K`, which has constant coefficients. The tower
  needs a root of `m` as a constant before this root.

For `√(−x)` over `K = ℚ(x, √x)` it finds `y / √x` with the minimal polynomial `Z² + 1`; over `ℚ(i)(x, √x)` the factors are `y ± i √x`.

The constants of `K[y]/(q)` are the solutions of `z′ = 0`, which the solver of the parametric Risch equation lists without any assumption on them
(`PrdeCl`).
-/

open Polynomial Differential

namespace VerifiedRisch

open FKt R2

section Code

variable {α : Type*}

/-- Is the element `z` of `K[y]/(F)` in `K`? -/
def inBase (O : COps α) (Fc z : GPoly α) : Bool := (O.algExt Fc).isZero ((O.algExt Fc).add z ((O.algExt Fc).neg [constY O Fc z]))

/-- Is `F = yⁿ − a`? Then `a` and `n`. -/
def isRadical (O : COps α) (Fc : GPoly α) : Option (α × ℕ) :=
  let n := degOf O Fc
  if (List.range n).all fun i ↦ i = 0 || O.isZero (Fc.getD i O.zero) then some (O.neg (Fc.getD 0 O.zero), n) else none

/-- A constant of `K[y]/(yⁿ − a)` that is not in `K`: `v yⁱ` is a constant when `v′ + i a′/(n a) v = 0`, an equation over `K`. -/
def radConst (P : RischOps α) (a : α) (n : ℕ) : Option (GPoly α) :=
  let l := P.O.mul (P.O.deriv a) (P.O.inv (P.O.mul (P.O.natCast n) a))
  (List.range (n - 1)).findSome? fun i ↦ (kerGen P (P.O.mul (P.O.natCast (i + 1)) l)).map fun v ↦ GPoly.monomial P.O (i + 1) v

/-- A constant of `K[y]/(F)` that is not in `K`, if there is one. -/
def newConst (P : RischOps α) (X : ExtOps α) (Fc : GPoly α) : Option (GPoly α) :=
  match isRadical P.O Fc with
  | some (a, n) => radConst P a n
  | none => ((X.sol Fc [] []).map Prod.snd).find? fun z ↦ !inBase P.O Fc z

/-- The minimal polynomial of `z ∈ K[y]/(F)` over `K`: the factor of the norm of `Z − z` that vanishes at `z`. -/
def minPolyC (O : COps α) (fac : GPoly α → List (GPoly α)) (Fc z : GPoly α) : GPoly α :=
  ((fac (faNormPoly O Fc ((GPoly.trim O Fc).length - 1) [(O.algExt Fc).neg z, (O.algExt Fc).one] 0)).find? fun m ↦
    (O.algExt Fc).isZero (horner (O.algExt Fc) (fun c ↦ [c]) z m)).getD []

/-- What a root of an irreducible polynomial is. -/
inductive RootKind (α : Type*) where
  | old (r : α)
  | new
  | const (z m : GPoly α)

/-- The kind of a root of the monic irreducible polynomial `Fc`. -/
def rootKind (P : RischOps α) (X : ExtOps α) (Fc : GPoly α) : RootKind α :=
  if degOf P.O Fc = 1 then .old (P.O.neg (Fc.getD 0 P.O.zero)) else
    match newConst P X Fc with
    | none => .new
    | some z => .const z (minPolyC P.O X.fac Fc z)

end Code

section Spec

variable {α K : Type} {O : COps α} [Field K] [Differential K] [CharZero K] (M : CField α K O) (Fc : GPoly α)
  [Fact (Irreducible (GPoly.toPoly M Fc))] [Fact (GPoly.toPoly M Fc).Monic]

local notation "tp" => GPoly.toPoly M

lemma inBase_iff (z : GPoly α) : inBase O Fc z = true ↔ (algM M Fc).sem z ∈ Set.range (algebraMap K (AL M Fc)) := by
  rw [inBase, (algM M Fc).isZero_iff, (algM M Fc).sem_add, (algM M Fc).sem_neg, sem_singleton, ← sub_eq_add_neg, sub_eq_zero]
  refine ⟨fun h ↦ ⟨_, h.symm⟩, fun ⟨k, hk⟩ ↦ ?_⟩
  rw [sem_constY M Fc z k hk.symm, hk]

/-- **`minPolyC` is the minimal polynomial.** -/
theorem minPolyC_spec {fac : GPoly α → List (GPoly α)} (hfac : FacCl M fac) (z : GPoly α) :
    tp (minPolyC O fac Fc z) = minpoly K ((algM M Fc).sem z) := by
  classical
  let E := AlgebraicClosure K
  have : Finite (AL M Fc →ₐ[K] E) := inferInstance
  let _ : Fintype (AL M Fc →ₐ[K] E) := Fintype.ofFinite _
  set Q : GPoly (GPoly α) := [(O.algExt Fc).neg z, (O.algExt Fc).one] with hQ
  set ζ := (algM M Fc).sem z with hζ
  have hQp : GPoly.toPoly (algM M Fc) Q = X - C ζ := by
    simp [hQ, (algM M Fc).sem_neg, (algM M Fc).sem_one, hζ, sub_eq_neg_add]
  have hN := faNormPoly_map M Fc (E := E) Q 0
  rw [Nat.cast_zero, zero_mul, C_0, sub_zero, comp_X, hQp] at hN
  set N := faNormPoly O Fc ((GPoly.trim O Fc).length - 1) Q 0 with hNd
  have hN0 : tp N ≠ 0 := fun h ↦ by
    rw [h, Polynomial.map_zero] at hN
    exact conjProd_ne_zero M Fc (E := E) (X_sub_C_ne_zero ζ) hN.symm
  have hint : IsIntegral K ζ := by
    have := (AdjoinRoot.powerBasis (Fact.out : Irreducible (tp Fc)).ne_zero).finite
    exact IsIntegral.of_finite _ ζ
  have hφ : Nonempty (AL M Fc →ₐ[K] E) := by
    have := (AdjoinRoot.powerBasis (Fact.out : Irreducible (tp Fc)).ne_zero).finite
    exact ⟨IsAlgClosed.lift⟩
  have hdvd : minpoly K ζ ∣ tp N := minpoly.dvd K ζ (by
    rw [aeval_def, ← eval_map]
    exact dvd_iff_isRoot.1 (dvd_map_of_conjProd (E := E) _ _ hN hφ.some))
  have hev : ∀ m : GPoly α, (O.algExt Fc).isZero (horner (O.algExt Fc) (fun c ↦ [c]) z m) = true ↔ aeval ζ (tp m) = 0 := fun m ↦ by
    rw [(algM M Fc).isZero_iff, sem_horner_hom M (algM M Fc) (algebraMap K (AL M Fc)) (sem_singleton M Fc) z m]; rfl
  obtain ⟨m, hm, hme⟩ := hfac.complete N hN0 _ (minpoly.monic hint) (minpoly.irreducible hint) hdvd
  rw [minPolyC, ← hQ, ← hNd]
  rcases h : (fac N).find? fun m ↦ (O.algExt Fc).isZero (horner (O.algExt Fc) (fun c ↦ [c]) z m) with _ | m'
  · exact absurd ((hev m).2 (by rw [hme, minpoly.aeval])) (List.find?_eq_none.1 h m hm)
  · have h1 := List.mem_of_find?_eq_some h
    exact minpoly.eq_of_irreducible_of_monic (hfac.irr _ _ h1) ((hev m').1 (by simpa using List.find?_some h)) (hfac.monic _ _ h1)

/-! ### Radicals -/

omit [CharZero K] in
lemma isRadical_some {a : α} {n : ℕ} (h : isRadical O Fc = some (a, n)) : tp Fc = X ^ n - C (M.sem a) ∧ n = (tp Fc).natDegree := by
  have hm : (tp Fc).Monic := Fact.out
  have hdeg := natDegree_eq_degOf M Fc hm.ne_zero
  have hpos := (Fact.out : Irreducible (tp Fc)).natDegree_pos
  simp only [isRadical, Option.ite_none_right_eq_some, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨h1, rfl, rfl⟩ := h
  refine ⟨?_, hdeg.symm⟩
  rw [← hdeg] at h1 ⊢
  ext i
  rw [coeff_sub, coeff_X_pow, coeff_C, M.sem_neg, ← coeff_toPoly_sem]
  rcases lt_trichotomy i (tp Fc).natDegree with hi | rfl | hi
  · by_cases h0 : i = 0
    · subst h0; simp [hi.ne]
    · have := List.all_eq_true.1 h1 i (List.mem_range.2 hi)
      rw [coeff_toPoly_sem, ite_eq_right hi.ne, ite_eq_right h0, sub_zero, ← M.isZero_iff]
      simpa [h0] using this
  · rw [ite_eq_left rfl, ite_eq_right hpos.ne', sub_zero]; exact hm
  · rw [coeff_eq_zero_of_natDegree_lt hi, ite_eq_right hi.ne', ite_eq_right (by omega), sub_zero]

/-- The derivative of a polynomial in a radical. -/
lemma aeval_deriv_radical {L : Type*} [Field L] [Differential L] [Algebra K L] [DifferentialAlgebra K L] {θ : L} {n : ℕ} {a : K}
    (hpos : 0 < n) (ha : a ≠ 0) (hpow : θ ^ n = algebraMap K L a) (q : K[X]) :
    (aeval θ q)′ = aeval θ (mapCoeffs q + C (a′ / (n * a)) * (X * derivative q)) := by
  have hn0 : (n : K) * a ≠ 0 := mul_ne_zero (by exact_mod_cast hpos.ne') ha
  set l := a′ / (n * a) with hl
  have hθ' : θ′ = algebraMap K L l * θ := by
    have h1 : (θ ^ n)′ = algebraMap K L a′ := by rw [hpow, deriv_algebraMap]
    rw [Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul] at h1
    have h3 : algebraMap K L a′ = algebraMap K L (n * a) * algebraMap K L l := by rw [← map_mul, hl, mul_div_cancel₀ _ hn0]
    refine mul_left_cancel₀ ((_root_.map_ne_zero (algebraMap K L)).2 hn0) ?_
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [Nat.add_sub_cancel] at h1
    rw [← mul_assoc, ← h3, ← h1, map_mul, ← hpow, map_natCast, pow_succ]
    ring
  rw [deriv_aeval_eq, hθ', map_add, map_mul, map_mul, aeval_C, aeval_X]
  ring

omit [CharZero K] [Fact (GPoly.toPoly M Fc).Monic] in
lemma root_pow_radical {n : ℕ} {a : K} (hF : tp Fc = X ^ n - C a) : (AdjoinRoot.root (tp Fc) : AL M Fc) ^ n = algebraMap K (AL M Fc) a := by
  have h : aeval (AdjoinRoot.root (tp Fc)) (X ^ n - C a) = 0 := by rw [← hF, AdjoinRoot.aeval_eq]; exact AdjoinRoot.mk_self
  rwa [map_sub, map_pow, aeval_X, aeval_C, sub_eq_zero] at h

/-- The constants of `K[y]/(yⁿ − a)`, coefficient by coefficient. -/
lemma radical_const_iff {n : ℕ} {a : K} (hF : tp Fc = X ^ n - C a) (hn : n = (tp Fc).natDegree) (ha : a ≠ 0) (q : K[X]) (hq : q.natDegree < n) :
    (AdjoinRoot.mk (tp Fc) q : AL M Fc)′ = 0 ↔ ∀ i, (q.coeff i)′ + i * (a′ / (n * a)) * q.coeff i = 0 := by
  have hpos : 0 < n := hn ▸ (Fact.out : Irreducible (tp Fc)).natDegree_pos
  set l := a′ / (n * a) with hl
  have hpow := root_pow_radical M Fc hF
  have hd : (AdjoinRoot.mk (tp Fc) q : AL M Fc)′ = AdjoinRoot.mk (tp Fc) (mapCoeffs q + C l * (X * derivative q)) := by
    rw [← AdjoinRoot.aeval_eq, ← AdjoinRoot.aeval_eq]
    exact aeval_deriv_radical hpos ha hpow q
  have hc : ∀ i, (mapCoeffs q + C l * (X * derivative q)).coeff i = (q.coeff i)′ + i * l * q.coeff i := fun i ↦ by
    rw [coeff_add, coeff_mapCoeffs, coeff_C_mul]
    rcases i with _ | i
    · simp
    · rw [coeff_X_mul, coeff_derivative]; push_cast; ring
  rw [hd]
  refine ⟨fun h i ↦ ?_, fun h ↦ ?_⟩
  · rw [← hc, alg_min_poly M Fc _ ?_ h, coeff_zero]
    rw [← hn]
    refine (natDegree_le_iff_coeff_eq_zero (n := n - 1).2 fun j hj ↦ ?_).trans_lt (by omega)
    rw [hc, coeff_eq_zero_of_natDegree_lt (by omega)]; simp
  · rw [show mapCoeffs q + C l * (X * derivative q) = 0 from ext fun i ↦ by rw [hc, h, coeff_zero], map_zero]

end Spec

section Kind

variable {α K : Type} [Field K] [Differential K] [CharZero K] {P : RischOps α} (R : RischField K P) (Fc : GPoly α)
  [Fact (Irreducible (GPoly.toPoly R.M Fc))] [Fact (GPoly.toPoly R.M Fc).Monic]

local notation "tp" => GPoly.toPoly R.M

/-- What `newConst` claims. -/
def NewConstSpec : Option (GPoly α) → Prop
  | none => NoNewAlg R.M Fc
  | some z => ((algM R.M Fc).sem z)′ = 0 ∧ (algM R.M Fc).sem z ∉ Set.range (algebraMap K (AL R.M Fc))

lemma radConst_spec {a : α} {n : ℕ} (h : isRadical P.O Fc = some (a, n)) : NewConstSpec R Fc (radConst P a n) := by
  obtain ⟨hF, hn⟩ := isRadical_some R.M Fc h
  have hpos : 0 < n := hn ▸ (Fact.out : Irreducible (tp Fc)).natDegree_pos
  have key : ∀ z : AL R.M Fc, ∃ q : K[X], q.natDegree < n ∧ AdjoinRoot.mk (tp Fc) q = z := fun z ↦ by
    obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective z
    have hm : (tp Fc).Monic := Fact.out
    refine ⟨p %ₘ tp Fc, hn ▸ natDegree_modByMonic_lt p hm fun h1 ↦ ?_, ?_⟩
    · rw [h1] at hn; simp at hn; omega
    · exact AdjoinRoot.mk_eq_mk.2 ⟨-(p /ₘ tp Fc), by linear_combination modByMonic_add_div p (tp Fc)⟩
  have ha : 2 ≤ n → R.M.sem a ≠ 0 := fun h2 h0 ↦ by
    rw [h0, C_0, sub_zero] at hF
    have hi := (Fact.out : Irreducible (tp Fc))
    rw [hF] at hi
    exact not_irreducible_pow (by omega) hi
  have hl : R.M.sem (P.O.mul (P.O.deriv a) (P.O.inv (P.O.mul (P.O.natCast n) a))) = (R.M.sem a)′ / (n * R.M.sem a) := by
    rw [R.M.sem_mul, R.M.sem_inv, R.M.sem_mul, R.M.sem_deriv, R.M.sem_natCast, div_eq_mul_inv]
  have hg : ∀ i, R.M.sem (P.O.mul (P.O.natCast (i + 1)) (P.O.mul (P.O.deriv a) (P.O.inv (P.O.mul (P.O.natCast n) a)))) =
      ((i + 1 : ℕ) : K) * ((R.M.sem a)′ / (n * R.M.sem a)) := fun i ↦ by rw [R.M.sem_mul, hl, R.M.sem_natCast]
  rcases hr : radConst P a n with _ | z
  · intro z hz
    obtain ⟨q, hq, rfl⟩ := key z
    have hq0 : q = C (q.coeff 0) := by
      ext i
      rcases i with _ | i
      · simp
      · rw [coeff_C_succ]
        by_cases hi : i + 1 < n
        · have ha' : R.M.sem a ≠ 0 := ha (by omega)
          have h1 := (radical_const_iff R.M Fc hF hn ha' q hq).1 hz (i + 1)
          have h2 := List.findSome?_eq_none_iff.1 hr i (List.mem_range.2 (by omega))
          rw [Option.map_eq_none_iff] at h2
          have h3 := kerGen_spec R (P.O.mul (P.O.natCast (i + 1)) (P.O.mul (P.O.deriv a) (P.O.inv (P.O.mul (P.O.natCast n) a))))
          rw [h2] at h3
          exact h3 _ (by rw [hg]; exact h1)
        · exact coeff_eq_zero_of_natDegree_lt (by omega)
    exact ⟨q.coeff 0, by rw [hq0]; simp⟩
  · obtain ⟨i, hi, h2⟩ := List.exists_of_findSome?_eq_some hr
    obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.1 h2
    have hi := List.mem_range.1 hi
    have h3 := kerGen_spec R (P.O.mul (P.O.natCast (i + 1)) (P.O.mul (P.O.deriv a) (P.O.inv (P.O.mul (P.O.natCast n) a))))
    rw [hv] at h3
    obtain ⟨hv0, h3⟩ := h3
    have h4 := (h3 (R.M.sem v)).2 ⟨1, by simp, (one_mul _).symm⟩
    rw [hg] at h4
    have hz : (algM R.M Fc).sem (GPoly.monomial P.O (i + 1) v) = AdjoinRoot.mk (tp Fc) (C (R.M.sem v) * X ^ (i + 1)) := by
      rw [algM_sem, GPoly.toPoly_monomial]
    have hdeg : (C (R.M.sem v) * X ^ (i + 1)).natDegree < n := by rw [natDegree_C_mul_X_pow _ _ hv0]; omega
    refine ⟨?_, ?_⟩
    · have ha' : R.M.sem a ≠ 0 := ha (by omega)
      rw [hz, radical_const_iff R.M Fc hF hn ha' _ hdeg]
      intro j
      rw [coeff_C_mul_X_pow]
      split_ifs with hj
      · subst hj; exact h4
      · simp
    · rintro ⟨c, hc⟩
      have h5 : AdjoinRoot.mk (tp Fc) (C (R.M.sem v) * X ^ (i + 1) - C c) = 0 := by
        rw [map_sub, ← hz, ← hc, AdjoinRoot.mk_C, sub_eq_zero]; rfl
      have h6 := alg_min_poly R.M Fc _ (by
        rw [← hn]; exact (natDegree_sub_C (p := C (R.M.sem v) * X ^ (i + 1)) (a := c)).trans_lt hdeg) h5
      have h7 := congrArg (fun p ↦ p.coeff (i + 1)) h6
      simp at h7
      exact hv0 h7

variable {Y : ExtOps α} (hsol : PrdeCl R.M Y.sol)

include hsol in
/-- **`newConst` finds a new constant exactly when there is one.** -/
theorem newConst_spec : NewConstSpec R Fc (newConst P Y Fc) := by
  unfold newConst
  rcases hr : isRadical P.O Fc with _ | ⟨a, n⟩
  swap
  · exact radConst_spec R Fc hr
  simp only
  have hS := hsol Fc [] []
  rcases h : ((Y.sol Fc [] []).map Prod.snd).find? fun z ↦ !inBase P.O Fc z with _ | z
  · intro z hz
    obtain ⟨π, -, -, rfl⟩ := (hS.2 (fun _ ↦ 0) z (by simp)).1 (by simp [hz, sem_nil_alg])
    have h1 : ∀ p ∈ Finset.range (Y.sol Fc [] []).length, (algM R.M Fc).sem ((Y.sol Fc [] []).getD p ([], (P.O.algExt Fc).zero)).2 ∈
        (algebraMap K (AL R.M Fc)).fieldRange := fun p hp ↦ by
      have hp' := Finset.mem_range.1 hp
      rw [List.getD_eq_getElem _ _ hp']
      have := List.find?_eq_none.1 h _ (List.mem_map_of_mem (List.getElem_mem hp'))
      exact (inBase_iff R.M Fc _).1 (by simpa using this)
    exact Subfield.sum_mem (algebraMap K (AL R.M Fc)).fieldRange fun p hp ↦ Subfield.mul_mem _ (RingHom.mem_fieldRange_self _ (π p)) (h1 p hp)
  · obtain ⟨s, hs, rfl⟩ := List.mem_map.1 (List.mem_of_find?_eq_some h)
    refine ⟨by simpa [sem_nil_alg] using hS.sol hs, fun h1 ↦ ?_⟩
    have := List.find?_some h
    simp [(inBase_iff R.M Fc _).2 h1] at this

/-- What `rootKind` claims about a root of `F`. -/
def RootKindSpec : RootKind α → Prop
  | .old r => tp Fc = X - C (R.M.sem r)
  | .new => 2 ≤ (tp Fc).natDegree ∧ NoNewAlg R.M Fc
  | .const z m => ((algM R.M Fc).sem z)′ = 0 ∧ tp m = minpoly K ((algM R.M Fc).sem z) ∧ Irreducible (tp m) ∧ (tp m).Monic ∧
      2 ≤ (tp m).natDegree ∧ (∀ i, ((tp m).coeff i)′ = 0) ∧ ¬ NoNewAlg R.M Fc

include hsol in
/-- **`rootKind` is right.** -/
theorem rootKind_spec (hfac : FacCl R.M Y.fac) : RootKindSpec R Fc (rootKind P Y Fc) := by
  have hm : (tp Fc).Monic := Fact.out
  have hdeg := natDegree_eq_degOf R.M Fc hm.ne_zero
  unfold rootKind
  split_ifs with h1
  · show tp Fc = X - C (R.M.sem (P.O.neg (Fc.getD 0 P.O.zero)))
    rw [hm.eq_X_add_C (hdeg.trans h1), coeff_toPoly_sem, R.M.sem_neg, C_neg, sub_neg_eq_add]
  · have hc := newConst_spec R Fc hsol
    rcases h : newConst P Y Fc with _ | z <;> rw [h] at hc
    · exact ⟨by have := (Fact.out : Irreducible (tp Fc)).natDegree_pos; omega, hc⟩
    · obtain ⟨hz, hz'⟩ := hc
      have hint : IsIntegral K ((algM R.M Fc).sem z) := by
        have := (AdjoinRoot.powerBasis (Fact.out : Irreducible (tp Fc)).ne_zero).finite
        exact IsIntegral.of_finite _ _
      have hmp := minPolyC_spec R.M Fc hfac z
      refine ⟨hz, hmp, hmp ▸ minpoly.irreducible hint, hmp ▸ minpoly.monic hint, ?_, fun i ↦ ?_, fun hF ↦ hz' (hF _ hz)⟩
      · rw [hmp]; exact (minpoly.two_le_natDegree_iff hint).2 hz'
      · rw [hmp]; exact minpoly_coeff_deriv hint hz i

end Kind

end VerifiedRisch
