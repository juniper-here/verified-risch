import VerifiedRisch.R2DerivSolve
import VerifiedRisch.R2HermL
import VerifiedRisch.R2NormFinal

/-!
# The integrator on `L = K(t)(θ)`, with the log part as a hook (milestone 2, step 8(a))

`integrateL` puts the pieces of step 8(a) together for `f ∈ L`, `L = K(t)(θ)` a curve over a
level `K(t)` (`t′ = η` or `η t`):

1. `f` in the basis `w` of `normBasis` (`toW`): `f = Σ Aⱼ wⱼ / D`;
2. `hermiteL`: `f = Σ gᵢ′ + h + s`, `h` with a squarefree normal denominator, `s` the special
   part (over `tˢ` at an exponential level);
3. **the log part (hook)**: it is to propose log derivatives `v₁, …, v_r` (from the residues of
   `h` and of `s` at `t = 0` and above infinity) such that `f` is elementary exactly when
   `f = Z′ + Σ cᵢ vᵢ` for some `Z ∈ L` and constants `cᵢ`. That is steps 6d–6e and T4 for a
   curve over a tower level, not built yet; `integrateL` takes the `vᵢ` as an argument `vs`;
4. `derivSolve` on `(h + s, −v₁, …, −v_r)`: `Z` and the `cᵢ`, by the Risch equation on the curve
   with the level's oracle (`XLevel.curveRde`).

* `integrateL_sound`: an answer `(G, c)` is an antiderivative, `f = G′ + Σ cᵢ vᵢ` with constant
  `cᵢ`, for any oracle.
* `integrateL_complete`: with the oracle of a level of a tower (`XLevel`), if
  `f = Z′ + Σ cᵢ vᵢ` for some `Z ∈ L` and constants `cᵢ`, then `integrateL` answers. With
  `vs = []` this decides whether `∫ f ∈ L`. The inverse check `integrateL` runs passes on a
  separable curve (`invOk_of_sep`), so this takes no hypothesis on it.

What is missing for `IntSpec` on `L` (a `nonElem` answer) is the hook's contract: that the `vs`
it proposes cover every elementary antiderivative (Liouville's theorem on `L` with the residues
and the torsion test).
-/

open Polynomial Differential

set_option linter.unusedSectionVars false

namespace VerifiedRisch.R2

open GPoly Ech

variable {α : Type*} (O : COps α)

/-- `−g`. -/
def negEl (g : El α) : El α := (g.1, rSmul O [O.neg O.one] g.2)

/-- `Σ xᵢ`, as an element. -/
def elSum (xs : List (El α)) : El α := xs.foldl (elAdd O) ([O.one], [])

/-- The rational part of `hermiteL` as one element, `Σ Bᵢ w / Vᵢ^mᵢ` (parts with a zero
denominator, which `hermite` does not produce, are dropped). -/
def ratPart (o : Ord α) (gs : List (GPoly α × Row α)) : El α :=
  elSum O ((gs.filter fun g ↦ !GPoly.isZero O g.1).map (ofW O o))

/-- **The integrator on `L` with the log part as a hook**: `some (G, c)` with
`f = G′ + Σ cᵢ vᵢ`, or `none`. `vs` is what the log part proposes (`[]` until it is built). -/
def integrateL (n : ℕ) (fs : Row α) (P : RischOps α)
    (orc : ℕ → Row α → Ord α → List ℤ → α → List (List α) → List (List α) × List (List α))
    (exp : Bool) (η : α) (f : El α) (vs : List (El α)) : Option (El α × List α) :=
  match normBasis P.O n fs with
  | none => none
  | some (o, e) =>
    if invOk P.O n fs ([P.O.one], fYRow P.O n fs) then
      let q := toW P.O n o f
      let r := hermiteL P.O n fs exp η o q.2 q.1
      let rem := elAdd P.O (ofW P.O o (r.2.1.2, r.2.1.1)) (ofW P.O o (r.2.2.2, r.2.2.1))
      match derivSolve n fs P (orc n fs o e) exp η o e (rem :: vs.map (negEl P.O)) with
      | some (Z, cs) => some (elAdd P.O (ratPart P.O o r.1) Z, cs.tail)
      | none => none
    else none

section Sound

variable {O} {K : Type*} [Field K] [Differential K] (M : CField α K O)
  {L : Type*} [Field L] [Algebra K[X] L] [FaithfulSMul K[X] L] [Differential L] (θ : L) (k : ℕ)

local notation "tp" => GPoly.toPoly M
local notation "alg" => algebraMap K[X] L

omit [Field K] [Differential K] [Field L] [Algebra K[X] L] [FaithfulSMul K[X] L] [Differential L] in
lemma getD_tail' {β : Type*} (l : List β) (i : ℕ) (d : β) : l.tail.getD i d = l.getD (i + 1) d := by
  cases l <;> simp

lemma negEl_spec (g : El α) (hg : ElOk M k g) :
    ElOk M k (negEl O g) ∧ esem M θ k (negEl O g) = -esem M θ k g :=
  ⟨negEl_ok M k g hg, esem_negEl M θ k g⟩

omit [FaithfulSMul K[X] L] [Differential L] in
lemma esem_zeroEl : esem M θ k (([O.one], []) : El α) = 0 := by
  simp [esem, VerifiedRisch.R2.ev, rsem, Ech.ent]

lemma elSum_spec (xs : List (El α)) (hxs : ∀ x ∈ xs, ElOk M k x) :
    ElOk M k (elSum O xs) ∧ esem M θ k (elSum O xs) = (xs.map (esem M θ k)).sum := by
  have key : ∀ (acc : El α), ElOk M k acc → ∀ xs : List (El α), (∀ x ∈ xs, ElOk M k x) →
      ElOk M k (xs.foldl (elAdd O) acc) ∧
        esem M θ k (xs.foldl (elAdd O) acc) = esem M θ k acc + (xs.map (esem M θ k)).sum := by
    intro acc hacc xs
    induction xs generalizing acc with
    | nil => intro _; simp [hacc]
    | cons x xs ih =>
      intro hx
      obtain ⟨h1, h2⟩ := elAdd_spec M θ k acc x hacc (hx x (by simp))
      obtain ⟨h3, h4⟩ := ih _ h1 fun y hy ↦ hx y (by simp [hy])
      refine ⟨h3, ?_⟩
      rw [List.foldl_cons, h4, h2, List.map_cons, List.sum_cons]; ring
  have h0 : ElOk M k (([O.one], []) : El α) :=
    ⟨by simp [M.sem_one], fun j _ ↦ by simp [rsem, Ech.ent]⟩
  obtain ⟨h1, h2⟩ := key _ h0 xs hxs
  exact ⟨h1, by rw [elSum, h2, esem_zeroEl, zero_add]⟩

/-- `ofW o (q, c)` is `hsem (c, q)`. -/
lemma esem_ofW_hsem (o : Ord α) (hl : o.2.length = k + 1) (ho : tp o.1 ≠ 0) (q : GPoly α)
    (c : Row α) (hq : tp q ≠ 0) :
    esem M θ k (ofW O o (q, c)) = hsem M θ k o (c, q) := by
  have h := esem_ofW M (θ := θ) o hl q c hq ho
  have hne : alg (tp q) ≠ 0 :=
    (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective K[X] L)).2 hq
  rw [hsem, eq_div_iff hne, h]

lemma ratPart_spec (o : Ord α) (hl : o.2.length = k + 1)
    (hs : ∀ r ∈ o.2, rsem M r ∈ supp (k + 1)) (ho : tp o.1 ≠ 0) (gs : List (GPoly α × Row α)) :
    ElOk M k (ratPart O o gs) ∧ (esem M θ k (ratPart O o gs))′ = (gs.map (gsem M θ k o)).sum := by
  have hok : ∀ x ∈ (gs.filter fun g ↦ !GPoly.isZero O g.1).map (ofW O o), ElOk M k x := by
    intro x hx
    obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hx
    have := (List.mem_filter.1 hg).2
    refine ofW_ok M k o hs ho _ _ fun h0 ↦ ?_
    simp [(GPoly.isZero_iff M _).2 h0] at this
  obtain ⟨h1, h2⟩ := elSum_spec M θ k _ hok
  refine ⟨h1, ?_⟩
  rw [ratPart, h2]
  clear h1 h2 hok
  induction gs with
  | nil => simp
  | cons g gs ih =>
    by_cases hz : GPoly.isZero O g.1 = true
    · have h0 : tp g.1 = 0 := (GPoly.isZero_iff M _).1 hz
      have hg0 : gsem M θ k o g = 0 := by simp [gsem, h0]
      simp only [List.filter_cons, hz, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        List.map_cons, List.sum_cons, hg0, zero_add]
      exact ih
    · have h0 : tp g.1 ≠ 0 := fun h ↦ hz ((GPoly.isZero_iff M _).2 h)
      simp only [List.filter_cons, hz, Bool.not_false, ↓reduceIte, List.map_cons,
        List.sum_cons, Derivation.map_add]
      rw [ih, esem_ofW_hsem M θ k o hl ho _ _ h0]
      rfl

variable [CharZero K] (F : Type*) [Field F] [Algebra K[X] F] [IsFractionRing K[X] F]
  [Algebra F L] [IsScalarTower K[X] F L] [Algebra.IsSeparable F L] [FiniteDimensional F L]

include F in
/-- The integral closure of `K[t]` in `L` is a Dedekind domain, finite over `K[t]`, with
fraction field `L`: the instances `hermite_spec` asks for. -/
lemma intClosure_insts :
    IsDedekindDomain (integralClosure K[X] L) ∧ Module.Finite K[X] (integralClosure K[X] L) ∧
      IsFractionRing (integralClosure K[X] L) L :=
  ⟨integralClosure.isDedekindDomain K[X] F L,
    IsIntegralClosure.finite K[X] F L (integralClosure K[X] L),
    integralClosure.isFractionRing_of_finite_extension F L⟩

/-- What `integrateL` computes once `normBasis` and the inverse check have passed. -/
lemma integrateL_eq {P : RischOps α} (n : ℕ) (fs : Row α)
    (orc : ℕ → Row α → Ord α → List ℤ → α → List (List α) → List (List α) × List (List α))
    (exp : Bool) (η : α) (f : El α) (vs : List (El α)) {o : Ord α} {e : List ℤ}
    (hnb : normBasis P.O n fs = some (o, e))
    (hinv : invOk P.O n fs ([P.O.one], fYRow P.O n fs) = true) :
    integrateL n fs P orc exp η f vs =
      let q := toW P.O n o f
      let r := hermiteL P.O n fs exp η o q.2 q.1
      let rem := elAdd P.O (ofW P.O o (r.2.1.2, r.2.1.1)) (ofW P.O o (r.2.2.2, r.2.2.1))
      match derivSolve n fs P (orc n fs o e) exp η o e (rem :: vs.map (negEl P.O)) with
      | some (Z, cs) => some (elAdd P.O (ratPart P.O o r.1) Z, cs.tail)
      | none => none := by
  simp only [integrateL, hnb, hinv, ite_true]

/-- **`integrateL` is sound**: an answer `(G, c)` is an antiderivative with logs,
`f = G′ + Σ cᵢ vᵢ` with constant `cᵢ`, whatever the oracle. -/
theorem integrateL_sound {P : RischOps α} (hPO : P.O = O) {fs : Row α} (S : Setup M θ k fs)
    (hsp : ⊤ ≤ Submodule.span F (Set.range fun i : Fin (k + 1) ↦ θ ^ (i : ℕ)))
    (orc : ℕ → Row α → Ord α → List ℤ → α → List (List α) → List (List α) × List (List α))
    (exp : Bool) (η : α)
    (hD : ∀ p : K[X], (alg p)′ = alg (implicitDeriv (tp (ktW O exp η)) p))
    (hW : NoNewConst (tp (ktW O exp η)))
    (f : El α) (hf : ElOk M k f) (vs : List (El α)) (hvs : ∀ v ∈ vs, ElOk M k v)
    {G : El α} {cs : List α} (h : integrateL (k + 1) fs P orc exp η f vs = some (G, cs)) :
    ElOk M k G ∧ cs.length = vs.length ∧ (∀ i, (M.sem (cs.getD i O.zero))′ = 0) ∧
      esem M θ k f = (esem M θ k G)′ + ∑ i ∈ Finset.range vs.length,
        alg (C (M.sem (cs.getD i O.zero))) * esem M θ k (vs.getD i ([], [])) := by
  subst hPO
  obtain ⟨iD, iF, iFr⟩ := intClosure_insts (K := K) (L := L) F
  obtain ⟨o, e, hnb, hd, -, ⟨hl, hs⟩, hint, hli, -⟩ := normBasis_spec F S hsp
  unfold integrateL at h
  rw [hnb] at h
  simp only at h
  split_ifs at h with hinv
  have hdet := det_ne_zero_of_li M hl hs hd hli
  set q := toW P.O (k + 1) o f with hq
  obtain ⟨hq0, hqf⟩ := toW_spec' M (θ := θ) hl hs hd hdet f hf
  obtain ⟨hid, hD0, -, -, hs0, -, -⟩ := hermiteL_spec M θ k fs S.hfs S.hθ exp η hD hW hinv hl hs
    hd hli hint q.2 q.1 hq0
  set r := hermiteL P.O (k + 1) fs exp η o q.2 q.1 with hr
  set rem := elAdd P.O (ofW P.O o (r.2.1.2, r.2.1.1)) (ofW P.O o (r.2.2.2, r.2.2.1)) with hrem
  obtain ⟨hrem1, hrem2⟩ := elAdd_spec M θ k _ _ (ofW_ok M k o hs hd _ _ hD0)
    (ofW_ok M k o hs hd _ _ hs0)
  rw [esem_ofW_hsem M θ k o hl hd _ _ hD0, esem_ofW_hsem M θ k o hl hd _ _ hs0] at hrem2
  rcases hds : derivSolve (k + 1) fs P (orc (k + 1) fs o e) exp η o e
    (rem :: vs.map (negEl P.O)) with _ | ⟨Z, cs'⟩
  · rw [hds] at h; simp at h
  rw [hds] at h
  simp only [Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  have hgs : ∀ g ∈ rem :: vs.map (negEl P.O), ElOk M k g := by
    intro g hg
    rcases List.mem_cons.1 hg with rfl | hg
    · exact hrem1
    · obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hg
      exact negEl_ok M k v (hvs v hv)
  obtain ⟨hZ1, hZlen, hZ0, hZc, hZ⟩ := derivSolve_sound M θ k rfl fs _ exp η o e _ S.hfs S.hθ
    hD hinv hl hs hd hli hgs hds
  obtain ⟨hR1, hR2⟩ := ratPart_spec M θ k o hl hs hd r.1
  obtain ⟨hG1, hG2⟩ := elAdd_spec M θ k _ _ hR1 hZ1
  have hlen : (rem :: vs.map (negEl P.O)).length = vs.length + 1 := by simp
  refine ⟨hG1, by simp [hZlen], fun i ↦ ?_, ?_⟩
  · rw [getD_tail']
    exact hZc (i + 1)
  · have hf' : esem M θ k f = hsem M θ k o (q.2, q.1) := by
      have hne : algebraMap K[X] L (GPoly.toPoly M q.1) ≠ 0 :=
        (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective K[X] L)).2 hq0
      rw [hsem, eq_div_iff hne, hqf]
    rw [hlen, Finset.sum_range_succ'] at hZ
    simp only [List.getD_cons_zero, List.getD_cons_succ, hZ0, map_one, one_mul] at hZ
    have hrem2' : esem M θ k rem = hsem M θ k o r.2.1 + hsem M θ k o r.2.2 := hrem2
    rw [hf', hid, hG2, Derivation.map_add, hR2, hZ, hrem2']
    have hneg : ∀ i ∈ Finset.range vs.length,
        algebraMap K[X] L (C (M.sem (cs'.getD (i + 1) P.O.zero))) *
          esem M θ k ((vs.map (negEl P.O)).getD i ([], [])) =
        -(algebraMap K[X] L (C (M.sem (cs'.tail.getD i P.O.zero))) * esem M θ k (vs.getD i ([], []))) := by
      intro i hi
      have hi' : i < vs.length := Finset.mem_range.1 hi
      rw [List.getD_eq_getElem (vs.map (negEl P.O)) ([], []) (by simpa using hi'),
        List.getElem_map, (negEl_spec M θ k _ (hvs _ (List.getElem_mem hi'))).2,
        List.getD_eq_getElem vs ([], []) hi', getD_tail']
      ring
    rw [Finset.sum_congr rfl hneg, Finset.sum_neg_distrib]
    ring

end Sound

section CompleteX

variable (T : XLevel) {L : Type} [Field L] [Differential L] [Algebra T.K[X] L]
  [FaithfulSMul T.K[X] L] [Algebra T.K L] [IsScalarTower T.K T.K[X] L]
  (F : Type) [Field F] [Algebra T.K[X] F] [IsFractionRing T.K[X] F] [Algebra F L]
  [IsScalarTower T.K[X] F L] [Algebra.IsSeparable F L] [FiniteDimensional F L]
  {θ : L} {k : ℕ}

local notation "tp" => GPoly.toPoly T.R.M

/-- `c₀ = 1`, then the `cᵢ`. -/
def consOne {K : Type*} [One K] (c : ℕ → K) : ℕ → K
  | 0 => 1
  | i + 1 => c i

/-- **`integrateL` is complete on a curve over a level of a tower**: with the level's oracle, if
`f = Z′ + Σ cᵢ vᵢ` for some `Z ∈ L` and constants `cᵢ`, `integrateL` answers (and by
`integrateL_sound` its answer is such an antiderivative). With `vs = []` it decides whether
`∫ f ∈ L`. -/
theorem integrateL_complete {fs : Row T.α} (S : Setup T.R.M θ k fs)
    (hsp : ⊤ ≤ Submodule.span F (Set.range fun i : Fin (k + 1) ↦ θ ^ (i : ℕ)))
    (exp : Bool) (η : T.α)
    (hD : ∀ p : T.K[X], (algebraMap T.K[X] L p)′ =
      algebraMap T.K[X] L (implicitDeriv (tp (ktW T.P.O exp η)) p))
    (hW : NoNewConst (tp (ktW T.P.O exp η))) (hηok : exp = true → T.R.ldrOk (T.R.M.sem η))
    (f : El T.α) (hf : ElOk T.R.M k f) (vs : List (El T.α)) (hvs : ∀ v ∈ vs, ElOk T.R.M k v)
    (Z : L) (c : ℕ → T.K) (hc : ∀ i < vs.length, (c i)′ = 0)
    (hZ : esem T.R.M θ k f = Z′ + ∑ i ∈ Finset.range vs.length,
      algebraMap T.K[X] L (C (c i)) * esem T.R.M θ k (vs.getD i ([], []))) :
    (integrateL (k + 1) fs T.P (T.orc exp η) exp η f vs).isSome := by
  obtain ⟨iD, iF, iFr⟩ := intClosure_insts (K := T.K) (L := L) F
  have : NzUnit T.K L := nzUnit_field
  have hinv := invOk_of_sep T.R.M F S
  obtain ⟨o, e, hnb, hd, -, ⟨hl, hs⟩, hint, hli, -⟩ := normBasis_spec F S hsp
  rw [integrateL_eq (k + 1) fs (T.orc exp η) exp η f vs hnb hinv]
  simp only
  have hdet := det_ne_zero_of_li T.R.M hl hs hd hli
  set q := toW T.P.O (k + 1) o f with hq
  obtain ⟨hq0, hqf⟩ := toW_spec' T.R.M (θ := θ) hl hs hd hdet f hf
  obtain ⟨hid, hD0, -, -, hs0, -, -⟩ := hermiteL_spec T.R.M θ k fs S.hfs S.hθ exp η hD hW hinv
    hl hs hd hli hint q.2 q.1 hq0
  set r := hermiteL T.P.O (k + 1) fs exp η o q.2 q.1 with hr
  set rem := elAdd T.P.O (ofW T.P.O o (r.2.1.2, r.2.1.1)) (ofW T.P.O o (r.2.2.2, r.2.2.1))
    with hrem
  obtain ⟨hrem1, hrem2⟩ := elAdd_spec T.R.M θ k _ _ (ofW_ok T.R.M k o hs hd _ _ hD0)
    (ofW_ok T.R.M k o hs hd _ _ hs0)
  rw [esem_ofW_hsem T.R.M θ k o hl hd _ _ hD0, esem_ofW_hsem T.R.M θ k o hl hd _ _ hs0] at hrem2
  obtain ⟨-, hR2⟩ := ratPart_spec T.R.M θ k o hl hs hd r.1
  have hgs : ∀ g ∈ rem :: vs.map (negEl T.P.O), ElOk T.R.M k g := by
    intro g hg
    rcases List.mem_cons.1 hg with rfl | hg
    · exact hrem1
    · obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hg
      exact negEl_ok T.R.M k v (hvs v hv)
  have hf' : esem T.R.M θ k f = hsem T.R.M θ k o (q.2, q.1) := by
    have hne : algebraMap T.K[X] L (tp q.1) ≠ 0 :=
      (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective T.K[X] L)).2 hq0
    rw [hsem, eq_div_iff hne, hqf]
  have hZ0 : (Z - esem T.R.M θ k (ratPart T.P.O o r.1))′ =
      ∑ m ∈ Finset.range (rem :: vs.map (negEl T.P.O)).length,
        algebraMap T.K[X] L (C (consOne c m)) *
          esem T.R.M θ k ((rem :: vs.map (negEl T.P.O)).getD m ([], [])) := by
    have hlen : (rem :: vs.map (negEl T.P.O)).length = vs.length + 1 := by simp
    rw [hlen, Finset.sum_range_succ']
    simp only [consOne, List.getD_cons_zero, List.getD_cons_succ, map_one, one_mul]
    have hneg : ∀ i ∈ Finset.range vs.length,
        algebraMap T.K[X] L (C (c i)) * esem T.R.M θ k ((vs.map (negEl T.P.O)).getD i ([], [])) =
        -(algebraMap T.K[X] L (C (c i)) * esem T.R.M θ k (vs.getD i ([], []))) := by
      intro i hi
      have hi' : i < vs.length := Finset.mem_range.1 hi
      rw [List.getD_eq_getElem (vs.map (negEl T.P.O)) ([], []) (by simpa using hi'),
        List.getElem_map, (negEl_spec T.R.M θ k _ (hvs _ (List.getElem_mem hi'))).2,
        List.getD_eq_getElem vs ([], []) hi']
      ring
    have hrem2' : esem T.R.M θ k rem = hsem T.R.M θ k o r.2.1 + hsem T.R.M θ k o r.2.2 := hrem2
    rw [Finset.sum_congr rfl hneg, Finset.sum_neg_distrib, Derivation.map_sub, hR2, hrem2']
    have h1 := hZ
    rw [hf', hid] at h1
    linear_combination -h1
  have hc' : ∀ m < (rem :: vs.map (negEl T.P.O)).length, (consOne c m)′ = 0 := by
    intro m hm
    rcases m with _ | i
    · simp [consOne]
    · exact hc i (by simpa using hm)
  have hsome := derivSolve_complete T F S hsp exp η o e hnb _ hD hW hηok hgs (by simp)
    _ (consOne c) rfl hc' hZ0
  rcases hds : derivSolve (k + 1) fs T.P (T.orc exp η (k + 1) fs o e) exp η o e
    (rem :: vs.map (negEl T.P.O)) with _ | ⟨Z', cs⟩
  · rw [hds] at hsome; simp at hsome
  · simp

end CompleteX

end VerifiedRisch.R2
