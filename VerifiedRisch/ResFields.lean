import VerifiedRisch.FinExt
import VerifiedRisch.MixNull
import VerifiedRisch.R2PrimEltSpec
import VerifiedRisch.R2CurveSem

/-!
# The residue fields of a finite algebra

`resFields O fac n c one`: `A` an algebra of dimension `n` over `K` with the multiplication table `c`, not necessarily reduced.
The nilradical `N` is the kernel of the trace form (characteristic zero), found by `linNull`. The vectors of `constNullIdx` have `1` at one
free index and `0` at the other free indices, so the basis vectors with non-free index are a basis of `A/N`, and the others are rewritten in it.
The table of `A/N` has a primitive element `v` with squarefree characteristic polynomial `m` (`primElt`), so `A/N ≅ K[Y]/(m)`. The residue
fields are `K[Y]/(q)` for the factors `q` of `m`, each once.
-/

open Polynomial Differential

namespace VerifiedRisch

set_option linter.unusedSectionVars false

variable {α : Type*}

namespace ResF

/-- `Tr(bₚ) = Σₗ c[p][l][l]`. -/
def trVec (O : COps α) (n : ℕ) (c : List (List (List α))) : List α :=
  (List.range n).map fun p ↦ R2.sumA O (fun l ↦ ((c.getD p []).getD l []).getD l O.zero) n

/-- Row `i` of the trace form: entry `k` is `Tr(bₖ bᵢ) = Σₚ c[k][i][p] Tr(bₚ)`. -/
def trRows (O : COps α) (n : ℕ) (c : List (List (List α))) : List (List α) :=
  (List.range n).map fun i ↦ (List.range n).map fun k ↦
    R2.sumA O (fun p ↦ O.mul (((c.getD k []).getD i []).getD p O.zero) ((trVec O n c).getD p O.zero)) n

/-- A spanning list of the nilradical, each vector with its free index. -/
def nilIdx (O : COps α) (n : ℕ) (c : List (List (List α))) : List (ℕ × List α) :=
  constNullIdx (zeroDeriv O) n (trRows O n c)

/-- The indices that are not free. -/
def keptIdx (O : COps α) (n : ℕ) (c : List (List (List α))) : List ℕ :=
  (List.range n).filter fun l ↦ !((nilIdx O n c).map Prod.fst).contains l

/-- The coordinates in the basis of `A/N` of the image of the element with coordinates `x`. -/
def redC (O : COps α) (n : ℕ) (c : List (List (List α))) (x : List α) : List α :=
  (keptIdx O n c).map fun k ↦ O.add (x.getD k O.zero) (O.neg (R2.sumA O (fun p ↦
    O.mul (x.getD ((nilIdx O n c).getD p (0, [])).1 O.zero) (((nilIdx O n c).getD p (0, [])).2.getD k O.zero))
      (nilIdx O n c).length))

/-- The table of `A/N`. -/
def redTab (O : COps α) (n : ℕ) (c : List (List (List α))) : List (List (List α)) :=
  (keptIdx O n c).map fun ks ↦ (keptIdx O n c).map fun kt ↦ redC O n c ((c.getD ks []).getD kt [])

/-- The coordinates of `Σₖ hₖ vᵏ` (`one` the unit). -/
def evalAt (O : COps α) (n : ℕ) (c : List (List (List α))) (one v : List α) (h : GPoly α) : List α :=
  (List.range n).map fun l ↦ R2.sumA O (fun k ↦ O.mul (h.getD k O.zero)
    (((List.range k).foldl (fun p _ ↦ R2.rMul O n c p v) one).getD l O.zero)) h.length

/-- The element of `A` with the coordinates `e` at the kept indices and `0` at the free ones. -/
def liftC (O : COps α) (n : ℕ) (c : List (List (List α))) (e : List α) : List α :=
  (List.range n).map fun l ↦ R2.sumA O (fun s ↦ if (keptIdx O n c).getD s 0 = l then e.getD s O.zero else O.zero)
    (keptIdx O n c).length

/-- `s (m/q)` with `s (m/q) ≡ 1` modulo `q`. -/
def idemP (O : COps α) (m q : GPoly α) : GPoly α :=
  GPoly.mul O (GPoly.smul O (O.inv (GPoly.lead O (GPoly.trim O (GPoly.egcd O (GPoly.div O m q) q).1)))
    (GPoly.egcd O (GPoly.div O m q) q).2.1) (GPoly.div O m q)

/-- Whether two polynomial codes are equal (the zero test on the difference). -/
def eqP (O : COps α) (p q : GPoly α) : Bool := (GPoly.trim O (GPoly.sub O p q)).isEmpty

/-- Each polynomial once. -/
def dedupP (O : COps α) (l : List (GPoly α)) : List (GPoly α) :=
  l.foldr (fun p acc ↦ p :: acc.filter fun q ↦ !eqP O p q) []

section Alg

variable (K : Type*) [Field K] [CharZero K] (A : Type*) [CommRing A] [Algebra K A] [FiniteDimensional K A]

omit [CharZero K] [FiniteDimensional K A] in
/-- A nilpotent element has trace `0`. -/
lemma trace_eq_zero_of_isNilpotent {z : A} (hz : IsNilpotent z) : Algebra.trace K A z = 0 := by
  have h := LinearMap.isNilpotent_trace_of_isNilpotent (R := K) (M := A) (hz.map (Algebra.lmul K A))
  exact (IsNilpotent.eq_zero h : _)

/-- **The nilradical is the kernel of the trace form** (characteristic zero). -/
lemma isNilpotent_of_trace (x : A) (h : ∀ y : A, Algebra.trace K A (x * y) = 0) : IsNilpotent x := by
  classical
  set f := Algebra.lmul K A x with hf
  obtain ⟨N, hc, hN1⟩ := ((f.eventually_isCompl_ker_pow_range_pow).and (Filter.eventually_ge_atTop 1)).exists
  have hpow : f ^ N = Algebra.lmul K A (x ^ N) := by rw [hf, map_pow]
  have h1 : (1 : A) ∈ LinearMap.ker (f ^ N) ⊔ LinearMap.range (f ^ N) := by
    rw [hc.sup_eq_top]; exact Submodule.mem_top
  obtain ⟨a, ha, e, he, hae⟩ := Submodule.mem_sup.1 h1
  rw [LinearMap.mem_ker, hpow, Algebra.coe_lmul_eq_mul, LinearMap.mul_apply'] at ha
  obtain ⟨y, hy⟩ := he
  rw [hpow, Algebra.coe_lmul_eq_mul, LinearMap.mul_apply'] at hy
  have hea : e * a = 0 := by rw [← hy]; linear_combination y * ha
  have hidem : e * e = e := by
    have : e = e * (a + e) := by rw [hae, mul_one]
    linear_combination -this - hea
  have hte : Algebra.trace K A e = 0 := by
    rw [← hy, show x ^ N * y = x * (x ^ (N - 1) * y) by
      rw [← mul_assoc, ← pow_succ']; congr 2; omega]
    exact h _
  have hidem' : IsIdempotentElem (Algebra.lmul K A e) := by
    have hid : IsIdempotentElem e := hidem
    exact hid.map (Algebra.lmul K A)
  have htr : LinearMap.trace K A (Algebra.lmul K A e) = 0 := hte
  have he0 : Algebra.lmul K A e = 0 := (LinearMap.IsIdempotentElem.trace_eq_zero_iff hidem').1 htr
  have : e = 0 := by simpa using congrArg (fun g ↦ g 1) he0
  rw [this, add_zero] at hae
  exact ⟨N, by rw [← mul_one (x ^ N), ← hae]; exact ha⟩

end Alg

section Spec

variable {O : COps α} {K : Type*} [Field K] [Differential K] [CharZero K] (M : CField α K O)
  {A : Type*} [CommRing A] [Algebra K A] {n : ℕ} (b : Module.Basis (Fin n) K A)

/-- The coordinates of `x` as a function on `ℕ`. -/
noncomputable def coord (x : A) : ℕ → K := fun k ↦ if h : k < n then b.repr x ⟨k, h⟩ else 0

omit [Differential K] [CharZero K] in
lemma trace_expand (x : A) :
    Algebra.trace K A x = ∑ p : Fin n, b.repr x p * Algebra.trace K A (b p) := by
  conv_lhs => rw [← b.sum_repr x]
  simp only [map_sum, map_smul, smul_eq_mul]

variable {M b} {c : List (List (List α))} (hc : R2.IsTable M n b c)
include hc

lemma sem_trVec (p : Fin n) :
    M.sem ((trVec O n c).getD p O.zero) = Algebra.trace K A (b p) := by
  classical
  rw [trVec, getD_range_map' _ _ _ _ p.2, R2.sem_sumA, Algebra.trace_eq_matrix_trace b, Matrix.trace,
    ← Fin.sum_univ_eq_sum_range (fun l ↦ M.sem (((c.getD p []).getD l []).getD l O.zero)) n]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [hc p l l, Matrix.diag_apply, Algebra.leftMulMatrix_eq_repr_mul]

lemma sem_trRows (i k : Fin n) :
    M.sem (((trRows O n c).getD i []).getD k O.zero) = Algebra.trace K A (b k * b i) := by
  classical
  rw [trRows, getD_range_map' _ _ _ _ i.2, getD_range_map' _ _ _ _ k.2, R2.sem_sumA,
    ← Fin.sum_univ_eq_sum_range (fun p ↦ M.sem (O.mul (((c.getD k []).getD i []).getD p O.zero)
      ((trVec O n c).getD p O.zero))) n, trace_expand b (b k * b i)]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [M.sem_mul, hc k i p, sem_trVec hc p]

lemma rapp_trRows (i : Fin n) (x : A) :
    rapp M n ((trRows O n c).getD i []) (coord b x) = Algebra.trace K A (x * b i) := by
  classical
  rw [rapp, ← Fin.sum_univ_eq_sum_range (fun k ↦ M.sem (((trRows O n c).getD i []).getD k O.zero) *
    coord b x k) n]
  conv_rhs => rw [← b.sum_repr x]
  simp only [Finset.sum_mul, map_sum, smul_mul_assoc, map_smul, smul_eq_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [sem_trRows hc, coord]
  simp only [k.2, ↓reduceDIte]
  rw [mul_comm]

variable [Module.Finite K A]

/-- **The nilradical is the solution space of the trace rows.** -/
lemma isNilpotent_iff_rows (x : A) :
    IsNilpotent x ↔ ∀ ρ ∈ trRows O n c, rapp M n ρ (coord b x) = 0 := by
  classical
  have hmem : ∀ ρ ∈ trRows O n c, ∃ i : Fin n, ρ = (trRows O n c).getD i [] := fun ρ hρ ↦ by
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hρ
    refine ⟨⟨i, List.mem_range.1 hi⟩, ?_⟩
    rw [trRows, getD_range_map' _ _ _ _ (List.mem_range.1 hi)]
  constructor
  · intro hx ρ hρ
    obtain ⟨i, rfl⟩ := hmem ρ hρ
    rw [rapp_trRows hc]
    exact trace_eq_zero_of_isNilpotent K A ((Commute.all x (b i)).isNilpotent_mul_right hx)
  · intro h
    refine isNilpotent_of_trace K A x fun y ↦ ?_
    rw [← b.sum_repr y]
    simp only [Finset.mul_sum, map_sum, mul_smul_comm, map_smul]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [← rapp_trRows hc, h _ (by
      rw [trRows]; exact List.mem_map.2 ⟨i, List.mem_range.2 i.2, by
        rw [getD_range_map' _ _ _ _ i.2]⟩)]
    simp

omit hc in
/-- The element with coordinates `x` (at the places below `n`). -/
lemma coord_eltB (v : List α) (k : ℕ) (hk : k < n) :
    coord b (R2.eltB M n b v) k = M.sem (v.getD k O.zero) := by
  rw [coord]
  simp only [hk, ↓reduceDIte, R2.eltB, map_sum, map_smul, Finsupp.coe_finsetSum, Finset.sum_apply,
    Finsupp.smul_apply, Module.Basis.repr_self, smul_eq_mul, Finsupp.single_apply]
  rw [Finset.sum_eq_single ⟨k, hk⟩]
  · simp
  · intro j _ hj
    simp [hj, Ne.symm hj]
  · simp

/-- **The free vectors are nilpotent elements.** -/
lemma nilpotent_nilIdx (v : ℕ × List α) (hv : v ∈ nilIdx O n c) : IsNilpotent (R2.eltB M n b v.2) := by
  rw [isNilpotent_iff_rows hc]
  intro ρ hρ
  have := (linNull_spec M n (trRows O n c)).1 v.2 (List.mem_map.2 ⟨v, hv, rfl⟩) ρ hρ
  rw [← this, rapp, rapp]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [coord_eltB (M := M) (b := b) v.2 k (Finset.mem_range.1 hk)]
  rfl

omit hc [Module.Finite K A] in
lemma linNull_getD (l : ℕ) :
    (linNull O n (trRows O n c)).getD l [] = ((nilIdx O n c).getD l (0, [])).2 := by
  by_cases hl : l < (nilIdx O n c).length
  · rw [linNull, constNull, List.getD_eq_getElem _ _ (by simpa [nilIdx] using hl),
      List.getD_eq_getElem _ _ hl]
    simp [nilIdx]
  · rw [List.getD_eq_default _ _ (by simpa [linNull, constNull, nilIdx] using hl),
      List.getD_eq_default _ _ (not_lt.1 hl)]

/-- **The free vectors span the nilradical.** -/
lemma nilIdx_span (x : A) (hx : IsNilpotent x) : ∃ z : ℕ → K, ∀ k < n,
    coord b x k = ∑ l ∈ Finset.range (nilIdx O n c).length,
      z l * vec M ((nilIdx O n c).getD l (0, [])).2 k := by
  obtain ⟨z, hz⟩ := (linNull_spec M n (trRows O n c)).2 (coord b x) ((isNilpotent_iff_rows hc x).1 hx)
  refine ⟨z, fun k hk ↦ ?_⟩
  rw [hz k hk, bval]
  have hlen : (linNull O n (trRows O n c)).length = (nilIdx O n c).length := by simp [linNull, constNull, nilIdx]
  rw [hlen]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  rw [linNull_getD]

end Spec

section Index

variable (O : COps α) (n : ℕ) (c : List (List (List α)))

/-- The free index of the `p`-th vector. -/
def fr (p : ℕ) : ℕ := ((nilIdx O n c).getD p (0, [])).1

/-- The `s`-th kept index. -/
def kp (s : ℕ) : ℕ := (keptIdx O n c).getD s 0

lemma free_nodup : ((nilIdx O n c).map Prod.fst).Nodup :=
  (constNullIdx_lt (O := zeroDeriv O) n (trRows O n c)).1.imp Nat.ne_of_lt

lemma fr_lt {p : ℕ} (hp : p < (nilIdx O n c).length) : fr O n c p < n := by
  have := (constNullIdx_lt (O := zeroDeriv O) n (trRows O n c)).2
  rw [fr, List.getD_eq_getElem _ _ hp]
  exact this _ (List.getElem_mem _)

lemma fr_inj {p q : ℕ} (hp : p < (nilIdx O n c).length) (hq : q < (nilIdx O n c).length)
    (h : fr O n c p = fr O n c q) : p = q := by
  have hn := free_nodup O n c
  simp only [fr, List.getD_eq_getElem _ _ hp, List.getD_eq_getElem _ _ hq] at h
  have e : ((nilIdx O n c).map Prod.fst)[p]'(by simpa using hp) =
      ((nilIdx O n c).map Prod.fst)[q]'(by simpa using hq) := by simpa using h
  exact (List.Nodup.getElem_inj_iff hn).1 e

lemma mem_free {l : ℕ} : l ∈ (nilIdx O n c).map Prod.fst ↔ ∃ p < (nilIdx O n c).length, fr O n c p = l := by
  constructor
  · intro h
    obtain ⟨v, hv, rfl⟩ := List.mem_map.1 h
    obtain ⟨p, hp, rfl⟩ := List.getElem_of_mem hv
    exact ⟨p, hp, by rw [fr, List.getD_eq_getElem _ _ hp]⟩
  · rintro ⟨p, hp, rfl⟩
    rw [fr, List.getD_eq_getElem _ _ hp]
    exact List.mem_map.2 ⟨_, List.getElem_mem _, rfl⟩

lemma mem_kept {l : ℕ} : l ∈ keptIdx O n c ↔ l < n ∧ ∀ p < (nilIdx O n c).length, fr O n c p ≠ l := by
  rw [keptIdx, List.mem_filter, List.mem_range]
  refine and_congr_right fun _ ↦ ?_
  rw [Bool.not_eq_true', ← Bool.not_eq_true, List.contains_iff_mem, mem_free]
  simp

lemma kept_nodup : (keptIdx O n c).Nodup := (List.nodup_range).filter _

lemma kp_lt {s : ℕ} (hs : s < (keptIdx O n c).length) : kp O n c s < n := by
  rw [kp, List.getD_eq_getElem _ _ hs]
  exact ((mem_kept O n c).1 (List.getElem_mem _)).1

lemma kp_inj {s t : ℕ} (hs : s < (keptIdx O n c).length) (ht : t < (keptIdx O n c).length)
    (h : kp O n c s = kp O n c t) : s = t := by
  simp only [kp, List.getD_eq_getElem _ _ hs, List.getD_eq_getElem _ _ ht] at h
  exact (List.Nodup.getElem_inj_iff (kept_nodup O n c)).1 h

lemma kp_ne_fr {s p : ℕ} (hs : s < (keptIdx O n c).length) (hp : p < (nilIdx O n c).length) :
    kp O n c s ≠ fr O n c p := by
  rw [kp, List.getD_eq_getElem _ _ hs]
  exact fun h ↦ ((mem_kept O n c).1 (List.getElem_mem _)).2 p hp h.symm

lemma sum_list_getD {G : Type*} [AddCommMonoid G] (f : ℕ → G) (L : List ℕ) :
    (L.map f).sum = ∑ s ∈ Finset.range L.length, f (L.getD s 0) := by
  induction L with
  | nil => simp
  | cons a L ih => rw [List.map_cons, List.sum_cons, ih, List.length_cons, Finset.sum_range_succ']; simp [add_comm]

/-- **Every index below `n` is kept or free.** -/
lemma sum_split {G : Type*} [AddCommMonoid G] (f : ℕ → G) :
    ∑ l ∈ Finset.range n, f l = ∑ s ∈ Finset.range (keptIdx O n c).length, f (kp O n c s) +
      ∑ p ∈ Finset.range (nilIdx O n c).length, f (fr O n c p) := by
  classical
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.range n) (fun l ↦ l ∈ (nilIdx O n c).map Prod.fst)]
  rw [add_comm]
  congr 1
  · have : (Finset.range n).filter (fun l ↦ l ∉ (nilIdx O n c).map Prod.fst) = (keptIdx O n c).toFinset := by
      ext l; simp [mem_kept O n c, mem_free O n c]
    rw [this, List.sum_toFinset f (kept_nodup O n c), sum_list_getD]; rfl
  · have : (Finset.range n).filter (fun l ↦ l ∈ (nilIdx O n c).map Prod.fst) =
        ((nilIdx O n c).map Prod.fst).toFinset := by
      ext l; simp only [Finset.mem_filter, Finset.mem_range, List.mem_toFinset, and_iff_right_iff_imp]
      intro h
      obtain ⟨p, hp, rfl⟩ := (mem_free O n c).1 h
      exact fr_lt O n c hp
    rw [this, List.sum_toFinset f (free_nodup O n c), sum_list_getD, List.length_map]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hp' := Finset.mem_range.1 hp
    rw [fr, List.getD_eq_getElem _ _ (by simpa using hp'), List.getD_eq_getElem _ _ hp', List.getElem_map]

end Index

section Quot

variable {O : COps α} {K : Type*} [Field K] [Differential K] [CharZero K] {M : CField α K O}
  {A : Type*} [CommRing A] [Algebra K A] {n : ℕ} {b : Module.Basis (Fin n) K A}
  {c : List (List (List α))} [Module.Finite K A]

/-- The basis elements as a function on `ℕ`. -/
noncomputable def bb (b : Module.Basis (Fin n) K A) (j : ℕ) : A := if h : j < n then b ⟨j, h⟩ else 0

/-- The coordinates in `A/N` of `x`. -/
noncomputable def redK (M : CField α K O) (b : Module.Basis (Fin n) K A) (c : List (List (List α))) (x : A) (s : ℕ) : K :=
  coord b x (kp O n c s) - ∑ p ∈ Finset.range (nilIdx O n c).length, coord b x (fr O n c p) *
    vec M ((nilIdx O n c).getD p (0, [])).2 (kp O n c s)

lemma coord_bb {j k : ℕ} (hj : j < n) (hk : k < n) : coord b (bb b j) k = if j = k then 1 else 0 := by
  simp only [coord, bb, hj, hk, ↓reduceDIte, Module.Basis.repr_self, Finsupp.single_apply, Fin.ext_iff]

lemma eltB_eq_sum (v : List α) : R2.eltB M n b v = ∑ j ∈ Finset.range n, vec M v j • bb b j := by
  rw [R2.eltB, ← Fin.sum_univ_eq_sum_range (fun j ↦ vec M v j • bb b j) n]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [vec, bb, j.2]

lemma eq_sum_coord (x : A) : x = ∑ j ∈ Finset.range n, coord b x j • bb b j := by
  rw [← Fin.sum_univ_eq_sum_range (fun j ↦ coord b x j • bb b j) n]
  conv_lhs => rw [← b.sum_repr x]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [coord, bb, j.2]

variable (hc : R2.IsTable M n b c)
include hc

lemma vec_nilIdx {p q : ℕ} (hp : p < (nilIdx O n c).length) (hq : q < (nilIdx O n c).length) :
    vec M ((nilIdx O n c).getD p (0, [])).2 (fr O n c q) = if p = q then 1 else 0 := by
  have hv := @constNullIdx_vec α (zeroDeriv O) K _ ⟨0⟩ (modelZeroDeriv M) n (trRows O n c)
    ((nilIdx O n c).getD p (0, [])) (by rw [List.getD_eq_getElem _ _ hp]; exact List.getElem_mem _)
    ((nilIdx O n c).getD q (0, [])) (by rw [List.getD_eq_getElem _ _ hq]; exact List.getElem_mem _)
  have e : ((nilIdx O n c).getD p (0, [])).1 = ((nilIdx O n c).getD q (0, [])).1 ↔ p = q :=
    ⟨fr_inj O n c hp hq, fun h ↦ h ▸ rfl⟩
  rw [if_congr e rfl rfl] at hv
  exact hv

lemma pi_free {p : ℕ} (hp : p < (nilIdx O n c).length) :
    Ideal.Quotient.mkₐ K (nilradical A) (bb b (fr O n c p)) =
      -∑ s ∈ Finset.range (keptIdx O n c).length, vec M ((nilIdx O n c).getD p (0, [])).2 (kp O n c s) •
        Ideal.Quotient.mkₐ K (nilradical A) (bb b (kp O n c s)) := by
  have hn : IsNilpotent (R2.eltB M n b ((nilIdx O n c).getD p (0, [])).2) := by
    apply nilpotent_nilIdx hc
    rw [List.getD_eq_getElem _ _ hp]; exact List.getElem_mem _
  have h0 : Ideal.Quotient.mkₐ K (nilradical A) (R2.eltB M n b ((nilIdx O n c).getD p (0, [])).2) = 0 :=
    (Ideal.Quotient.eq_zero_iff_mem).2 (mem_nilradical.2 hn)
  rw [eltB_eq_sum, sum_split O n c, map_add, map_sum, map_sum] at h0
  have h2 : ∑ q ∈ Finset.range (nilIdx O n c).length, Ideal.Quotient.mkₐ K (nilradical A)
      (vec M ((nilIdx O n c).getD p (0, [])).2 (fr O n c q) • bb b (fr O n c q)) =
      Ideal.Quotient.mkₐ K (nilradical A) (bb b (fr O n c p)) := by
    rw [Finset.sum_eq_single p]
    · rw [vec_nilIdx hc hp hp]; simp
    · intro q hq hne
      rw [vec_nilIdx hc hp (Finset.mem_range.1 hq), ite_eq_right (Ne.symm hne)]; simp
    · intro h; exact absurd (Finset.mem_range.2 hp) h
  rw [h2] at h0
  simp only [map_smul] at h0
  exact eq_neg_of_add_eq_zero_right h0

lemma pi_expand (x : A) : Ideal.Quotient.mkₐ K (nilradical A) x =
    ∑ s ∈ Finset.range (keptIdx O n c).length, redK M b c x s •
      Ideal.Quotient.mkₐ K (nilradical A) (bb b (kp O n c s)) := by
  conv_lhs => rw [eq_sum_coord (b := b) x]
  rw [map_sum, sum_split O n c]
  simp only [map_smul]
  have : ∀ p ∈ Finset.range (nilIdx O n c).length, coord b x (fr O n c p) •
      Ideal.Quotient.mkₐ K (nilradical A) (bb b (fr O n c p)) =
      -∑ s ∈ Finset.range (keptIdx O n c).length, (coord b x (fr O n c p) *
        vec M ((nilIdx O n c).getD p (0, [])).2 (kp O n c s)) •
        Ideal.Quotient.mkₐ K (nilradical A) (bb b (kp O n c s)) := fun p hp ↦ by
    rw [pi_free hc (Finset.mem_range.1 hp), smul_neg, Finset.smul_sum]
    simp only [mul_smul]
  rw [Finset.sum_congr rfl this, Finset.sum_neg_distrib, Finset.sum_comm, ← sub_eq_add_neg]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [redK, sub_smul, Finset.sum_smul]

omit hc in
lemma coord_sum_smul {ι : Type*} (t : Finset ι) (f : ι → K) (y : ι → A) (k : ℕ) :
    coord b (∑ i ∈ t, f i • y i) k = ∑ i ∈ t, f i * coord b (y i) k := by
  by_cases hk : k < n
  · simp [coord, hk]
  · simp [coord, hk]

lemma quot_li : LinearIndependent K fun s : Fin (keptIdx O n c).length ↦
    Ideal.Quotient.mkₐ K (nilradical A) (bb b (kp O n c s)) := by
  classical
  refine Fintype.linearIndependent_iff.2 fun g hg s0 ↦ ?_
  set x : A := ∑ s : Fin (keptIdx O n c).length, g s • bb b (kp O n c s) with hx
  have hπ : Ideal.Quotient.mkₐ K (nilradical A) x = 0 := by
    rw [hx, map_sum]; simpa only [map_smul] using hg
  obtain ⟨z, hz⟩ := nilIdx_span hc x (mem_nilradical.1 (Ideal.Quotient.eq_zero_iff_mem.1 hπ))
  have hcx : ∀ k < n, coord b x k = ∑ s : Fin (keptIdx O n c).length, g s * (if kp O n c s = k then 1 else 0) := by
    intro k hk
    rw [hx, coord_sum_smul]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [coord_bb (kp_lt O n c s.2) hk]
  have hzp : ∀ p < (nilIdx O n c).length, z p = 0 := by
    intro p hp
    have h1 := hz (fr O n c p) (fr_lt O n c hp)
    rw [hcx _ (fr_lt O n c hp), Finset.sum_eq_zero fun s _ ↦ by
      rw [ite_eq_right (kp_ne_fr O n c s.2 hp)]; simp] at h1
    rw [Finset.sum_eq_single p] at h1
    · rw [vec_nilIdx hc hp hp] at h1; simpa using h1.symm
    · intro q hq hne
      rw [vec_nilIdx hc (Finset.mem_range.1 hq) hp, ite_eq_right hne]; simp
    · intro h; exact absurd (Finset.mem_range.2 hp) h
  have h1 := hz (kp O n c s0) (kp_lt O n c s0.2)
  have hR : ∑ l ∈ Finset.range (nilIdx O n c).length,
      z l * vec M ((nilIdx O n c).getD l (0, [])).2 (kp O n c s0) = 0 :=
    Finset.sum_eq_zero fun l hl ↦ by rw [hzp l (Finset.mem_range.1 hl), zero_mul]
  rw [hR, hcx _ (kp_lt O n c s0.2), Finset.sum_eq_single s0] at h1
  · simpa using h1
  · intro t _ hne
    rw [ite_eq_right (fun h ↦ hne (Fin.ext (kp_inj O n c t.2 s0.2 h)))]; simp
  · intro h; exact absurd (Finset.mem_univ _) h

lemma quot_span : ⊤ ≤ Submodule.span K (Set.range fun s : Fin (keptIdx O n c).length ↦
    Ideal.Quotient.mkₐ K (nilradical A) (bb b (kp O n c s))) := by
  intro y _
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mkₐ_surjective K _ y
  rw [pi_expand hc, ← Fin.sum_univ_eq_sum_range (fun s ↦ redK M b c x s •
    Ideal.Quotient.mkₐ K (nilradical A) (bb b (kp O n c s))) _]
  exact Submodule.sum_mem _ fun s _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨s, rfl⟩)

/-- **The basis of `A/N` by the kept indices.** -/
noncomputable def quotBasis : Module.Basis (Fin (keptIdx O n c).length) K (A ⧸ nilradical A) :=
  Module.Basis.mk (quot_li hc) (quot_span hc)

lemma quotBasis_apply (s : Fin (keptIdx O n c).length) :
    quotBasis hc s = Ideal.Quotient.mkₐ K (nilradical A) (bb b (kp O n c s)) := by
  rw [quotBasis, Module.Basis.mk_apply]

lemma quotBasis_repr (x : A) (s : Fin (keptIdx O n c).length) :
    (quotBasis hc).repr (Ideal.Quotient.mkₐ K (nilradical A) x) s = redK M b c x s := by
  have : Ideal.Quotient.mkₐ K (nilradical A) x =
      ∑ s : Fin (keptIdx O n c).length, redK M b c x s • quotBasis hc s := by
    rw [pi_expand hc x, ← Fin.sum_univ_eq_sum_range (fun s ↦ redK M b c x s •
      Ideal.Quotient.mkₐ K (nilradical A) (bb b (kp O n c s))) _]
    exact Finset.sum_congr rfl fun s _ ↦ by rw [quotBasis_apply]
  rw [this, Module.Basis.repr_sum_self]

omit hc in
lemma getD_map_kept {γ : Type*} (f : ℕ → γ) (d : γ) {s : ℕ} (hs : s < (keptIdx O n c).length) :
    ((keptIdx O n c).map f).getD s d = f (kp O n c s) := by
  rw [List.getD_eq_getElem _ _ (by simpa using hs), List.getElem_map, kp, List.getD_eq_getElem _ _ hs]

lemma sem_redC (a : A) (x : List α) (hx : ∀ l < n, M.sem (x.getD l O.zero) = coord b a l) {s : ℕ}
    (hs : s < (keptIdx O n c).length) :
    M.sem ((redC O n c x).getD s O.zero) = redK M b c a s := by
  rw [redC, getD_map_kept _ _ hs, M.sem_add, M.sem_neg, R2.sem_sumA, redK, hx _ (kp_lt O n c hs), sub_eq_add_neg]
  congr 2
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  have hx' := hx (fr O n c p) (fr_lt O n c (Finset.mem_range.1 hp))
  rw [M.sem_mul]
  change M.sem (x.getD (fr O n c p) O.zero) * _ = _
  rw [hx']
  rfl

lemma isTable_red : R2.IsTable M (keptIdx O n c).length (quotBasis hc) (redTab O n c) := by
  intro s t l
  have hmul : quotBasis hc s * quotBasis hc t = Ideal.Quotient.mkₐ K (nilradical A)
      (bb b (kp O n c s) * bb b (kp O n c t)) := by
    rw [quotBasis_apply, quotBasis_apply, map_mul]
  rw [hmul, quotBasis_repr hc, redTab, getD_map_kept _ _ s.2, getD_map_kept _ _ t.2]
  refine sem_redC hc _ _ (fun l' hl' ↦ ?_) l.2
  have := hc ⟨kp O n c s, kp_lt O n c s.2⟩ ⟨kp O n c t, kp_lt O n c t.2⟩ ⟨l', hl'⟩
  rw [this]
  simp [coord, bb, hl', kp_lt O n c s.2, kp_lt O n c t.2]

lemma isOne_red (one : List α) (h1 : ∀ i : Fin n, M.sem (one.getD i O.zero) = b.repr 1 i)
    (i : Fin (keptIdx O n c).length) :
    M.sem ((redC O n c one).getD i O.zero) = (quotBasis hc).repr 1 i := by
  have : (1 : A ⧸ nilradical A) = Ideal.Quotient.mkₐ K (nilradical A) 1 := (map_one _).symm
  rw [this, quotBasis_repr hc]
  exact sem_redC hc 1 one (fun l hl ↦ by simpa [coord, hl] using h1 ⟨l, hl⟩) i.2

lemma redC_unit (i : Fin n) {s : ℕ} (hs : s < (keptIdx O n c).length) :
    M.sem ((redC O n c (R2.unitK O n i)).getD s O.zero) = redK M b c (b i) s := by
  refine sem_redC hc _ _ (fun l hl ↦ ?_) hs
  rw [R2.sem_unitK M n i l hl]
  simp [coord, hl, Module.Basis.repr_self, Finsupp.single_apply, Fin.ext_iff, eq_comm]

lemma vec_liftC {e : List α} {l : ℕ} (hl : l < n) :
    vec M (liftC O n c e) l = ∑ s ∈ Finset.range (keptIdx O n c).length,
      if kp O n c s = l then M.sem (e.getD s O.zero) else 0 := by
  rw [vec, liftC, getD_range_map' _ _ _ _ hl, R2.sem_sumA]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  simp only [kp]
  by_cases h : (keptIdx O n c).getD s 0 = l
  · simp only [h, ↓reduceIte]
  · simp only [h, ↓reduceIte]; exact M.sem_zero

lemma pi_liftC (e : List α) :
    Ideal.Quotient.mkₐ K (nilradical A) (R2.eltB M n b (liftC O n c e)) =
      R2.eltB M (keptIdx O n c).length (quotBasis hc) e := by
  rw [eltB_eq_sum, sum_split O n c, map_add, map_sum, map_sum]
  have hfree : ∀ p ∈ Finset.range (nilIdx O n c).length, Ideal.Quotient.mkₐ K (nilradical A)
      (vec M (liftC O n c e) (fr O n c p) • bb b (fr O n c p)) = 0 := fun p hp ↦ by
    rw [vec_liftC hc (fr_lt O n c (Finset.mem_range.1 hp)),
      Finset.sum_eq_zero fun s hs ↦ by rw [ite_eq_right (kp_ne_fr O n c (Finset.mem_range.1 hs) (Finset.mem_range.1 hp))]]
    simp
  rw [Finset.sum_eq_zero hfree, add_zero, R2.eltB, ← Fin.sum_univ_eq_sum_range (fun s ↦
    Ideal.Quotient.mkₐ K (nilradical A) (vec M (liftC O n c e) (kp O n c s) • bb b (kp O n c s))) _]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [map_smul, quotBasis_apply, vec_liftC hc (kp_lt O n c s.2),
    Finset.sum_eq_single (s : ℕ)]
  · simp
  · intro t ht hne
    rw [ite_eq_right (fun h ↦ hne (kp_inj O n c (Finset.mem_range.1 ht) s.2 h))]
  · intro h; exact absurd (Finset.mem_range.2 s.2) h

omit hc in
theorem isReduced_quot : IsReduced (A ⧸ nilradical A) :=
  (Ideal.isRadical_iff_quotient_reduced _).mp (Ideal.radical_isRadical ⊥)

end Quot

section Curve

variable {O : COps α} {K : Type*} [Field K] [Differential K] [CharZero K] (M : CField α K O)
  {B : Type*} [CommRing B] [Algebra K B] [Module.Finite K B] {d : ℕ} (bB : Module.Basis (Fin d) K B)
  {cb : List (List (List α))} (hcb : R2.IsTable M d bB cb) {one : List α}
  (hone : ∀ l : Fin d, M.sem (one.getD l O.zero) = bB.repr 1 l)
  {v : List α} {m : GPoly α} (hp : R2.primEltC d O cb [] (d ^ 3) = some (v, m))

omit hcb hone hp in
lemma primEltC_nil (N : ℕ) : R2.primEltC d O cb [] N = R2.primElt O d cb N := by
  simp [R2.primEltC]

omit hone in
/-- **The presentation sends `mk P` to the polynomial in `v`.** -/
lemma presEquiv_mk (P : GPoly α) :
    R2.presEquiv M d bB hcb hp (AdjoinRoot.mk _ (GPoly.toPoly M P)) =
      ∑ k ∈ Finset.range P.length, M.sem (P.getD k O.zero) • R2.eltB M d bB v ^ k := by
  rw [GPoly.toPoly_eq_sum_range M P O.zero, map_sum, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_mul, map_pow, AdjoinRoot.mk_C, AdjoinRoot.mk_X, map_mul, map_pow, R2.presEquiv_root, Algebra.smul_def]
  exact congrArg (· * _) ((R2.presEquiv M d bB hcb hp).commutes _)

include hone in
lemma presEquiv_toPowers (u : List α) :
    R2.presEquiv M d bB hcb hp (AdjoinRoot.mk _ (GPoly.toPoly M (R2.toPowers O d cb one v u))) =
      R2.eltB M d bB u := by
  have hli := R2.powers_linearIndependent M d bB hcb hp
  have h := R2.eltB_toPowers M d bB hcb hone v hli u
  have hlen : (R2.toPowers O d cb one v u).length = d := by simp [R2.toPowers]
  rw [presEquiv_mk, hlen, h, ← Fin.sum_univ_eq_sum_range (fun k ↦ M.sem ((R2.toPowers O d cb one v u).getD k O.zero) •
    R2.eltB M d bB v ^ k) d]

include hcb hone in
lemma eltB_pw (k : ℕ) :
    R2.eltB M d bB ((List.range k).foldl (fun p _ ↦ R2.rMul O d cb p v) one) = R2.eltB M d bB v ^ k := by
  induction k with
  | zero => simpa using R2.eltB_one M d bB hone
  | succ k ih => rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, R2.eltB_rMul M d bB hcb, ih, pow_succ]

include hcb hone in
lemma eltB_evalAt (h : GPoly α) :
    R2.eltB M d bB (ResF.evalAt O d cb one v h) =
      ∑ k ∈ Finset.range h.length, M.sem (h.getD k O.zero) • R2.eltB M d bB v ^ k := by
  have hl : ∀ l : Fin d, M.sem ((ResF.evalAt O d cb one v h).getD l O.zero) = ∑ k ∈ Finset.range h.length,
      M.sem (h.getD k O.zero) * M.sem (((List.range k).foldl (fun p _ ↦ R2.rMul O d cb p v) one).getD l O.zero) := by
    intro l
    rw [ResF.evalAt, getD_range_map' _ _ _ _ l.2, R2.sem_sumA]
    simp only [M.sem_mul]
  have e0 : R2.eltB M d bB (ResF.evalAt O d cb one v h) =
      ∑ l : Fin d, M.sem ((ResF.evalAt O d cb one v h).getD l O.zero) • bB l := rfl
  rw [e0]
  simp only [hl, Finset.sum_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← eltB_pw M bB hcb hone k]
  show _ = M.sem (h.getD k O.zero) • ∑ l : Fin d, M.sem (((List.range k).foldl (fun p _ ↦ R2.rMul O d cb p v) one).getD l O.zero) • bB l
  rw [Finset.smul_sum]
  simp only [mul_smul]

omit hcb hone hp in
lemma repr_eltB (u : List α) (s : Fin d) : bB.repr (R2.eltB M d bB u) s = M.sem (u.getD s O.zero) := by
  rw [R2.eltB, Module.Basis.repr_sum_self]

end Curve

section Dedup

variable {O : COps α} {K : Type*} [Field K] [Differential K] (M : CField α K O)

lemma eqP_iff (p q : GPoly α) : eqP O p q = true ↔ GPoly.toPoly M p = GPoly.toPoly M q := by
  rw [eqP, List.isEmpty_iff, GPoly.trim_eq_nil_iff M, GPoly.toPoly_sub, sub_eq_zero]

lemma dedupP_cons (p : GPoly α) (l : List (GPoly α)) :
    dedupP O (p :: l) = p :: (dedupP O l).filter fun q ↦ !eqP O p q := rfl

lemma dedupP_subset (l : List (GPoly α)) : ∀ q ∈ dedupP O l, q ∈ l := by
  induction l with
  | nil => simp [dedupP]
  | cons p l ih =>
    intro q hq
    rw [dedupP_cons, List.mem_cons] at hq
    rcases hq with rfl | hq
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih q (List.mem_filter.1 hq).1)

lemma dedupP_complete (l : List (GPoly α)) :
    ∀ q ∈ l, ∃ q' ∈ dedupP O l, GPoly.toPoly M q = GPoly.toPoly M q' := by
  induction l with
  | nil => simp
  | cons p l ih =>
    intro q hq
    rw [dedupP_cons]
    rcases List.mem_cons.1 hq with rfl | hq
    · exact ⟨q, List.mem_cons_self, rfl⟩
    · obtain ⟨q', hq', he⟩ := ih q hq
      by_cases hpq : eqP O p q' = true
      · exact ⟨p, List.mem_cons_self, he.trans ((eqP_iff M p q').1 hpq).symm⟩
      · exact ⟨q', List.mem_cons_of_mem _ (List.mem_filter.2 ⟨hq', by simpa using hpq⟩), he⟩

lemma dedupP_pairwise (l : List (GPoly α)) :
    (dedupP O l).Pairwise fun p q ↦ GPoly.toPoly M p ≠ GPoly.toPoly M q := by
  induction l with
  | nil => simp [dedupP]
  | cons p l ih =>
    rw [dedupP_cons, List.pairwise_cons]
    refine ⟨fun q hq he ↦ ?_, ih.filter _⟩
    have := (List.mem_filter.1 hq).2
    simp only [Bool.not_eq_true'] at this
    have h2 := (eqP_iff M p q).2 he
    rw [this] at h2
    exact Bool.false_ne_true h2

end Dedup

section Fac
variable {K : Type*} [Field K] {A : Type*} [CommRing A] [Algebra K A]

lemma aeval_root_dvd {Pm g : K[X]} (hg : g ∣ Pm) : aeval (AdjoinRoot.root g) Pm = 0 := by
  rw [AdjoinRoot.aeval_eq]; exact AdjoinRoot.mk_eq_zero.2 hg

/-- The projection `K[Y]/(m) → K[Y]/(g)` for a factor `g`. -/
noncomputable def projFac (Pm g : K[X]) (hg : g ∣ Pm) : AdjoinRoot Pm →ₐ[K] AdjoinRoot g :=
  AdjoinRoot.liftAlgHom Pm (Algebra.ofId K (AdjoinRoot g)) (AdjoinRoot.root g) (aeval_root_dvd hg)

lemma projFac_mk {Pm g : K[X]} (hg : g ∣ Pm) (f : K[X]) : projFac Pm g hg (AdjoinRoot.mk Pm f) = AdjoinRoot.mk g f := by
  rw [projFac, AdjoinRoot.liftAlgHom_mk Pm (Algebra.ofId K (AdjoinRoot g)) (AdjoinRoot.root g) (aeval_root_dvd hg) f]
  exact AdjoinRoot.aeval_eq f

lemma projFac_surj {Pm g : K[X]} (hg : g ∣ Pm) : Function.Surjective (projFac Pm g hg) := by
  intro y
  obtain ⟨f, rfl⟩ := AdjoinRoot.mk_surjective y
  exact ⟨AdjoinRoot.mk Pm f, projFac_mk hg f⟩

lemma ker_projFac {Pm g : K[X]} (hg : g ∣ Pm) :
    RingHom.ker (projFac Pm g hg) = Ideal.span {AdjoinRoot.mk Pm g} := by
  ext y
  obtain ⟨f, rfl⟩ := AdjoinRoot.mk_surjective y
  rw [RingHom.mem_ker, Ideal.mem_span_singleton]
  rw [projFac_mk hg, AdjoinRoot.mk_eq_zero]
  constructor
  · rintro ⟨h, rfl⟩
    exact ⟨AdjoinRoot.mk Pm h, by rw [map_mul]⟩
  · rintro ⟨w, hw⟩
    obtain ⟨h, rfl⟩ := AdjoinRoot.mk_surjective w
    rw [← map_mul, AdjoinRoot.mk_eq_mk] at hw
    have : g ∣ f - g * h := hg.trans hw
    simpa using (dvd_add this (dvd_mul_right g h))

/-- **A maximal ideal above the nilradical is cut out by a monic irreducible factor.** -/
lemma exists_factor_of_maximal {Pm : K[X]} (hPm : Pm ≠ 0) (ψ : A →ₐ[K] AdjoinRoot Pm)
    (hψ : Function.Surjective ψ) (I : Ideal A) (hI : I.IsMaximal) (hk : RingHom.ker ψ ≤ I) :
    ∃ g : K[X], g.Monic ∧ Irreducible g ∧ g ∣ Pm ∧ I = Ideal.comap ψ (Ideal.span {AdjoinRoot.mk Pm g}) := by
  classical
  have hψ' : Function.Surjective (ψ : A →+* AdjoinRoot Pm) := hψ
  have hJ : (I.map (ψ : A →+* AdjoinRoot Pm)).IsMaximal := Ideal.IsMaximal.map_of_surjective_of_ker_le hψ' hk
  have hIc : I = Ideal.comap (ψ : A →+* AdjoinRoot Pm) (I.map (ψ : A →+* AdjoinRoot Pm)) := by
    rw [Ideal.comap_map_of_surjective _ hψ', ← RingHom.ker_eq_comap_bot]
    exact (sup_eq_left.2 hk).symm
  set J := I.map (ψ : A →+* AdjoinRoot Pm) with hJdef
  have hmk : Function.Surjective (AdjoinRoot.mk Pm) := AdjoinRoot.mk_surjective
  have hC : (Ideal.comap (AdjoinRoot.mk Pm) J).IsMaximal := Ideal.comap_isMaximal_of_surjective _ hmk
  have hmem : Pm ∈ Ideal.comap (AdjoinRoot.mk Pm) J := by
    rw [Ideal.mem_comap, AdjoinRoot.mk_self]; exact J.zero_mem
  obtain ⟨g0, hg0⟩ := (IsPrincipalIdealRing.principal (Ideal.comap (AdjoinRoot.mk Pm) J)).principal
  have hg0' : Ideal.comap (AdjoinRoot.mk Pm) J = Ideal.span {g0} := hg0
  have hne : g0 ≠ 0 := by
    rintro rfl
    have := Ideal.mem_span_singleton.1 (hg0' ▸ hmem)
    exact hPm (zero_dvd_iff.1 this)
  have hprime : Prime g0 := (Ideal.span_singleton_prime hne).1 (hg0' ▸ hC.isPrime)
  have hass : Associated (normalize g0) g0 := normalize_associated g0
  have hspan : Ideal.comap (AdjoinRoot.mk Pm) J = Ideal.span {normalize g0} := by
    rw [hg0', Ideal.span_singleton_eq_span_singleton.2 hass.symm]
  refine ⟨normalize g0, Polynomial.monic_normalize hne, hass.irreducible_iff.2 hprime.irreducible, ?_, ?_⟩
  · exact (Ideal.mem_span_singleton.1 (hspan ▸ hmem))
  · have hJeq : J = Ideal.span {AdjoinRoot.mk Pm (normalize g0)} := by
      rw [← Ideal.map_comap_of_surjective _ hmk J, hspan, Ideal.map_span, Set.image_singleton]
    rw [hIc, hJeq]
    rfl
end Fac

section Idem

variable {O : COps α} {K : Type*} [Field K] [Differential K] [CharZero K] (M : CField α K O)

lemma tp_idemP (m q : GPoly α) : GPoly.toPoly M (idemP O m q) =
    C (M.sem (O.inv (GPoly.lead O (GPoly.trim O (GPoly.egcd O (GPoly.div O m q) q).1)))) *
      GPoly.toPoly M (GPoly.egcd O (GPoly.div O m q) q).2.1 * GPoly.toPoly M (GPoly.div O m q) := by
  rw [idemP, GPoly.toPoly_mul, GPoly.toPoly_smul]

lemma mul_div_eq (m q : GPoly α) (hq : Irreducible (GPoly.toPoly M q)) (hqm : GPoly.toPoly M q ∣ GPoly.toPoly M m) :
    GPoly.toPoly M m = GPoly.toPoly M (GPoly.div O m q) * GPoly.toPoly M q :=
  GPoly.div_mul_of_dvd M m q hq.ne_zero hqm

/-- The gcd of `m/q` and `q` is a nonzero constant when `m` is squarefree. -/
lemma egcd_unit (m q : GPoly α) (hm : Squarefree (GPoly.toPoly M m)) (hq : Irreducible (GPoly.toPoly M q))
    (hqm : GPoly.toPoly M q ∣ GPoly.toPoly M m) :
    ∃ c₀ : K, c₀ ≠ 0 ∧ C c₀ = GPoly.toPoly M (GPoly.egcd O (GPoly.div O m q) q).1 := by
  obtain ⟨hd1, hd2⟩ := GPoly.egcd_dvd M (GPoly.div O m q) q
  have hmd := mul_div_eq M m q hq hqm
  have hunit : IsUnit (GPoly.toPoly M (GPoly.egcd O (GPoly.div O m q) q).1) := by
    by_contra hnu
    obtain ⟨r, hr⟩ := hd2
    obtain ⟨u, hu⟩ := (hq.isUnit_or_isUnit hr).resolve_left hnu
    have hass : Associated (GPoly.toPoly M (GPoly.egcd O (GPoly.div O m q) q).1) (GPoly.toPoly M q) :=
      ⟨u, by rw [hu]; exact hr.symm⟩
    have hP : GPoly.toPoly M q ∣ GPoly.toPoly M (GPoly.div O m q) := hass.symm.dvd.trans hd1
    have : GPoly.toPoly M q * GPoly.toPoly M q ∣ GPoly.toPoly M m := by
      rw [hmd]; exact mul_dvd_mul hP (dvd_refl _)
    exact hq.not_isUnit (hm _ this)
  obtain ⟨c₀, hc0, hcg⟩ := Polynomial.isUnit_iff.1 hunit
  exact ⟨c₀, hc0.ne_zero, hcg⟩

/-- `s · (m/q) ≡ 1` modulo `q`. -/
lemma idemP_one (m q : GPoly α) (hm : Squarefree (GPoly.toPoly M m)) (hq : Irreducible (GPoly.toPoly M q))
    (hqm : GPoly.toPoly M q ∣ GPoly.toPoly M m) :
    AdjoinRoot.mk (GPoly.toPoly M q) (GPoly.toPoly M (idemP O m q)) = 1 := by
  have hspec : GPoly.toPoly M (GPoly.egcd O (GPoly.div O m q) q).2.1 * GPoly.toPoly M (GPoly.div O m q) +
      GPoly.toPoly M (GPoly.egcd O (GPoly.div O m q) q).2.2 * GPoly.toPoly M q =
      GPoly.toPoly M (GPoly.egcd O (GPoly.div O m q) q).1 := GPoly.egcd_spec M (GPoly.div O m q) q
  obtain ⟨c₀, hc0, hcg⟩ := egcd_unit M m q hm hq hqm
  have hlead : M.sem (GPoly.lead O (GPoly.trim O (GPoly.egcd O (GPoly.div O m q) q).1)) = c₀ := by
    rw [← GPoly.leadingCoeff_toPoly M (by rw [← hcg]; exact C_ne_zero.2 hc0), ← hcg, leadingCoeff_C]
  rw [tp_idemP, M.sem_inv, hlead]
  rw [← hcg] at hspec
  have hc1 : C c₀⁻¹ * C c₀ = 1 := by rw [← C_mul, inv_mul_cancel₀ hc0, C_1]
  have : C c₀⁻¹ * GPoly.toPoly M (GPoly.egcd O (GPoly.div O m q) q).2.1 * GPoly.toPoly M (GPoly.div O m q) =
      1 - GPoly.toPoly M q * (C c₀⁻¹ * GPoly.toPoly M (GPoly.egcd O (GPoly.div O m q) q).2.2) := by
    linear_combination (C c₀⁻¹) * hspec + hc1
  rw [this, map_sub, map_mul, AdjoinRoot.mk_self, zero_mul, sub_zero, map_one]

/-- `s · (m/q) ≡ 0` modulo the other factors. -/
lemma idemP_zero (m q q' : GPoly α) (hq : Irreducible (GPoly.toPoly M q))
    (hqm : GPoly.toPoly M q ∣ GPoly.toPoly M m) (hq' : Irreducible (GPoly.toPoly M q'))
    (hq'm : GPoly.toPoly M q' ∣ GPoly.toPoly M m) (hmon : (GPoly.toPoly M q).Monic)
    (hmon' : (GPoly.toPoly M q').Monic) (hne : GPoly.toPoly M q' ≠ GPoly.toPoly M q) :
    AdjoinRoot.mk (GPoly.toPoly M q') (GPoly.toPoly M (idemP O m q)) = 0 := by
  have hmd := mul_div_eq M m q hq hqm
  rw [AdjoinRoot.mk_eq_zero, tp_idemP]
  refine Dvd.dvd.mul_left ?_ _
  rcases hq'.prime.dvd_or_dvd (hmd ▸ hq'm) with h | h
  · exact h
  · exact absurd (eq_of_monic_of_associated hmon' hmon (hq'.associated_of_dvd hq h)) hne

end Idem

/-- The triple of the factor `q` of `m`: the images `zᵢ` of the basis elements, and the lift `u` of the idempotent. -/
def entry (O : COps α) (n : ℕ) (c : List (List (List α))) (one v : List α) (m q : GPoly α) :
    GPoly α × List (GPoly α) × List α :=
  (q, (List.range n).map fun i ↦ R2.toPowers O (keptIdx O n c).length (redTab O n c) (redC O n c one) v
      (redC O n c (R2.unitK O n i)),
    liftC O n c (evalAt O (keptIdx O n c).length (redTab O n c) (redC O n c one) v (idemP O m q)))

end ResF

/-- **The residue fields of a finite algebra**, from its multiplication table `c` in a basis `b₀, …, b_{n-1}` and the coordinates `one` of
`1`: for every maximal ideal a triple `(m, z, u)`. The residue field is `K[Y]/(m)`, `zᵢ` is the image of `bᵢ` in it, and `u` are the coordinates
of an element that is `1` in this residue field and `0` in all others. -/
def resFields (O : COps α) (fac : GPoly α → List (GPoly α)) (n : ℕ) (c : List (List (List α))) (one : List α) :
    List (GPoly α × List (GPoly α) × List α) :=
  match R2.primElt O (ResF.keptIdx O n c).length (ResF.redTab O n c) ((ResF.keptIdx O n c).length ^ 3) with
  | none => []
  | some (v, m) => (ResF.dedupP O (fac m)).map (ResF.entry O n c one v m)

variable {O : COps α} {K : Type*} [Field K] [Differential K] [CharZero K]

omit [Field K] [Differential K] [CharZero K] in
/-- Each residue field comes with the images of all `n` basis elements. -/
lemma length_resFields (fac : GPoly α → List (GPoly α)) (n : ℕ) (c : List (List (List α))) (one : List α) :
    ∀ p ∈ resFields O fac n c one, p.2.1.length = n := by
  intro p hp
  unfold resFields at hp
  split at hp
  · exact absurd hp (by simp)
  · obtain ⟨q, -, rfl⟩ := List.mem_map.1 hp
    simp [ResF.entry]

/-- **`resFields` is correct.** -/
theorem resFields_spec (M : CField α K O) {fac : GPoly α → List (GPoly α)} (hfac : FacCl M fac) {A : Type*}
    [CommRing A] [Algebra K A] {n : ℕ} (b : Module.Basis (Fin n) K A) (c : List (List (List α)))
    (hc : R2.IsTable M n b c) (one : List α) (h1 : ∀ i : Fin n, M.sem (one.getD i O.zero) = b.repr 1 i) :
    ∃ ρ : ∀ j : Fin (resFields O fac n c one).length,
      A →ₐ[K] AdjoinRoot (GPoly.toPoly M ((resFields O fac n c one).get j).1),
      (∀ j, (GPoly.toPoly M ((resFields O fac n c one).get j).1).Monic ∧
        Irreducible (GPoly.toPoly M ((resFields O fac n c one).get j).1) ∧
        Function.Surjective (ρ j) ∧
        (∀ i : Fin n, ρ j (b i) =
          AdjoinRoot.mk _ (GPoly.toPoly M (((resFields O fac n c one).get j).2.1.getD i []))) ∧
        ∀ j', ρ j' (R2.eltB M n b ((resFields O fac n c one).get j).2.2) = if j' = j then 1 else 0) ∧
      ∀ I : Ideal A, I.IsMaximal → ∃ j, RingHom.ker (ρ j) = I := by
  classical
  haveI : Module.Finite K A := Module.Finite.of_basis b
  haveI : IsReduced (A ⧸ nilradical A) := ResF.isReduced_quot
  have hcb := ResF.isTable_red hc
  have hob := ResF.isOne_red hc one h1
  obtain ⟨⟨v, m⟩, hprim⟩ := Option.isSome_iff_exists.1
    (R2.primElt_isSome M (ResF.keptIdx O n c).length (ResF.quotBasis hc) (ResF.redTab O n c) hcb)
  have hprimC : R2.primEltC (ResF.keptIdx O n c).length O (ResF.redTab O n c) [] ((ResF.keptIdx O n c).length ^ 3) =
      some (v, m) := by rw [ResF.primEltC_nil]; exact hprim
  have hres : resFields O fac n c one = (ResF.dedupP O (fac m)).map (ResF.entry O n c one v m) := by
    unfold resFields; rw [hprim]
  obtain ⟨hchar, hsq⟩ := R2.charpoly_of_primEltC M _ (ResF.quotBasis hc) hcb hprimC
  have hmon : (GPoly.toPoly M m).Monic := by rw [← hchar]; exact LinearMap.charpoly_monic _
  have hm0 : GPoly.toPoly M m ≠ 0 := hmon.ne_zero
  let e := R2.presEquiv M _ (ResF.quotBasis hc) hcb hprimC
  let π : A →ₐ[K] A ⧸ nilradical A := Ideal.Quotient.mkₐ K (nilradical A)
  let ψ : A →ₐ[K] AdjoinRoot (GPoly.toPoly M m) := e.symm.toAlgHom.comp π
  have hψs : Function.Surjective ψ := fun y ↦ by
    obtain ⟨x, hx⟩ := Ideal.Quotient.mkₐ_surjective K (nilradical A) (e y)
    exact ⟨x, by simp only [ψ, AlgHom.comp_apply]; rw [show π x = e y from hx]; simp⟩
  have hψe : ∀ x, e (ψ x) = π x := fun x ↦ by simp [ψ]
  -- the factors
  set qs := ResF.dedupP O (fac m) with hqs
  have hq_mem : ∀ q ∈ qs, q ∈ fac m := ResF.dedupP_subset _
  have hpw := ResF.dedupP_pairwise M (fac m)
  have hq_dvd : ∀ q ∈ qs, GPoly.toPoly M q ∣ GPoly.toPoly M m := fun q hq ↦ hfac.dvd m q (hq_mem q hq)
  have hq_complete : ∀ g : K[X], g.Monic → Irreducible g → g ∣ GPoly.toPoly M m → ∃ q ∈ qs, GPoly.toPoly M q = g :=
    fun g hg hirr hgd ↦ by
      obtain ⟨q0, hq0, hq0g⟩ := hfac.complete m hm0 g hg hirr hgd
      obtain ⟨q', hq', heq⟩ := ResF.dedupP_complete M (fac m) q0 hq0
      exact ⟨q', hq', heq.symm.trans hq0g⟩
  have hlen : (resFields O fac n c one).length = qs.length := by rw [hres, List.length_map]
  have hget : ∀ j : Fin (resFields O fac n c one).length, ∃ hj : j.1 < qs.length,
      (resFields O fac n c one).get j = ResF.entry O n c one v m (qs.get ⟨j.1, hj⟩) := fun j ↦ by
    refine ⟨hlen ▸ j.2, ?_⟩
    simp only [List.get_eq_getElem]
    rw [List.getElem_of_eq hres]
    simp [List.getElem_map]
  have hLq : ∀ j : Fin (resFields O fac n c one).length, ∃ hj : j.1 < qs.length,
      ((resFields O fac n c one).get j).1 = qs.get ⟨j.1, hj⟩ := fun j ↦ by
    obtain ⟨hj, h⟩ := hget j
    exact ⟨hj, by rw [h]; rfl⟩
  have hLmem : ∀ j : Fin (resFields O fac n c one).length, ((resFields O fac n c one).get j).1 ∈ qs := fun j ↦ by
    obtain ⟨hj, h⟩ := hLq j
    rw [h]; exact List.get_mem _ _
  have hdvdL : ∀ j : Fin (resFields O fac n c one).length,
      GPoly.toPoly M ((resFields O fac n c one).get j).1 ∣ GPoly.toPoly M m := fun j ↦ hq_dvd _ (hLmem j)
  refine ⟨fun j ↦ (ResF.projFac _ _ (hdvdL j)).comp ψ, fun j ↦ ⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · exact hfac.monic m _ (hq_mem _ (hLmem j))
  · exact hfac.irr m _ (hq_mem _ (hLmem j))
  · intro y
    obtain ⟨z, hz⟩ := ResF.projFac_surj (hdvdL j) y
    obtain ⟨x, hx⟩ := hψs z
    exact ⟨x, by simp only [AlgHom.comp_apply, hx, hz]⟩
  · intro i
    obtain ⟨hj, hjE⟩ := hget j
    have hπb : π (b i) = R2.eltB M (ResF.keptIdx O n c).length (ResF.quotBasis hc) (ResF.redC O n c (R2.unitK O n i)) := by
      refine (ResF.quotBasis hc).ext_elem fun s ↦ ?_
      rw [ResF.repr_eltB, ResF.quotBasis_repr hc, ResF.redC_unit hc i s.2]
    have hψb : ψ (b i) = AdjoinRoot.mk _ (GPoly.toPoly M (R2.toPowers O (ResF.keptIdx O n c).length (ResF.redTab O n c)
        (ResF.redC O n c one) v (ResF.redC O n c (R2.unitK O n i)))) := by
      apply e.injective
      rw [hψe, hπb, ResF.presEquiv_toPowers M (ResF.quotBasis hc) hcb hob hprimC]
    have hz : ((resFields O fac n c one).get j).2.1.getD i [] = R2.toPowers O (ResF.keptIdx O n c).length (ResF.redTab O n c)
        (ResF.redC O n c one) v (ResF.redC O n c (R2.unitK O n i)) := by
      rw [hjE]; exact getD_range_map' _ _ _ _ i.2
    change ResF.projFac _ _ (hdvdL j) (ψ (b i)) = _
    rw [hψb, ResF.projFac_mk, hz]
  · intro j'
    obtain ⟨hj, hjE⟩ := hget j
    have hu : ((resFields O fac n c one).get j).2.2 = ResF.liftC O n c (ResF.evalAt O (ResF.keptIdx O n c).length
        (ResF.redTab O n c) (ResF.redC O n c one) v (ResF.idemP O m ((resFields O fac n c one).get j).1)) := by
      rw [hjE]; rfl
    have key : ψ (R2.eltB M n b ((resFields O fac n c one).get j).2.2) =
        AdjoinRoot.mk _ (GPoly.toPoly M (ResF.idemP O m ((resFields O fac n c one).get j).1)) := by
      apply e.injective
      rw [hu, hψe]
      rw [ResF.pi_liftC hc, ResF.eltB_evalAt M (ResF.quotBasis hc) hcb hob,
        ← ResF.presEquiv_mk M (ResF.quotBasis hc) hcb hprimC]
    change ResF.projFac _ _ (hdvdL j') (ψ (R2.eltB M n b ((resFields O fac n c one).get j).2.2)) = _
    rw [key, ResF.projFac_mk]
    by_cases hjj : j' = j
    · subst hjj
      rw [ite_eq_left rfl]
      exact ResF.idemP_one M m _ hsq (hfac.irr m _ (hq_mem _ (hLmem j'))) (hdvdL j')
    · rw [ite_eq_right hjj]
      have hne : GPoly.toPoly M ((resFields O fac n c one).get j').1 ≠
          GPoly.toPoly M ((resFields O fac n c one).get j).1 := by
        obtain ⟨_, e1⟩ := hLq j
        obtain ⟨_, e2⟩ := hLq j'
        rw [e1, e2]
        have hpw' := List.pairwise_iff_getElem.1 hpw
        rcases lt_or_gt_of_ne (fun h : j'.1 = j.1 ↦ hjj (Fin.ext h)) with h | h
        · exact hpw' _ _ (by simpa [hqs] using hLq j' |>.1) (by simpa [hqs] using hLq j |>.1) h
        · exact (hpw' _ _ (by simpa [hqs] using hLq j |>.1) (by simpa [hqs] using hLq j' |>.1) h).symm
      exact ResF.idemP_zero M m _ _ (hfac.irr m _ (hq_mem _ (hLmem j))) (hdvdL j)
        (hfac.irr m _ (hq_mem _ (hLmem j'))) (hdvdL j') (hfac.monic m _ (hq_mem _ (hLmem j)))
        (hfac.monic m _ (hq_mem _ (hLmem j'))) hne
  · intro I hI
    have hker : RingHom.ker ψ ≤ I := by
      intro x hx
      have : π x = 0 := by
        apply e.symm.injective
        simpa [ψ] using hx
      have hx' : x ∈ nilradical A := by
        rw [← Ideal.mk_ker (I := nilradical A)]; exact this
      exact nilradical_le_prime I hx'
    obtain ⟨g, hgm, hgi, hgd, hI'⟩ := ResF.exists_factor_of_maximal hm0 ψ hψs I hI hker
    obtain ⟨q, hq, hqg⟩ := hq_complete g hgm hgi hgd
    obtain ⟨i, hi⟩ := List.mem_iff_get.1 hq
    have hi' : i.1 < (resFields O fac n c one).length := by rw [hlen]; exact i.2
    refine ⟨⟨i.1, hi'⟩, ?_⟩
    have hq1 : ((resFields O fac n c one).get ⟨i.1, hi'⟩).1 = q := by
      obtain ⟨hj, h⟩ := hLq ⟨i.1, hi'⟩
      rw [h]; exact hi
    have hdv : GPoly.toPoly M ((resFields O fac n c one).get ⟨i.1, hi'⟩).1 = g := by rw [hq1, hqg]
    have : RingHom.ker ((ResF.projFac _ _ (hdvdL ⟨i.1, hi'⟩)).comp ψ) =
        Ideal.comap ψ (RingHom.ker (ResF.projFac _ _ (hdvdL ⟨i.1, hi'⟩))) := by
      ext x; simp [RingHom.mem_ker, Ideal.mem_comap]
    refine this.trans ?_
    rw [ResF.ker_projFac, hI']
    congr 3
    · rw [hdv]

end VerifiedRisch
