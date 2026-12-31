import VerifiedRisch.ConstTowerLevel
import VerifiedRisch.FlatStep

/-!
# The roots of a field of constants as atoms

The field `C` of a tower of constants is `ℚ` with roots, and its codes are polynomials in the last root with coefficients in the field before. `rcBase` has the
relations of these roots, reads a code as one polynomial in all roots, and lists the codes of the roots. `rcBase_ok`: this keeps the values.
-/

open Polynomial Differential

namespace VerifiedRisch.Flat

open AntiderivCheck CTower

/-! ### Polynomials from coefficients -/

section

variable {K : Type*} [Field K] [CharZero K] {g : ℕ → K}

lemma ofCoeffs_eval (i : ℕ) (l : List Poly) : Poly.eval g (PP.ofCoeffs i l) = ∑ k ∈ Finset.range l.length, Poly.eval g (l.getD k []) * g i ^ k := by
  have key : ∀ (l : List Poly) (a : ℕ), Poly.eval g ((l.zipIdx a).flatMap fun ck ↦ ck.1.map fun t ↦
      (t.1, Mono.mul t.2 (if ck.2 = 0 then [] else List.replicate i 0 ++ [ck.2]))) = ∑ k ∈ Finset.range l.length, Poly.eval g (l.getD k []) * g i ^ (a + k) := by
    intro l
    induction l with
    | nil => intro a; simp
    | cons c l ih =>
      intro a
      rw [List.zipIdx_cons, List.flatMap_cons, Poly.eval_append, ih, List.length_cons, Finset.sum_range_succ', add_comm]
      congr 1
      · exact Finset.sum_congr rfl fun k _ ↦ by rw [List.getD_cons_succ, add_assoc, add_comm 1 k]
      · have h1 : Mono.eval g (if a = 0 then [] else List.replicate i 0 ++ [a]) = g i ^ a := by
          split_ifs with h
          · simp [h, Mono.eval]
          · rw [mono_eval_take i _ _ (by simp), List.take_left' (by simp), List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp)]
            have h2 : ∀ (i : ℕ) (g : ℕ → K), Mono.eval g (List.replicate i 0) = 1 := by
              intro i
              induction i with
              | zero => intro g; simp [Mono.eval]
              | succ i ih => intro g; rw [List.replicate_succ, Mono.eval, ih]; simp
            rw [h2]; simp
        rw [List.getD_cons_zero, add_zero]
        unfold Poly.eval
        rw [List.map_map, ← List.sum_map_mul_right]
        refine congrArg List.sum (List.map_congr_left fun t _ ↦ ?_)
        rw [Function.comp_apply, Mono.eval_mul, h1, mul_assoc]
  rw [PP.ofCoeffs, PP.eval_nz, key]
  simp only [zero_add]

lemma ofCoeffs_mem {i : ℕ} {l : List Poly} (hl : ∀ c ∈ l, ∀ t ∈ c, t.2.length ≤ i) {t : ℚ × Mono} (ht : t ∈ PP.ofCoeffs i l) :
    t.2.length ≤ i + 1 ∧ t.2.getD i 0 < l.length := by
  obtain ⟨s, hs, e⟩ := mem_nz ht
  obtain ⟨⟨c, k⟩, hc, hs⟩ := List.mem_flatMap.1 hs
  obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hs
  obtain ⟨hk, hc⟩ := List.mk_mem_zipIdx_iff_getElem?.1 hc |> List.getElem?_eq_some_iff.1
  have h1 := hl c (hc ▸ List.getElem_mem _) u hu
  have h2 : ∀ a b : Mono, (Mono.mul a b).length = max a.length b.length := by
    intro a
    induction a with
    | nil => simp [Mono.mul]
    | cons x a ih => intro b; cases b <;> simp [Mono.mul, ih]
  constructor
  · rw [← e]
    refine (trim_length _).trans ?_
    rw [h2]
    split_ifs <;> simp <;> omega
  · rw [← e, trim_getD, getD_mul, List.getD_eq_default _ _ h1, zero_add]
    split_ifs with h0
    · exact (Nat.zero_le k).trans_lt (by simpa using hk)
    · simpa using hk

end

/-! ### Roots as atoms -/

/-- Codes `β` read as polynomials in roots: the relations of the roots, the last root first, and the codes of the roots, the first root first. -/
structure Base (β : Type) where
  R : Rels
  inn : β → Poly
  gens : List β

variable {β : Type}

/-- The values of the roots. -/
noncomputable def Base.val {K : Type} [Field K] [Differential K] {O : COps β} (D : Base β) (M : CField β K O) (j : ℕ) : K := M.sem (D.gens.getD j O.zero)

/-- The roots have the relations, no others, and the polynomials have the values of the codes. -/
structure Base.Ok {K : Type} [Field K] [Differential K] {O : COps β} (D : Base β) (M : CField β K O) : Prop where
  len : D.gens.length = D.R.length
  vals : Vals D.R D.R.length (D.val M)
  sem : ∀ c, Poly.eval (D.val M) (D.inn c) = M.sem c
  low : ∀ c, ∀ t ∈ D.inn c, t.2.length ≤ D.R.length

/-- A fraction as a code. -/
def Base.out (D : Base β) (O : COps β) (a : Frac) : β := O.mul (radC O D.gens a.1) (O.inv (radC O D.gens a.2))

lemma monoV_eq : ∀ (vs : List ℂ) (e : Mono), e.length ≤ vs.length → monoV vs e = Mono.eval (fun j ↦ vs.getD j 0) e
  | vs, [], _ => by cases vs <;> simp [monoV, Mono.eval]
  | [], _ :: _, h => by simp at h
  | v :: vs, k :: e, h => by
    have ih := monoV_eq vs e (by simpa using h)
    simp only [monoV, List.zipWith_cons_cons, List.foldr_cons] at ih ⊢
    rw [ih, Mono.eval]
    simp

lemma Base.Ok.sem_out {P : RischOps β} {D : Base β} (M : Model P) (h : D.Ok M.R.M) (a : Fl D.R D.R.length) : M.R.M.sem (D.out P.O a.1) = ev (D.val M.R.M) a.1 := by
  have key : ∀ p : Poly, (∀ t ∈ p, t.2.length ≤ D.R.length) → M.R.M.sem (radC P.O D.gens p) = Poly.eval (D.val M.R.M) p := by
    intro p hp
    refine M.ev.injective ?_
    have h1 : List.Forall₂ (fun g v ↦ M.val g = v) D.gens (D.gens.map M.val) := List.forall₂_map_right_iff.2 (List.forall₂_same.2 fun _ _ ↦ rfl)
    refine (val_radC M h1 p).trans ?_
    rw [← eval_map]
    have h2 : (fun j ↦ M.ev (D.val M.R.M j)) = fun j ↦ (D.gens.map M.val).getD j 0 := funext fun j ↦ by
      rw [Base.val, show M.ev (M.R.M.sem (D.gens.getD j P.O.zero)) = M.val (D.gens.getD j P.O.zero) from rfl,
        show (0 : ℂ) = M.val P.O.zero by rw [Model.val, M.R.M.sem_zero, map_zero], List.getD_map]
    rw [h2]
    clear h2
    induction p with
    | nil => rfl
    | cons t p ih =>
      rw [radV_cons, Poly.eval_cons, monoV_eq _ _ (by rw [List.length_map, h.len]; exact hp t List.mem_cons_self), ih fun s hs ↦ hp s (List.mem_cons_of_mem _ hs)]
  rw [Base.out, M.R.M.sem_mul, M.R.M.sem_inv, key _ fun t ht ↦ (a.2.1.mono t ht).2.1, key _ fun t ht ↦ (a.2.2.mono t ht).2.1, ev, div_eq_mul_inv]

/-! ### One more root -/

/-- `K` with a root. -/
lemma Vals.root {K : Type*} [Field K] [CharZero K] {R : Rels} {g : ℕ → K} (V : Vals R R.length g) {F : K[X]} [Fact (Irreducible F)] {q : Poly}
    (hq : ∀ s ∈ q, s.2.length ≤ R.length + 1 ∧ s.2.getD R.length 0 < F.natDegree)
    (h : AdjoinRoot.root F ^ F.natDegree = Poly.eval (Flat.ext (AdjoinRoot.of F) (AdjoinRoot.root F) R.length g) q) :
    Vals ((F.natDegree, q) :: R) (R.length + 1) (Flat.ext (AdjoinRoot.of F) (AdjoinRoot.root F) R.length g) where
  rels := ⟨(Fact.out : Irreducible F).natDegree_pos, hq, by rw [ext_self]; exact h, V.rels.ext le_rfl⟩
  zero _ hj := ext_zero hj
  ne p hp hne := by
    refine eval_ne_zero (n := F.natDegree) (fun c hc hc0 ↦ ?_) (fun m hm ↦ ?_) (fun c hc hs k hk ↦ ?_) hp (fun t ht ↦ ?_) hne
    · have hc : Flat.Ok (Low R R.length) c := hc.imp fun m hm ↦ ⟨hm.1, hm.2.1, (Bool.and_eq_true_iff.1 hm.2.2).2⟩
      rw [eval_ext fun t ht ↦ (hc.mono t ht).2.1]
      exact (_root_.map_ne_zero _).2 (V.ne c hc hc0)
    · obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 hm
      refine Bool.and_eq_true_iff.2 ⟨?_, (Bd_take le_rfl).trans h2⟩
      rw [trim_getD, List.getD_eq_default _ _ (by simp)]
      exact decide_eq_true (Fact.out : Irreducible F).natDegree_pos
    · have e : ∀ k, Poly.eval (Flat.ext (AdjoinRoot.of F) (AdjoinRoot.root F) R.length g) (c k) = AdjoinRoot.mk F (C (Poly.eval g (c k))) := fun k ↦
        eval_ext fun t ht ↦ ((hc k).mono t ht).2.1
      have h1 : AdjoinRoot.mk F (∑ k ∈ Finset.range F.natDegree, C (Poly.eval g (c k)) * X ^ k) = 0 := by
        rw [map_sum, ← hs]
        exact Finset.sum_congr rfl fun k _ ↦ by rw [map_mul, map_pow, AdjoinRoot.mk_X, e, ext_self]
      have h2 : ∑ k ∈ Finset.range F.natDegree, C (Poly.eval g (c k)) * X ^ k = 0 := by
        by_contra h0
        refine absurd (degree_le_of_dvd (AdjoinRoot.mk_eq_zero.1 h1) h0) (not_le.2 ?_)
        rw [degree_eq_natDegree (Fact.out : Irreducible F).ne_zero]
        exact (degree_sum_fin_lt fun k : Fin F.natDegree ↦ Poly.eval g (c k)).trans_eq' (by rw [Fin.sum_univ_eq_sum_range fun k ↦ C (Poly.eval g (c k)) * X ^ k])
      have h3 := congrArg (·.coeff k) h2
      rw [finsetSum_coeff] at h3
      simp only [coeff_C_mul_X_pow, coeff_zero] at h3
      rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_range.2 hk)] at h3
      rw [e, h3, map_zero, map_zero]
    · exact of_decide_eq_true (Bool.and_eq_true_iff.1 (hp.mono t ht).2.2).1

/-- A list of coefficients as a polynomial with one more root. -/
def Base.innL (D : Base β) (c : GPoly β) : Poly := PP.ofCoeffs D.R.length (List.map D.inn c)

/-- **One more root**, with the minimal polynomial `Fc` of degree `n`. -/
def Base.root (D : Base β) (O : COps β) (Fc : GPoly β) (n : ℕ) : Base (GPoly β) where
  R := (n, PP.neg (D.innL (Fc.take n))) :: D.R
  inn := D.innL
  gens := D.gens.map (fun g ↦ [g]) ++ [[O.zero, O.one]]

section

variable {K : Type} [Field K] [Differential K] {O : COps β} (M : CField β K O)

lemma toPoly_eq_sum (c : GPoly β) {n : ℕ} (hn : c.length = n) : GPoly.toPoly M c = ∑ k ∈ Finset.range n, C (M.sem (c.getD k O.zero)) * X ^ k := by
  subst hn
  ext k
  rw [coeff_toPoly_sem, finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  split_ifs with hk
  · rfl
  · rw [List.getD_eq_default _ _ (not_lt.1 fun h ↦ hk (Finset.mem_range.2 h)), M.sem_zero]

variable {M} [CharZero K] {D : Base β} (h : D.Ok M) (Fc : GPoly β) [hirr : Fact (Irreducible (GPoly.toPoly M Fc))]
include h

omit [CharZero K] in
lemma Base.Ok.innL_mem (c : GPoly β) {t : ℚ × Mono} (ht : t ∈ D.innL c) : t.2.length ≤ D.R.length + 1 ∧ t.2.getD D.R.length 0 < c.length := by
  have := ofCoeffs_mem (fun c' hc' u hu ↦ ?_) ht
  · rwa [List.length_map] at this
  · obtain ⟨a, _, rfl⟩ := List.mem_map.1 hc'
    exact h.low a u hu

lemma Base.Ok.eval_innL (c : GPoly β) : Poly.eval (Flat.ext (AdjoinRoot.of (GPoly.toPoly M Fc)) (AdjoinRoot.root (GPoly.toPoly M Fc)) D.R.length (D.val M)) (D.innL c) =
    AdjoinRoot.mk (GPoly.toPoly M Fc) (GPoly.toPoly M c) := by
  rw [innL, ofCoeffs_eval, List.length_map, toPoly_eq_sum M c rfl, map_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk : k < c.length := Finset.mem_range.1 hk
  rw [List.getD_eq_getElem _ _ (by rwa [List.length_map]), List.getElem_map, List.getD_eq_getElem _ _ hk, eval_ext fun t ht ↦ h.low _ t ht, h.sem, ext_self,
    map_mul, map_pow, AdjoinRoot.mk_X, AdjoinRoot.mk_C]

lemma Base.Ok.val_root [Fact (GPoly.toPoly M Fc).Monic] (n : ℕ) : (D.root O Fc n).val (algM M Fc) =
    Flat.ext (AdjoinRoot.of (GPoly.toPoly M Fc)) (AdjoinRoot.root (GPoly.toPoly M Fc)) D.R.length (D.val M) := by
  funext j
  rw [Base.val, Flat.ext, algM_sem]
  have hlen : (D.gens.map fun g ↦ [g]).length = D.R.length := by rw [List.length_map, h.len]
  show AdjoinRoot.mk _ (GPoly.toPoly M ((D.gens.map (fun g ↦ [g]) ++ [[O.zero, O.one]]).getD j [])) = _
  split_ifs with h1 h2
  · have h2 : j < D.gens.length := by rwa [h.len]
    rw [List.getD_append _ _ _ _ (by rwa [hlen]), Base.val, List.getD_eq_getElem _ _ (by rwa [hlen]), List.getD_eq_getElem _ _ h2, List.getElem_map]
    simp
  · rw [List.getD_append_right _ _ _ _ (by omega), h2, hlen, Nat.sub_self, List.getD_cons_zero]
    simp [M.sem_zero, M.sem_one]
  · rw [List.getD_eq_default _ _ (by rw [List.length_append, hlen, List.length_singleton]; omega)]
    simp

/-- **One more root is right.** -/
theorem Base.Ok.root [hmon : Fact (GPoly.toPoly M Fc).Monic] {n : ℕ} (hn : (GPoly.toPoly M Fc).natDegree = n) : (D.root O Fc n).Ok (algM M Fc) := by
  have hv := h.val_root Fc n
  subst hn
  have hF : (GPoly.toPoly M Fc).natDegree ≤ Fc.length := by
    by_contra hlt
    have := hmon.out.coeff_natDegree
    rw [coeff_toPoly_sem, List.getD_eq_default _ _ (by omega), M.sem_zero] at this
    exact zero_ne_one this
  have ht : (Fc.take (GPoly.toPoly M Fc).natDegree).length = (GPoly.toPoly M Fc).natDegree := by rw [List.length_take]; omega
  refine ⟨?_, ?_, fun c ↦ ?_, fun c t ht ↦ ?_⟩
  · show (D.gens.map _ ++ _).length = (_ :: D.R).length
    rw [List.length_append, List.length_map, h.len]; rfl
  · rw [hv]
    refine h.vals.root (fun s hs ↦ ?_) ?_
    · obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hs
      have := h.innL_mem _ hu
      rwa [ht] at this
    · rw [PP.eval_neg, h.eval_innL Fc, eq_neg_iff_add_eq_zero, toPoly_eq_sum M _ ht]
      have h1 := congrArg (AdjoinRoot.mk (GPoly.toPoly M Fc)) hmon.out.as_sum
      rw [AdjoinRoot.mk_self, map_add, map_pow, AdjoinRoot.mk_X] at h1
      rw [h1]
      refine congrArg (_ + AdjoinRoot.mk _ ·) (Finset.sum_congr rfl fun k hk ↦ ?_)
      have hk := Finset.mem_range.1 hk
      rw [coeff_toPoly_sem, List.getD_eq_getElem _ _ (ht.symm ▸ hk), List.getElem_take, List.getD_eq_getElem _ _ (hk.trans_le hF)]
  · rw [hv]; exact h.eval_innL Fc c
  · exact (h.innL_mem c ht).1

end

/-- Rational numbers. -/
def baseQ : Base ℚ := ⟨[], PP.ofRat, []⟩

lemma baseQ_ok {O : COps ℚ} (M : CField ℚ ℚ O) (hM : ∀ a, M.sem a = a) : baseQ.Ok M := by
  have hv : ∀ j, baseQ.val M j = 0 := fun j ↦ by rw [Base.val, show baseQ.gens = [] from rfl, List.getD_nil, M.sem_zero]
  refine ⟨rfl, ⟨trivial, fun j _ ↦ hv j, fun p hp hne ↦ ?_⟩, fun c ↦ ((PP.eval_ofRat _ c).trans (Rat.cast_id _)).trans (hM c).symm, fun c t ht ↦ ?_⟩
  · -- only one term is possible, a number
    match p, hp, hne with
    | [t], hp, _ =>
      have h1 : t.2 = [] := List.length_eq_zero_iff.1 (Nat.le_zero.1 (hp.mono t List.mem_cons_self).2.1)
      rw [Poly.eval_cons, h1, Poly.eval_nil, Mono.eval, mul_one, add_zero]
      exact_mod_cast hp.ne t List.mem_cons_self
    | s :: t :: p, hp, _ =>
      have h1 : ∀ u ∈ s :: t :: p, u.2 = [] := fun u hu ↦ List.length_eq_zero_iff.1 (Nat.le_zero.1 (hp.mono u hu).2.1)
      have h2 := (List.pairwise_cons.1 hp.sorted).1 t List.mem_cons_self
      rw [h1 s (by simp), h1 t (by simp)] at h2
      exact absurd h2 (lt_irrefl _)
  · have : t ∈ PP.ofRat c := ht
    unfold PP.ofRat at this
    split_ifs at this
    · simp at this
    · rw [List.mem_singleton.1 this]; simp

/-- **The roots `rs` as atoms.** -/
def rcBase : (rs : List RStep) → Base (RC rs.length)
  | [] => baseQ
  | r :: rs => (rcBase rs).root (rcOps rs).O (rcF r rs) (rcDeg r rs)

/-- **The polynomials have the values of the codes**, and the roots have no other relations. -/
theorem rcBase_ok : ∀ (rs : List RStep) (h : rcOk rs = true), (rcBase rs).Ok (rcModel rs h).M.R.M
  | [], _ => baseQ_ok ratRischField.M fun _ ↦ rfl
  | r :: rs, h =>
    haveI := Fact.mk (rcF_irr (rcModel rs (rcOk_cons h).1) r h)
    haveI := Fact.mk (rcF_monic (rcModel rs (rcOk_cons h).1) r h)
    (rcBase_ok rs (rcOk_cons h).1).root (rcF r rs) (rcDeg_eq (rcModel rs (rcOk_cons h).1) h)

end VerifiedRisch.Flat
