import VerifiedRisch.FinExt
import VerifiedRisch.MixNull
import VerifiedRisch.LdrRows

/-!
# The Risch equation at one place, order by order

Let `L ⊇ K` be differential fields, `D y = y′ + a y`, and `V ⊆ L` a `K`-space of finite dimension. We look for all `y ∈ V` and constants
`c` of `K` with `D y = Σ cⱼ bⱼ`. At one place of `L` with residue field `k ⊇ K` the elements have orders and leading coefficients in `k`.
`D` takes order `≥ i` to order `≥ i − d`, and the leading coefficient of `D y` is `Λ i` of that of `y`, where `Λ i z = z′ + g z` or
`Λ i z = φ z`. So the equation for a leading coefficient is one over `k`, a finite extension of `K`.

`placeStep` passes from order `i` to `i + 1`. Its state is a list of triples `(c, Y, R)` with `R = Σ cⱼ bⱼ − D Y` of order `≥ i − d`, such
that every solution is a combination of the `(c, Y)` over the constants up to an element of `V` of order `≥ i`
(`StOk`, `placeStep_ok`). When no element of `V` has a larger order, the equation `Σ πₚ Rₚ = 0` is all that is left (`placeSol_spec`).
-/

open Differential

namespace VerifiedRisch

/-- `L` and its computable model as a `K`-vector space: the codes of the elements of `K`, and the linear conditions over `K` that say
that a combination of elements of `L` vanishes. -/
structure LinOps (α β : Type*) where
  Q : COps β
  emb : α → β
  rows : List β → List (List α)

section Code

variable {α β κ : Type*} (O : COps α)

/-- `Σ xⱼ yⱼ`. -/
def LinOps.comb (E : LinOps α β) (x : List α) (ys : List β) : β :=
  ((List.range ys.length).map fun j ↦ E.Q.mul (E.emb (x.getD j O.zero)) (ys.getD j E.Q.zero)).foldr E.Q.add E.Q.zero

/-- `y′ + a y`. -/
def LinOps.dOp (E : LinOps α β) (a y : β) : β := E.Q.add (E.Q.deriv y) (E.Q.mul a y)

/-- One order. `lc`: leading coefficients on `V`, `lcR`: on the right-hand sides, `slv`: the equation in the residue field, `B`: a spanning
list of the elements of `V` of order `≥ i`. -/
def placeStep (E : LinOps α β) (F : LinOps α κ) (a : β) (m : ℕ) (lc lcR : β → κ) (slv : List κ → List (List α × κ))
    (st : List (List α × β × β) × List β) : List (List α × β × β) × List β :=
  let S := st.1
  let B := st.2
  let g := B.map lc
  let T := slv (S.map fun s ↦ lcR s.2.2)
  let V := mixNull O B.length T.length (F.rows (g.map F.Q.neg ++ T.map Prod.snd))
  (V.map fun v ↦
    let π := vcomb O S.length (T.map Prod.fst) (v.drop B.length)
    let e := E.comb O (v.take B.length) B
    (vcomb O m (S.map Prod.fst) π, E.Q.add (E.comb O π (S.map fun s ↦ s.2.1)) e,
      E.Q.add (E.comb O π (S.map fun s ↦ s.2.2)) (E.Q.neg (E.dOp a e))),
    (linNull O B.length (F.rows g)).map fun v ↦ E.comb O v B)

end Code

section Semantics

variable {α β κ : Type*} {O : COps α} {K L k : Type*} [Field K] [Differential K] [Field L] [Differential L] [Algebra K L] [Field k]
  [Differential k] [Algebra K k] (M : CField α K O)

/-- The specification of `LinOps`. -/
structure LinModel (E : LinOps α β) (N : CField β L E.Q) : Prop where
  emb : ∀ a, N.sem (E.emb a) = algebraMap K L (M.sem a)
  rows : ∀ (ys : List β) (x : ℕ → K), ∑ j ∈ Finset.range ys.length, x j • N.sem (ys.getD j E.Q.zero) = 0 ↔
    ∀ ρ ∈ E.rows ys, rapp M ys.length ρ x = 0

variable {M}

/-- `Σ xⱼ yⱼ` for codes `yⱼ`. -/
noncomputable def ysum {Q : COps β} (N : CField β L Q) (x : ℕ → K) (ys : List β) : L :=
  ∑ j ∈ Finset.range ys.length, x j • N.sem (ys.getD j Q.zero)

variable {E : LinOps α β} {N : CField β L E.Q} {F : LinOps α κ} {Nk : CField κ k F.Q}

omit [Differential K] in
lemma ysum_congr {x x' : ℕ → K} {ys : List β} (h : ∀ j < ys.length, x j = x' j) : ysum N x ys = ysum N x' ys :=
  Finset.sum_congr rfl fun j hj ↦ by rw [h j (Finset.mem_range.1 hj)]

lemma sem_comb (hE : LinModel M E N) (x : List α) (ys : List β) : N.sem (E.comb O x ys) = ysum N (vec M x) ys := by
  have h : ∀ l : List ℕ, N.sem ((l.map fun j ↦ E.Q.mul (E.emb (x.getD j O.zero)) (ys.getD j E.Q.zero)).foldr E.Q.add E.Q.zero) =
      (l.map fun j ↦ vec M x j • N.sem (ys.getD j E.Q.zero)).sum := fun l ↦ by
    induction l with
    | nil => simp [N.sem_zero]
    | cons j l ih =>
      simp only [List.map_cons, List.foldr_cons, List.sum_cons, N.sem_add, N.sem_mul, hE.emb, ih, Algebra.smul_def, vec]
  rw [LinOps.comb, h, ysum, Finset.sum_range]
  rw [← List.sum_ofFn, List.ofFn_eq_map, ← List.map_coe_finRange_eq_range, List.map_map]
  rfl

lemma sem_dOp (a y : β) : N.sem (E.dOp a y) = (N.sem y)′ + N.sem a * N.sem y := by
  rw [LinOps.dOp, N.sem_add, N.sem_deriv, N.sem_mul]

/-- `Σₚ πₚ (Σⱼ xₚⱼ yⱼ)`. -/
lemma ysum_bval (π : ℕ → K) (xs : List (List α)) (ys : List β) :
    ysum N (bval M xs π) ys = ∑ p ∈ Finset.range xs.length, π p • ysum N (vec M (xs.getD p [])) ys := by
  simp only [ysum, bval, Finset.sum_smul, Finset.smul_sum, mul_smul]
  exact Finset.sum_comm

/-- A leading coefficient on `V` with kernel `V'`. -/
structure LcMap (V V' : Submodule K L) (lc : L → k) : Prop where
  add : ∀ x ∈ V, ∀ y ∈ V, lc (x + y) = lc x + lc y
  smul : ∀ (c : K), ∀ x ∈ V, lc (c • x) = c • lc x
  ker : ∀ x ∈ V, lc x = 0 ↔ x ∈ V'

omit [Differential K] [Differential L] [Differential k] in
lemma LcMap.sum {V V' : Submodule K L} {lc : L → k} (h : LcMap V V' lc) (c : ℕ → K) (x : ℕ → L) (n : ℕ) (hx : ∀ j < n, x j ∈ V) :
    lc (∑ j ∈ Finset.range n, c j • x j) = ∑ j ∈ Finset.range n, c j • lc (x j) := by
  induction n with
  | zero => simpa using (h.ker 0 V.zero_mem).2 V'.zero_mem
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, h.add _ (V.sum_mem fun j hj ↦ V.smul_mem _ (hx j (by
      have := Finset.mem_range.1 hj; omega))) _ (V.smul_mem _ (hx n (by omega))), h.smul _ _ (hx n (by omega)),
      ih fun j hj ↦ hx j (by omega)]

variable (M Nk) in
/-- `slv hs` spans the solutions `(π, z)` of `Λ z = Σ πₚ hₚ`. -/
def SlvSpec (Λ : k → k) (slv : List κ → List (List α × κ)) : Prop :=
  ∀ hs : List κ, (∀ s ∈ slv hs, (∀ j, (vec M s.1 j)′ = 0) ∧ Λ (Nk.sem s.2) = ysum Nk (vec M s.1) hs) ∧
    ∀ (π : ℕ → K) (z : k), (∀ j, (π j)′ = 0) → Λ z = ysum Nk π hs →
      ∃ σ : ℕ → K, (∀ q, (σ q)′ = 0) ∧ (∀ j < hs.length, π j = bval M ((slv hs).map Prod.fst) σ j) ∧
        z = ysum Nk σ ((slv hs).map Prod.snd)

variable (M N) in
/-- **The state at one order.** `VV`: the space of the unknown, `Vi`: its part of order `≥ i`, `Wi`: the elements of order `≥ i − d`. -/
structure StOk (a : β) (bs : List β) (VV Vi Wi : Submodule K L) (S : List (List α × β × β)) (B : List β) : Prop where
  const : ∀ s ∈ S, ∀ j, (vec M s.1 j)′ = 0
  mem : ∀ s ∈ S, N.sem s.2.1 ∈ VV
  res : ∀ s ∈ S, N.sem s.2.2 = ysum N (vec M s.1) bs - ((N.sem s.2.1)′ + N.sem a * N.sem s.2.1)
  ord : ∀ s ∈ S, N.sem s.2.2 ∈ Wi
  basis : ∀ b ∈ B, N.sem b ∈ Vi
  span : ∀ y ∈ Vi, ∃ x : ℕ → K, y = ysum N x B
  complete : ∀ (c : ℕ → K) (y : L), (∀ j, (c j)′ = 0) → y ∈ VV → y′ + N.sem a * y = ysum N c bs →
    ∃ π : ℕ → K, (∀ p, (π p)′ = 0) ∧ (∀ j < bs.length, c j = bval M (S.map Prod.fst) π j) ∧
      y - ysum N π (S.map fun s ↦ s.2.1) ∈ Vi

omit [Differential K] in
lemma ysum_append {Q : COps β} {N : CField β L Q} (x : ℕ → K) (l₁ l₂ : List β) :
    ysum N x (l₁ ++ l₂) = ysum N x l₁ + ysum N (fun j ↦ x (l₁.length + j)) l₂ := by
  rw [ysum, List.length_append, Finset.sum_range_add]
  congr 1
  · refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [List.getD_append _ _ _ _ (Finset.mem_range.1 hj)]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [List.getD_append_right _ _ _ _ (by omega), Nat.add_sub_cancel_left]

omit [Differential K] in
/-- A map on codes that has a meaning on the listed elements. -/
lemma ysum_map {γ : Type*} (x : ℕ → K) (l : List γ) (f : γ → β) (d : γ) :
    ysum N x (l.map f) = ∑ j ∈ Finset.range l.length, x j • N.sem (f (l.getD j d)) := by
  rw [ysum, List.length_map]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj' := Finset.mem_range.1 hj
  rw [List.getD_eq_getElem _ _ (by simpa using hj'), List.getElem_map, List.getD_eq_getElem _ _ hj']

omit [Differential K] in
lemma ysum_neg (x : ℕ → K) (ys : List β) : ysum N x (ys.map E.Q.neg) = -ysum N x ys := by
  rw [ysum_map x ys _ E.Q.zero, ysum, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [N.sem_neg, smul_neg]

lemma vec_drop_fun (n : ℕ) (v : List α) : vec M (v.drop n) = fun j ↦ vec M v (n + j) := funext (vec_drop n v)

/-- `D` is linear over the constants. -/
lemma dOp_sum [DifferentialAlgebra K L] (f : L) (π : ℕ → K) (hπ : ∀ p, (π p)′ = 0) (n : ℕ) (Y : ℕ → L) :
    (∑ p ∈ Finset.range n, π p • Y p)′ + f * ∑ p ∈ Finset.range n, π p • Y p =
      ∑ p ∈ Finset.range n, π p • ((Y p)′ + f * Y p) := by
  rw [map_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Algebra.smul_def, Algebra.smul_def, Derivation.leibniz, deriv_algebraMap, hπ p, map_zero, smul_zero, add_zero, smul_eq_mul]
  ring

/-- The right-hand sides of the state, combined. -/
lemma StOk.comb [DifferentialAlgebra K L] {a : β} {bs : List β} {VV Vi Wi : Submodule K L} {S : List (List α × β × β)} {B : List β}
    (h : StOk M N a bs VV Vi Wi S B) (π : ℕ → K) (hπ : ∀ p, (π p)′ = 0) : ysum N π (S.map fun s ↦ s.2.2) =
      ysum N (bval M (S.map Prod.fst) π) bs -
        ((ysum N π (S.map fun s ↦ s.2.1))′ + N.sem a * ysum N π (S.map fun s ↦ s.2.1)) := by
  rw [ysum_map π S _ (([], E.Q.zero, E.Q.zero) : List α × β × β), ysum_map π S _ (([], E.Q.zero, E.Q.zero) : List α × β × β),
    dOp_sum _ π hπ, ysum_bval, List.length_map, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  have hp' := Finset.mem_range.1 hp
  rw [h.res _ (by rw [List.getD_eq_getElem _ _ hp']; exact List.getElem_mem _), smul_sub,
    List.getD_eq_getElem (S.map _) _ (by simpa using hp'), List.getElem_map, List.getD_eq_getElem S _ hp']

/-- **One order is exact.** -/
theorem placeStep_ok [DifferentialAlgebra K L] (hE : LinModel M E N) (hF : LinModel M F Nk) {a : β} {bs : List β}
    {VV Vi Vi' Wi Wi' : Submodule K L} (hVV : Vi ≤ VV) {lcL lcRL : L → k} (h1 : LcMap Vi Vi' lcL) (h2 : LcMap Wi Wi' lcRL)
    (hV' : Vi' ≤ Vi) {lc lcR : β → κ} (hlc : ∀ y, N.sem y ∈ Vi → Nk.sem (lc y) = lcL (N.sem y))
    (hlcR : ∀ y, N.sem y ∈ Wi → Nk.sem (lcR y) = lcRL (N.sem y)) {Λ : k → k}
    (hΛ : ∀ (c : ℕ → K) (z : ℕ → k) (n : ℕ), (∀ j, (c j)′ = 0) →
      Λ (∑ j ∈ Finset.range n, c j • z j) = ∑ j ∈ Finset.range n, c j • Λ (z j))
    (hD : ∀ y ∈ Vi, y′ + N.sem a * y ∈ Wi ∧ lcRL (y′ + N.sem a * y) = Λ (lcL y)) {slv : List κ → List (List α × κ)}
    (hslv : SlvSpec M Nk Λ slv) {st : List (List α × β × β) × List β} (h : StOk M N a bs VV Vi Wi st.1 st.2) :
    StOk M N a bs VV Vi' Wi' (placeStep O E F a bs.length lc lcR slv st).1 (placeStep O E F a bs.length lc lcR slv st).2 := by
  obtain ⟨S, B⟩ := st
  obtain ⟨hc, hmem, hres, hord, hB, hspan, hcomp⟩ := h
  dsimp only at hc hmem hres hord hB hspan hcomp
  set d₀ : List α × β × β := ([], E.Q.zero, E.Q.zero)
  have hget : ∀ p < S.length, S.getD p d₀ ∈ S := fun p hp ↦ by
    rw [List.getD_eq_getElem _ _ hp]; exact List.getElem_mem _
  have hgetB : ∀ b < B.length, N.sem (B.getD b E.Q.zero) ∈ Vi := fun b hb ↦ by
    rw [List.getD_eq_getElem _ _ hb]; exact hB _ (List.getElem_mem _)
  -- leading coefficients of combinations
  have hBV : ∀ x : ℕ → K, ysum N x B ∈ Vi := fun x ↦
    Vi.sum_mem fun b hb ↦ Vi.smul_mem _ (hgetB b (Finset.mem_range.1 hb))
  have hBl : ∀ x : ℕ → K, ysum Nk x (B.map lc) = lcL (ysum N x B) := fun x ↦ by
    rw [ysum_map x B lc E.Q.zero, ysum, h1.sum _ _ _ hgetB]
    exact Finset.sum_congr rfl fun b hb ↦ by rw [hlc _ (hgetB b (Finset.mem_range.1 hb))]
  have hRW : ∀ x : ℕ → K, ysum N x (S.map fun s ↦ s.2.2) ∈ Wi := fun x ↦ by
    rw [ysum_map x S _ d₀]
    exact Wi.sum_mem fun p hp ↦ Wi.smul_mem _ (hord _ (hget p (Finset.mem_range.1 hp)))
  have hRl : ∀ x : ℕ → K, ysum Nk x (S.map fun s ↦ lcR s.2.2) = lcRL (ysum N x (S.map fun s ↦ s.2.2)) := fun x ↦ by
    rw [ysum_map x S _ d₀, ysum_map x S _ d₀, h2.sum _ _ _ fun p hp ↦ hord _ (hget p hp)]
    exact Finset.sum_congr rfl fun p hp ↦ by rw [hlcR _ (hord _ (hget p (Finset.mem_range.1 hp)))]
  have hYV : ∀ x : ℕ → K, ysum N x (S.map fun s ↦ s.2.1) ∈ VV := fun x ↦ by
    rw [ysum_map x S _ d₀]
    exact VV.sum_mem fun p hp ↦ VV.smul_mem _ (hmem _ (hget p (Finset.mem_range.1 hp)))
  have hcomb := StOk.comb ⟨hc, hmem, hres, hord, hB, hspan, hcomp⟩
  unfold placeStep
  dsimp only
  set T := slv (S.map fun s ↦ lcR s.2.2)
  obtain ⟨hs1, hs2⟩ := hslv (S.map fun s ↦ lcR s.2.2)
  change ∀ s ∈ T, _ at hs1
  set ys := (B.map lc).map F.Q.neg ++ T.map Prod.snd with hys
  have hyl : ys.length = B.length + T.length := by simp [hys]
  have hysum : ∀ x : ℕ → K, ysum Nk x ys = ysum Nk (fun j ↦ x (B.length + j)) (T.map Prod.snd) - lcL (ysum N x B) := fun x ↦ by
    rw [hys, ysum_append, ysum_neg, hBl, List.length_map, List.length_map]; ring
  obtain ⟨hm1, hm2, hm3⟩ := mixNull_spec M B.length T.length (F.rows ys)
  set V := mixNull O B.length T.length (F.rows ys)
  have hrel : ∀ v ∈ V, lcL (ysum N (vec M v) B) = ysum Nk (fun j ↦ vec M v (B.length + j)) (T.map Prod.snd) := fun v hv ↦ by
    have := (hF.rows ys (vec M v)).2 (by rw [hyl]; exact hm2 v hv)
    change ysum Nk _ ys = 0 at this
    rw [hysum, sub_eq_zero] at this
    exact this.symm
  have hπ : ∀ v : List α, ∀ p < S.length, vec M (vcomb O S.length (T.map Prod.fst) (v.drop B.length)) p =
      bval M (T.map Prod.fst) (fun j ↦ vec M v (B.length + j)) p := fun v p hp ↦ by
    rw [vec_vcomb, ite_eq_left hp, vec_drop_fun]
  have hTc : ∀ w ∈ T.map Prod.fst, ∀ j, (vec M w j)′ = 0 := fun w hw ↦ by
    obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hw; exact (hs1 s hs).1
  have hπc : ∀ v ∈ V, ∀ p, (vec M (vcomb O S.length (T.map Prod.fst) (v.drop B.length)) p)′ = 0 := fun v hv p ↦ by
    rw [vec_vcomb]; split_ifs
    · rw [vec_drop_fun]; exact deriv_bval hTc (hm1 v hv) p
    · exact map_zero _
  have he : ∀ v : List α, N.sem (E.comb O (v.take B.length) B) = ysum N (vec M v) B := fun v ↦ by
    rw [sem_comb hE]; exact ysum_congr fun j hj ↦ by rw [vec_take, ite_eq_left hj]
  -- `Λ` of a combination of solutions in the residue field
  have hΛT : ∀ σ : ℕ → K, (∀ q, (σ q)′ = 0) → Λ (ysum Nk σ (T.map Prod.snd)) =
      ysum Nk (bval M (T.map Prod.fst) σ) (S.map fun s ↦ lcR s.2.2) := fun σ hσ ↦ by
    rw [ysum_map σ T _ (([], F.Q.zero) : List α × κ), hΛ σ _ _ hσ, ysum_bval, List.length_map]
    refine Finset.sum_congr rfl fun q hq ↦ ?_
    have hq' := Finset.mem_range.1 hq
    rw [List.getD_eq_getElem (T.map _) _ (by simpa using hq'), List.getElem_map, List.getD_eq_getElem T _ hq',
      (hs1 _ (List.getElem_mem _)).2]
  have hV'd : ∀ v ∈ V, N.sem (E.Q.add (E.comb O (vcomb O S.length (T.map Prod.fst) (v.drop B.length)) (S.map fun s ↦ s.2.2))
      (E.Q.neg (E.dOp a (E.comb O (v.take B.length) B)))) =
      ysum N (vec M (vcomb O S.length (T.map Prod.fst) (v.drop B.length))) (S.map fun s ↦ s.2.2) -
        ((ysum N (vec M v) B)′ + N.sem a * ysum N (vec M v) B) := fun v _ ↦ by
    rw [N.sem_add, N.sem_neg, sem_dOp, he, sem_comb hE, sub_eq_add_neg]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- constants
    simp only [List.mem_map]
    rintro _ ⟨v, hv, rfl⟩ j
    dsimp only
    rw [vec_vcomb]; split_ifs
    · refine deriv_bval (fun w hw ↦ ?_) (hπc v hv) j
      obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hw; exact hc s hs
    · exact map_zero _
  · -- the solutions lie in `VV`
    simp only [List.mem_map]
    rintro _ ⟨v, hv, rfl⟩
    dsimp only
    rw [N.sem_add, he, sem_comb hE]
    exact VV.add_mem (hYV _) (hVV (hBV _))
  · -- the right-hand sides that remain
    simp only [List.mem_map]
    rintro _ ⟨v, hv, rfl⟩
    dsimp only
    rw [hV'd v hv, hcomb _ (hπc v hv), N.sem_add, he, sem_comb hE, map_add]
    rw [ysum_congr (N := N) (x := vec M (vcomb O bs.length _ _)) (fun j hj ↦ by rw [vec_vcomb, ite_eq_left hj])]
    ring
  · -- their order
    simp only [List.mem_map]
    rintro _ ⟨v, hv, rfl⟩
    dsimp only
    rw [hV'd v hv]
    obtain ⟨hd1, hd2⟩ := hD _ (hBV (vec M v))
    refine (h2.ker _ (Wi.sub_mem (hRW _) hd1)).1 ?_
    rw [sub_eq_add_neg, ← neg_one_smul K, h2.add _ (hRW _) _ (Wi.smul_mem _ hd1), h2.smul _ _ hd1, hd2, hrel v hv,
      hΛT _ (hm1 v hv), ← hRl, neg_one_smul, ← sub_eq_add_neg, sub_eq_zero]
    exact ysum_congr fun p hp ↦ hπ v p (by simpa using hp)
  · -- the next part of the basis
    simp only [List.mem_map]
    rintro _ ⟨v, hv, rfl⟩
    rw [sem_comb hE]
    refine (h1.ker _ (hBV _)).1 ?_
    rw [← hBl]
    refine (hF.rows (B.map lc) (vec M v)).2 ?_
    rw [List.length_map]
    exact (linNull_spec M B.length _).1 v hv
  · intro y hy
    obtain ⟨x, rfl⟩ := hspan y (hV' hy)
    obtain ⟨z, hz⟩ := (linNull_spec M B.length (F.rows (B.map lc))).2 x (by
      have := (hF.rows (B.map lc) x).1 (by change ysum Nk _ _ = 0; rw [hBl]; exact (h1.ker _ (hBV _)).2 hy)
      rwa [List.length_map] at this)
    refine ⟨z, ?_⟩
    rw [ysum_congr hz, ysum_bval, ysum_map z _ _ ([] : List α)]
    exact Finset.sum_congr rfl fun l _ ↦ by rw [sem_comb hE]
  · -- completeness
    intro c y hcc hyV hy
    obtain ⟨π, hπ0, hcπ, hr⟩ := hcomp c y hcc hyV hy
    set r := y - ysum N π (S.map fun s ↦ s.2.1) with hrdef
    have hDr : r′ + N.sem a * r = ysum N π (S.map fun s ↦ s.2.2) := by
      rw [hcomb π hπ0, ← ysum_congr hcπ, ← hy, hrdef, map_sub]; ring
    have hz : Λ (lcL r) = ysum Nk π (S.map fun s ↦ lcR s.2.2) := by
      rw [← (hD r hr).2, hDr, hRl]
    obtain ⟨σ, hσ0, hσπ, hσz⟩ := hs2 π _ hπ0 hz
    obtain ⟨x, hx⟩ := hspan r hr
    set w : ℕ → K := fun j ↦ if j < B.length then x j else σ (j - B.length) with hw
    have hwσ : (fun j ↦ w (B.length + j)) = σ := funext fun j ↦ by simp [hw]
    have hwB : ysum N w B = r := by rw [hx]; exact ysum_congr fun j hj ↦ by simp [hw, hj]
    obtain ⟨ζ, hζ0, hζ⟩ := hm3 w (fun j _ ↦ by rw [congrFun hwσ j]; exact hσ0 j) (by
      rw [← hyl]
      refine (hF.rows ys w).1 ?_
      change ysum Nk w ys = 0
      rw [hysum, hwσ, hwB, sub_eq_zero]; exact hσz.symm)
    simp only [congrFun hwσ] at hζ
    have hσ' : ∀ j < T.length, σ j = ∑ l ∈ Finset.range V.length, ζ l * vec M (V.getD l []) (B.length + j) := fun j hj ↦ hζ j hj
    -- `π` in terms of `ζ`
    have hπζ : ∀ p < S.length, π p =
        bval M (V.map fun v ↦ vcomb O S.length (T.map Prod.fst) (v.drop B.length)) ζ p := fun p hp ↦ by
      rw [hσπ p (by simpa using hp), bval, bval, List.length_map]
      simp only [List.length_map]
      rw [Finset.sum_congr rfl fun q hq ↦ by rw [hσ' q (Finset.mem_range.1 hq), Finset.sum_mul], Finset.sum_comm]
      refine Finset.sum_congr rfl fun l hl ↦ ?_
      rw [List.getD_eq_getElem (V.map _) _ (by simpa using hl), List.getElem_map, hπ _ p hp, bval, List.length_map, Finset.mul_sum,
        ← List.getD_eq_getElem V [] (Finset.mem_range.1 hl)]
      exact Finset.sum_congr rfl fun q _ ↦ by ring
    refine ⟨ζ, hζ0, fun j hj ↦ ?_, ?_⟩
    · rw [hcπ j hj, bval_congr (M := M) (S.map Prod.fst) π _ (fun p hp ↦ hπζ p (by simpa using hp)) j, List.map_map]
      have := bval_vcomb (M := M) bs.length (S.map Prod.fst)
        (V.map fun v ↦ vcomb O S.length (T.map Prod.fst) (v.drop B.length)) ζ j hj
      rw [List.map_map] at this
      exact this.symm
    · have hYζ : ysum N ζ ((V.map fun v ↦ (vcomb O bs.length (S.map Prod.fst) (vcomb O S.length (T.map Prod.fst) (v.drop B.length)),
          E.Q.add (E.comb O (vcomb O S.length (T.map Prod.fst) (v.drop B.length)) (S.map fun s ↦ s.2.1)) (E.comb O (v.take B.length) B),
          E.Q.add (E.comb O (vcomb O S.length (T.map Prod.fst) (v.drop B.length)) (S.map fun s ↦ s.2.2))
            (E.Q.neg (E.dOp a (E.comb O (v.take B.length) B))))).map fun s ↦ s.2.1) =
          ysum N π (S.map fun s ↦ s.2.1) + ysum N (bval M V ζ) B := by
        rw [List.map_map, ysum_map ζ V _ ([] : List α), ysum_bval, ysum_congr (N := N) (ys := S.map fun s ↦ s.2.1)
          (fun p hp ↦ hπζ p (by simpa using hp)), ysum_bval, List.length_map, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun l hl ↦ ?_
        rw [Function.comp_apply, N.sem_add, he, sem_comb hE, smul_add, List.getD_eq_getElem (V.map _) _ (by simpa using hl),
          List.getElem_map, ← List.getD_eq_getElem V [] (Finset.mem_range.1 hl)]
      rw [hYζ, ← sub_sub, ← hrdef]
      refine (h1.ker _ (Vi.sub_mem hr (hBV _))).1 ?_
      rw [sub_eq_add_neg, ← neg_one_smul K, h1.add _ hr _ (Vi.smul_mem _ (hBV _)), h1.smul _ _ (hBV _), neg_one_smul, ← sub_eq_add_neg,
        sub_eq_zero, hσz, ← hBl, ysum_bval, ysum_congr (N := Nk) (ys := T.map Prod.snd) (x' := fun j ↦ bval M V ζ (B.length + j))
        (fun j hj ↦ hζ j (by simpa using hj))]
      simp only [ysum, bval, Finset.sum_smul, mul_smul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l hl ↦ ?_
      rw [← Finset.smul_sum]
      congr 1
      have hv : V.getD l [] ∈ V := by
        rw [List.getD_eq_getElem _ _ (Finset.mem_range.1 hl)]; exact List.getElem_mem _
      exact (hrel _ hv).symm.trans (hBl _).symm

/-- A place of `L` with residue field `k`: orders, leading coefficients and how they meet the operations. `ω` is the residue of `π′/π` for
a uniformizer `π`. -/
structure DPlace (K L k : Type*) [Field K] [Field L] [Differential L] [Algebra K L] [Field k] [Differential k] [Algebra K k] where
  fil : ℤ → Submodule K L
  lc : ℤ → L → k
  ω : k
  anti : ∀ i, fil (i + 1) ≤ fil i
  map : ∀ i, LcMap (fil i) (fil (i + 1)) (lc i)
  deriv : ∀ i, ∀ y ∈ fil i, y′ ∈ fil i ∧ lc i y′ = (lc i y)′ + i * ω * lc i y
  mul : ∀ i j, ∀ x ∈ fil i, ∀ y ∈ fil j, x * y ∈ fil (i + j) ∧ lc (i + j) (x * y) = lc i x * lc j y

namespace DPlace

variable (P : DPlace K L k)

omit [Differential K] in
lemma anti_le {i j : ℤ} (h : i ≤ j) : P.fil j ≤ P.fil i := by
  obtain ⟨n, rfl⟩ := Int.le.dest h
  induction n with
  | zero => simp
  | succ n ih => exact (by simpa [add_assoc] using P.anti (i + n) : P.fil (i + ↑(n + 1)) ≤ _).trans (ih (by omega))

/-- The operator on leading coefficients of order `i`, when `a` has order `≥ −d`, and `= −d` if `d > 0`. -/
noncomputable def Λ (a : L) (d : ℕ) (i : ℤ) (z : k) : k :=
  if d = 0 then z′ + (P.lc 0 a + i * P.ω) * z else P.lc (-d) a * z

lemma Λ_sum [DifferentialAlgebra K k] (a : L) (d : ℕ) (i : ℤ) (c : ℕ → K) (z : ℕ → k) (n : ℕ) (hc : ∀ j, (c j)′ = 0) :
    P.Λ a d i (∑ j ∈ Finset.range n, c j • z j) = ∑ j ∈ Finset.range n, c j • P.Λ a d i (z j) := by
  unfold Λ
  split_ifs
  · exact dOp_sum _ c hc n z
  · rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by rw [mul_smul_comm]

omit [Differential K] in
lemma dOp_mem (a : L) (d : ℕ) (ha : a ∈ P.fil (-d)) (i : ℤ) (y : L) (hy : y ∈ P.fil i) :
    y′ + a * y ∈ P.fil (i - d) ∧ P.lc (i - d) (y′ + a * y) = P.Λ a d i (P.lc i y) := by
  obtain ⟨h1, h2⟩ := P.deriv i y hy
  obtain ⟨h3, h4⟩ := P.mul (-d) i a ha y hy
  rw [show -(d : ℤ) + i = i - d by ring] at h3 h4
  have h1' : y′ ∈ P.fil (i - d) := P.anti_le (by omega) h1
  refine ⟨add_mem h1' h3, ?_⟩
  rw [(P.map _).add _ h1' _ h3, h4, Λ]
  split_ifs with hd
  · subst hd
    simp only [Nat.cast_zero, sub_zero, neg_zero] at h2 ⊢
    rw [h2]; ring
  · rw [((P.map (i - d)).ker _ h1').2 (P.anti_le (by omega) h1), zero_add]

end DPlace

end Semantics

section Loop

variable {α β κ : Type*} (O : COps α)

/-- What the solver knows of a place: leading coefficients, `ω`, and the equation over the residue field. -/
structure PlaceOps (α β κ : Type*) where
  E : LinOps α β
  F : LinOps α κ
  lc : ℤ → β → κ
  ω : κ
  sol : κ → List κ → List (List α × κ)

variable (P : PlaceOps α β κ)

/-- The equation `Λ i z = Σ πₚ hₚ`. -/
def PlaceOps.slv (a : β) (d : ℕ) (i : ℤ) (hs : List κ) : List (List α × κ) :=
  if d = 0 then P.sol (P.F.Q.add (P.lc 0 a) (P.F.Q.mul (intCode P.F.Q i) P.ω)) hs
  else (constNull O hs.length []).map fun π ↦ (π, P.F.Q.mul (P.F.Q.inv (P.lc (-d) a)) (P.F.comb O π hs))

/-- `n` orders, from `i` up. -/
def PlaceOps.loop (a : β) (d m : ℕ) : ℕ → ℤ → List (List α × β × β) × List β → List (List α × β × β) × List β
  | 0, _, st => st
  | n + 1, i, st => loop a d m n (i + 1) (placeStep O P.E P.F a m (P.lc i) (P.lc (i - d)) (P.slv O a d i) st)

/-- **All solutions of `y′ + a y = Σ cⱼ bⱼ` in the span of `B`**, whose elements have orders from `i` to `i + n − 1`. -/
def PlaceOps.solve (a : β) (d : ℕ) (i : ℤ) (n : ℕ) (B bs : List β) : List (List α × β) :=
  let S := (P.loop O a d bs.length n i ((constNull O bs.length []).map fun c ↦ (c, P.E.Q.zero, P.E.comb O c bs), B)).1
  (constNull O S.length (P.E.rows (S.map fun s ↦ s.2.2))).map fun v ↦
    (vcomb O bs.length (S.map Prod.fst) v, P.E.comb O v (S.map fun s ↦ s.2.1))

/-- The pole order of `a` at the place, at most `D`. -/
def PlaceOps.poleOrd (a : β) : ℕ → ℕ
  | 0 => 0
  | D + 1 => if P.F.Q.isZero (P.lc (-(D + 1 : ℕ)) a) then poleOrd a D else D + 1

end Loop

section LoopSpec

variable {α β κ : Type*} {O : COps α} {K L k : Type*} [Field K] [Differential K] [Field L] [Differential L] [Algebra K L] [Field k]
  [Differential k] [Algebra K k] {M : CField α K O} {P : PlaceOps α β κ} {N : CField β L P.E.Q} {Nk : CField κ k P.F.Q}

variable (M N Nk) in
/-- The codes describe the place `v`. -/
structure PlaceModel (P : PlaceOps α β κ) (N : CField β L P.E.Q) (Nk : CField κ k P.F.Q) (v : DPlace K L k) : Prop where
  E : LinModel M P.E N
  F : LinModel M P.F Nk
  lc : ∀ i y, N.sem y ∈ v.fil i → Nk.sem (P.lc i y) = v.lc i (N.sem y)
  ω : Nk.sem P.ω = v.ω
  sol : ∀ f hs, SolSpan M Nk f hs (P.sol f hs)

/-- `π = Σ_q π_q e_q` for the unit vectors `constNull O n []`. -/
lemma constNull_nil (n : ℕ) : (∀ v ∈ constNull O n [], ∀ j, (vec M v j)′ = 0) ∧ ∀ x : ℕ → K, (∀ j < n, (x j)′ = 0) →
    ∃ z : ℕ → K, (∀ l, (z l)′ = 0) ∧ ∀ j < n, x j = bval M (constNull O n []) z j := by
  obtain ⟨h1, -, h3⟩ := constNull_spec M n []
  exact ⟨h1, fun x hx ↦ h3 x hx (by simp)⟩

variable {v : DPlace K L k}

/-- The equation in the residue field is solved in both cases. -/
theorem slv_spec (hP : PlaceModel M P N Nk v) {a : β} {d : ℕ} (ha : N.sem a ∈ v.fil (-d)) (hφ : d ≠ 0 → v.lc (-d) (N.sem a) ≠ 0)
    (i : ℤ) : SlvSpec M Nk (v.Λ (N.sem a) d i) (P.slv O a d i) := by
  intro hs
  unfold PlaceOps.slv DPlace.Λ
  split_ifs with hd
  · subst hd
    obtain ⟨h1, h2⟩ := hP.sol (P.F.Q.add (P.lc 0 a) (P.F.Q.mul (intCode P.F.Q i) P.ω)) hs
    generalize P.sol (P.F.Q.add (P.lc 0 a) (P.F.Q.mul (intCode P.F.Q i) P.ω)) hs = T at h1 h2 ⊢
    have hf : Nk.sem (P.F.Q.add (P.lc 0 a) (P.F.Q.mul (intCode P.F.Q i) P.ω)) = v.lc 0 (N.sem a) + i * v.ω := by
      rw [Nk.sem_add, Nk.sem_mul, sem_intCode Nk, hP.ω, hP.lc 0 a (by simpa using ha)]
    have hsum : ∀ x : ℕ → K, ∑ j ∈ Finset.range hs.length, algebraMap K k (x j) * Nk.sem (hs.getD j P.F.Q.zero) = ysum Nk x hs :=
      fun x ↦ Finset.sum_congr rfl fun _ _ ↦ (Algebra.smul_def _ _).symm
    have hget1 : ∀ p < T.length, (T.map Prod.fst).getD p [] = (T.getD p ([], P.F.Q.zero)).1 := fun p hp ↦ by
      rw [List.getD_eq_getElem _ _ (by simpa using hp), List.getElem_map, List.getD_eq_getElem _ _ hp]
    have hb : ∀ (π : ℕ → K) (j : ℕ), ∑ p ∈ Finset.range T.length, π p * M.sem ((T.getD p ([], P.F.Q.zero)).1.getD j O.zero) =
        bval M (T.map Prod.fst) π j := fun π j ↦ by
      rw [bval, List.length_map]
      exact Finset.sum_congr rfl fun p hp ↦ by rw [hget1 p (Finset.mem_range.1 hp), vec]
    have hz : ∀ π : ℕ → K, ∑ p ∈ Finset.range T.length, algebraMap K k (π p) * Nk.sem (T.getD p ([], P.F.Q.zero)).2 =
        ysum Nk π (T.map Prod.snd) := fun π ↦ by
      rw [ysum_map π T _ (([], P.F.Q.zero) : List α × κ)]
      exact Finset.sum_congr rfl fun _ _ ↦ (Algebra.smul_def _ _).symm
    simp only [hf, hsum, hb, hz] at h2
    refine ⟨fun s hsT ↦ ⟨h1 s hsT, ?_⟩, fun π z hπ h ↦ (h2 π z fun j _ ↦ hπ j).1 h⟩
    obtain ⟨p, hp, rfl⟩ := List.getElem_of_mem hsT
    have hsum1 : ∀ (g : ℕ → k), ∑ q ∈ Finset.range T.length, (if q = p then (1 : K) else 0) • g q = g p := fun g ↦ by
      rw [Finset.sum_eq_single p (fun q _ hq ↦ by rw [ite_eq_right hq, zero_smul]) (fun h ↦ absurd (Finset.mem_range.2 hp) h),
        ite_eq_left rfl, one_smul]
    refine (h2 (vec M T[p].1) _ fun j _ ↦ h1 _ hsT j).2 ⟨fun q ↦ if q = p then 1 else 0, fun q ↦ by dsimp only; split_ifs <;> simp, fun j _ ↦ ?_, ?_⟩
    · rw [bval, List.length_map, Finset.sum_eq_single p (fun q _ hq ↦ by rw [ite_eq_right hq, zero_mul])
        (fun h ↦ absurd (Finset.mem_range.2 hp) h), ite_eq_left rfl, one_mul, hget1 p hp, List.getD_eq_getElem _ _ hp]
    · rw [ysum_map _ T _ (([], P.F.Q.zero) : List α × κ), hsum1, List.getD_eq_getElem _ _ hp]
  · have hφ' : v.lc (-d) (N.sem a) ≠ 0 := hφ hd
    obtain ⟨h1, h3⟩ := constNull_nil (M := M) hs.length
    have hsem : ∀ π : List α, Nk.sem (P.F.Q.mul (P.F.Q.inv (P.lc (-d) a)) (P.F.comb O π hs)) =
        (v.lc (-d) (N.sem a))⁻¹ * ysum Nk (vec M π) hs := fun π ↦ by
      rw [Nk.sem_mul, Nk.sem_inv, hP.lc _ _ ha, sem_comb hP.F]
    have hfst : ((constNull O hs.length []).map fun π ↦ (π, P.F.Q.mul (P.F.Q.inv (P.lc (-d) a)) (P.F.comb O π hs))).map Prod.fst =
        constNull O hs.length [] := by
      rw [List.map_map]; exact List.map_id _
    refine ⟨?_, fun π z hπ h ↦ ?_⟩
    · simp only [List.mem_map]
      rintro _ ⟨π, hπ, rfl⟩
      exact ⟨h1 π hπ, by dsimp only; rw [hsem, mul_inv_cancel_left₀ hφ']⟩
    · obtain ⟨σ, hσ, hσπ⟩ := h3 π fun j _ ↦ hπ j
      refine ⟨σ, hσ, by rw [hfst]; exact hσπ, ?_⟩
      rw [List.map_map, ysum_map σ _ _ ([] : List α), (eq_inv_mul_iff_mul_eq₀ hφ').2 h, ysum_congr hσπ, ysum_bval, Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ ↦ by rw [Function.comp_apply, hsem, mul_smul_comm]

/-- **`n` orders.** -/
theorem loop_ok [DifferentialAlgebra K L] [DifferentialAlgebra K k] (hP : PlaceModel M P N Nk v) {a : β} {d : ℕ}
    (ha : N.sem a ∈ v.fil (-d)) (hφ : d ≠ 0 → v.lc (-d) (N.sem a) ≠ 0) {bs : List β} {VV : Submodule K L} (n : ℕ) :
    ∀ (i : ℤ) (st : List (List α × β × β) × List β), StOk M N a bs VV (VV ⊓ v.fil i) (v.fil (i - d)) st.1 st.2 →
      StOk M N a bs VV (VV ⊓ v.fil (i + n)) (v.fil (i + n - d)) (P.loop O a d bs.length n i st).1
        (P.loop O a d bs.length n i st).2 := by
  induction n with
  | zero => intro i st h; simpa [PlaceOps.loop] using h
  | succ n ih =>
    intro i st h
    have hstep := placeStep_ok (Vi' := VV ⊓ v.fil (i + 1)) (Wi' := v.fil (i - d + 1)) hP.E hP.F inf_le_left
      (lcL := v.lc i) (lcRL := v.lc (i - d))
      ⟨fun x hx y hy ↦ (v.map i).add x hx.2 y hy.2, fun c x hx ↦ (v.map i).smul c x hx.2,
        fun x hx ↦ ((v.map i).ker x hx.2).trans ⟨fun h ↦ ⟨hx.1, h⟩, fun h ↦ h.2⟩⟩ (v.map _)
      (inf_le_inf_left _ (v.anti i)) (lc := P.lc i) (lcR := P.lc (i - d)) (fun y hy ↦ hP.lc i y hy.2) (fun y hy ↦ hP.lc _ y hy)
      (Λ := v.Λ (N.sem a) d i) (fun c z n hc ↦ v.Λ_sum _ d i c z n hc) (fun y hy ↦ v.dOp_mem _ d ha i y hy.2)
      (slv_spec hP ha hφ i) h
    have := ih (i + 1) _ (by rwa [show i - d + 1 = i + 1 - (d : ℤ) by ring] at hstep)
    rwa [show i + 1 + (n : ℤ) = i + ((n + 1 : ℕ) : ℤ) by push_cast; ring] at this

/-- **The solver is exact on `VV`.** `B` spans `VV`; the orders on `VV` lie between `i` and `i + n − 1`, those of the `bⱼ` are `≥ i − d`. -/
theorem solve_spec [DifferentialAlgebra K L] [DifferentialAlgebra K k] (hP : PlaceModel M P N Nk v) {a : β} {d : ℕ}
    (ha : N.sem a ∈ v.fil (-d)) (hφ : d ≠ 0 → v.lc (-d) (N.sem a) ≠ 0) {bs B : List β} {VV : Submodule K L} {i : ℤ} {n : ℕ}
    (hB : ∀ b ∈ B, N.sem b ∈ VV) (hspan : ∀ y ∈ VV, ∃ x : ℕ → K, y = ysum N x B) (hi : VV ≤ v.fil i)
    (hbs : ∀ b ∈ bs, N.sem b ∈ v.fil (i - d)) (hn : VV ⊓ v.fil (i + n) = ⊥) :
    (∀ s ∈ P.solve O a d i n B bs, (∀ j, (vec M s.1 j)′ = 0) ∧ N.sem s.2 ∈ VV ∧
        (N.sem s.2)′ + N.sem a * N.sem s.2 = ysum N (vec M s.1) bs) ∧
      ∀ (c : ℕ → K) (y : L), (∀ j, (c j)′ = 0) → y ∈ VV → y′ + N.sem a * y = ysum N c bs →
        ∃ π : ℕ → K, (∀ p, (π p)′ = 0) ∧ (∀ j < bs.length, c j = bval M ((P.solve O a d i n B bs).map Prod.fst) π j) ∧
          y = ysum N π ((P.solve O a d i n B bs).map Prod.snd) := by
  have h0 : StOk M N a bs VV (VV ⊓ v.fil i) (v.fil (i - d))
      ((constNull O bs.length []).map fun c ↦ (c, P.E.Q.zero, P.E.comb O c bs)) B := by
    obtain ⟨h1, h3⟩ := constNull_nil (M := M) bs.length
    refine ⟨?_, ?_, ?_, ?_, fun b hb ↦ ⟨hB b hb, hi (hB b hb)⟩, fun y hy ↦ hspan y hy.1, fun c y hc hy _ ↦ ?_⟩
    · simp only [List.mem_map]; rintro _ ⟨c, hc, rfl⟩; exact h1 c hc
    · simp only [List.mem_map]; rintro _ ⟨c, -, rfl⟩; dsimp only; rw [N.sem_zero]; exact VV.zero_mem
    · simp only [List.mem_map]; rintro _ ⟨c, -, rfl⟩; dsimp only
      rw [N.sem_zero, sem_comb hP.E, map_zero, mul_zero, add_zero, sub_zero]
    · simp only [List.mem_map]; rintro _ ⟨c, -, rfl⟩; dsimp only
      rw [sem_comb hP.E]
      exact Submodule.sum_mem _ fun j hj ↦ Submodule.smul_mem _ _ (hbs _ (by
        rw [List.getD_eq_getElem _ _ (Finset.mem_range.1 hj)]; exact List.getElem_mem _))
    · obtain ⟨π, hπ, hcπ⟩ := h3 c fun j _ ↦ hc j
      have h0 : ysum N π (((constNull O bs.length []).map fun c ↦ (c, P.E.Q.zero, P.E.comb O c bs)).map fun s ↦ s.2.1) = 0 := by
        rw [List.map_map, ysum_map π _ _ ([] : List α)]
        exact Finset.sum_eq_zero fun j _ ↦ by rw [Function.comp_apply, N.sem_zero, smul_zero]
      refine ⟨π, hπ, by rw [List.map_map]; simpa [Function.comp_def] using hcπ, ?_⟩
      rw [h0, sub_zero]; exact ⟨hy, hi hy⟩
  have hst := loop_ok hP ha hφ n i (_, B) h0
  unfold PlaceOps.solve
  dsimp only
  generalize (P.loop O a d bs.length n i ((constNull O bs.length []).map fun c ↦ (c, P.E.Q.zero, P.E.comb O c bs), B)) = st at hst ⊢
  obtain ⟨S, B'⟩ := st
  dsimp only at hst ⊢
  rw [hn] at hst
  obtain ⟨hv1, hv2, hv3⟩ := constNull_spec M S.length (P.E.rows (S.map fun s ↦ s.2.2))
  have hzero : ∀ π : ℕ → K, ysum N π (S.map fun s ↦ s.2.2) = 0 ↔
      ∀ ρ ∈ P.E.rows (S.map fun s ↦ s.2.2), rapp M S.length ρ π = 0 := fun π ↦ by
    have := hP.E.rows (S.map fun s ↦ s.2.2) π
    rw [List.length_map] at this
    rwa [ysum, List.length_map]
  set V := constNull O S.length (P.E.rows (S.map fun s ↦ s.2.2))
  refine ⟨?_, fun c y hc hy hD ↦ ?_⟩
  · simp only [List.mem_map]
    rintro _ ⟨w, hw, rfl⟩
    dsimp only
    refine ⟨fun j ↦ ?_, ?_, ?_⟩
    · rw [vec_vcomb]; split_ifs
      · refine deriv_bval (fun u hu ↦ ?_) (hv1 w hw) j
        obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hu; exact hst.const s hs
      · exact map_zero _
    · rw [sem_comb hP.E, ysum_map _ S _ (([], P.E.Q.zero, P.E.Q.zero) : List α × β × β)]
      exact VV.sum_mem fun p hp ↦ VV.smul_mem _ (hst.mem _ (by
        rw [List.getD_eq_getElem _ _ (Finset.mem_range.1 hp)]; exact List.getElem_mem _))
    · have h := hst.comb (vec M w) (hv1 w hw)
      rw [(hzero _).2 (hv2 w hw)] at h
      rw [sem_comb hP.E, ← sub_eq_zero.1 h.symm]
      exact (ysum_congr fun j hj ↦ by rw [vec_vcomb, ite_eq_left hj]).symm
  · obtain ⟨π, hπ, hcπ, hyπ⟩ := hst.complete c y hc hy hD
    rw [Submodule.mem_bot, sub_eq_zero] at hyπ
    obtain ⟨z, hz, hzπ⟩ := hv3 π (fun j _ ↦ hπ j) ((hzero π).1 (by
      rw [hst.comb π hπ, ← hyπ, hD, ysum_congr hcπ, sub_self]))
    refine ⟨z, hz, fun j hj ↦ ?_, ?_⟩
    · rw [hcπ j hj, bval_congr (M := M) (S.map Prod.fst) π _ (fun p hp ↦ hzπ p (by simpa using hp)) j, List.map_map]
      exact (bval_vcomb (M := M) bs.length (S.map Prod.fst) V z j hj).symm
    · rw [hyπ, List.map_map, ysum_map z V _ ([] : List α), ysum_congr (N := N) (ys := S.map fun s ↦ s.2.1)
        (fun p hp ↦ hzπ p (by simpa using hp)), ysum_bval]
      exact Finset.sum_congr rfl fun l _ ↦ by rw [Function.comp_apply, sem_comb hP.E]

/-- `poleOrd` is the pole order. -/
lemma poleOrd_spec (hP : PlaceModel M P N Nk v) (a : β) (D : ℕ) (h : N.sem a ∈ v.fil (-D)) :
    N.sem a ∈ v.fil (-P.poleOrd a D) ∧ (P.poleOrd a D ≠ 0 → v.lc (-P.poleOrd a D) (N.sem a) ≠ 0) := by
  induction D with
  | zero => exact ⟨h, fun h ↦ absurd rfl h⟩
  | succ D ih =>
    rw [PlaceOps.poleOrd]
    split_ifs with h0
    · rw [Nk.isZero_iff, hP.lc _ _ h, (v.map _).ker _ h] at h0
      exact ih (by rwa [show -((D + 1 : ℕ) : ℤ) + 1 = -D by push_cast; ring] at h0)
    · rw [Nk.isZero_iff, hP.lc _ _ h] at h0
      exact ⟨h, fun _ ↦ h0⟩

end LoopSpec

end VerifiedRisch
