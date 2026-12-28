import VerifiedRisch.FinExt
import VerifiedRisch.MixNull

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
noncomputable def ysum {E : LinOps α β} (N : CField β L E.Q) (x : ℕ → K) (ys : List β) : L :=
  ∑ j ∈ Finset.range ys.length, x j • N.sem (ys.getD j E.Q.zero)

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
lemma ysum_append (x : ℕ → K) (l₁ l₂ : List β) :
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
  -- the residues of the state, combined
  have hcomb : ∀ π : ℕ → K, (∀ p, (π p)′ = 0) → ysum N π (S.map fun s ↦ s.2.2) =
      ysum N (bval M (S.map Prod.fst) π) bs -
        ((ysum N π (S.map fun s ↦ s.2.1))′ + N.sem a * ysum N π (S.map fun s ↦ s.2.1)) := fun π hπ ↦ by
    rw [ysum_map π S _ d₀, ysum_map π S _ d₀, dOp_sum _ π hπ, ysum_bval, List.length_map, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hp' := Finset.mem_range.1 hp
    rw [hres _ (hget p hp'), smul_sub, List.getD_eq_getElem (S.map _) _ (by simpa using hp'), List.getElem_map,
      List.getD_eq_getElem S _ hp']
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

end Semantics

end VerifiedRisch
