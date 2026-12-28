import VerifiedRisch.PlaceInfUni
import VerifiedRisch.CodeEval

/-!
# The program for one place over infinity

`ResCode` computes in the residue algebra `R̄ = O_∞ / (1/t) O_∞`: codes of elements over a basis of `R̄`, a bound for the poles over infinity, and
the coordinates of the class of an element of `O_∞`. A residue field `ρ : R̄ → k` is given by the images `zs` of the basis and an element
`u` that is `1` there and `0` in the other residue fields. Then `res` computes residues at the place (`sem_res`), `uni` a uniformizer (`val_uni`),
and `place` everything that the solver at one place needs (`place_model`).
-/

open Polynomial Differential IsDedekindDomain WithZero VerifiedRisch.CodeEval

set_option linter.unusedSectionVars false

namespace VerifiedRisch.R2

section Code

variable {α β κ : Type*} (O : COps α)

/-- Integer powers. -/
def zpowC (Q : COps β) (y : β) : ℤ → β
  | .ofNat n => powC Q y n
  | .negSucc n => Q.inv (powC Q y (n + 1))

/-- The codes of `z = 1/t` and of elements over a basis of `R̄`; `bnd y`: some `m` with `zᵐ y ∈ O_∞`; `lev y`: the coordinates of the class of
`y ∈ O_∞`. -/
structure ResCode (α β : Type*) where
  z : β
  wt : List β
  bnd : β → ℕ
  lev : β → List α

variable (E : LinOps α β) (F : LinOps α κ) (R : ResCode α β) (zs : List κ) (u : List α)

/-- `uⁿ`. -/
def ResCode.uN : β := powC E.Q (E.comb O u R.wt) R.wt.length

/-- The residue at the place, of an element without a pole there; `U = uⁿ`. -/
def ResCode.res (U : β) (y : β) : κ := F.comb O (R.lev (E.Q.mul (powC E.Q U (R.bnd y)) y)) zs

/-- `y ∈ O_∞` is a multiple of `z`. -/
def ResCode.isZ (y : β) : Bool := (List.range R.wt.length).all fun i ↦ O.isZero ((R.lev y).getD i O.zero)

/-- The least `s` with `wˢ uⁿ ∈ z O_∞`. -/
def ResCode.idx (U w : β) : ℕ :=
  ((List.range R.wt.length).find? fun s ↦ R.isZ O (E.Q.mul (powC E.Q w s) U)).getD R.wt.length

/-- Generators of the functions of `O_∞` that vanish at the place, modulo `z`. -/
def ResCode.gens : List β := (linNull O zs.length (F.rows zs)).map fun v ↦ E.comb O v R.wt

/-- A uniformizer. -/
def ResCode.uni (U : β) : β :=
  match (R.gens O E F zs).argmax (R.idx O E U) with
  | some w => if 2 ≤ R.idx O E U w then w else R.z
  | none => R.z

/-- **The place**; `sol` solves the equation over the residue field. -/
def ResCode.place (sol : κ → List κ → List (List α × κ)) : PlaceOps α β κ :=
  let U := R.uN O E u
  let π := R.uni O E F zs U
  { E := E
    F := F
    lc := fun i y ↦ R.res O E F zs U (E.Q.mul y (zpowC E.Q π (-i)))
    ω := R.res O E F zs U (E.Q.mul (E.Q.deriv π) (E.Q.inv π))
    sol := sol }

end Code

section Semantics

variable {α β κ : Type*} {O : COps α} {K : Type*} [Field K] [Differential K] [CharZero K] {L : Type*} [Field L] [Differential L]
  [Algebra K[X] L] [FaithfulSMul K[X] L] [NzUnit K L] [Algebra K L] [IsScalarTower K K[X] L]

lemma sem_zpowC {Q : COps β} (N : CField β L Q) (y : β) (i : ℤ) : N.sem (zpowC Q y i) = N.sem y ^ i := by
  cases i with
  | ofNat n => rw [zpowC, sem_powC]; exact (zpow_natCast _ _).symm
  | negSucc n => rw [zpowC, N.sem_inv, sem_powC, zpow_negSucc]

variable (M : CField α K O) {E : LinOps α β} (N : CField β L E.Q) (R : ResCode α β)

local notation "mkR" => Ideal.Quotient.mk (Ideal.span {zO K L})

/-- What the codes of `ResCode` mean, for a basis `b` of `R̄`. -/
structure ResModel {Q : COps β} (N : CField β L Q) {n : ℕ} (b : Module.Basis (Fin n) K (RBar K L)) : Prop where
  z : N.sem R.z = (zO K L : L)
  len : R.wt.length = n
  wt : ∀ i : Fin n, ∃ h : N.sem (R.wt.getD i Q.zero) ∈ oInf K L, mkR ⟨_, h⟩ = b i
  bnd : ∀ y, (zO K L : L) ^ R.bnd y * N.sem y ∈ oInf K L
  lev : ∀ (y : β) (h : N.sem y ∈ oInf K L) (i : Fin n), M.sem ((R.lev y).getD i O.zero) = b.repr (mkR ⟨_, h⟩) i

variable {M N R} {n : ℕ} {b : Module.Basis (Fin n) K (RBar K L)} (hR : ResModel M R N b) (hE : LinModel M E N)

include hR in
lemma isZ_iff (y : β) (h : N.sem y ∈ oInf K L) : R.isZ O y = true ↔ (⟨_, h⟩ : oInf K L) ∈ Ideal.span {zO K L} := by
  rw [← Ideal.Quotient.eq_zero_iff_mem, ← b.repr.map_eq_zero_iff, ResCode.isZ, List.all_eq_true, hR.len]
  simp only [List.mem_range, M.isZero_iff]
  exact ⟨fun h' ↦ Finsupp.ext fun i ↦ (hR.lev y h i).symm.trans (h' i i.2),
    fun h' i hi ↦ (hR.lev y h ⟨i, hi⟩).trans (by rw [h']; rfl)⟩

include hR hE in
/-- The code of the element with the coordinates `v`. -/
lemma sem_comb_wt (v : List α) : ∃ h : N.sem (E.comb O v R.wt) ∈ oInf K L, mkR ⟨_, h⟩ = ∑ i : Fin n, vec M v i • b i := by
  choose h1 h2 using hR.wt
  have e : N.sem (E.comb O v R.wt) = ((∑ i : Fin n, vec M v i • (⟨_, h1 i⟩ : oInf K L) : oInf K L) : L) := by
    rw [sem_comb hE, ysum, hR.len, Finset.sum_range]
    push_cast
    rfl
  refine ⟨by rw [e]; exact Subtype.coe_prop _, ?_⟩
  simp only [e, Subtype.coe_eta, map_sum, ← h2]
  rfl

variable [IsDedekindDomain (integralClosure K[X] (AtInf L))] [IsFractionRing (integralClosure K[X] (AtInf L)) (AtInf L)]
  [Module.Finite K[X] (integralClosure K[X] (AtInf L))]
  {k : Type*} [Field k] [Algebra K k] [Differential k] {F : LinOps α κ} {Nk : CField κ k F.Q}

local notation "BI" => integralClosure K[X] (AtInf L)
local notation "aX" => algebraMap K[X] (integralClosure K[X] (AtInf L)) X

/-- The residue map `O_∞ → R̄ → k`. -/
noncomputable def rhoO (ρ : RBar K L →ₐ[K] k) : oInf K L →ₐ[K] k := ρ.comp (Ideal.Quotient.mkₐ K _)

lemma rhoO_apply (ρ : RBar K L →ₐ[K] k) (x : oInf K L) : rhoO ρ x = ρ (mkR x) := rfl

lemma rhoO_z (ρ : RBar K L →ₐ[K] k) : rhoO ρ (zO K L) = 0 := by
  rw [rhoO_apply, Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _), map_zero]

variable (M Nk b) in
/-- `zs` are the images of the basis in the residue field `ρ`, and `u` is `1` there and `0` in the other residue fields. -/
structure ResFieldModel (ρ : RBar K L →ₐ[K] k) (zs : List κ) (u : List α) : Prop where
  surj : Function.Surjective ρ
  len : zs.length = n
  zs : ∀ i : Fin n, Nk.sem (zs.getD i F.Q.zero) = ρ (b i)
  one : ρ (∑ i : Fin n, vec M u i • b i) = 1
  zero : ∀ I : Ideal (RBar K L), I.IsMaximal → I ≠ RingHom.ker ρ → ∑ i : Fin n, vec M u i • b i ∈ I

variable {ρ : RBar K L →ₐ[K] k} {zs : List κ} {u : List α} (hF : LinModel M F Nk) (hk : ResFieldModel M b Nk ρ zs u)

local notation "ν" => valOfRes (rhoO_z ρ)

/-- The element of `O_∞` that `u` codes. -/
noncomputable def uO : oInf K L := ⟨_, (sem_comb_wt hR hE u).1⟩

include hk in
lemma uO_one : rhoO ρ (uO hR hE (u := u)) = 1 := by
  rw [rhoO_apply, uO, (sem_comb_wt hR hE u).2, hk.one]

include hk in
lemma uO_zero (v : HeightOneSpectrum BI) (hv : aX ∈ v.asIdeal) (hne : v ≠ placeOfRes (rhoO ρ) (rhoO_z ρ)) :
    v.valuation (AtInf L) (toInf (uO hR hE (u := u) : L)) < 1 := by
  obtain ⟨I, hI, h⟩ := exists_rbar_maximal v hv
  rw [← h, uO, (sem_comb_wt hR hE u).2]
  refine hk.zero I hI fun hIk ↦ hne (HeightOneSpectrum.ext (Ideal.ext fun x ↦ ?_))
  rw [mem_placeOfRes, rhoO_apply, ← biO_mem_idealOfPlace hv, mem_idealOfPlace, ← h, hIk]
  rfl

include hR in
lemma finrank_rbar : Module.finrank K (RBar K L) = R.wt.length := by
  rw [Module.finrank_eq_card_basis b, Fintype.card_fin, hR.len]

lemma sem_uN : N.sem (R.uN O E u) = (uO hR hE (u := u) : L) ^ R.wt.length := by rw [ResCode.uN, sem_powC]; rfl

include hR hE hF hk in
/-- **Residues.** -/
theorem sem_res (y : β) (hy : ν (N.sem y) ≤ 1) :
    Nk.sem (R.res O E F zs (R.uN O E u) y) = resOfRes (rhoO ρ) (N.sem y) := by
  have := Module.Finite.of_basis b
  obtain ⟨h, h'⟩ := residue_mul_pow (rhoO_z ρ) (uO_one hR hE hk) (uO_zero hR hE hk) (finrank_rbar hR).le hy (hR.bnd y)
  have e : N.sem (E.Q.mul (powC E.Q (R.uN O E u) (R.bnd y)) y) =
      (uO hR hE (u := u) : L) ^ (R.wt.length * R.bnd y) * N.sem y := by
    rw [N.sem_mul, sem_powC, sem_uN hR hE, pow_mul]
  have hmem : N.sem (E.Q.mul (powC E.Q (R.uN O E u) (R.bnd y)) y) ∈ oInf K L := by rw [e]; exact h
  have h2 : (⟨_, hmem⟩ : oInf K L) = ⟨_, h⟩ := Subtype.ext e
  rw [h', ← h2, rhoO_apply, ResCode.res, sem_comb hF, ysum, hk.len, Finset.sum_range, ← b.sum_repr (mkR ⟨_, hmem⟩), map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, hk.zs, ← hR.lev _ hmem i]
  rfl

include hR hE in
lemma isZ_iff_pow (w : β) (hw : N.sem w ∈ oInf K L) (s : ℕ) : R.isZ O (E.Q.mul (powC E.Q w s) (R.uN O E u)) = true ↔
    (⟨_, hw⟩ : oInf K L) ^ s * uO hR hE (u := u) ^ R.wt.length ∈ Ideal.span {zO K L} := by
  have e : N.sem (E.Q.mul (powC E.Q w s) (R.uN O E u)) =
      (((⟨_, hw⟩ : oInf K L) ^ s * uO hR hE (u := u) ^ R.wt.length : oInf K L) : L) := by
    rw [N.sem_mul, sem_powC, sem_uN hR hE]; push_cast; rfl
  rw [isZ_iff hR _ (by rw [e]; exact Subtype.coe_prop _)]
  simp only [e, Subtype.coe_eta]

include hR hE hk in
lemma idx_spec (w : β) (hw : N.sem w ∈ oInf K L) (h0 : rhoO ρ ⟨_, hw⟩ = 0) (s : ℕ) :
    (⟨_, hw⟩ : oInf K L) ^ s * uO hR hE (u := u) ^ R.wt.length ∈ Ideal.span {zO K L} ↔ R.idx O E (R.uN O E u) w ≤ s := by
  have := Module.Finite.of_basis b
  set P : ℕ → Prop := fun s ↦ (⟨_, hw⟩ : oInf K L) ^ s * uO hR hE (u := u) ^ R.wt.length ∈ Ideal.span {zO K L}
  have hmono : ∀ i j, i ≤ j → P i → P j := fun i j hij h ↦ by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
    have := Ideal.mul_mem_left (Ideal.span {zO K L}) ((⟨_, hw⟩ : oInf K L) ^ d) h
    change _ ∈ Ideal.span _
    convert this using 1; ring
  have hlast : P R.wt.length := by
    refine (pow_mul_pow_mem_iff (rhoO_z ρ) (uO_one hR hE hk) (uO_zero hR hE hk) (finrank_rbar hR).le _ _).2 ?_
    exact val_pow_le (v := placeOfRes (rhoO ρ) (rhoO_z ρ)) (rhoO_z ρ) ((val_oInf_lt_one_iff (rhoO_z ρ) _).2 h0) (finrank_rbar hR).le
  have hd := fun s ↦ isZ_iff_pow hR hE (u := u) w hw s
  change P s ↔ _
  unfold ResCode.idx
  cases hf : (List.range R.wt.length).find? fun s ↦ R.isZ O (E.Q.mul (powC E.Q w s) (R.uN O E u)) with
  | none =>
    rw [Option.getD_none]
    refine ⟨fun h ↦ not_lt.1 fun hs ↦ ?_, fun h ↦ hmono _ _ h hlast⟩
    exact List.find?_eq_none.1 hf s (List.mem_range.2 hs) ((hd s).2 h)
  | some i =>
    rw [Option.getD_some]
    obtain ⟨h1, h2, h3⟩ := List.find?_range_eq_some.1 hf
    refine ⟨fun h ↦ not_lt.1 fun hs ↦ ?_, fun h ↦ hmono _ _ h ((hd i).1 h1)⟩
    have := h3 s hs
    rw [(hd s).2 h] at this
    exact absurd this (by simp)

variable [DifferentialAlgebra K k]

include hR hE hF hk in
/-- The generators vanish at the place, and they generate. -/
lemma gens_spec : (∀ w ∈ R.gens O E F zs, ∃ hw : N.sem w ∈ oInf K L, rhoO ρ ⟨_, hw⟩ = 0) ∧
    ∀ x : oInf K L, rhoO ρ x = 0 → ∃ (c : ℕ → K) (r : oInf K L),
      (x : L) = ysum N c (R.gens O E F zs) + (zO K L : L) * r := by
  have hsum : ∀ x : ℕ → K, ysum Nk x zs = ρ (∑ i : Fin n, x i • b i) := fun x ↦ by
    rw [ysum, hk.len, Finset.sum_range, map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, hk.zs]
  obtain ⟨h1, h2⟩ := linNull_spec M zs.length (F.rows zs)
  constructor
  · intro w hw
    obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hw
    obtain ⟨h, h'⟩ := sem_comb_wt hR hE v
    exact ⟨h, by rw [rhoO_apply, h', ← hsum]; exact (hF.rows zs _).2 (h1 v hv)⟩
  · intro x hx
    set c : ℕ → K := fun i ↦ if h : i < n then b.repr (mkR x) ⟨i, h⟩ else 0
    have hc : ∑ i : Fin n, c i • b i = mkR x := by
      conv_rhs => rw [← b.sum_repr (mkR x)]
      exact Finset.sum_congr rfl fun i _ ↦ by simp [c]
    obtain ⟨z, hz⟩ := h2 c ((hF.rows zs c).1 (by change ysum Nk c zs = 0; rw [hsum, hc]; exact hx))
    have hg : ysum N z (R.gens O E F zs) = ysum N c R.wt := by
      rw [ResCode.gens, ysum_map z _ _ ([] : List α), ysum_congr (x := c) (x' := bval M (linNull O zs.length (F.rows zs)) z)
        fun j hj ↦ hz j (by rwa [hk.len, ← hR.len]), ysum_bval]
      exact Finset.sum_congr rfl fun l _ ↦ by rw [sem_comb hE]
    choose h1 h2 using hR.wt
    have e : ysum N c R.wt = ((∑ i : Fin n, c i • (⟨_, h1 i⟩ : oInf K L) : oInf K L) : L) := by
      rw [ysum, hR.len, Finset.sum_range]; push_cast; rfl
    have h3 : x - ∑ i : Fin n, c i • (⟨_, h1 i⟩ : oInf K L) ∈ Ideal.span {zO K L} := by
      rw [← Ideal.Quotient.eq, ← hc, map_sum]
      exact Finset.sum_congr rfl fun i _ ↦ congrArg (c i • ·) (h2 i).symm
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.1 h3
    refine ⟨z, r, ?_⟩
    have := congrArg (fun y : oInf K L ↦ (y : L)) hr
    push_cast at this
    rw [hg, e]
    push_cast
    linear_combination -this

include hR hE hF hk in
/-- **The uniformizer.** -/
theorem val_uni : ν (N.sem (R.uni O E F zs (R.uN O E u))) = exp (-1) := by
  have := Module.Finite.of_basis b
  obtain ⟨hg1, hg2⟩ := gens_spec hR hE hF hk
  set G := R.gens O E F zs
  set U := R.uN O E u
  have hG : ∀ l < G.length, G.getD l E.Q.zero ∈ G := fun l hl ↦ by
    rw [List.getD_eq_getElem _ _ hl]; exact List.getElem_mem _
  have hcoe : ∀ l < G.length, ∃ w : oInf K L, (w : L) = N.sem (G.getD l E.Q.zero) ∧ rhoO ρ w = 0 := fun l hl ↦
    let ⟨h, h'⟩ := hg1 _ (hG l hl); ⟨⟨_, h⟩, rfl, h'⟩
  choose! w hw hw0 using hcoe
  have D : UniData (rhoO ρ) (rhoO_z ρ) (uO hR hE (u := u)) R.wt.length G.length w fun l ↦ R.idx O E U (G.getD l E.Q.zero) := by
    refine ⟨uO_one hR hE hk, uO_zero hR hE hk, (finrank_rbar hR).le, hw0, fun x hx ↦ ?_, fun l hl s ↦ ?_⟩
    · obtain ⟨c, r, h⟩ := hg2 x hx
      refine ⟨c, r, Subtype.ext ?_⟩
      rw [h, ysum]
      push_cast
      rw [Finset.sum_congr rfl fun l hl ↦ by rw [← hw l (Finset.mem_range.1 hl)]]
    · have hmem : N.sem (G.getD l E.Q.zero) ∈ oInf K L := by rw [← hw l hl]; exact (w l).2
      have e : w l = ⟨_, hmem⟩ := Subtype.ext (hw l hl)
      rw [e]
      exact idx_spec hR hE hk _ hmem (by rw [← e]; exact hw0 l hl) s
  have hidx : ∀ v ∈ G, ∃ l < G.length, v = G.getD l E.Q.zero := fun v hv ↦ by
    obtain ⟨l, hl, rfl⟩ := List.getElem_of_mem hv
    exact ⟨l, hl, (List.getD_eq_getElem _ _ hl).symm⟩
  unfold ResCode.uni
  change ν (N.sem (match G.argmax (R.idx O E U) with | some w => if 2 ≤ R.idx O E U w then w else R.z | none => R.z)) = _
  cases hm : G.argmax (R.idx O E U) with
  | none =>
    dsimp only
    rw [hR.z]
    refine uni_z D fun l hl ↦ ?_
    rw [List.argmax_eq_none] at hm
    rw [hm] at hl; exact absurd hl (by simp)
  | some v =>
    dsimp only
    have hmax : ∀ l < G.length, R.idx O E U (G.getD l E.Q.zero) ≤ R.idx O E U v := fun l hl ↦ List.le_of_mem_argmax (hG l hl) hm
    split_ifs with h2
    · obtain ⟨l₀, hl₀, rfl⟩ := hidx v (List.argmax_mem hm)
      rw [← hw l₀ hl₀]
      exact uni_max D hl₀ h2 hmax
    · rw [hR.z]
      exact uni_z D fun l hl ↦ (hmax l hl).trans (by omega)

variable {w c0 : K[X]}
  (hD : ∀ p : K[X], (algebraMap K[X] (AtInf L) p)′ = algebraMap K[X] (AtInf L) (implicitDeriv w p)) (hc0 : implicitDeriv w X = X * c0)
  [DifferentialAlgebra K L] [Algebra.IsAlgebraic K k]

include hR hE hF hk in
/-- **The program describes the place over infinity with the residue field `ρ`.** -/
theorem place_model {sol : κ → List κ → List (List α × κ)} (hsol : ∀ f hs, SolSpan M Nk f hs (sol f hs)) :
    PlaceModel M (R.place O E F zs u sol) N Nk
      (placeInf (rhoO_z ρ) hD hc0 (hk.surj.comp Ideal.Quotient.mk_surjective) _ (val_uni hR hE hF hk)).toPlace := by
  set P := placeInf (rhoO_z ρ) hD hc0 (hk.surj.comp Ideal.Quotient.mk_surjective) _ (val_uni hR hE hF hk)
  refine ⟨hE, hF, fun i y hy ↦ ?_, ?_, hsol⟩
  · have h : N.sem (E.Q.mul y (zpowC E.Q (R.uni O E F zs (R.uN O E u)) (-i))) =
        N.sem y * N.sem (R.uni O E F zs (R.uN O E u)) ^ (-i) := by rw [N.sem_mul, sem_zpowC]
    have h1 := (P.mem_fil_iff (x := N.sem y)).1 hy
    exact (sem_res hR hE hF hk _ (by rw [h]; exact h1)).trans (by rw [h]; rfl)
  · have h : N.sem (E.Q.mul (E.Q.deriv (R.uni O E F zs (R.uN O E u))) (E.Q.inv (R.uni O E F zs (R.uN O E u)))) =
        (N.sem (R.uni O E F zs (R.uN O E u)))′ / N.sem (R.uni O E F zs (R.uN O E u)) := by
      rw [N.sem_mul, N.sem_deriv, N.sem_inv, div_eq_mul_inv]
    exact (sem_res hR hE hF hk _ (by rw [h]; exact P.logDeriv_π)).trans (by rw [h]; rfl)

end Semantics

end VerifiedRisch.R2
