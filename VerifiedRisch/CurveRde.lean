import VerifiedRisch.CurveFlip

/-!
# The parametric Risch equation on a curve over an exponential or a logarithm

`rdeCurve` solves `y′ + a y = Σ cⱼ bⱼ` on a curve over `K(t)`: a denominator `D₀` at the finite places other than `t = 0`, the bounds at infinity and at
`t = 0` (`infN`, for the curve and for the curve in `1/t`), and the equation on the space of candidates at one place over infinity (`rdeCurve_spec`).
The residue fields and `D₀` are arguments.
-/

open Polynomial Differential IsDedekindDomain WithZero

set_option linter.unusedSectionVars false

namespace VerifiedRisch.R2

open GPoly Ech

section Code

variable {α β : Type*}

/-- What the solver uses at infinity: the residue algebra as codes, and its residue fields. -/
structure InfData (α β : Type*) where
  C : ResCode α β
  ps : List (GPoly α × List (GPoly α) × List α)

/-- The bound at infinity for right-hand sides `bs`. -/
def InfData.bound (I : InfData α β) (P : RischOps α) (exp : Bool) (η : α) (n : ℕ) (fs : Row α) (E : LinOps α β) (T : ElCode α β) (a : β)
    (bs : List β) : ℕ :=
  infN P exp η n fs E T I.C (I.ps.map fun p ↦ p.2.2) a ((bs.map I.C.bnd).foldr max 0)

/-- **All solutions of `y′ + a y = Σ cⱼ bⱼ`** on the curve. `(o, es)`: the basis normal at infinity; `I`, `I₀`: the data at infinity and at `t = 0`;
`D₀`: a denominator at the other places; `sol`: the equation over the finite extensions of `K`. -/
def rdeCurve (P : RischOps α) (sol : GPoly α → GPoly α → List (GPoly α) → List (List α × GPoly α)) (exp : Bool) (η : α) (n : ℕ) (fs : Row α)
    (E : LinOps α β) (T : ElCode α β) (o : Ord α) (es : List ℤ) (I I₀ : InfData α β) (D₀ : GPoly α) (a : β) (bs : List β) : List (List α × β) :=
  let N := I.bound P exp η n fs E T a bs
  let D := if exp then GPoly.mul P.O D₀
    (GPoly.monomial P.O (I₀.bound P true (P.O.neg η) n (infFs P.O n fs) E (flipCode P.O n (mC n fs) T) a bs) P.O.one) else D₀
  match I.ps with
  | [] => []
  | p :: _ => infSolve P.O (I.C.place P.O E (algLin P.O p.1) p.2.1 p.2.2 (sol p.1)) I.C n D N (solSpace P.O n o es T D N) a bs

end Code

section Span

variable {α β K : Type*} [Field K] [Differential K] {O : COps α} {M : CField α K O} {L : Type*} [Field L] [Differential L] [Algebra K L]
  {E : LinOps α β} {N : CField β L E.Q}

/-- `SolSpan`, from soundness and completeness. -/
lemma solSpan_of [DifferentialAlgebra K L] {a : β} {bs : List β} {S : List (List α × β)}
    (h1 : ∀ s ∈ S, (∀ j, (vec M s.1 j)′ = 0) ∧ (N.sem s.2)′ + N.sem a * N.sem s.2 = ysum N (vec M s.1) bs)
    (h2 : ∀ (c : ℕ → K) (y : L), (∀ j, (c j)′ = 0) → y′ + N.sem a * y = ysum N c bs → ∃ π : ℕ → K, (∀ p, (π p)′ = 0) ∧
      (∀ j < bs.length, c j = bval M (S.map Prod.fst) π j) ∧ y = ysum N π (S.map Prod.snd)) : SolSpan M N a bs S := by
  have e1 : ∀ c : ℕ → K, ∑ j ∈ Finset.range bs.length, algebraMap K L (c j) * N.sem (bs.getD j E.Q.zero) = ysum N c bs := fun c ↦
    Finset.sum_congr rfl fun j _ ↦ (Algebra.smul_def _ _).symm
  have e2 : ∀ π : ℕ → K, ∑ p ∈ Finset.range S.length, algebraMap K L (π p) * N.sem (S.getD p ([], E.Q.zero)).2 = ysum N π (S.map Prod.snd) := fun π ↦ by
    rw [ysum_map π S _ (([], E.Q.zero) : List α × β)]
    exact Finset.sum_congr rfl fun j _ ↦ (Algebra.smul_def _ _).symm
  have e3 : ∀ (π : ℕ → K) j, ∑ p ∈ Finset.range S.length, π p * M.sem ((S.getD p ([], E.Q.zero)).1.getD j O.zero) = bval M (S.map Prod.fst) π j := fun π j ↦ by
    rw [bval, List.length_map]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hp := Finset.mem_range.1 hp
    rw [List.getD_eq_getElem _ _ hp, List.getD_eq_getElem (S.map Prod.fst) _ (by simpa using hp), List.getElem_map]
    rfl
  refine ⟨fun s hs j ↦ (h1 s hs).1 j, fun c z hc ↦ ?_⟩
  simp only [e1, e2, e3]
  constructor
  · intro h
    obtain ⟨π, hπ, hc', hz⟩ := h2 (fun j ↦ if j < bs.length then c j else 0) z (fun j ↦ by
      split_ifs with hj; exacts [hc j hj, map_zero _]) (h.trans (ysum_congr fun j hj ↦ by simp [hj]))
    exact ⟨π, hπ, fun j hj ↦ by have := hc' j hj; simpa [hj] using this, hz⟩
  · rintro ⟨π, hπ, hc', rfl⟩
    have hS : ∀ p < S.length, S.getD p ([], E.Q.zero) ∈ S := fun p hp ↦ by rw [List.getD_eq_getElem _ _ hp]; exact List.getElem_mem _
    rw [ysum_map π S _ (([], E.Q.zero) : List α × β), dOp_sum _ π hπ, ysum_congr hc', ysum_bval, List.length_map]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hp := Finset.mem_range.1 hp
    rw [(h1 _ (hS p hp)).2, List.getD_eq_getElem _ _ hp, List.getD_eq_getElem (S.map Prod.fst) _ (by simpa using hp), List.getElem_map]

end Span

section Spec

variable {α β K : Type*} [Field K] [Differential K] [CharZero K] {P : RischOps α} (R : RischField K P) {L : Type*} [Field L] [Differential L]
  [Algebra K[X] L] [FaithfulSMul K[X] L] [NzUnit K L] [Algebra K L] [IsScalarTower K K[X] L] [DifferentialAlgebra K L] [Algebra (RatFunc K) L]
  [IsScalarTower K[X] (RatFunc K) L] {E : LinOps α β} {N : CField β L E.Q} {T : ElCode α β} {θ : L} {k : ℕ} {fs : Row α}

/-- The data at infinity are right. -/
structure InfOk {O : COps α} (M : CField α K O) {Q : COps β} (N : CField β L Q) (k : ℕ) (I : InfData α β) : Prop where
  ok : ∃ b : Module.Basis (Fin (k + 1)) K (RBar K L), ResModel M I.C N b ∧ PlacesOk M b I.ps

omit [DifferentialAlgebra K L] [Algebra (RatFunc K) L] [IsScalarTower K[X] (RatFunc K) L] in
/-- A right-hand side has a pole over infinity of order at most the largest `bnd`. -/
lemma rhs_mem {C : ResCode α β} {n : ℕ} {b : Module.Basis (Fin n) K (RBar K L)} (hC : ResModel R.M C N b) (c : ℕ → K) (bs : List β) :
    (zO K L : L) ^ (bs.map C.bnd).foldr max 0 * ysum N c bs ∈ oInf K L := by
  have hle : ∀ b ∈ bs, C.bnd b ≤ (bs.map C.bnd).foldr max 0 := fun b hb ↦ by
    have := List.mem_map_of_mem (f := C.bnd) hb
    generalize bs.map C.bnd = ls at this ⊢
    induction ls with
    | nil => exact absurd this (by simp)
    | cons a ls ih =>
      rcases List.mem_cons.1 this with h | h
      · rw [h]; exact le_max_left _ _
      · exact (ih h).trans (le_max_right _ _)
  rw [ysum, Finset.mul_sum]
  refine Subalgebra.sum_mem _ fun j hj ↦ ?_
  have hj := Finset.mem_range.1 hj
  rw [mul_smul_comm]
  refine Subalgebra.smul_mem _ ?_ _
  have hm : bs.getD j E.Q.zero ∈ bs := by rw [List.getD_eq_getElem _ _ hj]; exact List.getElem_mem _
  rw [← Nat.sub_add_cancel (hle _ hm), pow_add, mul_assoc]
  exact mul_mem (pow_mem (zO K L).2 _) (hC.bnd _)

variable (hc : CurveOk R.M E N T θ k fs)

include hc in
/-- **The bound at infinity for a solution.** -/
lemma bound_spec {I : InfData α β} (hI : InfOk R.M N k I) {exp : Bool} {η : α}
    (hD : ∀ p : K[X], (algebraMap K[X] L p)′ = algebraMap K[X] L (implicitDeriv (GPoly.toPoly R.M (ktW P.O exp η)) p))
    (hW : NoNewConst (GPoly.toPoly R.M (ktW P.O exp η))) (hη : R.ldrOk (R.M.sem η)) {a : β} {bs : List β} {c : ℕ → K} {y : L}
    (h : y′ + N.sem a * y = ysum N c bs) : (zO K L : L) ^ I.bound P exp η (k + 1) fs E T a bs * y ∈ oInf K L := by
  obtain ⟨b, hC, hps⟩ := hI
  exact infN_spec R hc hC hps hD hW hη a y _ (by rw [h]; exact rhs_mem R hC c bs)

include hc in
/-- **The bound at `t = 0` for a solution**, at an exponential level. -/
lemma bound_zero_spec {I₀ : InfData α β}
    (hI : letI := algKFlip K L; haveI := towerKFlip (K := K) (L := L); InfOk (L := AtInf L) R.M (flipField N) k I₀) {η : α}
    (hD : ∀ p : K[X], (algebraMap K[X] L p)′ = algebraMap K[X] L (implicitDeriv (GPoly.toPoly R.M (ktW P.O true η)) p))
    (hW : NoNewConst (GPoly.toPoly R.M (ktW P.O true η))) (hη : R.ldrOk (R.M.sem η)) {a : β} {bs : List β} {c : ℕ → K} {y : L}
    (h : y′ + N.sem a * y = ysum N c bs) : ∃ s : K[X], s.coeff 0 ≠ 0 ∧ IsIntegral K[X]
      (algebraMap K[X] L (s * X ^ I₀.bound P true (P.O.neg η) (k + 1) (infFs P.O (k + 1) fs) E (flipCode P.O (k + 1) (mC (k + 1) fs) T) a bs) * y) := by
  let _ := algKFlip K L; let _ := algFlip K L; have _ := towerKFlip (K := K) (L := L); have _ := towerFlip (K := K) (L := L)
  have _ : DifferentialAlgebra K (AtInf L) := ⟨fun x ↦ deriv_algebraMap (B := L) x⟩
  rw [toPoly_ktW_true, C_0, zero_add] at hD hW
  have h1 := bound_spec (L := AtInf L) R (curve_flip hc) hI (exp := true) (η := P.O.neg η) (y := toInf y) (a := a) (c := c) (bs := bs)
    (by rw [toPoly_ktW_true, C_0, zero_add, R.M.sem_neg]; exact deriv_atInf_exp _ hD)
    (by
      rw [toPoly_ktW_true, C_0, zero_add, R.M.sem_neg, noNewConst_exp_iff]
      intro j z hj hz hl
      exact (noNewConst_exp_iff _).1 hW (-j) z (neg_ne_zero.2 hj) hz (by rw [hl]; push_cast; ring))
    (by rw [R.M.sem_neg, ← neg_one_mul]; exact R.ldrOk_csmul _ _ (by simp) hη) h
  obtain ⟨s, hs, h2⟩ := (mem_oInf_atInf_iff (K := K) (L := L) _).1 h1
  refine ⟨s, hs, ?_⟩
  have e : ((zO K (AtInf L) : oInf K (AtInf L)) : AtInf L) = toInf (algebraMap K[X] L X) := algebraMap_atInf_atInf X
  rw [e] at h2
  rw [map_mul, map_pow, mul_assoc]
  exact h2

/-- Two denominators, one prime to `X` and one a power of `X` up to a factor prime to `X`. -/
lemma isIntegral_bezout {D s : K[X]} {n m : ℕ} (hs : s.coeff 0 ≠ 0) {y : L} (h1 : IsIntegral K[X] (algebraMap K[X] L (D * X ^ m) * y))
    (h2 : IsIntegral K[X] (algebraMap K[X] L (s * X ^ n) * y)) : IsIntegral K[X] (algebraMap K[X] L (D * X ^ n) * y) := by
  have hcop : IsCoprime (X ^ m) s := ((prime_X.coprime_iff_not_dvd).2 (mt X_dvd_iff.1 hs)).pow_left
  obtain ⟨u, v, huv⟩ := hcop
  have e : algebraMap K[X] L (D * X ^ n) * y = algebraMap K[X] L (u * X ^ n) * (algebraMap K[X] L (D * X ^ m) * y) +
      algebraMap K[X] L (v * D) * (algebraMap K[X] L (s * X ^ n) * y) := by
    rw [← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul, ← add_mul, ← map_add]
    congr 2
    linear_combination -(D * X ^ n) * huv
  rw [e]
  exact (isIntegral_algebraMap.mul h1).add (isIntegral_algebraMap.mul h2)

include hc in
/-- **`rdeCurve` solves the parametric Risch equation on the curve.** -/
theorem rdeCurve_spec {sol : GPoly α → GPoly α → List (GPoly α) → List (List α × GPoly α)} (hsol : PrdeCl R.M sol) {exp : Bool} {η : α}
    (hD : ∀ p : K[X], (algebraMap K[X] L p)′ = algebraMap K[X] L (implicitDeriv (GPoly.toPoly R.M (ktW P.O exp η)) p))
    (hW : NoNewConst (GPoly.toPoly R.M (ktW P.O exp η))) (hη : R.ldrOk (R.M.sem η)) {o : Ord α} {es : List ℤ} {B : ND K (RatFunc K) L (k + 1)}
    (hB : NBasis R.M θ k o es B) {I I₀ : InfData α β} (hI : InfOk R.M N k I)
    (hI₀ : exp = true → letI := algKFlip K L; haveI := towerKFlip (K := K) (L := L); InfOk (L := AtInf L) R.M (flipField N) k I₀)
    {D₀ : GPoly α} (hD₀ : GPoly.toPoly R.M D₀ ≠ 0) (a : β) (bs : List β)
    (hden : ∀ (c : ℕ → K) (y : L), y′ + N.sem a * y = ysum N c bs → ∃ m : ℕ, (exp = false → m = 0) ∧
      IsIntegral K[X] (algebraMap K[X] L (GPoly.toPoly R.M D₀ * X ^ m) * y)) :
    SolSpan R.M N a bs (rdeCurve P sol exp η (k + 1) fs E T o es I I₀ D₀ a bs) := by
  have := hc.finite
  obtain ⟨i1, i2, i3⟩ := atInf_inst (K := K) (RatFunc K) (E := L)
  obtain ⟨b, hC, hps⟩ := id hI
  have hfin := Module.Finite.of_basis b
  -- a place over infinity
  obtain ⟨p, ps, hp⟩ : ∃ p ps, I.ps = p :: ps := by
    have : Nontrivial (RBar K L) := Module.nontrivial_of_finrank_pos (R := K)
      (by rw [Module.finrank_eq_card_basis b, Fintype.card_fin]; exact Nat.succ_pos k)
    obtain ⟨J, hJ⟩ := Ideal.exists_maximal (RBar K L)
    obtain ⟨p, hp, -⟩ := hps.all J hJ
    exact List.exists_cons_of_ne_nil (List.ne_nil_of_mem hp)
  obtain ⟨h1, h2, ρ, hk⟩ := hps.model p (by rw [hp]; exact List.mem_cons_self)
  obtain ⟨w, c0, hD', hc0⟩ := exists_deriv_atInf R hD
  have : FiniteDimensional K (AL R.M p.1) := (AdjoinRoot.powerBasis (Fact.out : (GPoly.toPoly R.M p.1).Monic).ne_zero).finite
  have : Algebra.IsAlgebraic K (AL R.M p.1) := Algebra.IsAlgebraic.of_finite K _
  set D := if exp then GPoly.mul P.O D₀ (GPoly.monomial P.O
    (I₀.bound P true (P.O.neg η) (k + 1) (infFs P.O (k + 1) fs) E (flipCode P.O (k + 1) (mC (k + 1) fs) T) a bs) P.O.one) else D₀ with hDdef
  set Nn := I.bound P exp η (k + 1) fs E T a bs
  have hDne : GPoly.toPoly R.M D ≠ 0 := by
    rw [hDdef]; split_ifs
    · rw [GPoly.toPoly_mul]; refine mul_ne_zero hD₀ ?_; simp [R.M.sem_one]
    · exact hD₀
  obtain ⟨hs1, hs2⟩ := solSpace_spec hc.el hB hDne (N := Nn)
  have hrk := finrank_curve R.M hc.setup hc.span
  have key := infSolve_spec hC hc.lin (algLin_model R.M p.1) hk (RatFunc K) hrk hD' hc0 (sol := sol p.1) (hsol p.1) hDne Nn hs1 hs2 a bs
  have hprog : rdeCurve P sol exp η (k + 1) fs E T o es I I₀ D₀ a bs = infSolve P.O (I.C.place P.O E (algLin P.O p.1) p.2.1 p.2.2 (sol p.1)) I.C (k + 1) D Nn
      (solSpace P.O (k + 1) o es T D Nn) a bs := by
    rw [rdeCurve, hp]
  rw [hprog]
  refine solSpan_of key.1 fun c y hcc hy ↦ key.2 c y hcc ⟨?_, bound_spec R hc hI hD hW hη hy⟩ hy
  obtain ⟨m, hm, hint⟩ := hden c y hy
  cases exp with
  | false => rw [hm rfl, pow_zero, mul_one] at hint; exact hint
  | true =>
    obtain ⟨s, hs, h3⟩ := bound_zero_spec R hc (hI₀ rfl) hD hW hη hy
    have := isIntegral_bezout hs hint h3
    simp only [hDdef, ↓reduceIte, GPoly.toPoly_mul, GPoly.toPoly_monomial, R.M.sem_one, C_1, one_mul]
    exact this

end Spec

end VerifiedRisch.R2
