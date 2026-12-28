import VerifiedRisch.R2BoundCoord
import VerifiedRisch.R2BoundAuto
import VerifiedRisch.R2Decide
import VerifiedRisch.KtRoots

/-!
# A denominator at the finite places, for a coefficient on the curve

`rdeDenL` bounds the poles of the solutions of `y′ + a y = Σ cⱼ gⱼ` at the finite places, for `a` and the `gⱼ` on a curve over `K(t)`
(`rdeDenL_spec`). `R2BoundFin` has this for `a ∈ K(t)`.

Let `v` be a place over a normal `p`, `e = v(p)`, and `y` a solution of order `m < 0` at `v`. Either the pole of `y` comes from the right-hand
side, `m ≥ e (1 − k)` for `pᵏ` in the common denominator `H`, or `p (y′/y + a)` vanishes at `v`. Then `p` divides the squarefree kernel `A` of the
denominator of `a`, and `h = a A / A′` is integral at `v` with the value `r = −m/e`, a positive rational number (`val_mul_le_one_curve`).

So `gcd(H, H′) Aᴮ` is a denominator once `B` bounds these `r`. Let `Q(z)` be the characteristic polynomial of `h` over `K(t)`, scaled to
coefficients in `K[t]` without a common factor (`primP`). Since `h` is a root of `Q` and `h ≡ r` at `v`, `p` divides `Q(r)`: the other places over
`p`, which may be poles of `h`, do not matter. Hence `r` is a root of the norm of `Q(z)` modulo `A` (`normP`), a polynomial over `K`. It is not
zero, because no prime factor of `A` divides all coefficients of `Q` (`normZ_ne_zero`).
-/

open Polynomial Differential IsDedekindDomain WithZero

set_option linter.unusedSectionVars false

namespace VerifiedRisch.R2

open GPoly Ech

/-! ### The bound at a normal place -/

section Place

variable {K : Type*} [Field K] [Differential K] [CharZero K] {L : Type*} [Field L]
  [Algebra K[X] L] [Differential L] [FaithfulSMul K[X] L]

attribute [local instance] algKL towerKL

local notation "alg" => algebraMap K[X] L

variable [IsDedekindDomain (integralClosure K[X] L)] [IsFractionRing (integralClosure K[X] L) L]
  (v : HeightOneSpectrum (integralClosure K[X] L))

lemma val_alg_le_one (q : K[X]) : v.valuation L (alg q) ≤ 1 :=
  v.valuation_le_one (K := L) (algebraMap K[X] (integralClosure K[X] L) q)

/-- A root `β` of `Q`, integral at `v` and congruent to `s ∈ K[t]` there, makes `Q(s)` vanish at `v`. -/
lemma val_eval_lt_one {β : L} (hβ : v.valuation L β ≤ 1) (s : K[X])
    (hs : v.valuation L (β - alg s) < 1) (Q : K[X][X]) (hQ : Q.eval₂ alg β = 0) :
    v.valuation L (alg (Q.eval s)) < 1 := by
  let A := (v.valuation L).integer
  let f : K[X] →+* A := (algebraMap K[X] L).codRestrict A (val_alg_le_one v)
  obtain ⟨b, hb⟩ : ∃ b : A, A.subtype b = β := ⟨⟨β, hβ⟩, rfl⟩
  obtain ⟨c, hc⟩ := sub_dvd_eval_sub b (f s) (Q.map f)
  have h2 : A.subtype.comp f = algebraMap K[X] L := RingHom.ext fun _ ↦ rfl
  have h1 := congrArg A.subtype hc
  have h3 : A.subtype (f s) = alg s := rfl
  have h4 : A.subtype (f (Q.eval s)) = alg (Q.eval s) := rfl
  rw [eval_map, eval_map, eval₂_at_apply, map_sub, hom_eval₂, h2, map_mul, map_sub, hb, h3, h4] at h1
  rw [hQ, zero_sub] at h1
  rw [← Valuation.map_neg, h1, Valuation.map_mul]
  exact mul_lt_one_of_lt_of_le hs c.2

variable [Module.Finite K[X] (integralClosure K[X] L)] (w : K[X])
  (hD : ∀ p : K[X], (algebraMap K[X] L p)′ = algebraMap K[X] L (implicitDeriv w p))

include hD in
/-- **The denominator bound at a normal place, for a coefficient on the curve.** Let `y′ + a y = G` with `H G` integral, `a` integral
away from `A`, and `Q` a polynomial over `K[t]` with the root `a A / A′`. Then `D Aᴮ y` is integral at `v` over `p₀` if `D` contains
`p₀ᵏ` whenever `H` contains `p₀ᵏ⁺¹`, and `B` bounds the rational `r` with `p₀ ∣ Q(r)`. -/
theorem val_mul_le_one_curve {p0 : K[X]} (hp : Irreducible p0)
    (hcomap : ∀ q : K[X], algebraMap K[X] (integralClosure K[X] L) q ∈ v.asIdeal ↔ p0 ∣ q)
    (hnorm : ¬ p0 ∣ implicitDeriv w p0) {A H D : K[X]} (hH : H ≠ 0) {a y G : L} (hy : y′ + a * y = G)
    (hG : v.valuation L (alg H * G) ≤ 1) (ha : ¬ p0 ∣ A → v.valuation L a ≤ 1) (hA2 : ¬ p0 ^ 2 ∣ A)
    (Q : K[X][X]) (hQ : Q.eval₂ alg (a * alg A / alg (implicitDeriv w A)) = 0) (B : ℕ)
    (hB : p0 ∣ A → ∀ r : ℚ, p0 ∣ Q.eval (C (r : K)) → r ≤ B) (hDH : ∀ k : ℕ, p0 ^ (k + 1) ∣ H → p0 ^ k ∣ D) :
    v.valuation L (alg (D * A ^ B) * y) ≤ 1 := by
  have hp0 := hp.ne_zero
  have hv : algebraMap K[X] (integralClosure K[X] L) p0 ∈ v.asIdeal := (hcomap p0).2 dvd_rfl
  obtain ⟨r, hr0, hr⟩ := exists_ram v p0 hp0 hv
  rcases eq_or_ne y 0 with rfl | hy0
  · simp
  have hne : v.valuation L y ≠ 0 := (Valuation.ne_zero_iff _).2 hy0
  obtain ⟨m, hm⟩ : ∃ m : ℤ, v.valuation L y = exp (-m) :=
    ⟨-(log (v.valuation L y)), by rw [neg_neg, exp_log hne]⟩
  have hint := val_alg_le_one (L := L) v
  rcases le_or_gt 0 m with hm0 | hm0
  · rw [Valuation.map_mul]
    exact mul_le_one' (hint _) (by rw [hm, ← exp_zero, exp_le_exp]; omega)
  have hp0' : alg p0 ≠ 0 := (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective K[X] L)).2 hp0
  rcases le_or_gt 1 (v.valuation L (alg p0 * (Differential.logDeriv y + a))) with hS | hS
  · -- the pole of `y` comes from the right-hand side
    obtain ⟨kH, ht, hht, rfl⟩ := WfDvdMonoid.max_power_factor hH hp
    have hGy : alg p0 * (alg (p0 ^ kH * ht) * G) = alg (p0 ^ kH * ht) * y * (alg p0 * (Differential.logDeriv y + a)) := by
      rw [← hy, Differential.logDeriv]; field_simp
    have h1 : v.valuation L (alg (p0 ^ kH * ht) * y) ≤ exp (-r) := by
      refine (le_mul_of_one_le_right' hS).trans ?_
      rw [← Valuation.map_mul, ← hGy, Valuation.map_mul, hr]
      exact mul_le_of_le_one_right' hG
    rw [Valuation.map_mul, val_poly v p0 hv r hr hcomap kH hht, hm, ← exp_add, exp_le_exp] at h1
    have hk : kH ≠ 0 := by rintro rfl; simp at h1; omega
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
    obtain ⟨q, rfl⟩ := hDH j (dvd_mul_right _ _)
    have h2 : v.valuation L (alg (p0 ^ j) * y) ≤ 1 := by
      rw [Valuation.map_mul, map_pow, map_pow, hr, hm, ← exp_nsmul, ← exp_add, ← exp_zero, exp_le_exp]
      push_cast at h1
      simp only [nsmul_eq_mul]
      linarith
    rw [show alg (p0 ^ j * q * A ^ B) * y = alg (q * A ^ B) * (alg (p0 ^ j) * y) by
      simp only [map_mul]; ring, Valuation.map_mul]
    exact mul_le_one' (hint _) h2
  -- the leading terms cancel
  have h1 := resid_cond v w hD p0 hp0 hv r hr hy0 m hm a hS
  have hnv := val_poly_unit v p0 hv hcomap hnorm
  have hpv : v.valuation L (alg p0) < 1 := by rw [hr, ← exp_zero, exp_lt_exp]; omega
  have hpA : p0 ∣ A := by
    by_contra hpA
    have h2 : v.valuation L (r * (alg p0 * a)) < 1 := by
      rw [Valuation.map_mul, val_intCast v hr0.ne', one_mul, Valuation.map_mul]
      exact mul_lt_one_of_lt_of_le hpv (ha hpA)
    have h3 := Valuation.map_sub_lt _ h1 h2
    rw [add_sub_cancel_right, Valuation.map_mul, val_intCast v hm0.ne, one_mul, hnv] at h3
    exact lt_irrefl _ h3
  obtain ⟨s, rfl⟩ := hpA
  have hs : ¬ p0 ∣ s := fun h ↦ hA2 (by rw [pow_two]; exact mul_dvd_mul_left _ h)
  have hA' : ¬ p0 ∣ implicitDeriv w (p0 * s) := by
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, dvd_add_right (dvd_mul_right _ _)]
    exact hp.prime.not_dvd_mul hs hnorm
  have hA'v := val_poly_unit v p0 hv hcomap hA'
  have hA'0 : alg (implicitDeriv w (p0 * s)) ≠ 0 := fun h ↦ zero_ne_one (by rwa [h, map_zero] at hA'v)
  have : CharZero L := charZero_of_injective_algebraMap (FaithfulSMul.algebraMap_injective K[X] L)
  have hrL : (r : L) ≠ 0 := by exact_mod_cast hr0.ne'
  set β := a * alg (p0 * s) / alg (implicitDeriv w (p0 * s)) with hβ
  set ρ : ℚ := -m / r with hρ
  have hρL : alg (C (ρ : K)) = -(m : L) / r := by
    rw [eq_div_iff hrL, hρ, ← map_intCast (algebraMap K[X] L), ← map_intCast (algebraMap K[X] L), ← map_mul, ← map_neg]
    congr 1
    rw [← C_eq_intCast, ← C_eq_intCast, ← C_mul, ← C_neg]
    congr 1
    have : (r : K) ≠ 0 := by exact_mod_cast hr0.ne'
    push_cast; field_simp
  have hβρ : v.valuation L (β - alg (C (ρ : K))) < 1 := by
    have e1 : β * alg (implicitDeriv w (p0 * s)) = a * (alg p0 * alg s) := by
      rw [hβ, div_mul_cancel₀ _ hA'0, map_mul]
    have e2 : (r : L) * alg (C (ρ : K)) = -m := by rw [hρL, mul_div_cancel₀ _ hrL]
    have e3 : alg (implicitDeriv w (p0 * s)) = alg p0 * alg (implicitDeriv w s) + alg s * alg (implicitDeriv w p0) := by
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul]
    have e : (r : L) * alg (implicitDeriv w (p0 * s)) * (β - alg (C (ρ : K))) =
        alg s * (m * alg (implicitDeriv w p0) + r * (alg p0 * a)) + alg p0 * (m * alg (implicitDeriv w s)) := by
      linear_combination (r : L) * e1 - alg (implicitDeriv w (p0 * s)) * e2 + (m : L) * e3
    have h2 := congrArg (v.valuation L) e
    rw [Valuation.map_mul, Valuation.map_mul, val_intCast v hr0.ne', hA'v, one_mul, one_mul] at h2
    rw [h2]
    refine Valuation.map_add_lt _ ?_ ?_
    · rw [Valuation.map_mul, mul_comm]; exact mul_lt_one_of_lt_of_le h1 (hint _)
    · rw [Valuation.map_mul, Valuation.map_mul, val_intCast v hm0.ne, one_mul]
      exact mul_lt_one_of_lt_of_le hpv (hint _)
  have hβ1 : v.valuation L β ≤ 1 := by
    have := (v.valuation L).map_add (β - alg (C (ρ : K))) (alg (C (ρ : K)))
    rw [sub_add_cancel] at this
    exact this.trans (max_le hβρ.le (hint _))
  have h2 := val_eval_lt_one v hβ1 _ hβρ Q hQ
  have h3 : p0 ∣ Q.eval (C (ρ : K)) := (hcomap _).1 ((v.valuation_lt_one_iff_mem (K := L) _).1 h2)
  have h4 := hB (dvd_mul_right _ _) ρ h3
  have hrq : (0 : ℚ) < r := by exact_mod_cast hr0
  rw [hρ, div_le_iff₀ hrq] at h4
  have h5 : -m ≤ B * r := by exact_mod_cast h4
  have h6 : v.valuation L (alg p0 ^ B * y) ≤ 1 := by
    rw [Valuation.map_mul, map_pow, hr, hm, ← exp_nsmul, ← exp_add, ← exp_zero, exp_le_exp]
    simp only [nsmul_eq_mul]
    linarith
  rw [show alg (D * (p0 * s) ^ B) * y = alg (D * s ^ B) * (alg p0 ^ B * y) by
    simp only [map_mul, map_pow]; ring, Valuation.map_mul]
  exact mul_le_one' (hint _) h6

end Place

/-! ### The norm modulo `A` of a polynomial over `K[t]` -/

section Norm

variable {K : Type*} [Field K]

open Tower.Sys

/-- The norm modulo `A` of `Q(z) = Σ_{l<N} Q_l zˡ`, a polynomial in `z` over `K`. -/
noncomputable def normZ (A : K[X]) (Q : K[X][X]) (N : ℕ) : K[X] :=
  (Matrix.of fun i j ↦ ∑ l ∈ Finset.range N, C (multMat A (Q.coeff l) i j) * X ^ l).det

lemma eval_normZ (A : K[X]) (Q : K[X][X]) (N : ℕ) (hN : Q.natDegree < N) (e : K) :
    (normZ A Q N).eval e = (multMat A (Q.eval (C e))).det := by
  rw [normZ, ← coe_evalRingHom, RingHom.map_det, RingHom.mapMatrix_apply]
  congr 1
  rw [eval_eq_sum_range' hN, Finset.sum_congr rfl fun l _ ↦ by rw [← C_pow, mul_comm], multMat_sum]
  ext i j
  simp only [Matrix.map_apply, Matrix.of_apply, coe_evalRingHom, eval_finsetSum, eval_mul, eval_C,
    eval_pow, eval_X, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

lemma natDegree_normZ (A : K[X]) (Q : K[X][X]) (N : ℕ) : (normZ A Q N).natDegree ≤ A.natDegree * N := by
  have := natDegree_det_le_of (Matrix.of fun i j ↦ ∑ l ∈ Finset.range N,
    C (multMat A (Q.coeff l) i j) * X ^ l) N (fun i j ↦ by
      simp only [Matrix.of_apply]
      exact natDegree_sum_le_of_forall_le _ _ fun l hl ↦
        (natDegree_C_mul_X_pow_le _ _).trans (Finset.mem_range.1 hl).le)
  simpa [normZ] using this

/-- **The norm is not zero** when no prime factor of `A` divides all coefficients of `Q`. -/
lemma normZ_ne_zero [CharZero K] {A : K[X]} (hA : A.Monic) (Q : K[X][X]) (N : ℕ) (hN : Q.natDegree < N)
    (hQ : ∀ p : K[X], Irreducible p → p ∣ A → ∃ l, ¬ p ∣ Q.coeff l) : normZ A Q N ≠ 0 := by
  classical
  intro h0
  -- for each `p` only finitely many `z` have `p ∣ Q(z)`
  have hfin : ∀ p : K[X], Irreducible p → p ∣ A → {e : ℕ | p ∣ Q.eval (C (e : K))}.Finite := by
    intro p hp hpA
    obtain ⟨l, hl⟩ := hQ p hp hpA
    have : Fact (Irreducible p) := ⟨hp⟩
    set q := Q.map (AdjoinRoot.mk p) with hq
    have hq0 : q ≠ 0 := fun h ↦ hl (by
      rw [← AdjoinRoot.mk_eq_zero, ← coeff_map, ← hq, h, coeff_zero])
    have : CharZero (AdjoinRoot p) := charZero_of_injective_algebraMap (algebraMap K (AdjoinRoot p)).injective
    refine Set.Finite.of_finite_image (f := fun e : ℕ ↦ (e : AdjoinRoot p))
      ((q.roots.toFinset.finite_toSet).subset ?_) (Nat.cast_injective.injOn)
    rintro _ ⟨e, he, rfl⟩
    have he : p ∣ Q.eval (C (e : K)) := he
    have : (e : AdjoinRoot p) = AdjoinRoot.mk p (C (e : K)) := by simp
    rw [Finset.mem_coe, Multiset.mem_toFinset, mem_roots hq0]
    change q.eval (e : AdjoinRoot p) = 0
    rw [this, hq, eval_map, eval₂_at_apply]
    exact AdjoinRoot.mk_eq_zero.2 he
  have hU : (⋃ p ∈ (UniqueFactorizationMonoid.normalizedFactors A).toFinset,
      {e : ℕ | p ∣ Q.eval (C (e : K))}).Finite := by
    refine Set.Finite.biUnion (Finset.finite_toSet _) fun p hp ↦ ?_
    have hp := Multiset.mem_toFinset.1 (Finset.mem_coe.1 hp)
    exact hfin p (UniqueFactorizationMonoid.irreducible_of_normalized_factor p hp)
      (UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hp)
  obtain ⟨e, he⟩ := hU.exists_notMem
  refine det_multMat_ne_zero A (Q.eval (C (e : K))) hA ?_ (by rw [← eval_normZ A Q N hN, h0, eval_zero])
  refine isCoprime_of_irreducible_dvd (fun h ↦ hA.ne_zero h.1) fun z hz hzA hzQ ↦ he ?_
  obtain ⟨p, hp, hzp⟩ := UniqueFactorizationMonoid.exists_mem_normalizedFactors_of_dvd hA.ne_zero hz hzA
  exact Set.mem_biUnion (Finset.mem_coe.2 (Multiset.mem_toFinset.2 hp)) (hzp.symm.dvd.trans hzQ)

/-- The eigenvalue of a matrix is a root of its characteristic polynomial. -/
lemma charpoly_eval₂_eq_zero {F L : Type*} [Field F] [Field L] (ψ : F →+* L) {n : ℕ} (B : Matrix (Fin n) (Fin n) F)
    (β : L) (u : Fin n → L) (hu : u ≠ 0) (h : (B.map ψ).mulVec u = β • u) : B.charpoly.eval₂ ψ β = 0 := by
  rw [← eval_map, ← Matrix.charpoly_map, Matrix.eval_charpoly]
  refine Matrix.exists_mulVec_eq_zero_iff.1 ⟨u, hu, ?_⟩
  rw [Matrix.sub_mulVec, h, sub_eq_zero]
  ext i
  simp [Matrix.scalar_apply, Matrix.mulVec_diagonal]

end Norm

/-! ### The code -/

section Code

variable {α : Type*} (O : COps α)

/-- The monic squarefree kernel of `d`, without `t` at an exponential level. -/
def sqfDen (exp : Bool) (d : GPoly α) : GPoly α :=
  let d0 := if exp then (GPoly.splitX O d).2 else d
  monicC O (GPoly.div O d0 (GPoly.gcd O d0 (GPoly.derivX O d0)))

/-- The matrix of the multiplication by `a A / A′` in the basis `1, θ, …, θⁿ⁻¹`. -/
def resMul (n : ℕ) (fs : Row α) (w A : GPoly α) (a : El α) : List (List (GFrac α)) :=
  let e := GPoly.mul O a.1 (GPoly.derivT O w A)
  (List.range n).map fun i ↦
    let r := pmul O n fs (eRow O n i) a.2
    (List.range n).map fun j ↦ (GPoly.mul O (ent j r) A, e)

/-- Coefficients in `K[t]` without a common factor, for a polynomial over `K(t)`. -/
def primP (p : List (GFrac α)) : List (GPoly α) :=
  let Gs := (comDen O (p.map (normFrac O))).2
  let g := Gs.foldl (fun g q ↦ GPoly.gcd O g q) []
  Gs.map fun G ↦ GPoly.div O G g

/-- The norm modulo `A` of `Σ Nᵢ zⁱ`, a polynomial in `z` over `K`: its values by elimination, then interpolation. -/
def normP (A : GPoly α) (Ns : List (GPoly α)) : GPoly α :=
  let d := (GPoly.trim O A).length - 1
  interp O ((List.range (d * Ns.length + 1)).map fun z ↦
    let v := evalP O [O.natCast z] Ns
    let cols := (List.range d).map fun j ↦ (GPoly.divMod O (shiftX O j v) A).2
    detK O d ((List.range d).map fun i ↦ cols.map fun c ↦ c.getD i O.zero))

/-- **A denominator for the solutions of `y′ + a y = Σ cⱼ gⱼ` on the curve**, at the finite places: `a` and the `gⱼ` are elements of the
curve `θⁿ + Σ fsᵢ θⁱ = 0` over `K(t)`. -/
def rdeDenL (P : RischOps α) (n : ℕ) (fs : Row α) (exp : Bool) (η : α) (a : El α) (gs : List (El α)) : GPoly α :=
  let w := ktW P.O exp η
  let A := sqfDen P.O exp a.1
  let p := charPolyK (P.O.nmonomial w) n (resMul P.O n fs w A a)
  let B := ratRootBound P (normP P.O A (primP P.O p))
  let H := match intBasisT P.O n fs with
    | some o => denH P.O n o gs
    | none => [P.O.one]
  GPoly.mul P.O (denD P.O exp H) (gpow P.O A B)

end Code

/-! ### What the code computes -/

section Spec

variable {α K : Type*} [Field K] [Differential K] [CharZero K] {O : COps α} (M : CField α K O)

local notation "tp" => GPoly.toPoly M
local notation "φ" => algebraMap K[X] (RatFunc K)

lemma sqfDen_spec (exp : Bool) (d : GPoly α) (hd : tp d ≠ 0) :
    (tp (sqfDen O exp d)).Monic ∧ Squarefree (tp (sqfDen O exp d)) ∧
      ∀ p : K[X], Irreducible p → (exp = true → ¬ p ∣ X) → p ∣ tp d → p ∣ tp (sqfDen O exp d) := by
  have h0 : tp (if exp then (GPoly.splitX O d).2 else d) ≠ 0 := by
    cases exp
    · simpa using hd
    · simpa using splitX_ne_zero M d hd
  obtain ⟨h1, h2, s, h3⟩ := sqf_spec M _ h0
  have ha := associated_monicC M h1
  refine ⟨?_, (ha.squarefree_iff).2 h2, fun p hp hX hpd ↦ ?_⟩
  · have htr : GPoly.trim O (GPoly.div O (if exp then (GPoly.splitX O d).2 else d) (GPoly.gcd O
        (if exp then (GPoly.splitX O d).2 else d) (GPoly.derivX O (if exp then (GPoly.splitX O d).2 else d)))) ≠ [] :=
      fun h ↦ h1 ((trim_eq_nil_iff M _).1 h)
    obtain ⟨-, h4, h5⟩ := natDegree_toPoly_of_trim_ne_nil M htr
    rw [sqfDen, toPoly_monicC, M.sem_inv, Monic, leadingCoeff_mul, leadingCoeff_C, ← sem_lead_trim M]
    exact inv_mul_cancel₀ h5
  · refine Dvd.dvd.trans (hp.prime.dvd_of_dvd_pow (Dvd.dvd.trans ?_ h3)) ha.symm.dvd
    cases exp
    · simpa using hpd
    · have := dvd_splitX M hp (hX rfl) d (j := 1) (by rwa [pow_one])
      simpa using this

lemma natDegree_toPP_lt {Ns : List (GPoly α)} (hNs : Ns ≠ []) : (toPP M Ns).natDegree < Ns.length := by
  have hl := List.length_pos_iff.2 hNs
  refine (natDegree_le_iff_coeff_eq_zero.2 fun l hl' ↦ ?_ : _ ≤ Ns.length - 1).trans_lt (by omega)
  rw [coeff_toPP, List.getD_eq_default _ _ (by omega), toPoly_nil]

/-- `normP` computes the norm. -/
lemma toPoly_normP (A : GPoly α) (hA : (tp A).Monic) (Ns : List (GPoly α)) (hNs : Ns ≠ []) :
    tp (normP O A Ns) = normZ (tp A) (toPP M Ns) Ns.length := by
  have hd : (GPoly.trim O A).length - 1 = (tp A).natDegree :=
    (natDegree_toPoly_of_trim_ne_nil M fun h ↦ hA.ne_zero ((trim_eq_nil_iff M A).1 h)).1.symm
  have hdeg := natDegree_toPP_lt M hNs
  set s : Finset K := (Finset.range ((tp A).natDegree * Ns.length + 1)).map (Nat.castEmbedding (R := K))
  have hs : s.card = (tp A).natDegree * Ns.length + 1 := by rw [Finset.card_map, Finset.card_range]
  unfold normP
  rw [hd]
  refine eq_of_degree_sub_lt_of_eval_finset_eq s ?_ fun x hx ↦ ?_
  · rw [hs]
    refine (degree_sub_le _ _).trans_lt (max_lt ?_ ?_)
    · refine (degree_interp_lt M _).trans_le ?_
      simp
    · refine degree_le_natDegree.trans_lt ?_
      exact_mod_cast Nat.lt_succ_of_le (natDegree_normZ (tp A) (toPP M Ns) Ns.length)
  · obtain ⟨z, hz, rfl⟩ := Finset.mem_map.1 hx
    have hz := Finset.mem_range.1 hz
    rw [show (Nat.castEmbedding z : K) = (z : K) from rfl, eval_interp _ _ _ (by simpa using hz),
      getD_map_range _ _ _ hz, sem_detK _ _ _ (by simp), eval_normZ _ _ _ hdeg]
    congr 1
    ext i j
    simp only [matK, Matrix.of_apply]
    rw [getD_map_range _ _ _ i.2, List.map_map, getD_map_range _ _ _ j.2]
    change M.sem (remCoeff O A (shiftX O j _) i) = _
    rw [sem_remCoeff M A _ hA, toPoly_shiftX, toPoly_evalP, Tower.Sys.multMat, Matrix.of_apply]
    simp [M.sem_natCast]

lemma dvd_foldl_gcd {r : K[X]} (l : List (GPoly α)) (g : GPoly α) (hg : r ∣ tp g) (hl : ∀ q ∈ l, r ∣ tp q) :
    r ∣ tp (l.foldl (fun g q ↦ GPoly.gcd O g q) g) := by
  induction l generalizing g with
  | nil => simpa using hg
  | cons q l ih =>
    refine ih _ ?_ fun q' h ↦ hl q' (List.mem_cons_of_mem _ h)
    rw [toPoly_gcd]; exact dvd_egcd M g q hg (hl q List.mem_cons_self)

end Spec

section Final

universe u

variable {α : Type*} {K : Type u} [Field K] [Differential K] [CharZero K] {P : RischOps α} (R : RischField K P)

local notation "tp" => GPoly.toPoly R.M
local notation "φ" => algebraMap K[X] (RatFunc K)

/-- `primP p` is `p` up to a factor from `K(t)`, and no irreducible polynomial divides all its coefficients. -/
lemma primP_spec (w : GPoly α) (p : List (GFrac α)) :
    letI := ratFuncOfDeriv (tp w)
    GPoly.toPoly (CField.nmonomial R.M w) p ≠ 0 →
      primP P.O p ≠ [] ∧
      (∃ c : RatFunc K, (toPP R.M (primP P.O p)).map φ = C c * GPoly.toPoly (CField.nmonomial R.M w) p) ∧
      ∀ q : K[X], Irreducible q → ∃ l, ¬ q ∣ (toPP R.M (primP P.O p)).coeff l := by
  let _ := ratFuncOfDeriv (tp w)
  intro hp
  obtain ⟨hD, -, hmap⟩ := comDen_normFrac_spec R p
  have hφD := RatFunc.algebraMap_ne_zero hD
  set d := tp (comDen P.O (p.map (normFrac P.O))).1
  unfold primP
  set Gs := (comDen P.O (p.map (normFrac P.O))).2
  have _ : Infinite (RatFunc K) := .of_injective (fun n : ℕ ↦ algebraMap K (RatFunc K) n)
    ((algebraMap K (RatFunc K)).injective.comp Nat.cast_injective)
  have hG : (toPP R.M Gs).map φ = C (φ d) * GPoly.toPoly (CField.nmonomial R.M w) p :=
    Polynomial.funext fun y ↦ by
      rw [eval_map, ← eval_clear R.M w _ y hφD p _ hmap, eval_mul, eval_C]
  set g := Gs.foldl (fun g q ↦ GPoly.gcd P.O g q) [] with hg
  have hgd : ∀ G ∈ Gs, tp g ∣ tp G := (foldl_gcd_dvd R.M Gs []).2
  have hG0 : toPP R.M Gs ≠ 0 := fun h ↦ by
    rw [h, Polynomial.map_zero, eq_comm, mul_eq_zero, C_eq_zero] at hG
    exact hG.elim hφD hp
  have hg0 : tp g ≠ 0 := fun h ↦ hG0 (ext fun l ↦ by
    rw [coeff_toPP, coeff_zero]
    by_cases hl : l < Gs.length
    · rw [List.getD_eq_getElem _ _ hl]
      exact zero_dvd_iff.1 (h ▸ hgd _ (List.getElem_mem hl))
    · rw [List.getD_eq_default _ _ (not_lt.1 hl), toPoly_nil])
  have hco : toPP R.M Gs = C (tp g) * toPP R.M (Gs.map fun G ↦ GPoly.div P.O G g) := ext fun l ↦ by
    rw [coeff_C_mul, coeff_toPP, coeff_toPP]
    by_cases hl : l < Gs.length
    · rw [List.getD_eq_getElem _ _ hl, List.getD_eq_getElem _ _ (by simpa using hl), List.getElem_map, mul_comm]
      exact div_mul_of_dvd R.M _ g hg0 (hgd _ (List.getElem_mem hl))
    · rw [List.getD_eq_default _ _ (not_lt.1 hl), List.getD_eq_default _ _ (by simpa using hl), toPoly_nil, mul_zero]
  have hφg := RatFunc.algebraMap_ne_zero hg0
  refine ⟨fun h ↦ hG0 (by rw [hco, h, toPP, mul_zero]), ⟨(φ (tp g))⁻¹ * φ d, ?_⟩, fun q hq ↦ ?_⟩
  · rw [C_mul, mul_assoc, ← hG, hco, Polynomial.map_mul, map_C, ← mul_assoc, ← C_mul, inv_mul_cancel₀ hφg, C_1, one_mul]
  · by_contra hn
    push Not at hn
    have h1 : q * tp g ∣ tp g := by
      refine dvd_foldl_gcd R.M Gs [] (by simp) fun G hG' ↦ ?_
      obtain ⟨l, hl, rfl⟩ := List.getElem_of_mem hG'
      have h2 := congrArg (fun Q ↦ Q.coeff l) hco
      simp only [coeff_C_mul] at h2
      rw [coeff_toPP, List.getD_eq_getElem _ _ hl, mul_comm] at h2
      rw [h2]
      exact mul_dvd_mul_right (hn l) _
    have h3 : q * tp g ∣ 1 * tp g := by rwa [one_mul]
    exact hq.not_isUnit (isUnit_of_dvd_one ((mul_dvd_mul_iff_right hg0).1 h3))

variable {L : Type*} [Field L] [Algebra K[X] L] [FaithfulSMul K[X] L] {θ : L} {k : ℕ} {fs : Row α}

local notation "alg" => algebraMap K[X] L

/-- `a A / A′` is a root of the primitive polynomial that the code finds. -/
lemma eval_primP (S : Setup R.M θ k fs) (w A : GPoly α) (a : El α) (ha : ElOk R.M k a) :
    let Ns := primP P.O (charPolyK (P.O.nmonomial w) (k + 1) (resMul P.O (k + 1) fs w A a))
    Ns ≠ [] ∧ (∀ q : K[X], Irreducible q → ∃ l, ¬ q ∣ (toPP R.M Ns).coeff l) ∧
      (toPP R.M Ns).eval₂ alg (esem R.M θ k a * alg (tp A) / alg (implicitDeriv (tp w) (tp A))) = 0 := by
  have : NzUnit K L := nzUnit_field
  let _ := ratFuncOfDeriv (tp w)
  set N := CField.nmonomial R.M w
  set rows := resMul P.O (k + 1) fs w A a with hrows
  have hch := toPoly_charPolyK N (k + 1) rows
  obtain ⟨h1, ⟨c, h2⟩, h3⟩ := primP_spec R w (charPolyK (P.O.nmonomial w) (k + 1) rows)
    (by rw [hch]; exact (Matrix.charpoly_monic _).ne_zero)
  refine ⟨h1, h3, ?_⟩
  set β := esem R.M θ k a * alg (tp A) / alg (implicitDeriv (tp w) (tp A)) with hβ
  let ψ : RatFunc K →+* L := IsFractionRing.lift (A := K[X]) (FaithfulSMul.algebraMap_injective K[X] L)
  have hψ : ∀ q : K[X], ψ (φ q) = alg q := fun q ↦ IsFractionRing.lift_algebraMap _ q
  have h4 : ψ.comp φ = algebraMap K[X] L := RingHom.ext hψ
  rw [← h4, ← eval₂_map, h2, eval₂_mul, hch]
  refine mul_eq_zero_of_right _ (charpoly_eval₂_eq_zero ψ _ β (fun j ↦ θ ^ (j : ℕ)) (fun h ↦ ?_) ?_)
  · simpa using congrFun h 0
  ext i
  have hent : ∀ j : Fin (k + 1), (matK N (k + 1) rows).map ψ i j =
      alg (rsem R.M ((mulRows P.O (k + 1) fs a.2).getD i []) j) * (alg (tp A) / (alg (tp a.1) *
        alg (implicitDeriv (tp w) (tp A)))) := fun j ↦ by
    rw [Matrix.map_apply, matK, Matrix.of_apply, hrows, resMul, getD_map_range _ _ _ i.2, getD_map_range _ _ _ j.2,
      getD_map_range _ _ _ i.2]
    change ψ (GFrac.sem R.M _) = _
    rw [GFrac.sem, map_div₀, hψ, hψ, toPoly_mul, toPoly_mul, toPoly_derivT, map_mul, map_mul, mul_div_assoc]
    rfl
  obtain ⟨-, h5⟩ := mulRows_spec R.M S a.2 ha.2 i i.2
  rw [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, hβ, esem_eq_div]
  simp only [hent]
  have h6 : ∑ j : Fin (k + 1), alg (rsem R.M ((mulRows P.O (k + 1) fs a.2).getD i []) j) * θ ^ (j : ℕ) =
      θ ^ (i : ℕ) * ev R.M θ (k + 1) a.2 := by
    rw [← h5, ev_eq_evF, Finset.sum_range]
  rw [Finset.sum_congr rfl fun j _ ↦ mul_right_comm _ _ _, ← Finset.sum_mul, h6]
  simp only [div_eq_mul_inv, mul_inv]
  ring

end Final

/-- **`rdeDenL` clears the denominators at the finite places**; at an exponential level a power of `t` remains. -/
theorem rdeDenL_spec {α K : Type*} [Field K] [Differential K] [CharZero K] {P : RischOps α} (R : RischField K P) {L F : Type*} [Field L]
    [Differential L] [Algebra K[X] L] [FaithfulSMul K[X] L] [Algebra K L] [IsScalarTower K K[X] L] [Field F] [Algebra K[X] F]
    [IsFractionRing K[X] F] [Algebra F L] [IsScalarTower K[X] F L] [FiniteDimensional F L] {θ : L} {k : ℕ} {fs : Row α}
    (S : Setup R.M θ k fs) (hsp : ⊤ ≤ Submodule.span F (Set.range fun i : Fin (k + 1) ↦ θ ^ (i : ℕ))) (exp : Bool) (η : α)
    (hD : ∀ p : K[X], (algebraMap K[X] L p)′ = algebraMap K[X] L (implicitDeriv (GPoly.toPoly R.M (ktW P.O exp η)) p))
    (hW : NoNewConst (GPoly.toPoly R.M (ktW P.O exp η))) (a : El α) (ha : ElOk R.M k a) (gs : List (El α))
    (hgs : ∀ g ∈ gs, ElOk R.M k g) (c : ℕ → K) (y : L)
    (hy : y′ + esem R.M θ k a * y = ∑ j ∈ Finset.range gs.length, algebraMap K L (c j) * esem R.M θ k (gs.getD j ([P.O.one], []))) :
    GPoly.toPoly R.M (rdeDenL P (k + 1) fs exp η a gs) ≠ 0 ∧ ∃ N : ℕ, (exp = false → N = 0) ∧
      IsIntegral K[X] (algebraMap K[X] L (GPoly.toPoly R.M (rdeDenL P (k + 1) fs exp η a gs) * X ^ N) * y) := by
  classical
  have : NzUnit K L := nzUnit_field
  have : NoZeroSMulDivisors K[X] L := NzUnit.noZeroSMulDivisors (K := K)
  have : CharZero F := charZero_of_injective_algebraMap (IsFractionRing.injective K[X] F)
  have : CharZero L := charZero_of_injective_algebraMap (FaithfulSMul.algebraMap_injective K[X] L)
  obtain ⟨_, _, _⟩ := intClosure_insts (K := K) (L := L) F
  obtain ⟨o, ho, G, hint⟩ := intBasisT_spec F S hsp
  set w := ktW P.O exp η with hw
  obtain ⟨hAm, hAs, hAd⟩ := sqfDen_spec R.M exp a.1 ha.1
  obtain ⟨hN0, hNp, hNr⟩ := eval_primP R S w (sqfDen P.O exp a.1) a ha
  have hdef : rdeDenL P (k + 1) fs exp η a gs = GPoly.mul P.O (denD P.O exp (denH P.O (k + 1) o gs))
      (gpow P.O (sqfDen P.O exp a.1) (ratRootBound P (normP P.O (sqfDen P.O exp a.1) (primP P.O
        (charPolyK (P.O.nmonomial w) (k + 1) (resMul P.O (k + 1) fs w (sqfDen P.O exp a.1) a)))))) := by
    simp only [rdeDenL, ho, ← hw]
  set A := sqfDen P.O exp a.1
  set Ns := primP P.O (charPolyK (P.O.nmonomial w) (k + 1) (resMul P.O (k + 1) fs w A a))
  set B := ratRootBound P (normP P.O A Ns)
  have hdet := det_ne_zero_of_good R.M G
  have hH := denH_ne_zero R.M (k + 1) o gs fun q hq ↦ by
    obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hq
    exact (toW_spec R.M (θ := θ) G g (hgs g hg)).1
  have hHG := denH_mul_sum_mem R.M hint G.length G.supp G.d0 hdet gs hgs c
  have hsum : ∑ j ∈ Finset.range gs.length, algebraMap K L (c j) * esem R.M θ k (gs.getD j ([P.O.one], [])) =
      ∑ m ∈ Finset.range gs.length, algebraMap K[X] L (C (c m)) * esem R.M θ k (gs.getD m ([], [])) :=
    Finset.sum_congr rfl fun j hj ↦ by
      have hj := Finset.mem_range.1 hj
      rw [List.getD_eq_getElem _ _ hj, List.getD_eq_getElem _ _ hj, IsScalarTower.algebraMap_apply K K[X] L]
      rfl
  rw [hsum] at hy
  have hB : ∀ p : K[X], Irreducible p → p ∣ GPoly.toPoly R.M A → ∀ r : ℚ,
      p ∣ (toPP R.M Ns).eval (C (r : K)) → r ≤ B := fun p hp hpA r hpr ↦ by
    have hdeg := natDegree_toPP_lt R.M hN0
    refine le_ratRootBound R _ ?_ r ?_
    · rw [toPoly_normP R.M A hAm Ns hN0]
      exact normZ_ne_zero hAm _ _ hdeg fun q hq _ ↦ hNp q hq
    · rw [toPoly_normP R.M A hAm Ns hN0, eval_normZ _ _ _ hdeg]
      exact Tower.Sys.det_multMat_eq_zero _ _ p hAm hp hpA hpr
  have hmain : ∀ (v : HeightOneSpectrum (integralClosure K[X] L)) (p : K[X]), Irreducible p →
      (∀ q : K[X], algebraMap K[X] (integralClosure K[X] L) q ∈ v.asIdeal ↔ p ∣ q) → (exp = true → ¬ p ∣ X) →
      v.valuation L (algebraMap K[X] L (GPoly.toPoly R.M (rdeDenL P (k + 1) fs exp η a gs)) * y) ≤ 1 := by
    intro v p hp hcomap hX
    rw [hdef, toPoly_mul, toPoly_gpow]
    refine val_mul_le_one_curve v _ hD hp hcomap (normal_of_not_X R.M exp η hW p hp fun h h' ↦
      hX h (irreducible_X.associated_of_dvd hp h').symm.dvd) hH hy
      (v.valuation_le_one ⟨_, hHG⟩) (fun hpA ↦ ?_) (fun h ↦ hp.not_isUnit (hAs p (by rwa [← pow_two]))) _ hNr B
      (fun hpA r hr ↦ hB p hp hpA r hr) fun j hj ↦ pow_dvd_denD R.M exp _ hp hX hj
    have hpd : ¬ p ∣ GPoly.toPoly R.M a.1 := fun h ↦ hpA (hAd p hp hX h)
    rw [esem_eq_div, map_div₀, val_poly_unit v p ((hcomap p).2 dvd_rfl) hcomap hpd, div_one]
    have hθi : IsIntegral K[X] θ := S.isIntegral_theta fs
    exact v.valuation_le_one ⟨ev R.M θ (k + 1) a.2, IsIntegral.sum _ fun j _ ↦
      (isIntegral_algebraMap (R := K[X])).mul (hθi.pow j)⟩
  have hne : GPoly.toPoly R.M (rdeDenL P (k + 1) fs exp η a gs) ≠ 0 := by
    rw [hdef, toPoly_mul, toPoly_gpow]
    exact mul_ne_zero (denD_ne_zero R.M exp _ hH) (pow_ne_zero _ hAm.ne_zero)
  refine ⟨hne, ?_⟩
  set D := GPoly.toPoly R.M (rdeDenL P (k + 1) fs exp η a gs)
  -- the power of `t`
  have hyalg : IsAlgebraic K[X] y :=
    (IsFractionRing.isAlgebraic_iff K[X] F L).2 (Algebra.IsAlgebraic.isAlgebraic (R := F) y)
  obtain ⟨q, hq0, hq⟩ := hyalg.exists_integral_multiple
  obtain ⟨n, q1, hq1, rfl⟩ := WfDvdMonoid.max_power_factor hq0 (irreducible_X (R := K))
  refine ⟨if exp then n else 0, fun h ↦ by simp [h], ?_⟩
  suffices h : algebraMap K[X] L (D * X ^ (if exp then n else 0)) * y ∈
      (algebraMap (integralClosure K[X] L) L).range by
    obtain ⟨x, hx⟩ := h
    rw [← hx]; exact x.2
  refine HeightOneSpectrum.mem_integers_of_valuation_le_one L _ fun v ↦ ?_
  obtain ⟨p, hp, hcomap⟩ := exists_prime_below v
  by_cases hX : exp = true ∧ p ∣ X
  · obtain ⟨rfl, hX⟩ := hX
    have hcX : ∀ q : K[X], algebraMap K[X] (integralClosure K[X] L) q ∈ v.asIdeal ↔ X ∣ q :=
      fun q ↦ (hcomap q).trans (dvd_iff_of_dvd_X hp hX q)
    have h1 : v.valuation L ((X ^ n * q1) • y) ≤ 1 := v.valuation_le_one ⟨_, hq⟩
    rw [Algebra.smul_def, mul_comm (X ^ n), map_mul (algebraMap K[X] L), mul_assoc, Valuation.map_mul,
      val_poly_unit v X ((hcX X).2 dvd_rfl) hcX hq1, one_mul] at h1
    rw [ite_eq_left rfl, map_mul (algebraMap K[X] L), mul_assoc, Valuation.map_mul]
    exact mul_le_one' (val_alg_le_one v D) h1
  · rw [mul_comm D, map_mul (algebraMap K[X] L), mul_assoc, Valuation.map_mul]
    exact mul_le_one' (val_alg_le_one v _) (hmain v p hp hcomap fun h1 h2 ↦ hX ⟨h1, h2⟩)

end VerifiedRisch.R2
