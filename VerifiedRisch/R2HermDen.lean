import VerifiedRisch.R2HermInv
import VerifiedRisch.R2DerivMat
import VerifiedRisch.R2BoundSpecial
import VerifiedRisch.R2BoundCoord

/-!
# The denominator of the derivation matrix (milestone 2, step 5)

`derivMat w o = (E, M)` writes `E wᵢ′ = Σⱼ Mᵢⱼ wⱼ`, with `E` the lcm of the reduced denominators
of the `wᵢ′` in the basis `w` (`toW`). When `w` is a basis of the integral closure `Ō` of `K[t]`,
`E` is **squarefree and all its irreducible factors are normal** (`derivMat_den_good`):

* at a place over a special `p` (`p ∣ p′`) the derivation keeps `Ō_v` (`place_special`), so `p`
  does not divide the denominator of `wᵢ′`;
* at a place over a normal `p`, `p D` maps `Ō_v` into itself (`place_twist`), so `p²` does not
  divide it (`not_pow_dvd_den`: a reduced denominator `d` of `x` with `pᵃ x` integral at every
  place over `p` has `p^(a+1) ∤ d`).

So in a Hermite step, `E / gcd(E, U₀ V)` is coprime to `U₀ V`, and `U` stays coprime to `V`.
-/

open Polynomial Differential IsDedekindDomain WithZero

set_option linter.unusedSectionVars false

namespace VerifiedRisch.R2

open GPoly Ech

/-! ### Squarefree denominators with normal factors -/

section Poly

variable {K : Type*} [Field K] [Differential K]

/-- `f` is non-zero, squarefree, and its irreducible factors are normal for `t′ = w`. -/
def DenGood (w f : K[X]) : Prop :=
  f ≠ 0 ∧ Squarefree f ∧ ∀ p : K[X], Irreducible p → p ∣ f → ¬ p ∣ implicitDeriv w p

lemma denGood_of_isUnit {w f : K[X]} (hf : IsUnit f) : DenGood w f :=
  ⟨hf.ne_zero, hf.squarefree, fun _ hp hd ↦ absurd (isUnit_of_dvd_unit hd hf) hp.not_isUnit⟩

/-- If `l g = a b` with `g` a greatest common divisor of the squarefree `a` and `b` (any common
divisor divides it), then `l` (their lcm) is squarefree. -/
lemma squarefree_of_mul_gcd {a b l g : K[X]} (hl : l * g = a * b) (hga : g ∣ a) (hgb : g ∣ b)
    (hcd : ∀ h : K[X], h ∣ a → h ∣ b → h ∣ g) (ha : Squarefree a) (hb : Squarefree b) :
    Squarefree l := by
  have hl0 : l ≠ 0 := by
    rintro rfl
    rw [zero_mul] at hl
    rcases mul_eq_zero.1 hl.symm with h | h
    · exact ha.ne_zero h
    · exact hb.ne_zero h
  refine (squarefree_iff_irreducible_sq_not_dvd_of_ne_zero hl0).2 fun p hp hpl ↦ ?_
  have hpr := hp.prime
  have hab : p * p ∣ a * b := hl ▸ hpl.mul_right g
  by_cases hpa : p ∣ a
  · by_cases hpb : p ∣ b
    · obtain ⟨a1, rfl⟩ := hpa
      obtain ⟨b1, rfl⟩ := hpb
      have hpg : p ∣ g := hcd p ⟨a1, rfl⟩ ⟨b1, rfl⟩
      have h3 : p * p * p ∣ p * a1 * (p * b1) := hl ▸ mul_dvd_mul hpl hpg
      have h4 : p ∣ a1 * b1 := by
        have : p * p * p ∣ p * p * (a1 * b1) := by rwa [show p * a1 * (p * b1) =
          p * p * (a1 * b1) by ring] at h3
        exact (mul_dvd_mul_iff_left (mul_ne_zero hp.ne_zero hp.ne_zero)).1 this
      rcases hpr.dvd_or_dvd h4 with h | h
      · exact hp.not_isUnit (ha p (mul_dvd_mul_left p h))
      · exact hp.not_isUnit (hb p (mul_dvd_mul_left p h))
    · have : p ^ 2 ∣ a := hpr.pow_dvd_of_dvd_mul_right 2 hpb (by rwa [pow_two])
      exact hp.not_isUnit (ha p (by rwa [pow_two] at this))
  · have : p ^ 2 ∣ b := hpr.pow_dvd_of_dvd_mul_left 2 hpa (by rwa [pow_two])
    exact hp.not_isUnit (hb p (by rwa [pow_two] at this))

lemma denGood_of_mul_gcd {w a b l g : K[X]} (hl : l * g = a * b) (hga : g ∣ a) (hgb : g ∣ b)
    (hcd : ∀ h : K[X], h ∣ a → h ∣ b → h ∣ g) (ha : DenGood w a) (hb : DenGood w b) :
    DenGood w l := by
  have hsq := squarefree_of_mul_gcd hl hga hgb hcd ha.2.1 hb.2.1
  refine ⟨hsq.ne_zero, hsq, fun p hp hpl ↦ ?_⟩
  rcases hp.prime.dvd_or_dvd (hl ▸ hpl.mul_right g) with h | h
  · exact ha.2.2 p hp h
  · exact hb.2.2 p hp h

end Poly

section Code

variable {α K : Type*} [Field K] [Differential K] {O : COps α} (M : CField α K O)

local notation "tp" => GPoly.toPoly M

lemma lcmP_mul_gcd (a b : GPoly α) (ha : tp a ≠ 0) :
    tp (lcmP O a b) * tp (GPoly.gcd O a b) = tp a * tp b := by
  have hg := GPoly.egcd_dvd M a b
  rw [← GPoly.toPoly_gcd] at hg
  have hg0 : tp (GPoly.gcd O a b) ≠ 0 := fun h ↦ ha (zero_dvd_iff.1 (h ▸ hg.1))
  have hdiv : tp (GPoly.gcd O a b) ∣ tp (GPoly.mul O a b) := by
    rw [GPoly.toPoly_mul]; exact hg.1.mul_right _
  have e := GPoly.div_mul_of_dvd M (GPoly.mul O a b) _ hg0 hdiv
  rw [GPoly.toPoly_mul] at e
  exact e.symm

lemma denGood_lcmP {w : K[X]} (a b : GPoly α) (ha : DenGood w (tp a)) (hb : DenGood w (tp b)) :
    DenGood w (tp (lcmP O a b)) := by
  have hg := GPoly.egcd_dvd M a b
  rw [← GPoly.toPoly_gcd] at hg
  refine denGood_of_mul_gcd (lcmP_mul_gcd M a b ha.1) hg.1 hg.2 (fun h h1 h2 ↦ ?_) ha hb
  rw [GPoly.toPoly_gcd]; exact GPoly.dvd_egcd M a b h1 h2

lemma denGood_foldl_lcmP {w : K[X]} (cols : List (El α)) (d : GPoly α) (hd : DenGood w (tp d))
    (hc : ∀ c ∈ cols, DenGood w (tp c.1)) :
    DenGood w (tp (cols.foldl (fun d c ↦ lcmP O d c.1) d)) := by
  induction cols generalizing d with
  | nil => simpa using hd
  | cons c cs ih =>
    simp only [List.foldl_cons]
    exact ih _ (denGood_lcmP M d c.1 hd (hc c (by simp))) fun c' hc' ↦ hc c' (by simp [hc'])

/-- `normQ` returns a reduced fraction: a common divisor of the denominator and all the
numerators is a unit. -/
lemma normQ_reduced (q : GPoly α × Row α) (hq : tp q.1 ≠ 0) (h : K[X])
    (h1 : h ∣ tp (normQ O q).1) (h2 : ∀ i, h ∣ rsem M (normQ O q).2 i) : IsUnit h := by
  obtain ⟨hg1, hg2⟩ := foldl_gcd_dvd M q.2 q.1
  set g := q.2.foldl (fun g p ↦ GPoly.gcd O g p) q.1 with hgdef
  have hg0 : tp g ≠ 0 := fun h0 ↦ hq (by simpa [h0] using hg1)
  obtain ⟨g', hg'0, hn1, hn2⟩ := normQ_spec M q hq
  -- `g'` is `tp g`: both come from the same division
  have hgg : g' = tp g := by
    have e := (GPoly.div_mul_of_dvd M q.1 g hg0 hg1)
    have hn : tp (normQ O q).1 = tp (GPoly.div O q.1 g) := rfl
    have hn0 : tp (normQ O q).1 ≠ 0 := fun h0 ↦ hq (by rw [← hn1, h0, zero_mul])
    rw [hn] at hn1 hn0
    exact mul_left_cancel₀ hn0 (by rw [hn1]; exact e)
  subst hgg
  -- `h g` is a common divisor of `q.1` and the entries, so it divides `g`
  have hcom : ∀ p ∈ q.2, h * tp g ∣ tp p := by
    intro p hp
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
    have := mul_dvd_mul_right (h2 i) (tp g)
    rw [hn2 i] at this
    simpa [rsem, ent, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi] using this
  have hdg : h * tp g ∣ tp g := by
    have key : ∀ (l : Row α) (g0 : GPoly α), h * tp g ∣ tp g0 → (∀ p ∈ l, h * tp g ∣ tp p) →
        h * tp g ∣ tp (l.foldl (fun g p ↦ GPoly.gcd O g p) g0) := by
      intro l
      induction l with
      | nil => intro g0 h0 _; simpa using h0
      | cons p l ih =>
        intro g0 h0 hl
        simp only [List.foldl_cons]
        refine ih _ ?_ fun p' hp' ↦ hl p' (by simp [hp'])
        rw [GPoly.toPoly_gcd]
        exact GPoly.dvd_egcd M _ _ h0 (hl p (by simp))
    exact key q.2 q.1 (by rw [← hn1]; exact mul_dvd_mul_right h1 _) hcom
  have : h * tp g ∣ 1 * tp g := by rwa [one_mul]
  exact isUnit_of_dvd_one ((mul_dvd_mul_iff_right hg0).1 this)

/-- The coordinates that `toW` returns vanish past the rank. -/
lemma toW_row_zero (k : ℕ) (o : Ord α) (e : El α)
    (hq : tp (GPoly.mul O (detL O (k + 1) o.2) e.1) ≠ 0) (j : ℕ) (hj : k + 1 ≤ j) :
    rsem M (toW O (k + 1) o e).2 j = 0 := by
  set q0 : GPoly α × Row α := (GPoly.mul O (detL O (k + 1) o.2) e.1,
    rSmul O o.1 (lcomb O e.2 (adjL O (k + 1) o.2)))
  obtain ⟨g, hg0, -, hg2⟩ := normQ_spec M q0 hq
  have hlen : ∀ l, ((adjL O (k + 1) o.2).getD l []).length ≤ k + 1 := by
    intro l
    rcases lt_or_ge l (adjL O (k + 1) o.2).length with hl | hl
    · rw [List.getD_eq_getElem _ _ hl]
      simp [adjL, mkRow]
    · rw [List.getD_eq_default _ _ hl]; simp
  have hz : rsem M q0.2 j = 0 := by
    simp only [q0, rsem_rSmul, rsem_eq_sum_getD, Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
    refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun l _ ↦ ?_)
    have : rsem M ((adjL O (k + 1) o.2).getD l []) j = 0 := by
      simp only [rsem, ent]
      rw [List.getD_eq_default _ _ ((hlen l).trans hj)]; simp
    rw [this, mul_zero]
  have := hg2 j
  rw [hz] at this
  exact (mul_eq_zero.1 this).resolve_right hg0

end Code

/-! ### The bound at a place -/

section Places

variable {K : Type*} [Field K] [Differential K] [CharZero K] {L : Type*} [Field L]
  [Algebra K[X] L] [Differential L] [FaithfulSMul K[X] L]

attribute [local instance] algKL towerKL

local notation "BF" => integralClosure K[X] L
local notation "alg" => algebraMap K[X] L

variable [IsDedekindDomain (integralClosure K[X] L)] [Module.Finite K[X] (integralClosure K[X] L)]
  [IsFractionRing (integralClosure K[X] L) L]
  (n : ℕ) (b : ℕ → L)
  (hbI : ∀ y : ℕ → K[X],
    ∑ i ∈ Finset.range n, algebraMap K[X] L (y i) * b i ∈ integralClosure K[X] L)
  (hbC : ∀ x : L, IsIntegral K[X] x →
    ∃ y : ℕ → K[X], x = ∑ i ∈ Finset.range n, algebraMap K[X] L (y i) * b i)
  (hbL : ∀ y : ℕ → K[X], ∑ i ∈ Finset.range n, algebraMap K[X] L (y i) * b i = 0 →
    ∀ i < n, y i = 0)
include hbI hbC hbL

/-- **A reduced denominator is bounded by the poles at a place.** If `x d = Σ Aⱼ bⱼ` with no
common factor of `d` and the `Aⱼ`, and `pᵃ x` is integral at every place over `p`, then
`p^(a+1) ∤ d`. -/
theorem not_pow_dvd_den {x : L} {d : K[X]} {A : ℕ → K[X]}
    (hx : x * alg d = ∑ j ∈ Finset.range n, alg (A j) * b j)
    (hred : ∀ h : K[X], h ∣ d → (∀ j < n, h ∣ A j) → IsUnit h)
    {p : K[X]} (hp : Irreducible p) (a : ℕ)
    (hloc : ∀ v : HeightOneSpectrum BF, algebraMap K[X] BF p ∈ v.asIdeal →
      v.valuation L (alg p ^ a * x) ≤ 1) :
    ¬ p ^ (a + 1) ∣ d := by
  rintro ⟨s, hs⟩
  set y := alg s * (alg p ^ a * x) with hy
  have hyp : y * alg p = ∑ j ∈ Finset.range n, alg (A j) * b j := by
    rw [← hx, hs, hy, map_mul, map_pow]; ring
  -- `y` is integral: check every place
  have hyI : IsIntegral K[X] y := by
    obtain ⟨⟨z, hz⟩, hzy⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one L y fun v ↦ by
      by_cases hpv : algebraMap K[X] BF p ∈ v.asIdeal
      · rw [hy, Valuation.map_mul]
        exact mul_le_one' (v.valuation_le_one (K := L) (algebraMap K[X] BF s)) (hloc v hpv)
      · have h1 : v.valuation L (alg p) = 1 := (v.valuation_eq_one_iff_notMem (K := L)).2 hpv
        have h2 := v.valuation_le_one (K := L) ⟨_, hbI A⟩
        have : v.valuation L (y * alg p) = v.valuation L y := by
          rw [Valuation.map_mul, h1, mul_one]
        rw [← this, hyp]; exact h2
    exact hzy ▸ hz
  obtain ⟨c, hc⟩ := hbC y hyI
  have h0 : ∑ j ∈ Finset.range n, alg (A j - p * c j) * b j = 0 := by
    simp only [map_sub, map_mul, sub_mul, Finset.sum_sub_distrib]
    rw [← hyp, hc, Finset.sum_mul, sub_eq_zero]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have hpA : ∀ j < n, p ∣ A j := fun j hj ↦ ⟨c j, sub_eq_zero.1 (hbL _ h0 j hj)⟩
  exact hp.not_isUnit (hred p ⟨p ^ a * s, by rw [hs]; ring⟩ hpA)

variable (w : K[X])
  (hD : ∀ p : K[X], (algebraMap K[X] L p)′ = algebraMap K[X] L (implicitDeriv w p))
include hD

/-- **The reduced denominator of `b′` is squarefree with normal factors**, for `b` integral. -/
theorem denGood_of_deriv {x : L} (hxI : IsIntegral K[X] x) {d : K[X]} (hd : d ≠ 0) {A : ℕ → K[X]}
    (hx : x′ * alg d = ∑ j ∈ Finset.range n, alg (A j) * b j)
    (hred : ∀ h : K[X], h ∣ d → (∀ j < n, h ∣ A j) → IsUnit h) : DenGood w d := by
  have hvx : ∀ v : HeightOneSpectrum BF, v.valuation L x ≤ 1 := fun v ↦
    v.valuation_le_one (K := L) ⟨x, hxI⟩
  -- a special `p` does not divide `d`; a normal one divides it at most once
  have hspec : ∀ p : K[X], Irreducible p → p ∣ implicitDeriv w p → ¬ p ∣ d := by
    intro p hp hsp hpd
    refine not_pow_dvd_den n b hbI hbC hbL hx hred hp 0 (fun v hv ↦ ?_) (by simpa using hpd)
    rw [pow_zero, one_mul]
    exact place_special w hD p hp.ne_zero hsp v hv x (hvx v)
  have hnorm : ∀ p : K[X], Irreducible p → ¬ p ∣ implicitDeriv w p → ¬ p ^ 2 ∣ d := by
    intro p hp _
    refine not_pow_dvd_den n b hbI hbC hbL hx hred hp 1 fun v hv ↦ ?_
    rw [pow_one]
    exact (place_twist w hD p hp.ne_zero v hv x (hvx v)).le
  refine ⟨hd, (squarefree_iff_irreducible_sq_not_dvd_of_ne_zero hd).2 fun p hp hpd ↦ ?_,
    fun p hp hpd hsp ↦ hspec p hp hsp hpd⟩
  by_cases hsp : p ∣ implicitDeriv w p
  · exact hspec p hp hsp ((dvd_mul_right p p).trans hpd)
  · exact hnorm p hp hsp (by rwa [pow_two])

end Places

/-! ### The matrix of the code -/

section Mat

variable {α K : Type*} [Field K] [Differential K] [CharZero K] {O : COps α} (M : CField α K O)
  {L : Type*} [Field L] [Algebra K[X] L] [FaithfulSMul K[X] L] [Differential L] (θ : L)
  (k : ℕ) (w : GPoly α) (fs : Row α) (hfs : rsem M fs ∈ supp (k + 1))
  (hθ : θ ^ (k + 1) = -∑ j ∈ Finset.range (k + 1), algebraMap K[X] L (rsem M fs j) * θ ^ j)
  (hD : ∀ p : K[X], (algebraMap K[X] L p)′ =
    algebraMap K[X] L (Differential.implicitDeriv (toPoly M w) p))

attribute [local instance] algKL towerKL

local notation "tp" => GPoly.toPoly M

variable [IsDedekindDomain (integralClosure K[X] L)] [Module.Finite K[X] (integralClosure K[X] L)]
  [IsFractionRing (integralClosure K[X] L) L]
include hfs hθ hD

/-- **The denominator `E` of `derivMat` is squarefree with normal factors**, for an integral
basis `o`. -/
theorem derivMat_den_good (hinv : invOk O (k + 1) fs ([O.one], fYRow O (k + 1) fs) = true)
    {o : Ord α} (hl : o.2.length = k + 1) (hs : ∀ r ∈ o.2, rsem M r ∈ supp (k + 1))
    (hd : tp o.1 ≠ 0) (hli : LinearIndependent K[X] fun i : Fin (k + 1) ↦ wv M θ k o i)
    (hint : ∀ x, x ∈ ordOf M θ k o ↔ IsIntegral K[X] x) :
    DenGood (tp w) (tp (derivMat O (k + 1) fs w o).1) := by
  have hdet := det_ne_zero_of_li M hl hs hd hli
  obtain ⟨t1, t2⟩ := thetaD_spec_w M θ k w fs hfs hθ hD hinv
  set thp := thetaD O (k + 1) fs w
  have hel : ∀ i < k + 1, ElOk M k (o.1, o.2.getD i []) := fun i hi ↦
    ⟨hd, hs _ (by rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _)⟩
  have hbI : ∀ y : ℕ → K[X], ∑ i ∈ Finset.range (k + 1),
      algebraMap K[X] L (y i) * wv M θ k o i ∈ integralClosure K[X] L :=
    sum_mem_intClosure M hint
  have hbC : ∀ x : L, IsIntegral K[X] x → ∃ y : ℕ → K[X],
      x = ∑ i ∈ Finset.range (k + 1), algebraMap K[X] L (y i) * wv M θ k o i :=
    fun x hx ↦ exists_coords M hint hx
  have hbL : ∀ y : ℕ → K[X], ∑ i ∈ Finset.range (k + 1),
      algebraMap K[X] L (y i) * wv M θ k o i = 0 → ∀ i < k + 1, y i = 0 := by
    intro y hy i hi
    have h := Fintype.linearIndependent_iff.1 hli (fun j ↦ y j) (by
      rw [← Fin.sum_univ_eq_sum_range (fun j ↦ algebraMap K[X] L (y j) * wv M θ k o j)] at hy
      simpa [Algebra.smul_def] using hy)
    exact h ⟨i, hi⟩
  refine denGood_foldl_lcmP M _ _ (denGood_of_isUnit (by simp [M.sem_one])) fun c hc ↦ ?_
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hc
  have hi' := List.mem_range.1 hi
  obtain ⟨e1, e2⟩ := elDeriv_spec M θ k w hD fs hfs hθ thp _ t1 t2 (hel i hi')
  obtain ⟨h0, h⟩ := toW_spec' M (θ := θ) hl hs hd hdet _ e1
  rw [e2, ← wv_eq_esem] at h
  set e := elDeriv O (k + 1) fs w thp (o.1, o.2.getD i [])
  have hq0 : tp (GPoly.mul O (detL O (k + 1) o.2) e.1) ≠ 0 := by
    rw [GPoly.toPoly_mul, toPoly_detL]; exact mul_ne_zero hdet e1.1
  refine denGood_of_deriv (k + 1) (wv M θ k o) hbI hbC hbL (tp w) hD
    ((hint _).1 (Submodule.subset_span ⟨⟨i, hi'⟩, rfl⟩)) h0 h fun g hg1 hg2 ↦ ?_
  refine normQ_reduced M _ hq0 g hg1 fun j ↦ ?_
  by_cases hj : j < k + 1
  · exact hg2 j hj
  · rw [show rsem M (normQ O _).2 j = rsem M (toW O (k + 1) o e).2 j from rfl,
      toW_row_zero M k o e hq0 j (by omega)]
    exact dvd_zero _

end Mat

end VerifiedRisch.R2
