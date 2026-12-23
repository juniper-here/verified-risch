import VerifiedRisch.R2HermCode
import Mathlib.FieldTheory.Separable
import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity

/-!
# The gcd chain of Hermite reduction (milestone 2, step 5)

`hermStep` takes `V` to be the last non-constant term of the chain `D, gcd(D, D′), …`
(`gcdChain`, `D′ = dD/dt`). In characteristic `0`, for `p` irreducible and `k ≥ 1`,
`pᵏ ∣ gcd(f, f′) ⇔ pᵏ⁺¹ ∣ f` (`pow_dvd_gcd_deriv_iff`), so `pᵏ` divides the `i`-th term exactly
when `pᵏ⁺ⁱ ∣ D` (`pow_dvd_iter_iff`). Hence, with `m + 1` the length of the chain:

* every irreducible factor of `D` has multiplicity at most `m + 1` (`multLe_chain`), and some has
  multiplicity `m + 1`;
* `V` is squarefree, `p ∣ V ⇔ p^(m+1) ∣ D`, `V^(m+1) ∣ D` and `D / V^(m+1)` is coprime to `V`
  (`chainV_spec`);
* if the chain has length at most `1`, `D` is squarefree (`squarefree_of_chain_le_one`).

`multLe_step`: after a step, `Mf U₀ V^m` has multiplicities at most `m`, which is what makes the
fuel of `hermite` enough.
-/

open Polynomial

set_option linter.unusedSectionVars false

namespace VerifiedRisch.R2

section Math

variable {K : Type*} [Field K] [CharZero K]

/-- Every irreducible factor of `f` has multiplicity at most `n`. -/
def MultLe (f : K[X]) (n : ℕ) : Prop := ∀ p : K[X], Irreducible p → ¬ p ^ (n + 1) ∣ f

/-- In characteristic `0`, if `pⁿ` divides `f` exactly (`n ≥ 1`), then `pⁿ ∤ f′`. -/
lemma not_pow_dvd_derivative {f p : K[X]} (hp : Irreducible p) {n : ℕ} (hn : n ≠ 0)
    (h1 : p ^ n ∣ f) (h2 : ¬ p ^ (n + 1) ∣ f) : ¬ p ^ n ∣ derivative f := by
  obtain ⟨q, rfl⟩ := h1
  have hq : ¬ p ∣ q := fun ⟨r, hr⟩ ↦ h2 ⟨r, by rw [hr]; ring⟩
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hn
  intro hd
  rw [derivative_mul, derivative_pow] at hd
  simp only [Nat.add_sub_cancel] at hd
  have h3 : p ^ (n + 1) ∣ p ^ n * (C ((n + 1 : ℕ) : K) * derivative p * q) := by
    have : p ^ (n + 1) ∣ p ^ (n + 1) * derivative q := dvd_mul_right _ _
    have h := (dvd_add_left this).1 hd
    have he : C ((n + 1 : ℕ) : K) * p ^ n * derivative p * q =
        p ^ n * (C ((n + 1 : ℕ) : K) * derivative p * q) := by ring
    rwa [Nat.cast_succ, ← Nat.cast_succ, he] at h
  rw [pow_succ, mul_dvd_mul_iff_left (pow_ne_zero _ hp.ne_zero)] at h3
  have hpr := hp.prime
  rcases hpr.dvd_or_dvd h3 with h4 | h4
  · rcases hpr.dvd_or_dvd h4 with h5 | h5
    · have hu : IsUnit (C ((n + 1 : ℕ) : K)) :=
        isUnit_C.2 (isUnit_iff_ne_zero.2 (by exact_mod_cast Nat.succ_ne_zero n))
      exact hp.not_isUnit (isUnit_of_dvd_unit h5 hu)
    · have hs : IsCoprime p (derivative p) := hp.separable
      exact hp.not_isUnit (hs.isUnit_of_dvd' dvd_rfl h5)
  · exact hq h4

/-- **`pᵏ ∣ f` and `pᵏ ∣ f′` exactly when `pᵏ⁺¹ ∣ f`** (`p` irreducible, `k ≥ 1`, char. `0`). -/
lemma pow_dvd_and_deriv_iff {f p : K[X]} (hp : Irreducible p) {k : ℕ} (hk : k ≠ 0) :
    (p ^ k ∣ f ∧ p ^ k ∣ derivative f) ↔ p ^ (k + 1) ∣ f := by
  constructor
  · rintro ⟨h1, h2⟩
    by_contra h
    exact not_pow_dvd_derivative hp hk h1 h h2
  · intro h
    exact ⟨(pow_dvd_pow p (Nat.le_succ k)).trans h,
      by simpa using pow_sub_one_dvd_derivative_of_pow_dvd h⟩

lemma multLe_natDegree {f : K[X]} (hf : f ≠ 0) : MultLe f f.natDegree := by
  intro p hp hd
  have h1 := natDegree_le_of_dvd hd hf
  rw [natDegree_pow] at h1
  have : 1 ≤ p.natDegree := Polynomial.natDegree_pos_iff_degree_pos.2
    (Polynomial.degree_pos_of_irreducible hp)
  nlinarith

lemma squarefree_of_multLe_one {f : K[X]} (hf : f ≠ 0) (h : MultLe f 1) : Squarefree f :=
  (squarefree_iff_irreducible_sq_not_dvd_of_ne_zero hf).2 fun p hp hd ↦ h p hp (by
    rwa [← pow_two] at hd)

lemma multLe_mono {f : K[X]} {a b : ℕ} (hab : a ≤ b) (h : MultLe f a) : MultLe f b :=
  fun p hp hd ↦ h p hp ((pow_dvd_pow p (by omega)).trans hd)

/-- **After a Hermite step**, `Mf U₀ V^m` has multiplicities at most `m`, when `V` holds every
irreducible factor of multiplicity `m + 1` in `U₀ V^(m+1)` and `Mf` is squarefree and coprime to
`U₀ V`. -/
lemma multLe_step {U0 V Mf : K[X]} {m : ℕ} (hm : 1 ≤ m) (hV : Squarefree V)
    (hUV : IsCoprime U0 V) (hV1 : ∀ p : K[X], Irreducible p → p ^ (m + 1) ∣ U0 * V ^ (m + 1) →
      p ∣ V)
    (hMf : Squarefree Mf) (hMfc : IsCoprime Mf (U0 * V)) : MultLe (Mf * U0 * V ^ m) m := by
  intro p hp hd
  have hpr := hp.prime
  by_cases hpV : p ∣ V
  · have hpMf : ¬ p ∣ Mf := fun h ↦ hp.not_isUnit (hMfc.isUnit_of_dvd' h (hpV.mul_left _))
    have hpU : ¬ p ∣ U0 := fun h ↦ hp.not_isUnit (hUV.isUnit_of_dvd' h hpV)
    have h0 : ¬ p ∣ Mf * U0 := fun h ↦ (hpr.dvd_or_dvd h).elim hpMf hpU
    have h1 : p ^ (m + 1) ∣ V ^ m := hpr.pow_dvd_of_dvd_mul_left _ h0 hd
    obtain ⟨V1, rfl⟩ := hpV
    have hV1' : ¬ p ∣ V1 := fun ⟨r, hr⟩ ↦ hp.not_isUnit (hV p ⟨r, by rw [hr]; ring⟩)
    rw [mul_pow, pow_succ, mul_dvd_mul_iff_left (pow_ne_zero _ hp.ne_zero)] at h1
    exact hV1' (hpr.dvd_of_dvd_pow h1)
  · have h1 : p ^ (m + 1) ∣ Mf * U0 :=
      hpr.pow_dvd_of_dvd_mul_right _ (fun h ↦ hpV (hpr.dvd_of_dvd_pow h)) hd
    by_cases hpMf : p ∣ Mf
    · have hpU : ¬ p ∣ U0 := fun h ↦ hp.not_isUnit (hMfc.isUnit_of_dvd' hpMf (h.mul_right _))
      have h2 : p ^ (m + 1) ∣ Mf := hpr.pow_dvd_of_dvd_mul_right _ hpU h1
      have h3 : p ^ 2 ∣ Mf := (pow_dvd_pow p (by omega : 2 ≤ m + 1)).trans h2
      rw [pow_two] at h3
      exact hp.not_isUnit (hMf p h3)
    · have h2 : p ^ (m + 1) ∣ U0 := hpr.pow_dvd_of_dvd_mul_left _ hpMf h1
      exact hpV (hV1 p hp (h2.mul_right _))

end Math

section Code

variable {α K : Type*} [Field K] [Differential K] [CharZero K] {O : COps α} (M : CField α K O)

open GPoly

variable (O) in
/-- One step of the chain: `G ↦ gcd(G, G′)`. -/
def chainStep (G : GPoly α) : GPoly α := GPoly.gcd O G (GPoly.derivX O G)

lemma dvd_chainStep_iff (G : GPoly α) (h : K[X]) :
    h ∣ toPoly M (chainStep O G) ↔ h ∣ toPoly M G ∧ h ∣ derivative (toPoly M G) := by
  rw [chainStep, toPoly_gcd, ← toPoly_derivX M G]
  exact ⟨fun hh ↦ ⟨hh.trans (egcd_dvd M _ _).1, hh.trans (egcd_dvd M _ _).2⟩,
    fun ⟨h1, h2⟩ ↦ dvd_egcd M _ _ h1 h2⟩

lemma chainStep_ne_zero {G : GPoly α} (hG : toPoly M G ≠ 0) : toPoly M (chainStep O G) ≠ 0 :=
  fun h ↦ hG (zero_dvd_iff.1 ((dvd_chainStep_iff M G 0).1 (by rw [h])).1)

lemma iter_ne_zero {D : GPoly α} (hD : toPoly M D ≠ 0) (i : ℕ) :
    toPoly M ((chainStep O)^[i] D) ≠ 0 := by
  induction i with
  | zero => simpa using hD
  | succ i ih => rw [Function.iterate_succ_apply']; exact chainStep_ne_zero M ih

/-- **`pᵏ` divides the `i`-th term of the chain exactly when `pᵏ⁺ⁱ ∣ D`.** -/
lemma pow_dvd_iter_iff (D : GPoly α) {p : K[X]} (hp : Irreducible p) (i : ℕ) {k : ℕ}
    (hk : k ≠ 0) : p ^ k ∣ toPoly M ((chainStep O)^[i] D) ↔ p ^ (k + i) ∣ toPoly M D := by
  induction i generalizing k with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply', dvd_chainStep_iff, pow_dvd_and_deriv_iff hp hk,
      ih (Nat.succ_ne_zero k), show k + 1 + i = k + (i + 1) by omega]

lemma dvd_iter_iff (D : GPoly α) {p : K[X]} (hp : Irreducible p) (i : ℕ) :
    p ∣ toPoly M ((chainStep O)^[i] D) ↔ p ^ (i + 1) ∣ toPoly M D := by
  have := pow_dvd_iter_iff M D hp i one_ne_zero
  rw [pow_one] at this
  rw [this, add_comm]

/-- A polynomial code is constant (`trim` has length at most one) exactly when its polynomial
has degree `0`. -/
lemma trim_length_le_one_iff (G : GPoly α) :
    (GPoly.trim O G).length ≤ 1 ↔ (toPoly M G).natDegree = 0 := by
  by_cases h : GPoly.trim O G = []
  · have h0 := (trim_eq_nil_iff M G).1 h
    simp [h, h0]
  · rw [length_trim M h]; omega

/-- A non-zero polynomial of degree `0` has no irreducible factor, and conversely. -/
lemma natDegree_eq_zero_iff_no_irr {f : K[X]} (hf : f ≠ 0) :
    f.natDegree = 0 ↔ ∀ p : K[X], Irreducible p → ¬ p ∣ f := by
  constructor
  · intro h p hp hd
    have hu : IsUnit f := by
      rw [eq_C_of_natDegree_eq_zero h]
      exact isUnit_C.2 (isUnit_iff_ne_zero.2 fun h0 ↦ hf (by
        rw [eq_C_of_natDegree_eq_zero h, h0, C_0]))
    exact hp.not_isUnit (isUnit_of_dvd_unit hd hu)
  · intro h
    by_contra hne
    have hnu : ¬ IsUnit f := fun hu ↦ hne (natDegree_eq_zero_of_isUnit hu)
    obtain ⟨p, hp, hd⟩ := WfDvdMonoid.exists_irreducible_factor hnu hf
    exact h p hp hd

lemma gcdChain_eq (F : ℕ) (G : GPoly α) :
    gcdChain O (F + 1) G = if (GPoly.trim O G).length ≤ 1 then [] else
      G :: gcdChain O F (chainStep O G) := rfl

/-- The terms of the chain are the iterates. -/
lemma gcdChain_getD (F : ℕ) (G : GPoly α) (i : ℕ) (hi : i < (gcdChain O F G).length)
    (d : GPoly α) : (gcdChain O F G).getD i d = (chainStep O)^[i] G := by
  induction F generalizing G i with
  | zero => simp [gcdChain] at hi
  | succ F ih =>
    rw [gcdChain_eq] at hi ⊢
    split_ifs with h
    · simp [h] at hi
    · simp only [h, ite_false] at hi
      cases i with
      | zero => simp
      | succ i =>
        simp only [List.getD_cons_succ, Function.iterate_succ_apply]
        exact ih _ i (by simpa using hi)

/-- Every term of the chain is non-constant, and it stops at a constant term or when the fuel
ends. -/
lemma gcdChain_length_spec (F : ℕ) (G : GPoly α) :
    (∀ i < (gcdChain O F G).length, ¬ (GPoly.trim O ((chainStep O)^[i] G)).length ≤ 1) ∧
      ((gcdChain O F G).length = F ∨
        (GPoly.trim O ((chainStep O)^[(gcdChain O F G).length] G)).length ≤ 1) := by
  induction F generalizing G with
  | zero => simp [gcdChain]
  | succ F ih =>
    rw [gcdChain_eq]
    split_ifs with h
    · simp [h]
    · obtain ⟨h1, h2⟩ := ih (chainStep O G)
      refine ⟨fun i hi ↦ ?_, ?_⟩
      · cases i with
        | zero => simpa using h
        | succ i =>
          rw [Function.iterate_succ_apply]
          exact h1 i (by simpa using hi)
      · rcases h2 with h2 | h2
        · left; simp [h2]
        · right; simpa [Function.iterate_succ_apply] using h2

variable {D : GPoly α} (hD : toPoly M D ≠ 0)
include hD

/-- For `i` below the length, some irreducible factor of `D` has multiplicity `> i`. -/
lemma exists_pow_dvd_of_lt_chain {F i : ℕ} (hi : i < (gcdChain O F D).length) :
    ∃ p : K[X], Irreducible p ∧ p ^ (i + 1) ∣ toPoly M D := by
  have h := (gcdChain_length_spec (O := O) F D).1 i hi
  rw [trim_length_le_one_iff M, natDegree_eq_zero_iff_no_irr (iter_ne_zero M hD i)] at h
  push Not at h
  obtain ⟨p, hp, hd⟩ := h
  exact ⟨p, hp, (dvd_iter_iff M D hp i).1 hd⟩

/-- **The multiplicities of `D` are at most the length of its chain.** -/
lemma multLe_chain : MultLe (toPoly M D) (gcdChain O D.length D).length := by
  set l := (gcdChain O D.length D).length with hl
  rcases (gcdChain_length_spec (O := O) D.length D).2 with h | h <;> rw [← hl] at h
  · -- the fuel ran out: impossible, the degree is too small
    intro p hp hd
    have hDl : (toPoly M D).natDegree < D.length := by
      have := degree_toPoly_lt M D
      rw [degree_eq_natDegree hD] at this
      exact_mod_cast this
    have hl0 : l ≠ 0 := by
      intro h0
      rw [h0] at h
      have : D = [] := List.length_eq_zero_iff.1 (by omega)
      exact hD (by simp [this])
    obtain ⟨q, hq, hqd⟩ := exists_pow_dvd_of_lt_chain M hD (F := D.length) (i := l - 1)
      (by omega)
    have h1 := natDegree_le_of_dvd hqd hD
    rw [natDegree_pow, Nat.sub_add_cancel (Nat.pos_of_ne_zero hl0)] at h1
    have : 1 ≤ q.natDegree := Polynomial.natDegree_pos_iff_degree_pos.2
      (Polynomial.degree_pos_of_irreducible hq)
    nlinarith
  · intro p hp hd
    rw [trim_length_le_one_iff M, natDegree_eq_zero_iff_no_irr (iter_ne_zero M hD l)] at h
    exact h p hp ((dvd_iter_iff M D hp l).2 hd)

/-- **A chain of length at most one means `D` is squarefree.** -/
lemma squarefree_of_chain_le_one (h : (gcdChain O D.length D).length ≤ 1) :
    Squarefree (toPoly M D) :=
  squarefree_of_multLe_one hD (multLe_mono h (multLe_chain M hD))

/-- **The last term of the chain** (`m + 1` the length, `m ≥ 1`): `V` is squarefree, its
irreducible factors are those of multiplicity `m + 1` in `D`, `V^(m+1) ∣ D`, and the cofactor is
coprime to `V`. -/
theorem chainV_spec {m : ℕ} (hm : (gcdChain O D.length D).length = m + 1) :
    let V := toPoly M ((gcdChain O D.length D).getD m [O.one])
    V ≠ 0 ∧ 0 < V.natDegree ∧ Squarefree V ∧
      (∀ p : K[X], Irreducible p → (p ∣ V ↔ p ^ (m + 1) ∣ toPoly M D)) ∧
      V ^ (m + 1) ∣ toPoly M D ∧
      ∀ U0 : K[X], toPoly M D = U0 * V ^ (m + 1) → IsCoprime U0 V := by
  intro V
  have hVi : V = toPoly M ((chainStep O)^[m] D) := by
    simp only [V]; rw [gcdChain_getD (O := O) _ _ _ (by omega)]
  have hV0 : V ≠ 0 := hVi ▸ iter_ne_zero M hD m
  have hmul := multLe_chain M hD
  rw [hm] at hmul
  have hdv : ∀ p : K[X], Irreducible p → (p ∣ V ↔ p ^ (m + 1) ∣ toPoly M D) := fun p hp ↦ by
    rw [hVi]; exact dvd_iter_iff M D hp m
  have hsq : Squarefree V := by
    refine (squarefree_iff_irreducible_sq_not_dvd_of_ne_zero hV0).2 fun p hp hd ↦ ?_
    rw [← pow_two, hVi, pow_dvd_iter_iff M D hp m two_ne_zero] at hd
    exact hmul p hp (by rwa [show m + 1 + 1 = 2 + m by ring])
  have hdeg : 0 < V.natDegree := by
    have h := (gcdChain_length_spec (O := O) D.length D).1 m (by omega)
    rw [trim_length_le_one_iff M] at h
    rw [hVi]; omega
  refine ⟨hV0, hdeg, hsq, hdv, ?_, ?_⟩
  · rw [UniqueFactorizationMonoid.dvd_iff_emultiplicity_le (pow_ne_zero _ hV0)]
    intro p hp
    rw [emultiplicity_pow hp]
    by_cases hpV : p ∣ V
    · have h1 : emultiplicity p V = 1 := by
        rw [← Nat.cast_one, emultiplicity_eq_coe]
        refine ⟨by simpa using hpV, fun h ↦ ?_⟩
        rw [show (1 : ℕ) + 1 = 2 from rfl, pow_two] at h
        exact hp.not_isUnit (hsq p h)
      rw [h1, mul_one]
      exact le_emultiplicity_of_pow_dvd ((hdv p hp.irreducible).1 hpV)
    · rw [emultiplicity_eq_zero.2 hpV, mul_zero]; exact zero_le
  · intro U0 hU0
    refine isCoprime_of_irreducible_dvd (fun h ↦ hV0 h.2) fun p hp hpU hpV ↦ ?_
    refine hmul p hp ?_
    rw [hU0, pow_succ]
    rw [mul_comm (p ^ (m + 1)) p]
    exact mul_dvd_mul hpU (pow_dvd_pow_of_dvd hpV _)

end Code

end VerifiedRisch.R2
