import VerifiedRisch.R2BoundDen

/-!
# The denominator bound for `rdeAuto`

`rdeAuto_QZ_integral`: for every solution `Z` of `Z′ + (fa/fq) Z = G` with `H G` integral over
`K[t]`, the `Q` that `rdeAuto` computes makes `Q Z` integral over `K[t]`. This instantiates
`QZ_mem_integralClosure` with the algorithm's own `gcd(H₀, H₀′)`, `F`, `Bi` and `μ`.
-/

open Polynomial Differential IsDedekindDomain

set_option linter.unusedSectionVars false

namespace VerifiedRisch.R2

open GPoly Ech

section Poly

variable {α K : Type*} [Field K] [Differential K] {O : COps α} (M : CField α K O)

local notation "tp" => GPoly.toPoly M

lemma denD_ne_zero (exp : Bool) (H : GPoly α) (h : tp H ≠ 0) : tp (denD O exp H) ≠ 0 := by
  have h0 : tp (if exp then (GPoly.splitX O H).2 else H) ≠ 0 := by
    cases exp
    · simpa using h
    · simpa using splitX_ne_zero M H h
  have hg := GPoly.egcd_dvd M (if exp then (GPoly.splitX O H).2 else H)
    (GPoly.derivX O (if exp then (GPoly.splitX O H).2 else H))
  rw [← GPoly.toPoly_gcd] at hg
  exact fun hz ↦ h0 (zero_dvd_iff.1 (hz ▸ hg.1))

lemma pow_dvd_denD (exp : Bool) (H : GPoly α) {p0 : K[X]} (hp : Irreducible p0)
    (hX : exp = true → ¬ p0 ∣ X) {k : ℕ} (h : p0 ^ (k + 1) ∣ tp H) :
    p0 ^ k ∣ tp (denD O exp H) := by
  unfold denD
  apply pow_dvd_gcd_derivX
  cases exp
  · simpa using h
  · simpa using dvd_splitX M hp (hX rfl) H h

lemma sem_headD_zero (p : GPoly α) : M.sem (p.headD O.zero) = (tp p).coeff 0 := by
  cases p <;> simp [M.sem_zero]

lemma sem_headD_one (p : GPoly α) (h : tp p ≠ 0) : M.sem (p.headD O.one) = (tp p).coeff 0 := by
  cases p
  · simp at h
  · simp

end Poly

variable {α K : Type*} [Field K] [Differential K] [CharZero K] {P : RischOps α}
  (R : RischField K P) {L : Type*} [Field L] [Algebra K[X] L] [Differential L]
  [FaithfulSMul K[X] L]

attribute [local instance] algKL towerKL

local notation "alg" => algebraMap K[X] L
local notation "tp" => GPoly.toPoly R.M

variable [IsDedekindDomain (integralClosure K[X] L)] [Module.Finite K[X] (integralClosure K[X] L)]
  [IsFractionRing (integralClosure K[X] L) L]

/-- **`rdeAuto`'s denominator bound.** -/
theorem rdeAuto_QZ_integral (n : ℕ) (fs : Row α)
    (prdeR : α → List (List α) → List (List α) × List (List α)) (exp : Bool) (η : α)
    (o : Ord α) (e : List ℤ) (fr : GPoly α × GPoly α) (gs : List (El α))
    (hηok : exp = true → R.ldrOk (R.M.sem η))
    (hD : ∀ p : K[X], (alg p)′ = alg (implicitDeriv (tp (ktW P.O exp η)) p))
    (hW : NoNewConst (tp (ktW P.O exp η))) (hH : tp (denH P.O n o gs) ≠ 0) {Z G : L}
    (hZG : Z′ + alg (tp (fracF P.O exp fr).1) / alg (tp (fracF P.O exp fr).2.1) * Z = G)
    (hHG : ∀ v : HeightOneSpectrum (integralClosure K[X] L),
      v.valuation L (alg (tp (denH P.O n o gs)) * G) ≤ 1) :
    alg (tp (rdeAuto n fs P prdeR exp η o e fr gs).1) * Z ∈
      (algebraMap (integralClosure K[X] L) L).range := by
  have hn := normFrac_spec R.M fr
  have hQ : tp (rdeAuto n fs P prdeR exp η o e fr gs).1 =
      tp (denD P.O exp (denH P.O n o gs)) * tp (fracF P.O exp fr).2.2 ^
        (rdeBounds n P exp η o e fr gs).2.2 *
        (if exp then X ^ (rdeBounds n P exp η o e fr gs).2.1 else 1) := by
    change tp (rdeT P.O n fs prdeR exp η o e fr gs _ _ _).1 = _
    rw [rdeT_fst]
    cases exp <;> simp [GPoly.toPoly_mul, toPoly_gpow, R.M.sem_one]
  rw [hQ]
  rw [tp_ktW] at hD hW
  have hfq : tp (fracF P.O exp fr).2.1 ≠ 0 := hn.2.1.ne_zero
  have hF0 : tp (fracF P.O exp fr).2.2 ≠ 0 := by
    cases exp
    · exact hn.2.1.ne_zero
    · exact (monic_splitX R.M _ hn.2.1).ne_zero
  set f0 := if (GPoly.splitX P.O (fracF P.O exp fr).2.1).1 = 0 then
    P.O.mul ((fracF P.O exp fr).1.headD P.O.zero)
      (P.O.inv ((fracF P.O exp fr).2.1.headD P.O.one)) else P.O.zero with hf0
  refine QZ_mem_integralClosure (R.M.sem η) exp hD hW _ _ hn.2.2 hfq hH
    (denD_ne_zero R.M exp _ hH) hF0 (fun p0 hp hX k hk ↦ pow_dvd_denD R.M exp _ hp hX hk)
    (fun p0 hp hX hpq a b ha hdv ↦ ?_)
    ((P.logDerivRel (P.O.neg f0) [η]).map fun r ↦ (r.1, r.2.1, R.M.sem r.2.2))
    (fun he hXq ↦ ?_) (fun he k hk ↦ ?_) (fun he x hx hs ↦ ?_) hZG hHG
  · rw [← tp_ktW] at hdv
    rw [rdeBounds_Bi]
    exact neg_le_mul_Bi R exp (ktW P.O exp η) fr hp hX hpq a b ha hdv
  · subst he
    have h0 : (GPoly.splitX P.O (fracF P.O true fr).2.1).1 = 0 := splitX_fst_eq_zero R.M _ hXq
    have hs := R.logDerivRel_spec (P.O.neg f0) [η] (by simpa using hηok rfl)
    simp only [hf0, h0, ↓reduceIte, List.map_cons, List.map_nil, R.M.sem_neg, R.M.sem_mul,
      R.M.sem_inv, sem_headD_zero, sem_headD_one R.M _ hfq] at hs ⊢
    rwa [div_eq_mul_inv]
  · subst he
    rw [rdeBounds_μ]
    exact le_max_of_le_left (le_splitX R.M _ hH hk)
  · subst he
    have hE : expS P f0 η = some (x.2.1.headD 0 / (x.1 : ℚ)) := by
      obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.1 hx
      simp [expS, hr]
    rw [rdeBounds_μ, ← hf0, hE, Option.getD_some]
    simp only [hs, ↓reduceIte]
    set s := x.2.1.headD 0 / (x.1 : ℚ)
    have h1 : ((⌈-s⌉ + 1).toNat : ℚ) ≤ (max (GPoly.splitX P.O (denH P.O n o gs)).1
        (⌈-s⌉ + 1).toNat : ℕ) := by exact_mod_cast le_max_right _ _
    have h2 : ((⌈-s⌉ + 1 : ℤ) : ℚ) ≤ ((⌈-s⌉ + 1).toNat : ℚ) := by
      exact_mod_cast Int.self_le_toNat _
    have h3 := Int.le_ceil (-s)
    push_cast at h2
    linarith

end VerifiedRisch.R2
