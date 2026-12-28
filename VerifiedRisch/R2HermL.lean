import VerifiedRisch.R2HermSpec
import VerifiedRisch.R2BoundDen
import VerifiedRisch.DenSpecial

/-!
# Hermite reduction on `L = K(t)(θ)` with the special part split off (milestone 2, step 8(a))

`hermite` needs a denominator whose irreducible factors are normal (`p ∤ p′`). Over `K(t)` with no
new constants, the special irreducibles are the associates of `t` at an exponential level and
there are none at a primitive level (`exp_special_X`, `prim_not_special`). So `hermiteL` writes
`f = Σ Aⱼ wⱼ / D` as

* at an exponential level, `D = tˢ D₀` with `t ∤ D₀` (`splitX`), and `u tˢ + v D₀ = 1`
  (`solveBezout`): `f = Σ (u Aⱼ) wⱼ / D₀ + Σ (v Aⱼ) wⱼ / tˢ`, a normal part and a special part;
* at a primitive level, all of `f` is the normal part;

and runs `hermite` on the normal part.

`hermiteL_spec`: `f = Σᵢ gᵢ′ + h + s` exactly, with `h = Σ A′ⱼ wⱼ / D′`, `D′` squarefree with
normal factors (prime to `t` at an exponential level), and `s` the special part (`0` at a
primitive level). No hypothesis on `D`.
-/

open Polynomial Differential

set_option linter.unusedSectionVars false

namespace VerifiedRisch.R2

open GPoly Ech Tower.Sys

variable {α : Type*} (O : COps α)

/-- **Hermite reduction on `L` with the special part split off**: the rational parts, the
remainder `(A′, D′)` (`D′` squarefree with normal factors) and the special part `(Aₛ, tˢ)`. -/
def hermiteL (n : ℕ) (fs : Row α) (exp : Bool) (η : α) (o : Ord α) (A : Row α) (D : GPoly α) :
    List (GPoly α × Row α) × (Row α × GPoly α) × (Row α × GPoly α) :=
  let w := ktW O exp η
  if exp then
    let sp := GPoly.splitX O D
    let ts := GPoly.monomial O sp.1 O.one
    let uv := GPoly.solveBezout O ts sp.2 [O.one]
    let h := hermite O n fs w o (rSmul O uv.1 A) sp.2
    (h.1, h.2, (rSmul O uv.2 A, ts))
  else
    let h := hermite O n fs w o A D
    (h.1, h.2, ([], [O.one]))

section Spec

variable {O} {K : Type*} [Field K] [Differential K] [CharZero K] (M : CField α K O)
  {L : Type*} [Field L] [Algebra K[X] L] [FaithfulSMul K[X] L] [Differential L] (θ : L)
  (k : ℕ)

local notation "tp" => GPoly.toPoly M
local notation "alg" => algebraMap K[X] L

/-- No new constants: at an exponential level, an irreducible special polynomial is divisible
by `t`; at a primitive level there is none. -/
lemma normal_of_not_X (exp : Bool) (η : α) (hW : NoNewConst (tp (ktW O exp η))) (p : K[X])
    (hp : Irreducible p) (hX : exp = true → ¬ X ∣ p) :
    ¬ p ∣ implicitDeriv (tp (ktW O exp η)) p := by
  rw [tp_ktW]
  rw [tp_ktW] at hW
  cases exp
  · have h := prim_not_special (M.sem η) (by
      have : (C (M.sem η) + C 0 * X : K[X]) = C (M.sem η) := by simp
      rw [this]; exact hW) p hp
    simpa [DzL] using h
  · intro hdv
    refine hX rfl (exp_special_X (M.sem η) (by
      have : (C 0 + C (M.sem η) * X : K[X]) = C (M.sem η) * X := by simp
      rw [this]; exact hW) p hp ?_)
    simpa [DzL] using hdv

/-- The value of `Σ Aⱼ wⱼ / D` splits along `u tˢ + v D₀ = 1`. -/
lemma hsem_split (o : Ord α) (A : Row α) (a b u v : GPoly α) (ha : tp a ≠ 0) (hb : tp b ≠ 0)
    (huv : tp u * tp a + tp v * tp b = 1) :
    hsem M θ k o (A, GPoly.mul O a b) =
      hsem M θ k o (rSmul O u A, b) + hsem M θ k o (rSmul O v A, a) := by
  have inj := FaithfulSMul.algebraMap_injective K[X] L
  have ha' : alg (tp a) ≠ 0 := (map_ne_zero_iff _ inj).2 ha
  have hb' : alg (tp b) ≠ 0 := (map_ne_zero_iff _ inj).2 hb
  have huv' : alg (tp u) * alg (tp a) + alg (tp v) * alg (tp b) = 1 := by
    rw [← map_mul, ← map_mul, ← map_add, huv, map_one]
  simp only [hsem, rsem_rSmul, Pi.smul_apply, smul_eq_mul, map_mul, toPoly_mul]
  set S := ∑ j ∈ Finset.range (k + 1), alg (rsem M A j) * wv M θ k o j
  have h1 : ∑ j ∈ Finset.range (k + 1), alg (tp u) * alg (rsem M A j) * wv M θ k o j =
      alg (tp u) * S := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have h2 : ∑ j ∈ Finset.range (k + 1), alg (tp v) * alg (rsem M A j) * wv M θ k o j =
      alg (tp v) * S := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [h1, h2]
  field_simp
  linear_combination (-S) * huv'

variable (fs : Row α) (hfs : rsem M fs ∈ supp (k + 1))
  (hθ : θ ^ (k + 1) = -∑ j ∈ Finset.range (k + 1), algebraMap K[X] L (rsem M fs j) * θ ^ j)

variable [IsDedekindDomain (integralClosure K[X] L)] [Module.Finite K[X] (integralClosure K[X] L)]
  [IsFractionRing (integralClosure K[X] L) L]

include hfs hθ in
/-- **Hermite reduction on `L` is complete**, with no hypothesis on `D`: `f = Σ gᵢ′ + h + s`,
`h`'s denominator squarefree with normal factors (prime to `t` at an exponential level), `s` the
special part over `tˢ` (`0` at a primitive level). -/
theorem hermiteL_spec (exp : Bool) (η : α)
    (hD : ∀ p : K[X], (alg p)′ = alg (implicitDeriv (tp (ktW O exp η)) p))
    (hW : NoNewConst (tp (ktW O exp η)))
    (hinv : invOk O (k + 1) fs ([O.one], fYRow O (k + 1) fs) = true)
    {o : Ord α} (hl : o.2.length = k + 1) (hs : ∀ r ∈ o.2, rsem M r ∈ supp (k + 1))
    (hd : tp o.1 ≠ 0) (hli : LinearIndependent K[X] fun i : Fin (k + 1) ↦ wv M θ k o i)
    (hint : ∀ x, x ∈ ordOf M θ k o ↔ IsIntegral K[X] x) (A : Row α) (D : GPoly α)
    (hD0 : tp D ≠ 0) :
    let r := hermiteL O (k + 1) fs exp η o A D
    hsem M θ k o (A, D) = (r.1.map (gsem M θ k o)).sum + hsem M θ k o r.2.1 +
        hsem M θ k o r.2.2 ∧
      tp r.2.1.2 ≠ 0 ∧ Squarefree (tp r.2.1.2) ∧
      (∀ p : K[X], Irreducible p → p ∣ tp r.2.1.2 →
        ¬ p ∣ implicitDeriv (tp (ktW O exp η)) p) ∧
      tp r.2.2.2 ≠ 0 ∧
      (exp = true → ¬ X ∣ tp r.2.1.2 ∧ tp r.2.2.2 = X ^ (GPoly.splitX O D).1) ∧
      (exp = false → hsem M θ k o r.2.2 = 0) := by
  intro r
  cases exp with
  | false =>
    have hDn : ∀ p : K[X], Irreducible p → p ∣ tp D → ¬ p ∣ implicitDeriv (tp (ktW O false η)) p :=
      fun p hp _ ↦ normal_of_not_X M false η hW p hp (by simp)
    obtain ⟨h1, h2, h3, h4⟩ := hermite_spec M θ k (ktW O false η) fs hfs hθ hD hinv hl hs hd hli
      hint A D hD0 hDn
    have hz : hsem M θ k o (([] : Row α), [O.one]) = 0 := by simp [hsem, rsem, Ech.ent]
    refine ⟨?_, h2, h3, h4, by simp [r, hermiteL, M.sem_one], by simp, fun _ ↦ hz⟩
    show _ = _ + hsem M θ k o (([] : Row α), [O.one])
    rw [hz, add_zero]; exact h1
  | true =>
    set sp := GPoly.splitX O D with hsp
    set ts := GPoly.monomial O sp.1 O.one with hts
    set uv := GPoly.solveBezout O ts sp.2 [O.one] with huv
    have hts' : tp ts = X ^ sp.1 := by simp [hts, M.sem_one]
    have hD0' : tp sp.2 ≠ 0 := splitX_ne_zero M D hD0
    have hX0 : ¬ X ∣ tp sp.2 := not_X_dvd_splitX M D hD0'
    have hcop : IsCoprime (tp ts) (tp sp.2) := by
      rw [hts']; exact IsCoprime.pow_left ((irreducible_X.coprime_iff_not_dvd).2 hX0)
    have hbez := GPoly.solveBezout_spec M ts sp.2 [O.one] hD0' hcop
    have hbez' : tp uv.1 * tp ts + tp uv.2 * tp sp.2 = 1 := by
      rw [hbez]; simp [M.sem_one]
    have hDn : ∀ p : K[X], Irreducible p → p ∣ tp sp.2 →
        ¬ p ∣ implicitDeriv (tp (ktW O true η)) p :=
      fun p hp hpd ↦ normal_of_not_X M true η hW p hp fun _ hXp ↦ hX0 (hXp.trans hpd)
    obtain ⟨h1, h2, h3, h4⟩ := hermite_spec M θ k (ktW O true η) fs hfs hθ hD hinv hl hs hd hli
      hint (rSmul O uv.1 A) sp.2 hD0' hDn
    have hsplit : hsem M θ k o (A, D) = hsem M θ k o (A, GPoly.mul O ts sp.2) := by
      have e : tp (GPoly.mul O ts sp.2) = tp D := by rw [toPoly_mul, hts', toPoly_splitX M D]
      simp only [hsem, e]
    refine ⟨?_, h2, h3, h4, ?_, fun _ ↦ ⟨?_, hts'⟩, by simp⟩
    · have hts0 : tp ts ≠ 0 := by rw [hts']; exact pow_ne_zero _ X_ne_zero
      rw [hsplit, hsem_split M θ k o A ts sp.2 uv.1 uv.2 hts0 hD0' hbez', h1]
      rfl
    · show tp ts ≠ 0
      rw [hts']; exact pow_ne_zero _ X_ne_zero
    · intro hX
      refine h4 X irreducible_X hX ?_
      rw [tp_ktW, ite_eq_left_iff.2 (by simp), implicitDeriv_X]
      exact dvd_mul_left _ _

end Spec

end VerifiedRisch.R2
