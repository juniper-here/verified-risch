import VerifiedRisch.ExpPart
import RischTragerBronstein.Computable.GHermiteComplete
import RischTragerBronstein.Liouville.HermitePrimitive
import RischTragerBronstein.Liouville.HermiteExponential

/-!
# The computable step never gives up

At a primitive or exponential level with no new constants, the internal checks of `normalCore`
(the Hermite certificate and the Bezout identity for the residue polynomial) and of
`expNormalPart` (`t ∤ s`) always pass: `normalPart` and `expNormalPart` never answer `none`
(`normalPart_ne_none`, `expNormalPart_ne_none`). With the soundness theorems and the
"not elementary" theorems, the step is totally correct.

The hypothesis is the same as for the "not elementary" direction: every constant of `K(t)` lies in
`K`. It gives that every irreducible of `K[t]` is normal (primitive case), or normal unless it
is `t` (exponential case), by RTB's `not_dvd_deriv_of_irreducible_primitive` and
`dvd_X_of_irreducible_special`.
-/

universe u

open Polynomial Differential

namespace VerifiedRisch

variable {K : Type u} [Field K] [Differential K]

section Normal

/-- Leibniz rule, stated generically to avoid the two `ℤ`-algebra structures on `RatFunc`. -/
private lemma deriv_mul' {L : Type*} [CommRing L] [Differential L] (a b : L) :
    (a * b)′ = a′ * b + a * b′ := by
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]; ring

/-- A polynomial with derivative zero is a constant. -/
lemma poly_const_of_ratFunc (W : K[X])
    (hconst : letI := ratFuncOfDeriv W
      ∀ a : RatFunc K, a′ = 0 → a ∈ Set.range (algebraMap K (RatFunc K)))
    (P : K[X]) (hP : implicitDeriv W P = 0) : ∃ e : K, P = C e := by
  let _ := ratFuncOfDeriv W
  have h0 : (algebraMap K[X] (RatFunc K) P)′ = 0 := by
    rw [ratFuncOfDeriv_algebraMap, hP, map_zero]
  obtain ⟨e, he⟩ := hconst _ h0
  refine ⟨e, RatFunc.algebraMap_injective K ?_⟩
  rw [← he, RatFunc.algebraMap_C, RatFunc.algebraMap_eq_C]

/-- `P / tⁿ` with derivative zero is a constant. -/
lemma poly_const_mul_X_pow_of_ratFunc (W : K[X])
    (hconst : letI := ratFuncOfDeriv W
      ∀ a : RatFunc K, a′ = 0 → a ∈ Set.range (algebraMap K (RatFunc K)))
    (P : K[X]) (n : ℕ) (hP : implicitDeriv W P * X ^ n = P * implicitDeriv W (X ^ n)) :
    ∃ e : K, P = C e * X ^ n := by
  let _ := ratFuncOfDeriv W
  set x := algebraMap K[X] (RatFunc K) (X ^ n) with hx
  have hx0 : x ≠ 0 := RatFunc.algebraMap_ne_zero (pow_ne_zero _ X_ne_zero)
  set a := algebraMap K[X] (RatFunc K) P / x with ha
  have hPx : algebraMap K[X] (RatFunc K) P = a * x := (div_mul_cancel₀ _ hx0).symm
  have h1 : (algebraMap K[X] (RatFunc K) P)′ * x = algebraMap K[X] (RatFunc K) P * x′ := by
    rw [hx, ratFuncOfDeriv_algebraMap, ratFuncOfDeriv_algebraMap, ← map_mul, ← map_mul, hP]
  rw [hPx, deriv_mul'] at h1
  have h2 : a′ * (x * x) = 0 := by linear_combination h1
  have h0 : a′ = 0 := (mul_eq_zero.1 h2).resolve_right (mul_ne_zero hx0 hx0)
  obtain ⟨e, he⟩ := hconst _ h0
  refine ⟨e, RatFunc.algebraMap_injective K ?_⟩
  rw [map_mul, ← hx, hPx, ← he, RatFunc.algebraMap_C, RatFunc.algebraMap_eq_C]

/-- Primitive level: every irreducible is normal. -/
lemma normal_prim [CharZero K] (η : K)
    (hconst : letI := ratFuncOfDeriv (C η)
      ∀ a : RatFunc K, a′ = 0 → a ∈ Set.range (algebraMap K (RatFunc K)))
    {p : K[X]} (hp : Irreducible p) : ¬p ∣ implicitDeriv (C η) p := by
  let _ : Differential K[X] := polynomialOfDeriv (C η)
  exact not_dvd_deriv_of_irreducible_primitive η (fun _ ↦ rfl)
    (poly_const_of_ratFunc _ hconst) hp

/-- Exponential level: every irreducible other than `t` is normal. -/
lemma normal_exp [CharZero K] (e : K)
    (hconst : letI := ratFuncOfDeriv (C e * X)
      ∀ a : RatFunc K, a′ = 0 → a ∈ Set.range (algebraMap K (RatFunc K)))
    {p : K[X]} (hp : Irreducible p) (hX : ¬X ∣ p) : ¬p ∣ implicitDeriv (C e * X) p := by
  let _ : Differential K[X] := polynomialOfDeriv (C e * X)
  exact fun h ↦ hX (dvd_X_of_irreducible_special e (fun _ ↦ rfl)
    (poly_const_mul_X_pow_of_ratFunc _ hconst) hp h)

/-- A squarefree polynomial whose irreducible factors are normal is coprime to its
derivative. -/
lemma isCoprime_implicitDeriv (W s : K[X]) (hsq : Squarefree s)
    (hn : ∀ p : K[X], Irreducible p → p ∣ s → ¬p ∣ implicitDeriv W p) :
    IsCoprime (implicitDeriv W s) s := by
  refine isCoprime_of_irreducible_dvd (fun h ↦ hsq.ne_zero h.2) fun p hp hd hs ↦ ?_
  obtain ⟨s₁, rfl⟩ := hs
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul] at hd
  have hd' : p ∣ s₁ * implicitDeriv W p := (dvd_add_right (dvd_mul_right _ _)).1 hd
  rcases hp.prime.dvd_or_dvd hd' with h1 | h1
  · obtain ⟨s₂, rfl⟩ := h1
    exact hp.not_isUnit (hsq p ⟨s₂, by ring⟩)
  · exact hn p hp (dvd_mul_right _ _) h1

end Normal

variable {α : Type*} {O : COps α} (M : CField α K O)

/-- **`normalCore` succeeds** when the irreducible factors of `D` are normal. -/
theorem normalCore_isSome [CharZero K] (w A D : GPoly α)
    (hn : ∀ p : K[X], Irreducible p → p ∣ GPoly.toPoly M D →
      ¬p ∣ implicitDeriv (GPoly.toPoly M w) p)
    (hD : GPoly.toPoly M D ≠ 0) : (normalCore O w A D).isSome := by
  set H := hermiteS O w A D with hH
  have hc := hermiteCheck_hermiteS M w A D hn hD
  rw [← hH] at hc
  obtain ⟨-, hsq⟩ := GPoly.hermiteCheck_sound M w A D H hc
  have hsD : GPoly.toPoly M H.s ∣ GPoly.toPoly M D :=
    hermiteS_s O w A D ▸ GPoly.hermite_s_dvd M w A D hD
  have hcop := isCoprime_implicitDeriv _ _ hsq fun p hp hps ↦ hn p hp (hps.trans hsD)
  set qb := GPoly.divMod O H.b H.s with hqb
  have hspec := GPoly.residuePoly_spec M w qb.2 H.s hsq.ne_zero hcop
  have hb : GPoly.isZero O (GPoly.divMod O (GPoly.sub O (GPoly.mul O
      (GPoly.residuePoly O w qb.2 H.s) (GPoly.derivT O w H.s)) qb.2) H.s).2 = true := by
    rw [GPoly.isZero_iff M]
    refine GPoly.divMod_exact M _ _ hsq.ne_zero ?_
    rwa [GPoly.toPoly_sub, GPoly.toPoly_mul, GPoly.toPoly_derivT]
  simp [normalCore, ← hH, hc, ← hqb, hb]

/-- **`normalPart` never gives up at a primitive level.** -/
theorem normalPart_ne_none [CharZero K] (w A D : GPoly α) (θ : GFrac α) (η : K)
    (hw : GPoly.toPoly M w = C η)
    (hconst : letI := ratFuncOfDeriv (GPoly.toPoly M w)
      ∀ a : RatFunc K, a′ = 0 → a ∈ Set.range (algebraMap K (RatFunc K)))
    (hD : GPoly.toPoly M D ≠ 0) : normalPart O w A D θ ≠ none := by
  rw [hw] at hconst
  have hs := normalCore_isSome M w A D (fun p hp _ ↦ hw ▸ normal_prim η hconst hp) hD
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 hs
  simp only [normalPart, hx]
  split_ifs <;> simp

/-- **`expNormalPart` never gives up at an exponential level.** -/
theorem expNormalPart_ne_none [CharZero K] (w A D : GPoly α) (θ : GFrac α) (e : K)
    (hw : GPoly.toPoly M w = C e * X)
    (hconst : letI := ratFuncOfDeriv (GPoly.toPoly M w)
      ∀ a : RatFunc K, a′ = 0 → a ∈ Set.range (algebraMap K (RatFunc K)))
    (hD : GPoly.toPoly M D ≠ 0) : expNormalPart O w A D θ ≠ none := by
  rw [hw] at hconst
  set sp := GPoly.expSplit O A D with hsp
  obtain ⟨-, hDk, hXd⟩ := GPoly.expSplit_spec M A D hD
  rw [← hsp] at hDk hXd
  have hd₁ : GPoly.toPoly M sp.2.2.2 ≠ 0 := fun h0 ↦ hD (by rw [hDk, h0, mul_zero])
  have hn : ∀ p : K[X], Irreducible p → p ∣ GPoly.toPoly M sp.2.2.2 →
      ¬p ∣ implicitDeriv (GPoly.toPoly M w) p := fun p hp hpd ↦ by
    rw [hw]
    refine normal_exp e hconst hp fun hX ↦ hXd (hX.trans hpd)
  have hs := normalCore_isSome M w sp.1 sp.2.2.2 hn hd₁
  obtain ⟨⟨g, q, b₀, s, r⟩, hx⟩ := Option.isSome_iff_exists.1 hs
  -- `t ∤ s`, since `s ∣ d₁`
  have hsd : GPoly.toPoly M s ∣ GPoly.toPoly M sp.2.2.2 := by
    have : s = (hermiteS O w sp.1 sp.2.2.2).s := by
      simp only [normalCore] at hx
      split_ifs at hx
      simp only [Option.some.injEq, Prod.mk.injEq] at hx
      exact hx.2.2.2.1.symm
    rw [this, hermiteS_s]
    exact GPoly.hermite_s_dvd M w sp.1 sp.2.2.2 hd₁
  have hk : (GPoly.splitX O s).1 = 0 := by
    by_contra hk
    have h1 := GPoly.toPoly_splitX M s
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hk
    exact hXd ((dvd_pow_self X (by omega)).trans
      (hm ▸ (Dvd.intro _ h1.symm)) |>.trans hsd)
  simp only [expNormalPart, ← hsp, hx, hk, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  split_ifs <;> simp

end VerifiedRisch
