import VerifiedRisch.Dependent
import VerifiedRisch.NewAlg

/-!
# Maps between towers, on codes

A `LevelMap L L'` is a differential homomorphism `L.K → L'.K` with a function on codes that computes
it. A map extends to a new level `t = log u` or `t = exp u` as soon as the target has a code of an
element that satisfies the equation of `t` (`LevelMap.ext`). So one construction covers

* the same new level on both sides (`LevelMap.lift`);
* the change of generator `t = exp u ↦ sⁿ`, `s = exp (u/n)` (`LevelMap.root`).
-/

universe v

open Polynomial Differential

namespace VerifiedRisch

/-- A differential homomorphism between the fields of two levels, with a function on codes that
computes it. -/
structure LevelMap (L L' : Level) extends Realization L L'.K where
  code : L.α → L'.α
  sem_code : ∀ a, L'.R.M.sem (code a) = hom (L.R.M.sem a)

/-- Horner's scheme: the value of a polynomial at `τ`, its coefficients mapped by `f`. -/
def horner {α β : Type*} (O : COps β) (f : α → β) (τ : β) (p : GPoly α) : β :=
  p.foldr (fun a acc ↦ O.add (f a) (O.mul τ acc)) O.zero

/-- The value of a fraction at `τ`, its coefficients mapped by `f`. -/
def extCode {α β : Type*} (O : COps β) (f : α → β) (τ : β) (a : GFrac α) : β :=
  O.mul (horner O f τ a.1) (O.inv (horner O f τ a.2))

lemma sem_horner {L L' : Level} (σ : LevelMap L L') (τ : L'.α) (p : GPoly L.α) :
    L'.R.M.sem (horner L'.P.O σ.code τ p) =
      (GPoly.toPoly L.R.M p).eval₂ σ.hom (L'.R.M.sem τ) := by
  induction p with
  | nil => simp [horner, L'.R.M.sem_zero]
  | cons a p ih =>
    rw [horner, List.foldr_cons, ← horner, L'.R.M.sem_add, L'.R.M.sem_mul, ih, σ.sem_code,
      GPoly.toPoly_cons, eval₂_add, eval₂_C, eval₂_mul, eval₂_X]

lemma Realization.isNew_log {L : Level} {E : Type v} [Field E] [Differential E]
    {ρ : Realization L E} {u : L.α} {τ : E}
    (h : τ′ = (ρ.hom (L.R.M.sem u))′ / ρ.hom (L.R.M.sem u)) : ρ.IsNew false u τ := by
  simpa [Realization.IsNew, Differential.logDeriv] using h

lemma Realization.isNew_exp {L : Level} {E : Type v} [Field E] [Differential E]
    {ρ : Realization L E} {u : L.α} {τ : E} (h0 : τ ≠ 0)
    (h : τ′ = (ρ.hom (L.R.M.sem u))′ * τ) : ρ.IsNew true u τ := by
  simpa [Realization.IsNew] using ⟨h0, h⟩

/-- If `s` satisfies the equation of `exp v` and `n v′ = u′`, then `sⁿ` satisfies that of `exp u`. -/
lemma isNew_pow {L : Level} {E : Type v} [Field E] [Differential E] {ρ : Realization L E}
    {u w : L.α} {s : E} (h : ρ.IsNew true w s) {n : ℕ}
    (hn : (n : L.K) * (L.R.M.sem w)′ = (L.R.M.sem u)′) : ρ.IsNew true u (s ^ n) := by
  obtain ⟨h0, h⟩ : s ≠ 0 ∧ s′ = (ρ.hom (L.R.M.sem w))′ * s := by
    simpa [Realization.IsNew] using h
  refine Realization.isNew_exp (pow_ne_zero n h0) ?_
  rw [ρ.deriv, ← hn, map_mul, map_natCast, ← ρ.deriv, Derivation.leibniz_pow, h, nsmul_eq_mul,
    smul_eq_mul]
  cases n with
  | zero => simp
  | succ n => rw [Nat.add_sub_cancel, pow_succ]; ring

section Ext

variable {L L' : Level} (σ : LevelMap L L') (exp : Bool) (u : L.α)
  (hu : exp = false → L.R.M.sem u ≠ 0)
  (hconst : letI := ratFuncOfDeriv (GPoly.toPoly L.R.M (ktW L.P.O exp (ktEta L.P.O exp u)))
    ∀ a : RatFunc L.K, a′ = 0 → a ∈ Set.range (algebraMap L.K (RatFunc L.K)))
  (τ : L'.α) (hτ : σ.toRealization.IsNew exp u (L'.R.M.sem τ))

/-- **Extension to a new level**, by an element that satisfies its equation. -/
noncomputable def LevelMap.ext : LevelMap (L.ext exp u hu hconst) L' where
  toRealization := Realization.ext hu hconst hτ
  code := extCode L'.P.O σ.code τ
  sem_code := fun a ↦ by
    have h := evalHom_algebraMap σ.hom (L'.R.M.sem τ) (ext_injective hconst hτ)
    unfold extCode
    rw [L'.R.M.sem_mul, L'.R.M.sem_inv, sem_horner, sem_horner, ← h, ← h, ← div_eq_mul_inv,
      ← map_div₀]
    rfl

lemma LevelMap.ext_coe (a : L.K) :
    (σ.ext exp u hu hconst τ hτ).hom (algebraMap L.K (RatFunc L.K) a) = σ.hom a :=
  Realization.ext_coe hu hconst hτ a

lemma LevelMap.ext_t :
    (σ.ext exp u hu hconst τ hτ).hom (RatFunc.X : RatFunc L.K) = L'.R.M.sem τ :=
  Realization.ext_t hu hconst hτ

end Ext

section Incl

variable (L : Level) (exp : Bool) (u : L.α)
  (hu : exp = false → L.R.M.sem u ≠ 0)
  (hconst : letI := ratFuncOfDeriv (GPoly.toPoly L.R.M (ktW L.P.O exp (ktEta L.P.O exp u)))
    ∀ a : RatFunc L.K, a′ = 0 → a ∈ Set.range (algebraMap L.K (RatFunc L.K)))

/-- The code of an element of the level below. -/
def inclCode {α : Type*} (O : COps α) (a : α) : GFrac α := ([a], [O.one])

/-- A level in the next one. -/
noncomputable def LevelMap.incl : LevelMap L (L.ext exp u hu hconst) where
  hom := (algebraMap L.K (RatFunc L.K) : L.K →+* RatFunc L.K)
  deriv := fun a ↦ by
    have := ratFuncOfDeriv_algebraMap (GPoly.toPoly L.R.M (ktW L.P.O exp (ktEta L.P.O exp u))) (C a)
    rw [implicitDeriv_C, RatFunc.algebraMap_C, RatFunc.algebraMap_C] at this
    exact this
  code := inclCode L.P.O
  sem_code := fun a ↦ by
    change GFrac.sem L.R.M _ = _
    simp only [GFrac.sem, inclCode, GPoly.toPoly_cons, GPoly.toPoly_nil, L.R.M.sem_one, mul_zero,
      add_zero, map_one, div_one]
    exact RatFunc.algebraMap_C _

/-- The code of `tⁿ`. -/
def powCode {α : Type*} (O : COps α) (n : ℕ) : GFrac α :=
  (List.replicate n O.zero ++ [O.one], [O.one])

lemma sem_powCode (n : ℕ) :
    (L.ext exp u hu hconst).R.M.sem (powCode L.P.O n) = (RatFunc.X : RatFunc L.K) ^ n := by
  change GFrac.sem L.R.M _ = _
  have : GPoly.toPoly L.R.M (List.replicate n L.P.O.zero ++ [L.P.O.one]) = X ^ n := by
    induction n with
    | zero => simp [L.R.M.sem_one]
    | succ n ih =>
      rw [List.replicate_succ, List.cons_append, GPoly.toPoly_cons, ih, L.R.M.sem_zero, C_0,
        zero_add, pow_succ']
  simp only [GFrac.sem, powCode, this, GPoly.toPoly_cons, GPoly.toPoly_nil, L.R.M.sem_one,
    mul_zero, add_zero, map_one, div_one, map_pow, RatFunc.algebraMap_X]

/-- The new element of a level satisfies its equation. -/
lemma LevelMap.incl_isNew :
    (LevelMap.incl L exp u hu hconst).toRealization.IsNew exp u (RatFunc.X : RatFunc L.K) := by
  have h := ratFuncOfDeriv_algebraMap (GPoly.toPoly L.R.M (ktW L.P.O exp (ktEta L.P.O exp u))) X
  rw [implicitDeriv_X, RatFunc.algebraMap_X] at h
  have hd := (LevelMap.incl L exp u hu hconst).deriv
  cases exp
  · have e : algebraMap L.K[X] (RatFunc L.K) (GPoly.toPoly L.R.M (ktW L.P.O false
        (ktEta L.P.O false u))) = RatFunc.C (L.R.M.sem u)′ / RatFunc.C (L.R.M.sem u) := by
      rw [toPoly_ktW_log L.R u, RatFunc.algebraMap_C, Differential.logDeriv, map_div₀]
    exact Realization.isNew_log (L := L) (E := (L.ext false u hu hconst).K)
      (ρ := (LevelMap.incl L false u hu hconst).toRealization) (u := u) (τ := RatFunc.X)
      ((h.trans e).trans
        (congrArg (· / (RatFunc.C (L.R.M.sem u) : RatFunc L.K)) (hd _).symm))
  · have e : algebraMap L.K[X] (RatFunc L.K) (GPoly.toPoly L.R.M (ktW L.P.O true
        (ktEta L.P.O true u))) = RatFunc.C (L.R.M.sem u)′ * RatFunc.X := by
      rw [toPoly_ktW_exp' L.R u, map_mul, RatFunc.algebraMap_C, RatFunc.algebraMap_X]
    exact Realization.isNew_exp (L := L) (E := (L.ext true u hu hconst).K)
      (ρ := (LevelMap.incl L true u hu hconst).toRealization) (u := u) (τ := RatFunc.X)
      RatFunc.X_ne_zero ((h.trans e).trans
        (congrArg (· * (RatFunc.X : RatFunc L.K)) (hd _).symm))

lemma LevelMap.incl_isNew_code : (LevelMap.incl L exp u hu hconst).toRealization.IsNew exp u
    ((L.ext exp u hu hconst).R.M.sem (powCode L.P.O 1)) := by
  rw [sem_powCode, pow_one]
  exact LevelMap.incl_isNew L exp u hu hconst

end Incl

/-- Composition. -/
noncomputable def LevelMap.comp {L L' L'' : Level} (σ' : LevelMap L' L'') (σ : LevelMap L L') :
    LevelMap L L'' where
  hom := σ'.hom.comp σ.hom
  deriv := fun a ↦ by simp only [RingHom.comp_apply, σ'.deriv, σ.deriv]
  code := σ'.code ∘ σ.code
  sem_code := fun a ↦ by simp only [Function.comp_apply, σ'.sem_code, σ.sem_code, RingHom.comp_apply]

lemma LevelMap.comp_isNew {L L' L'' : Level} {σ' : LevelMap L' L''} {σ : LevelMap L L'} {exp : Bool}
    {u : L.α} {τ : L''.K} (h : σ'.toRealization.IsNew exp (σ.code u) τ) :
    (σ'.comp σ).toRealization.IsNew exp u τ := by
  unfold Realization.IsNew at h ⊢
  rwa [σ.sem_code] at h

/-! ### Algebraic maps -/

/-- A field map into `K(t)` is integral if the constants of `K(t)` and `t` are integral. -/
lemma isIntegral_ratFunc {F K : Type*} [Field F] [Field K] (f : F →+* RatFunc K)
    (hC : ∀ a, f.IsIntegralElem (RatFunc.C a)) (hX : f.IsIntegralElem RatFunc.X) :
    f.IsIntegral := by
  let _ : Algebra F (RatFunc K) := f.toAlgebra
  have hp : ∀ p : K[X], IsIntegral F (algebraMap K[X] (RatFunc K) p) := fun p ↦ by
    induction p using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add]; exact hp.add hq
    | monomial n a =>
      rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, RatFunc.algebraMap_C, RatFunc.algebraMap_X]
      exact IsIntegral.mul (hC a) (IsIntegral.pow hX n)
  intro z
  rw [← RatFunc.num_div_denom z, div_eq_mul_inv]
  exact IsIntegral.mul (hp _) (IsIntegral.inv (hp _))

/-- A map `K(t) → K'(t)` that is integral on `K` and sends `t` to `tⁿ`, `n ≠ 0`, is integral. -/
lemma isIntegral_ratFunc_map {K K' : Type*} [Field K] [Field K'] (f : RatFunc K →+* RatFunc K')
    (j : K →+* K') (hj : j.IsIntegral) (hC : ∀ a, f (algebraMap K (RatFunc K) a) = RatFunc.C (j a))
    {n : ℕ} (hn : n ≠ 0) (hX : f RatFunc.X = RatFunc.X ^ n) : f.IsIntegral := by
  refine isIntegral_ratFunc _ (fun z ↦ ?_) ?_
  · obtain ⟨p, hp, hpz⟩ := hj z
    refine ⟨p.map (algebraMap K (RatFunc K)), hp.map _, ?_⟩
    rw [eval₂_map, show f.comp (algebraMap K (RatFunc K)) =
      (RatFunc.C : K' →+* RatFunc K').comp j from RingHom.ext hC, ← hom_eval₂, hpz, map_zero]
  · exact ⟨X ^ n - C RatFunc.X, monic_X_pow_sub_C _ hn, by
      rw [eval₂_sub, eval₂_pow, eval₂_X, eval₂_C, hX, sub_self]⟩

section Lift

variable {L L' : Level} (σ : LevelMap L L') (hσ : σ.hom.IsIntegral) (exp : Bool) (u : L.α)
  (hu : exp = false → L.R.M.sem u ≠ 0)
  (hconst : NoNewConst (GPoly.toPoly L.R.M (ktW L.P.O exp (ktEta L.P.O exp u))))

include hu in
lemma LevelMap.sem_code_ne (he : exp = false) : L'.R.M.sem (σ.code u) ≠ 0 := by
  rw [σ.sem_code]
  exact (map_ne_zero σ.hom).2 (hu he)

include hσ hconst in
/-- **A new level stays new under an algebraic map.** -/
theorem LevelMap.noNewConst :
    NoNewConst (GPoly.toPoly L'.R.M (ktW L'.P.O exp (ktEta L'.P.O exp (σ.code u)))) := by
  let _ : Algebra L.K L'.K := σ.hom.toAlgebra
  have _ : DifferentialAlgebra L.K L'.K := ⟨σ.deriv⟩
  have _ : Algebra.IsAlgebraic L.K L'.K :=
    ⟨fun z ↦ (show IsIntegral L.K z from hσ z).isAlgebraic⟩
  cases exp
  · rw [toPoly_ktW_log L.R] at hconst
    rw [toPoly_ktW_log L'.R, σ.sem_code]
    have := noNewConst_map (E := L'.K) false _ (by simpa using hconst)
    simpa [Differential.logDeriv, RingHom.algebraMap_toAlgebra, σ.deriv] using this
  · rw [toPoly_ktW_exp' L.R] at hconst
    rw [toPoly_ktW_exp' L'.R, σ.sem_code]
    have := noNewConst_map (E := L'.K) true _ (by simpa using hconst)
    simpa [RingHom.algebraMap_toAlgebra, σ.deriv] using this

/-- **The same new level on both sides** of an algebraic map. -/
noncomputable def LevelMap.lift : LevelMap (L.ext exp u hu hconst)
    (L'.ext exp (σ.code u) (σ.sem_code_ne exp u hu) (σ.noNewConst hσ exp u hconst)) :=
  ((LevelMap.incl L' exp (σ.code u) (σ.sem_code_ne exp u hu)
    (σ.noNewConst hσ exp u hconst)).comp σ).ext exp u hu hconst (powCode L'.P.O 1)
    (LevelMap.comp_isNew (LevelMap.incl_isNew_code _ _ _ _ _))

lemma LevelMap.lift_coe (a : L.K) :
    (σ.lift hσ exp u hu hconst).hom (algebraMap L.K (RatFunc L.K) a) =
      algebraMap L'.K (RatFunc L'.K) (σ.hom a) :=
  LevelMap.ext_coe _ _ _ _ _ _ _ a

lemma LevelMap.lift_t :
    (σ.lift hσ exp u hu hconst).hom (RatFunc.X : RatFunc L.K) = (RatFunc.X : RatFunc L'.K) :=
  (LevelMap.ext_t _ _ _ _ _ _ _).trans ((sem_powCode _ _ _ _ _ _).trans (pow_one _))

/-- The lift of an algebraic map is algebraic. -/
theorem LevelMap.lift_isIntegral : (σ.lift hσ exp u hu hconst).hom.IsIntegral :=
  isIntegral_ratFunc_map (K := L.K) (K' := L'.K) _ σ.hom hσ
    (σ.lift_coe hσ exp u hu hconst) one_ne_zero
    ((σ.lift_t hσ exp u hu hconst).trans (pow_one _).symm)

end Lift

section Root

variable (L : Level) (u : L.α) (n : ℕ) (hn : n ≠ 0)
  (hconst : NoNewConst (GPoly.toPoly L.R.M (ktW L.P.O true (ktEta L.P.O true u))))

/-- `u/n`. -/
def divNat {α : Type*} (O : COps α) (u : α) (n : ℕ) : α := O.mul u (O.inv (O.natCast n))

lemma sem_divNat : L.R.M.sem (divNat L.P.O u n) = L.R.M.sem u / n := by
  rw [divNat, L.R.M.sem_mul, L.R.M.sem_inv, L.R.M.sem_natCast, div_eq_mul_inv]

include hn in
lemma deriv_divNat : (n : L.K) * (L.R.M.sem (divNat L.P.O u n))′ = (L.R.M.sem u)′ := by
  have h : (n : L.K) * L.R.M.sem (divNat L.P.O u n) = L.R.M.sem u := by
    rw [sem_divNat]; exact mul_div_cancel₀ _ (Nat.cast_ne_zero.2 hn)
  rw [← h, Derivation.leibniz, Derivation.map_natCast, smul_zero, add_zero, smul_eq_mul]

include hn hconst in
/-- `exp (u/n)` is new when `exp u` is. -/
theorem noNewConst_divNat :
    NoNewConst (GPoly.toPoly L.R.M (ktW L.P.O true (ktEta L.P.O true (divNat L.P.O u n)))) := by
  rw [toPoly_ktW_exp' L.R, noNewConst_exp_iff] at hconst ⊢
  intro m y hm hy hl
  refine hconst m (y ^ (n : ℤ)) hm (zpow_ne_zero _ hy) ?_
  rw [logDeriv_zpowZ, hl, ← deriv_divNat L u n hn]
  push_cast; ring

/-- The level `exp (u/n)`. -/
noncomputable def Level.root : Level :=
  L.ext true (divNat L.P.O u n) (by simp) (noNewConst_divNat L u n hn hconst)

/-- `exp (u/n)ⁿ` satisfies the equation of `exp u`. -/
lemma root_isNew : (LevelMap.incl L true (divNat L.P.O u n) (by simp)
    (noNewConst_divNat L u n hn hconst)).toRealization.IsNew true u
      ((L.root u n hn hconst).R.M.sem (powCode L.P.O n)) := by
  have h := LevelMap.incl_isNew L true (divNat L.P.O u n) (by simp)
    (noNewConst_divNat L u n hn hconst)
  rw [show (L.root u n hn hconst).R.M.sem (powCode L.P.O n) = (RatFunc.X : RatFunc L.K) ^ n from
    sem_powCode _ _ _ _ _ _]
  exact isNew_pow h (deriv_divNat L u n hn)

/-- **Change of generator** `exp u ↦ exp (u/n)ⁿ`. -/
noncomputable def LevelMap.root : LevelMap (L.ext true u (by simp) hconst) (L.root u n hn hconst) :=
  (LevelMap.incl L true (divNat L.P.O u n) (by simp) (noNewConst_divNat L u n hn hconst)).ext
    true u (by simp) hconst (powCode L.P.O n) (root_isNew L u n hn hconst)

lemma LevelMap.root_coe (a : L.K) :
    (LevelMap.root L u n hn hconst).hom (algebraMap L.K (RatFunc L.K) a) =
      algebraMap L.K (RatFunc L.K) a :=
  LevelMap.ext_coe _ _ _ _ _ _ _ a

lemma LevelMap.root_t : (LevelMap.root L u n hn hconst).hom (RatFunc.X : RatFunc L.K) =
    (RatFunc.X : RatFunc L.K) ^ n :=
  (LevelMap.ext_t _ _ _ _ _ _ _).trans (sem_powCode _ _ _ _ _ _)

/-- The change of generator is algebraic. -/
theorem LevelMap.root_isIntegral : (LevelMap.root L u n hn hconst).hom.IsIntegral :=
  isIntegral_ratFunc_map (K := L.K) (K' := L.K) _ (RingHom.id _)
    (fun z ↦ ⟨X - C z, monic_X_sub_C _, by rw [eval₂_sub, eval₂_X, eval₂_C, RingHom.id_apply,
      sub_self]⟩) (LevelMap.root_coe L u n hn hconst) hn (LevelMap.root_t L u n hn hconst)

end Root

end VerifiedRisch
