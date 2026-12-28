import VerifiedRisch.LevelMap

/-!
# Replacing an exponential inside a tower by a root of it

`exp x`, then `exp (x/2)`: the second is not new, and its square is the first. The tower with
`s = exp (x/2)` in the place of `exp x = s²` contains both. `Tower.root` makes this change at any
exponential of a tower and carries the levels above along: each stays new, since the change is
algebraic (`LevelMap.lift`), and the map from the old tower to the new one computes on codes.

`Tower.root_realization`: if the old tower is realized in `E`, and `E` has an `n`-th root of the
exponential, the new tower is realized in `E` so that every old element keeps its value.
-/

universe v

open Polynomial Differential

namespace VerifiedRisch

/-- A tower of levels over `B`. -/
inductive Tower (B : Level) : Level → Type 1
  | nil : Tower B B
  | ext {L : Level} (T : Tower B L) (exp : Bool) (u : L.α) (hu : exp = false → L.R.M.sem u ≠ 0)
      (hconst : NoNewConst (GPoly.toPoly L.R.M (ktW L.P.O exp (ktEta L.P.O exp u)))) :
      Tower B (L.ext exp u hu hconst)

/-- The identity. -/
def LevelMap.id (L : Level) : LevelMap L L where
  hom := RingHom.id _
  deriv := fun _ ↦ rfl
  code := _root_.id
  sem_code := fun _ ↦ rfl

/-- The base in the tower. -/
noncomputable def Tower.incl {B : Level} : {L : Level} → Tower B L → LevelMap B L
  | _, .nil => .id B
  | _, .ext (L := L) T exp u hu hconst => (LevelMap.incl L exp u hu hconst).comp T.incl

/-- An algebraic map between levels. -/
structure AlgMap (L L' : Level) extends LevelMap L L' where
  isIntegral : hom.IsIntegral

/-- **A tower over an algebraic map of its base**: the same levels, each new again. -/
noncomputable def Tower.map {B B' : Level} (σ : AlgMap B B') {L : Level} :
    Tower B L → (L' : Level) × Tower B' L' × AlgMap L L'
  | .nil => ⟨B', .nil, σ⟩
  | .ext T exp u hu hconst =>
    let r := T.map σ
    let τ := r.2.2
    ⟨_, .ext r.2.1 exp (τ.code u) (τ.sem_code_ne exp u hu) (τ.noNewConst τ.isIntegral exp u hconst),
      ⟨τ.toLevelMap.lift τ.isIntegral exp u hu hconst, τ.toLevelMap.lift_isIntegral _ _ _ _ _⟩⟩

/-- **`exp u` replaced by `exp (u/n)`** in a tower. -/
noncomputable def Tower.root {B : Level} (u : B.α) (n : ℕ) (hn : n ≠ 0)
    (hconst : NoNewConst (GPoly.toPoly B.R.M (ktW B.P.O true (ktEta B.P.O true u)))) {L : Level}
    (T : Tower (B.ext true u (by simp) hconst) L) :
    (L' : Level) × Tower (B.root u n hn hconst) L' × AlgMap L L' :=
  T.map ⟨LevelMap.root B u n hn hconst, LevelMap.root_isIntegral B u n hn hconst⟩

/-! ### Realizations -/

section Real

variable {E : Type v} [Field E] [Differential E]

/-- A realization of `L'` gives one of `L`. -/
def Realization.comap {L L' : Level} (ρ : Realization L' E) (σ : LevelMap L L') :
    Realization L E where
  hom := ρ.hom.comp σ.hom
  deriv := fun a ↦ by simp only [RingHom.comp_apply, ρ.deriv, σ.deriv]

lemma Realization.comap_isNew {L L' : Level} {ρ : Realization L' E} {σ : LevelMap L L'}
    {exp : Bool} {u : L.α} {τ : L'.K} (h : σ.toRealization.IsNew exp u τ) :
    (ρ.comap σ).IsNew exp u (ρ.hom τ) := by
  cases exp
  · have h : τ′ = Differential.logDeriv (σ.hom (L.R.M.sem u)) := by
      simpa [Realization.IsNew] using h
    refine Realization.isNew_log ?_
    rw [ρ.deriv, h, Differential.logDeriv, map_div₀, ← ρ.deriv]
    rfl
  · obtain ⟨h0, h⟩ : τ ≠ 0 ∧ τ′ = (σ.hom (L.R.M.sem u))′ * τ := by
      simpa [Realization.IsNew] using h
    refine Realization.isNew_exp ((map_ne_zero ρ.hom).2 h0) ?_
    rw [ρ.deriv, h, map_mul, ← ρ.deriv]
    rfl

/-- Two field maps on `K(t)` agree when they agree on `K` and at `t`. -/
lemma ratFunc_hom_ext {K F : Type*} [Field K] [Field F] {f g : RatFunc K →+* F}
    (hC : ∀ a, f (algebraMap K (RatFunc K) a) = g (algebraMap K (RatFunc K) a))
    (hX : f RatFunc.X = g RatFunc.X) : f = g := by
  have hp : f.comp (algebraMap K[X] (RatFunc K)) = g.comp (algebraMap K[X] (RatFunc K)) := by
    refine Polynomial.ringHom_ext (fun a ↦ ?_) ?_
    · simpa [RatFunc.algebraMap_C, RatFunc.algebraMap_eq_C] using hC a
    · simpa [RatFunc.algebraMap_X] using hX
  exact IsLocalization.ringHom_ext (nonZeroDivisors K[X]) hp

/-- **Realizations carry over.** Let `ρ` realize the old tower and `ρ₀` the new base, so that they
agree on the old base. Then `ρ₀` extends to a realization of the new tower, and every element of
the old tower keeps its value. -/
theorem Tower.map_realization {B B' : Level} (σ : AlgMap B B') (ρ₀ : Realization B' E)
    {L : Level} (T : Tower B L) : ∀ ρ : Realization L E,
      ρ₀.hom.comp σ.hom = ρ.hom.comp T.incl.hom →
      ∃ ρ' : Realization (T.map σ).1 E, ρ'.hom.comp (T.map σ).2.2.hom = ρ.hom ∧
        ρ'.hom.comp (T.map σ).2.1.incl.hom = ρ₀.hom := by
  induction T with
  | nil => exact fun ρ h ↦ ⟨ρ₀, h, RingHom.ext fun _ ↦ rfl⟩
  | @ext L T exp u hu hconst ih =>
    intro ρ h
    set ι := LevelMap.incl L exp u hu hconst
    obtain ⟨ρ₁, h1, h2⟩ := ih (ρ.comap ι) h
    set τ := (T.map σ).2.2
    have hnew : ρ₁.IsNew exp (τ.code u) (ρ.hom (RatFunc.X : RatFunc L.K)) := by
      have h3 := Realization.comap_isNew (ρ := ρ) (LevelMap.incl_isNew L exp u hu hconst)
      have h4 : ρ₁.hom ((T.map σ).1.R.M.sem (τ.code u)) = (ρ.comap ι).hom (L.R.M.sem u) := by
        rw [τ.sem_code, ← h1]; rfl
      unfold Realization.IsNew at h3 ⊢
      rwa [h4]
    refine ⟨Realization.ext (τ.sem_code_ne exp u hu) (τ.noNewConst τ.isIntegral exp u hconst) hnew,
      ratFunc_hom_ext (K := L.K) (fun a ↦ ?_) ?_, RingHom.ext fun b ↦ ?_⟩
    · exact (congrArg (Realization.ext _ _ hnew).hom
        (τ.toLevelMap.lift_coe τ.isIntegral exp u hu hconst a)).trans
          ((Realization.ext_coe _ _ hnew _).trans (RingHom.congr_fun h1 a))
    · exact (congrArg (Realization.ext _ _ hnew).hom
        (τ.toLevelMap.lift_t τ.isIntegral exp u hu hconst)).trans (Realization.ext_t _ _ hnew)
    · exact (Realization.ext_coe (τ.sem_code_ne exp u hu)
        (τ.noNewConst τ.isIntegral exp u hconst) hnew _).trans (RingHom.congr_fun h2 b)

/-- An `n`-th root of `exp u` satisfies the equation of `exp (u/n)`. -/
lemma isNew_root [CharZero E] {L : Level} {ρ : Realization L E} {u w : L.α} {τ s : E}
    (h : ρ.IsNew true u τ) {n : ℕ} (hs : s ^ n = τ) (hn0 : n ≠ 0)
    (hn : (n : L.K) * (L.R.M.sem w)′ = (L.R.M.sem u)′) : ρ.IsNew true w s := by
  obtain ⟨h0, h⟩ : τ ≠ 0 ∧ τ′ = (ρ.hom (L.R.M.sem u))′ * τ := by
    simpa [Realization.IsNew] using h
  have hs0 : s ≠ 0 := fun hs0 ↦ h0 (by rw [← hs, hs0, zero_pow hn0])
  have hn' : (n : E) ≠ 0 := Nat.cast_ne_zero.2 hn0
  refine Realization.isNew_exp hs0 ?_
  have h1 := Differential.logDeriv_pow n s
  rw [hs, Differential.logDeriv, h, mul_div_cancel_right₀ _ h0, ρ.deriv, ← hn, map_mul,
    map_natCast, ← ρ.deriv] at h1
  have h2 := mul_left_cancel₀ hn' h1
  rw [h2, Differential.logDeriv, div_mul_cancel₀ _ hs0]

/-- **The new tower is realized** wherever the old one is and the exponential `t = exp u` has an
`n`-th root `s`: `s` realizes `exp (u/n)`, and every element of the old tower keeps its value. -/
theorem Tower.root_realization [CharZero E] {B : Level} (u : B.α) (n : ℕ) (hn : n ≠ 0)
    (hconst : NoNewConst (GPoly.toPoly B.R.M (ktW B.P.O true (ktEta B.P.O true u)))) {L : Level}
    (T : Tower (B.ext true u (by simp) hconst) L) (ρ : Realization L E) (s : E)
    (hs : s ^ n = ρ.hom (T.incl.hom (RatFunc.X : RatFunc B.K))) :
    ∃ ρ' : Realization (T.root u n hn hconst).1 E,
      ρ'.hom.comp (T.root u n hn hconst).2.2.hom = ρ.hom ∧
        ρ'.hom ((T.root u n hn hconst).2.1.incl.hom (RatFunc.X : RatFunc B.K)) = s := by
  have h3 := Realization.comap_isNew (ρ := ρ.comap T.incl)
    (LevelMap.incl_isNew B true u (by simp) hconst)
  have hnew : ((ρ.comap T.incl).comap (LevelMap.incl B true u (by simp) hconst)).IsNew true
      (divNat B.P.O u n) s := isNew_root h3 hs hn (deriv_divNat B u n hn)
  have hbase : (Realization.ext (by simp) (noNewConst_divNat B u n hn hconst) hnew).hom.comp
      (LevelMap.root B u n hn hconst).hom = ρ.hom.comp T.incl.hom :=
    ratFunc_hom_ext (K := B.K)
      (fun a ↦ (congrArg (Realization.ext _ _ hnew).hom (LevelMap.root_coe B u n hn hconst a)).trans
        (Realization.ext_coe _ _ hnew _))
      ((congrArg (Realization.ext _ _ hnew).hom (LevelMap.root_t B u n hn hconst)).trans
        ((map_pow _ _ _).trans ((congrArg (· ^ n) (Realization.ext_t _ _ hnew)).trans hs)))
  obtain ⟨ρ', h1, h2⟩ := T.map_realization
    ⟨LevelMap.root B u n hn hconst, LevelMap.root_isIntegral B u n hn hconst⟩ _ ρ hbase
  exact ⟨ρ', h1, (RingHom.congr_fun h2 _).trans
    (Realization.ext_t (by simp) (noNewConst_divNat B u n hn hconst) hnew)⟩

end Real

end VerifiedRisch
