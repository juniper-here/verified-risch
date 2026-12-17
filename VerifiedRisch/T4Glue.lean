import RischTragerBronstein.Algebraic.SupRedEvent

/-!
# T4 glue: RTB's computable fields and Mathlib's

RTB's reductions mod `p` (`rfFns_exists`, `nfkFns_exists`, `rf_evOk`, `nfk_evOk`) are stated for
`RatFuncC K` and `NFK.NF f`. Our tower levels are `RatFunc K` and `AdjoinRoot P`. Here: the ring
equivalences `ratFuncEquiv`, `nfkEquiv`, countability, the coefficient list `polyToC P` of a
polynomial (so that `Fact (Irreducible (toPoly (polyToC P)))` follows from the level's own
hypothesis), a transport of reductions along an equivalence, and the transported `EvOk` lemmas.
-/

open Polynomial CPoly RFC

namespace VerifiedRisch

section Field

variable {K : Type*} [Field K] [DecidableEq K] [CharZero K]

/-- The coefficient list of a polynomial. -/
def polyToC (P : K[X]) : CPoly K := (List.range (P.natDegree + 1)).map P.coeff

omit [DecidableEq K] [CharZero K] in
lemma toPoly_polyToC (P : K[X]) : toPoly (polyToC P) = P := by
  ext n
  rw [coeff_toPoly, polyToC]
  by_cases hn : n < P.natDegree + 1
  · simp [List.getD_eq_getElem?_getD, hn]
  · have : P.coeff n = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
    simp [List.getD_eq_getElem?_getD, hn, this]

omit [DecidableEq K] [CharZero K] in
/-- The irreducibility of a level's polynomial, as RTB's `Fact` on its coefficient list. -/
theorem fact_irreducible_polyToC (P : K[X]) (h : Irreducible P) :
    Fact (Irreducible (toPoly (polyToC P))) := ⟨by rw [toPoly_polyToC]; exact h⟩

/-! ### `RatFuncC K ≃+* RatFunc K` -/

lemma toRF_surjective : Function.Surjective (toRF (K := K)) := fun y ↦
  ⟨mk (polyToC y.num) (polyToC y.denom), by
    rw [toRF_mk, toPoly_polyToC, toPoly_polyToC]; exact RatFunc.num_div_denom y⟩

/-- **`K(t)`, computably and in Mathlib, agree.** -/
noncomputable def ratFuncEquiv : RatFuncC K ≃+* RatFunc K :=
  RingEquiv.ofBijective toRFHom ⟨toRF_injective, toRF_surjective⟩

lemma ratFuncEquiv_apply (x : RatFuncC K) : ratFuncEquiv x = toRF x := rfl

instance [Countable K] : Countable (RatFunc K) :=
  (ratFuncEquiv (K := K)).symm.injective.countable

/-! ### `NFK.NF f ≃+* AdjoinRoot (toPoly f)` -/

variable (f : CPoly K) [Fact (Irreducible (toPoly f))]

/-- `NFK.toAR` as a ring homomorphism. -/
noncomputable def nfkToARHom : NFK.NF f →+* AdjoinRoot (toPoly f) where
  toFun := NFK.toAR f
  map_one' := NFK.toAR_one f
  map_mul' := NFK.toAR_mul f
  map_zero' := NFK.toAR_zero f
  map_add' := NFK.toAR_add f

lemma nfkToAR_surjective : Function.Surjective (NFK.toAR f) := fun y ↦ by
  obtain ⟨P, rfl⟩ := AdjoinRoot.mk_surjective y
  exact ⟨NFK.mk f (polyToC P), by rw [NFK.toAR_mk, toPoly_polyToC]⟩

/-- **`K[y]/(f)`, computably and in Mathlib, agree.** -/
noncomputable def nfkEquiv : NFK.NF f ≃+* AdjoinRoot (toPoly f) :=
  RingEquiv.ofBijective (nfkToARHom f) ⟨NFK.toAR_injective f, nfkToAR_surjective f⟩

lemma nfkEquiv_apply (x : NFK.NF f) : nfkEquiv f x = NFK.toAR f x := rfl

instance [Countable K] : Countable (NFK.NF f) := by
  unfold NFK.NF; infer_instance

instance [Countable K] : Countable (AdjoinRoot (toPoly f)) :=
  (nfkEquiv f).symm.injective.countable

end Field

/-! ### Transport of reductions and the `EvOk` lemmas -/

open Sup

/-- A reduction of `A` read on `B` through `e : A ≃ B`. -/
def transportRed {p : ℕ} {A B : Type*} (e : A ≃ B) (R : RedFns p A) : RedFns p B :=
  ⟨fun y ↦ R.ok (e.symm y), fun y ↦ R.red (e.symm y)⟩

lemma evOk_transport {A B : Type*} (e : A ≃ B) (G : ℕ → Prop)
    (Rf : (p : ℕ) → [Fact p.Prime] → RedFns p A) (x : A) :
    EvOk G (fun p _ ↦ transportRed e (Rf p)) (e x) ↔ EvOk G Rf x := by
  simp only [EvOk, transportRed, Equiv.symm_apply_apply]

variable {K : Type*} [Field K] [DecidableEq K] [CharZero K]

/-- **The level step** for `RatFunc K`: RTB's `rf_evOk`, transported along `ratFuncEquiv`. -/
theorem rf_evOk' (G : ℕ → Prop) (Rf : (p : ℕ) → [Fact p.Prime] → RedFns p K)
    (hV : ∀ (p : ℕ) [Fact p.Prime], G p → ∃ φ : K →+* ℚ_[p], RedValid p (Rf p) φ) (c : ℤ)
    (x : RatFunc K) (hco : ∀ a ∈ (canon (ratFuncEquiv.symm x)).1 ++ (canon (ratFuncEquiv.symm x)).2,
      EvOk G Rf a)
    (hQ0 : (toPoly (canon (ratFuncEquiv.symm x)).2).eval (c : K) ≠ 0)
    (hinv : EvOk G Rf ((toPoly (canon (ratFuncEquiv.symm x)).2).eval (c : K))⁻¹) :
    EvOk G (fun p _ ↦ transportRed ratFuncEquiv.toEquiv (rfFns p (Rf p) (c : ZMod p))) x := by
  have := (evOk_transport ratFuncEquiv.toEquiv G
    (fun p _ ↦ rfFns p (Rf p) (c : ZMod p)) (ratFuncEquiv.symm x)).mpr
    (rf_evOk G Rf hV c _ hco hQ0 hinv)
  simpa using this

/-- **Algebraic level** `K[y]/(f)`: RTB's `nfk_evOk`, transported along `nfkEquiv`. -/
theorem nfk_evOk' (G : ℕ → Prop) (Rf : (p : ℕ) → [Fact p.Prime] → RedFns p K) (f : CPoly K)
    [Fact (Irreducible (toPoly f))] (s : (p : ℕ) → ZMod p) (z : AdjoinRoot (toPoly f))
    (h : ∀ a ∈ (nfkEquiv f).symm z |>.1, EvOk G Rf a) :
    EvOk G (fun p _ ↦ transportRed (nfkEquiv f).toEquiv (nfkFns (Rf p) f (s p))) z := by
  have := (evOk_transport (nfkEquiv f).toEquiv G
    (fun p _ ↦ nfkFns (Rf p) f (s p)) ((nfkEquiv f).symm z)).mpr
    (nfk_evOk G Rf f s _ h)
  simpa using this

end VerifiedRisch
