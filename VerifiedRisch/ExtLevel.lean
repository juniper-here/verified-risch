import VerifiedRisch.AlgLdr
import VerifiedRisch.ExtTransport
import VerifiedRisch.FactorAlg
import VerifiedRisch.PrdeAlg
import VerifiedRisch.SolSpanBase

/-!
# Levels with procedures for all their finite extensions

`ExtOps`: factors over `K`, and the parametric Risch equation, integration and the logarithmic derivative test over every finite extension `K[y]/(F)`.
`ExtSpec` says what they do, on the extensions in a set `A`: those for which covering logarithms are known. This is what the recursion on towers with
roots carries. A root over a level (`ExtOps.alg`, `ExtSpec.alg`): an extension of an
extension is an extension of `K`, by a primitive element. `algField`: the extension as a field for the Risch algorithm.
-/

open Polynomial Differential

namespace VerifiedRisch

section Code

variable {α : Type*}

/-- Procedures for the finite extensions `K[y]/(F)` of a field `K`. -/
structure ExtOps (α : Type*) where
  /-- Factors over `K`. -/
  fac : GPoly α → List (GPoly α)
  /-- The equation `z′ + a z = Σ cⱼ bⱼ` over `K[y]/(F)`. -/
  sol : GPoly α → GPoly α → List (GPoly α) → List (List α × GPoly α)
  /-- Integration over `K[y]/(F)`. -/
  int : GPoly α → GPoly α → IntResult (GPoly α)
  /-- The logarithmic derivative test over `K[y]/(F)`. -/
  ldr : GPoly α → GPoly α → List (GPoly α) → Option (ℤ × List ℚ × GPoly α)

/-- The Risch algorithm's procedures over `K[y]/(F)`. -/
def algOps (P : RischOps α) (X : ExtOps α) (Fc : GPoly α) : RischOps (GPoly α) where
  O := P.O.algExt Fc
  integrate := X.int Fc
  prde a bs := let S := X.sol Fc a bs; (S.map Prod.snd, solRows P.O Fc bs.length S)
  logDerivRel := X.ldr Fc
  intRoots := algIntRoots P Fc
  ratRoots := algRatRoots P Fc
  ratNull := algRatNull P Fc
  cRoots := algCRoots P Fc

/-- The procedures over the extensions of `K[y]/(F)`. -/
def ExtOps.alg (O : COps α) (X : ExtOps α) (Fc : GPoly α) : ExtOps (GPoly α) where
  fac := facAlg O X.fac Fc
  sol := algSol O X.sol Fc
  int Gc f := match towerPrim O Fc Gc with
    | none => .nonElem
    | some (v, H) => (X.int H (towerDown O Fc Gc v f)).map (towerUp O Fc Gc v)
  ldr Gc f ws := match towerPrim O Fc Gc with
    | none => none
    | some (v, H) => (X.ldr H (towerDown O Fc Gc v f) (ws.map (towerDown O Fc Gc v))).map fun r ↦ (r.1, r.2.1, towerUp O Fc Gc v r.2.2)

end Code

section Spec

variable {α K : Type} [Field K] [Differential K] [CharZero K]

/-- `K[y]/(F)` has no constants besides those of `K`. -/
def NoNewAlg {O : COps α} (M : CField α K O) (Fc : GPoly α) [Fact (Irreducible (GPoly.toPoly M Fc))] [Fact (GPoly.toPoly M Fc).Monic] : Prop :=
  ∀ a : AL M Fc, a′ = 0 → a ∈ Set.range (algebraMap K (AL M Fc))

/-- The `w` for which the logarithmic derivative test is complete: `w = G′ + Σ cⱼ vⱼ′/vⱼ`, or any `w` when the derivation is zero. -/
def LdrGood (L : Type) [Field L] [Differential L] (w : L) : Prop := (∀ x : L, x′ = 0) ∨ IsEC L w

/-- The extensions of `K[y]/(F)` that are in `A` as extensions of `K`, by the primitive element of `towerPrim`. -/
def algSet (O : COps α) (A : GPoly α → Prop) (Fc : GPoly α) (Gc : GPoly (GPoly α)) : Prop := ∀ v H, towerPrim O Fc Gc = some (v, H) → A H

section Good

variable {L L' : Type} [Field L] [CharZero L] [Differential L] [Field L'] [Differential L']

lemma LdrGood.add {a b : L} : LdrGood L a → LdrGood L b → LdrGood L (a + b)
  | .inl h, _ => .inl h
  | _, .inl h => .inl h
  | .inr h, .inr h' => .inr (isEC_add h h')

lemma LdrGood.csmul (c : L) {a : L} (hc : c′ = 0) (h : LdrGood L a) : LdrGood L (c * a) := h.imp_right (isEC_csmul c hc)

omit [CharZero L] in
lemma LdrGood.transport (e : L ≃+* L') (he : ∀ x, e x′ = (e x)′) {a : L} (h : LdrGood L a) : LdrGood L' (e a) :=
  h.imp (fun h x ↦ by rw [← e.apply_symm_apply x, ← he, h, map_zero]) (IsEC.transport e he)

end Good

/-- **The specification of `ExtOps`**: integration and the logarithmic derivative test are right on the extensions `K[y]/(F)` with `A F`. -/
structure ExtSpec {P : RischOps α} (R : RischField K P) (X : ExtOps α) (A : GPoly α → Prop) : Prop where
  good : ∀ a : K, LdrGood K a → R.ldrOk a
  fac : FacCl R.M X.fac
  sol : PrdeCl R.M X.sol
  int : ∀ (Fc : GPoly α) [Fact (Irreducible (GPoly.toPoly R.M Fc))] [Fact (GPoly.toPoly R.M Fc).Monic], A Fc → NoNewAlg R.M Fc → ∀ f,
    IntSpec (algM R.M Fc).sem (GPoly.toPoly (algM R.M Fc)) ((algM R.M Fc).sem f) (X.int Fc f)
  ldr : ∀ (Fc : GPoly α) [Fact (Irreducible (GPoly.toPoly R.M Fc))] [Fact (GPoly.toPoly R.M Fc).Monic], A Fc → NoNewAlg R.M Fc → ∀ f ws,
    (∀ w ∈ ws, LdrGood (AL R.M Fc) ((algM R.M Fc).sem w)) → LogDerivRelSpec ((algM R.M Fc).sem f) (ws.map (algM R.M Fc).sem)
      ((X.ldr Fc f ws).map fun r ↦ (r.1, r.2.1, (algM R.M Fc).sem r.2.2))

variable {P : RischOps α} (R : RischField K P) {X : ExtOps α} {A : GPoly α → Prop} (hX : ExtSpec R X A) (Fc : GPoly α) [Fact (Irreducible (GPoly.toPoly R.M Fc))]
  [Fact (GPoly.toPoly R.M Fc).Monic] (hA : A Fc) (hF : NoNewAlg R.M Fc)

/-- **The extension `K[y]/(F)` as a field for the Risch algorithm.** -/
noncomputable def algField : RischField (AL R.M Fc) (algOps P X Fc) where
  M := algM R.M Fc
  integrate_spec := hX.int Fc hA hF
  prde_spec a bs := prdeSpec_of_solSpan R.M Fc hF a bs _ (hX.sol Fc a bs)
  ldrOk := LdrGood (AL R.M Fc)
  ldrOk_add _ _ := LdrGood.add
  ldrOk_csmul c _ := LdrGood.csmul c
  ldrOk_deriv g := .inr (isEC_deriv g)
  ldrOk_logDeriv v := .inr (isEC_logDeriv v)
  logDerivRel_spec := hX.ldr Fc hA hF
  intRoots_spec := algIntRoots_spec R Fc hF
  ratRoots_spec := algRatRoots_spec R Fc
  ratNull_spec := algRatNull_spec R Fc
  cRoots_spec := algCRoots_spec R Fc hF

include hF in
/-- Constants of an extension of `K[y]/(F)`. -/
lemma noNewAlg_tower {Gc : GPoly (GPoly α)} [Fact (Irreducible (GPoly.toPoly (algM R.M Fc) Gc))] [Fact (GPoly.toPoly (algM R.M Fc) Gc).Monic]
    (hG : NoNewAlg (algM R.M Fc) Gc) {H : GPoly α} [Fact (Irreducible (GPoly.toPoly R.M H))] [Fact (GPoly.toPoly R.M H).Monic]
    (e : AL R.M H ≃ₐ[K] AL (algM R.M Fc) Gc) (he : ∀ x, e x′ = (e x)′) : NoNewAlg R.M H := fun a ha ↦ by
  obtain ⟨b, hb⟩ := hG (e a) (by rw [← he, ha, map_zero])
  obtain ⟨c, rfl⟩ := hF b ((algebraMap (AL R.M Fc) (AL (algM R.M Fc) Gc)).injective (by
    rw [← deriv_algebraMap, hb, ← he, ha, map_zero, map_zero]))
  exact ⟨c, e.injective (by rw [AlgEquiv.commutes, ← hb, ← IsScalarTower.algebraMap_apply])⟩

omit hA in
include hX hF in
lemma alg_int_spec (Gc : GPoly (GPoly α)) [Fact (Irreducible (GPoly.toPoly (algM R.M Fc) Gc))] [Fact (GPoly.toPoly (algM R.M Fc) Gc).Monic]
    (hH : algSet P.O A Fc Gc) (hG : NoNewAlg (algM R.M Fc) Gc) (f : GPoly (GPoly α)) :
    IntSpec (algM (algM R.M Fc) Gc).sem (GPoly.toPoly (algM (algM R.M Fc) Gc)) ((algM (algM R.M Fc) Gc).sem f) ((X.alg P.O Fc).int Gc f) := by
  obtain ⟨v, H, hp, h1, h2, e, he, hup, hdown⟩ := tower_iso R.M Fc Gc
  have h := (hX.int H (hH v H hp) (noNewAlg_tower R Fc hF hG e he) (towerDown P.O Fc Gc v f)).transport (e : AL R.M H ≃+* _) he
    (sem' := (algM (algM R.M Fc) Gc).sem) (tp' := GPoly.toPoly (algM (algM R.M Fc) Gc)) (φ := towerUp P.O Fc Gc v) hup
    (toPoly_map_hom (algM R.M H) _ ((e : AL R.M H ≃+* AL (algM R.M Fc) Gc) : AL R.M H →+* AL (algM R.M Fc) Gc) hup)
  have h3 : (X.alg P.O Fc).int Gc f = (X.int H (towerDown P.O Fc Gc v f)).map (towerUp P.O Fc Gc v) := by
    simp only [ExtOps.alg, hp]
  rw [h3, ← hdown f]
  exact h

omit hA in
include hX hF in
lemma alg_ldr_spec (Gc : GPoly (GPoly α)) [Fact (Irreducible (GPoly.toPoly (algM R.M Fc) Gc))] [Fact (GPoly.toPoly (algM R.M Fc) Gc).Monic]
    (hH : algSet P.O A Fc Gc) (hG : NoNewAlg (algM R.M Fc) Gc) (f : GPoly (GPoly α)) (ws : List (GPoly (GPoly α)))
    (hws : ∀ w ∈ ws, LdrGood (AL (algM R.M Fc) Gc) ((algM (algM R.M Fc) Gc).sem w)) :
    LogDerivRelSpec ((algM (algM R.M Fc) Gc).sem f) (ws.map (algM (algM R.M Fc) Gc).sem)
      (((X.alg P.O Fc).ldr Gc f ws).map fun r ↦ (r.1, r.2.1, (algM (algM R.M Fc) Gc).sem r.2.2)) := by
  obtain ⟨v, H, hp, h1, h2, e, he, hup, hdown⟩ := tower_iso R.M Fc Gc
  have h0 := hX.ldr H (hH v H hp) (noNewAlg_tower R Fc hF hG e he) (towerDown P.O Fc Gc v f) (ws.map (towerDown P.O Fc Gc v)) fun w hw' ↦ by
    obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hw'
    have := (hws w hw).transport (e : AL R.M H ≃+* _).symm (deriv_symm _ he)
    rw [← hdown w] at this
    simpa using this
  have h := LogDerivRelSpec.transport (K := AL R.M H) (L := AL (algM R.M Fc) Gc) (e : AL R.M H ≃+* AL (algM R.M Fc) Gc) he h0
  have h3 : (X.alg P.O Fc).ldr Gc f ws = (X.ldr H (towerDown P.O Fc Gc v f) (ws.map (towerDown P.O Fc Gc v))).map fun r ↦
      (r.1, r.2.1, towerUp P.O Fc Gc v r.2.2) := by
    simp only [ExtOps.alg, hp]
  have h4 : ws.map (algM (algM R.M Fc) Gc).sem = ((ws.map (towerDown P.O Fc Gc v)).map (algM R.M H).sem).map e := by
    rw [List.map_map, List.map_map]
    exact List.map_congr_left fun w _ ↦ (hdown w).symm
  rw [h3, Option.map_map, ← hdown f, h4]
  rw [Option.map_map] at h
  simp only [Function.comp_def, hup]
  exact h

/-- **A root over a level**: the procedures for the finite extensions of `K[y]/(F)`. -/
theorem ExtSpec.alg : ExtSpec (algField R hX Fc hA hF) (X.alg P.O Fc) (algSet P.O A Fc) where
  good _ h := h
  fac := facAlg_spec R.M hX.fac Fc
  sol := algSol_spec R.M hX.sol Fc hF
  int := alg_int_spec R hX Fc hF
  ldr := alg_ldr_spec R hX Fc hF

end Spec

end VerifiedRisch
