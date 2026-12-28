import VerifiedRisch.ExtInt
import VerifiedRisch.LdrBasic

/-!
# Specifications along an isomorphism of differential fields

`IntSpec` and `LogDerivRelSpec` move along an isomorphism `e : K ≃+* L` that commutes with the derivations, with codes translated by a function that computes
`e` (`IntSpec.transport`, `LogDerivRelSpec.transport`).
-/

open Polynomial Differential

namespace VerifiedRisch

universe u

variable {K L : Type u} [Field K] [Differential K] [Field L] [Differential L] (e : K ≃+* L) (he : ∀ x, e x′ = (e x)′)

lemma GPoly.toPoly_map_code {α β : Type*} {O : COps α} {Q : COps β} (M : CField α K O) (N : CField β L Q) {φ : α → β}
    (h : ∀ a, N.sem (φ a) = e (M.sem a)) (p : GPoly α) : GPoly.toPoly N (p.map φ) = (GPoly.toPoly M p).map (e : K →+* L) := by
  induction p with
  | nil => simp
  | cons a p ih => simp [GPoly.toPoly_cons, h, ih]

include he in
lemma deriv_symm (y : L) : e.symm y′ = (e.symm y)′ := e.injective (by rw [he, e.apply_symm_apply, e.apply_symm_apply])

include he in
lemma IsEC.transport {h : K} (H : IsEC K h) : IsEC L (e h) := by
  obtain ⟨G, l, hl, rfl⟩ := H
  refine ⟨e G, l.map fun x ↦ (e x.1, e x.2), fun y hy ↦ ?_, ?_⟩
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
    exact ⟨by rw [← he, (hl x hx).1, map_zero], (map_ne_zero_iff e e.injective).2 (hl x hx).2⟩
  · rw [map_add, he, map_list_sum, List.map_map, List.map_map]
    congr 2
    refine List.map_congr_left fun x _ ↦ ?_
    simp only [Function.comp_apply, map_mul, Differential.logDeriv, map_div₀, he]

variable [CharZero K]

include he in
lemma hasElementaryIntegral_transport {f : K} (h : HasElementaryIntegral f) : HasElementaryIntegral (e f) := by
  let _ : Algebra K L := (e : K →+* L).toAlgebra
  have : DifferentialAlgebra K L := ⟨fun x ↦ (he x).symm⟩
  exact h.over_ext L

variable [CharZero L]

include he in
theorem IntSpec.transport {α β : Type*} {sem : α → K} {tp : GPoly α → K[X]} {sem' : β → L} {tp' : GPoly β → L[X]} {φ : α → β}
    (h1 : ∀ a, sem' (φ a) = e (sem a)) (h2 : ∀ p : GPoly α, tp' (p.map φ) = (tp p).map (e : K →+* L)) {f : K} {r : IntResult α}
    (h : IntSpec sem tp f r) : IntSpec sem' tp' (e f) (r.map φ) := by
  let _ : Algebra K L := (e : K →+* L).toAlgebra
  have : DifferentialAlgebra K L := ⟨fun x ↦ (he x).symm⟩
  cases r with
  | nonElem => exact fun h' ↦ h (by simpa using hasElementaryIntegral_transport e.symm (deriv_symm e he) h')
  | elem g logs =>
    rw [IntSpec] at h
    rw [IntResult.map, IntSpec, List.map_map, h1]
    have := holds_map (L := L) h
    rw [List.map_map] at this
    change Holds (algebraMap K L f) (algebraMap K L (sem g)) _
    convert this using 2
    funext l
    simp only [Function.comp_apply, h2, LogPoly.mapAlg]
    rfl

omit [Differential K] [Differential L] in
lemma combo_transport (cs : List ℚ) (ws : List K) : e (combo (cs.map fun c : ℚ ↦ (c : K)) ws) = combo (cs.map fun c : ℚ ↦ (c : L)) (ws.map e) := by
  rw [combo, combo, map_list_sum, List.map_zipWith, List.zipWith_map_left, List.zipWith_map]
  simp

include he in
lemma IsLogDerivRel.transport {f : K} {ws : List K} {n : ℤ} {cs : List ℚ} {v : K} (h : IsLogDerivRel f ws n cs v) :
    IsLogDerivRel (e f) (ws.map e) n cs (e v) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨h1, by simpa using h2, (map_ne_zero_iff e e.injective).2 h3, ?_⟩
  have := congrArg e h4
  rw [map_mul, map_intCast, map_add, combo_transport] at this
  rw [this, Differential.logDeriv, Differential.logDeriv, map_div₀, he]

include he in
theorem LogDerivRelSpec.transport {f : K} {ws : List K} {r : Option (ℤ × List ℚ × K)} (h : LogDerivRelSpec f ws r) :
    LogDerivRelSpec (e f) (ws.map e) (r.map fun r ↦ (r.1, r.2.1, e r.2.2)) := by
  cases r with
  | some r => exact IsLogDerivRel.transport e he h
  | none =>
    intro n cs v hv
    have := hv.transport e.symm (deriv_symm e he)
    rw [List.map_map, show (e.symm : L → K) ∘ e = id from funext e.symm_apply_apply, List.map_id, e.symm_apply_apply] at this
    exact h n cs _ this

end VerifiedRisch
