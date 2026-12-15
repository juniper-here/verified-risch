import VerifiedRisch.ExtBound
import VerifiedRisch.RemKnown
import VerifiedRisch.CurveDecide
import RischTragerBronstein.Algebraic.NFSplit

/-!
# The field-extension loop

For a curve problem `P0` over `K = ℚ[θ]/(f)`, `extLoop` works over number fields `ℚ[γ]/(M)` that
contain a root `r` of `f`: it builds the branch data of `P0` there (`certsOf`), and when a
polynomial `g` does not split it adjoins a root of the part of `g` without roots in the field
(`remK`, `extStep`) and carries `r` into the new field (`nextRoot`).

* `nextRoot_sound`, `nextRoot_ne_none`: the image of `r` under an embedding of the old field
  under which the adjoined polynomial has a root;
* `extStart_sound`: the first field contains a root of `f`;
* **`extRun_valid`**: an answer is valid branch data.
-/

open Polynomial

namespace Puis

open CPoly Sup NFC Curves

set_option linter.unusedSectionVars false

/-- A root `θ` of `M` in `ℚ[x]/(M')` under which `h` has a root, and the image of `r` under
`θ ↦`: an embedding of the old field that the new field extends. -/
def nextRoot (M M' : CPoly ℚ) [Fact (Irreducible (toPoly M'))] (h : CPoly (NF M)) (r : NF M) :
    Option (NF M') :=
  ((rootsIn M' (EllQuad.liftK (K := NF M') M)).getD []).findSome? fun θ ↦
    if ((rootsIn M' (h.map fun c ↦ EllQuad.evalQK c.1 θ)).getD []).isEmpty then none
    else some (EllQuad.evalQK r.1 θ)

section Next

variable (M M' : CPoly ℚ) [Fact (Irreducible (toPoly M))] [Fact (Irreducible (toPoly M'))]

lemma squarefree_liftK : Squarefree (toPoly (EllQuad.liftK (K := NF M') M)) := by
  rw [EllQuad.toPoly_liftK]
  exact ((Fact.out : Irreducible (toPoly M)).separable.map).squarefree

lemma nextRoot_sound {h : CPoly (NF M)} {r : NF M} {r' : NF M'} (hn : nextRoot M M' h r = some r') :
    ∃ (θ : NF M') (hθ : aeval θ (toPoly M) = 0) (α : NF M'),
      ((toPoly h).map (emb M M' hθ)).eval α = 0 ∧ r' = emb M M' hθ r := by
  obtain ⟨θ, hθl, hθ⟩ := List.exists_of_findSome?_eq_some hn
  have hθ0 : aeval θ (toPoly M) = 0 := by
    rcases e : rootsIn M' (EllQuad.liftK (K := NF M') M) with _ | rs
    · rw [e] at hθl; simp at hθl
    · rw [e, Option.getD_some] at hθl
      have := rootsIn_sound M' _ e θ hθl
      rwa [EllQuad.toPoly_liftK, eval_map_algebraMap] at this
  refine ⟨θ, hθ0, ?_⟩
  split_ifs at hθ with hemp
  rcases e : rootsIn M' (h.map fun c ↦ EllQuad.evalQK c.1 θ) with _ | rs
  · rw [e] at hemp; simp at hemp
  rw [e, Option.getD_some] at hemp
  obtain ⟨α, hα⟩ := List.exists_mem_of_ne_nil rs (by simpa using hemp)
  refine ⟨α, ?_, ?_⟩
  · rw [map_emb_eq M M' hθ0]
    exact rootsIn_sound M' _ e α hα
  · rw [emb_apply]; exact (Option.some.inj hθ).symm

lemma nextRoot_ne_none {h : CPoly (NF M)} (hsq : Squarefree (toPoly h)) (r : NF M)
    {θ' : NF M'} (hθ' : aeval θ' (toPoly M) = 0) {α' : NF M'}
    (hα' : ((toPoly h).map (emb M M' hθ')).eval α' = 0) : nextRoot M M' h r ≠ none := by
  obtain ⟨rs, hrs, hc⟩ := rootsIn_complete M' _ (squarefree_liftK M M')
  have hθm : θ' ∈ rs := hc θ' (by rw [EllQuad.toPoly_liftK, eval_map_algebraMap]; exact hθ')
  have hsq' : Squarefree (toPoly (h.map fun c ↦ EllQuad.evalQK c.1 θ')) := by
    rw [show (h.map fun c ↦ EllQuad.evalQK c.1 θ') = h.map (evK M M' θ') from rfl,
      ← map_emb_eq M M' hθ']
    exact ((PerfectField.separable_iff_squarefree.mpr hsq).map).squarefree
  obtain ⟨rs2, hrs2, hc2⟩ := rootsIn_complete M' _ hsq'
  have hα2 : α' ∈ rs2 := hc2 α' (by
    rw [show (h.map fun c ↦ EllQuad.evalQK c.1 θ') = h.map (evK M M' θ') from rfl,
      ← map_emb_eq M M' hθ']; exact hα')
  unfold nextRoot
  rw [hrs, Option.getD_some, Ne, List.findSome?_eq_none_iff]
  intro hall
  have := hall θ' hθm
  rw [hrs2, Option.getD_some] at this
  simp [List.isEmpty_iff, List.ne_nil_of_mem hα2] at this

end Next

section Loop

variable (f : CPoly ℚ) [Fact (Irreducible (toPoly f))]

/-- A placeholder certificate (`certsOf` reads neither `pts` nor `inf`). -/
def dfltCert {F : Type*} : BranchCert F := ⟨1, [], 0⟩

/-- The answer: a field `ℚ[γ]/(M)`, a root of `f` in it, and branch data. -/
abbrev ExtAns := Σ M : CPoly ℚ, Σ' _ : Kron.irredQ M = true,
  NF M × List (NF M × BranchCert (NF M)) × BranchCert (NF M)

/-- **The loop** (fuel first): branch data over `ℚ[γ]/(M)`, or a larger field. -/
def extLoop (P0 : CurveProb (NF f)) (hS : P0.shapeOK = true) :
    ℕ → (M : CPoly ℚ) → Kron.irredQ M = true → NF M → Option ExtAns
  | 0, _, _, _ => none
  | fuel + 1, M, hM, r =>
    haveI : Fact (Irreducible (toPoly M)) := ⟨Kron.irredQ_sound M hM⟩
    if hr : EllQuad.evalQK f r = 0 then
      match certsOf (rmNF M) (P0.baseChange (CurveNF.embC f M (r := r)
          (by rwa [EllQuad.evalQK_eq] at hr)) P0.k [] dfltCert)
          (shapeOK_baseChange _ P0 hS _ _) (rmNF_spec M) with
      | .ok (pts, inf) => some ⟨M, hM, r, pts, inf⟩
      | .error g =>
        match NFC.extStep M (remK (rootsIn M) g) with
        | none => none
        | some ⟨M', hM'⟩ =>
          haveI : Fact (Irreducible (toPoly M')) := ⟨Kron.irredQ_sound M' hM'⟩
          match nextRoot M M' (remK (rootsIn M) g) r with
          | none => none
          | some r' => extLoop P0 hS fuel M' hM' r'
    else none

/-- `ℚ` as a number field. -/
instance factQ : Fact (Irreducible (toPoly ([0, 1] : CPoly ℚ))) :=
  ⟨Kron.irredQ_sound _ NFC.irredQ_X⟩

/-- **The first field**: `K` itself when `irredQ` accepts `f`, else a field with a root of `f`. -/
def extStart : Option (Σ M : CPoly ℚ, Σ' _ : Kron.irredQ M = true, NF M) :=
  if hf : Kron.irredQ f = true then some ⟨f, hf, gen f⟩ else
  match NFC.extStep [0, 1] (EllQuad.liftK (K := NF [0, 1]) f) with
  | none => none
  | some ⟨M, hM⟩ =>
    haveI : Fact (Irreducible (toPoly M)) := ⟨Kron.irredQ_sound M hM⟩
    ((rootsIn M (EllQuad.liftK (K := NF M) f)).getD []).head?.map fun r ↦ ⟨M, hM, r⟩

/-- The loop from the first field. -/
def extRun (P0 : CurveProb (NF f)) (hS : P0.shapeOK = true) (fuel : ℕ) : Option ExtAns :=
  (extStart f).bind fun s ↦ extLoop f P0 hS fuel s.1 s.2.1 s.2.2

/-- **The loop's answer is valid branch data.** -/
theorem extLoop_valid (P0 : CurveProb (NF f)) (hS : P0.shapeOK = true) :
    ∀ (fuel : ℕ) (M : CPoly ℚ) (hM : Kron.irredQ M = true) (r : NF M) (a : ExtAns),
      extLoop f P0 hS fuel M hM r = some a →
      haveI : Fact (Irreducible (toPoly a.1)) := ⟨Kron.irredQ_sound _ a.2.1⟩
      ∃ hr : aeval a.2.2.1 (toPoly f) = 0,
        (P0.baseChange (CurveNF.embC f a.1 hr) P0.k a.2.2.2.1 a.2.2.2.2).valid = true
  | 0, _, _, _, _, h => by cases h
  | fuel + 1, M, hM, r, a, h => by
    have : Fact (Irreducible (toPoly M)) := ⟨Kron.irredQ_sound M hM⟩
    unfold extLoop at h
    split_ifs at h with hr
    split at h
    · rename_i pts inf hc
      obtain rfl := (Option.some.inj h).symm
      have hv := certsOf_valid (rmNF_spec M) hc
      exact ⟨(by rwa [EllQuad.evalQK_eq] at hr), hv⟩
    · split at h
      · cases h
      · split at h
        · cases h
        · exact extLoop_valid P0 hS fuel _ _ _ a h

theorem extRun_valid (P0 : CurveProb (NF f)) (hS : P0.shapeOK = true) {fuel : ℕ} {a : ExtAns}
    (h : extRun f P0 hS fuel = some a) :
    haveI : Fact (Irreducible (toPoly a.1)) := ⟨Kron.irredQ_sound _ a.2.1⟩
    ∃ hr : aeval a.2.2.1 (toPoly f) = 0,
      (P0.baseChange (CurveNF.embC f a.1 hr) P0.k a.2.2.2.1 a.2.2.2.2).valid = true := by
  obtain ⟨s, -, hs⟩ := Option.bind_eq_some_iff.mp h
  exact extLoop_valid f P0 hS _ _ _ _ a hs

end Loop

end Puis
