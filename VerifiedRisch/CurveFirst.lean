import VerifiedRisch.CurveAuto
import VerifiedRisch.ExtHalt

/-!
# The curve search: the built certificate first, then the exhaustive search

`decideFirst f P0 N` checks the certificate built by `autoCertK` (not proved to exist) and, if it
does not pass, runs the exhaustive search over the first `N` certificates (`decideEnumKW`). Only
the proved checker `CertK.runW` decides, so the guarantees are those of the exhaustive search:

* `decideFirst_mono`: once it answers, a larger bound gives the same answer;
* `decideFirst_decides`: for every large bound it answers, correctly, with the witness's origin.

The same for the bound on the residues in the Risch equation: `brBound` checks branch data built
by `autoBrK` and otherwise runs the field-extension loop (`Puis.extRun`, proved to halt and to
answer valid branch data); `brBound_spec` says it comes from valid branch data.
-/

open Polynomial IntermediateField Differential

namespace CurveNF

open CPoly Sup NFC Curves

variable (f : CPoly ℚ) [Fact (Irreducible (toPoly f))]

/-- The answer of the built certificate, if it passes the check. -/
def autoAns (P0 : CurveProb (NF f)) : Option (Option CurveWK) :=
  (autoCertK f P0).bind (CertK.runW f P0)

/-- **The search**: the built certificate, then the first `N` certificates. -/
def decideFirst (P0 : CurveProb (NF f)) (N : ℕ) : Option (Option CurveWK) :=
  match autoAns f P0 with
  | some o => some o
  | none => decideEnumKW f P0 N

/-- Once the exhaustive search answers, a larger bound gives the same answer. -/
lemma decideEnumKW_mono {P0 : CurveProb (NF f)} {N N' : ℕ} {o : Option CurveWK}
    (h : decideEnumKW f P0 N = some o) (hN : N ≤ N') : decideEnumKW f P0 N' = some o := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hN
  unfold decideEnumKW at h ⊢
  rw [List.range_add, List.findSome?_append, h]
  rfl

/-- Once the search answers, a larger bound gives the same answer. -/
lemma decideFirst_mono {P0 : CurveProb (NF f)} {N N' : ℕ} {o : Option CurveWK}
    (h : decideFirst f P0 N = some o) (hN : N ≤ N') : decideFirst f P0 N' = some o := by
  unfold decideFirst at h ⊢
  cases ha : autoAns f P0 with
  | some o' => rw [ha] at h; exact h
  | none => rw [ha] at h; exact decideEnumKW_mono f h hN

section Valid

universe u

variable {Kc E : Type u} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc] [Differential E]
variable [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E] [IsAlgClosed Kc]

/-- **The search halts and decides**: for every large bound it answers; the answer is a witness
exactly when there is an elementary integral, and a witness comes from the checker. -/
theorem decideFirst_decides (hC : ∀ c : Kc, c′ = 0) (S : CurveData Kc E) (hx : S.x′ = 1)
    (hgen : ∀ z : E, z ∈ Kc⟮S.x⟯⟮S.y⟯) (P0 : CurveProb (NF f)) (hS : P0.shapeOK = true)
    (ιc : NF f →+* Kc) (hSF : S.F = (toB P0.Fc).map (mapRingHom ιc)) :
    ∃ N₀, ∀ N, N₀ ≤ N → ∃ o, decideFirst f P0 N = some o ∧
      (HasElementaryIntegral ((S.fE P0 ιc : Kc⟮S.x⟯⟮S.y⟯) : E) ↔ o.isSome) ∧
      ∀ V, o = some V → V.Src f P0 := by
  cases ha : autoAns f P0 with
  | none =>
    obtain ⟨N₀, h⟩ := decideEnumKW_decides f hC S hx hgen P0 hS ιc hSF
    refine ⟨N₀, fun N hN ↦ ?_⟩
    obtain ⟨o, ho, h2⟩ := h N hN
    exact ⟨o, by unfold decideFirst; rw [ha]; exact ho, h2⟩
  | some o =>
    refine ⟨0, fun N _ ↦ ⟨o, by unfold decideFirst; rw [ha], ?_, ?_⟩⟩
    · obtain ⟨c, -, hc⟩ := Option.bind_eq_some_iff.mp ha
      have hrun : c.run f P0 = some o.isSome := by
        rw [← CertK.runW_isSome, hc]; rfl
      exact CertK.run_spec f hC S hx hgen P0 ιc hSF c _ hrun
    · intro V hV
      obtain ⟨c, -, hc⟩ := Option.bind_eq_some_iff.mp ha
      exact CertK.runW_src f P0 c V (by rw [hc, hV])

end Valid

/-- The loop's answer at the least fuel where it answers (`Puis.extRun_halts`). -/
def brAns (P0 : CurveProb (NF f)) (hS : P0.shapeOK = true) : Puis.ExtAns :=
  (Puis.extRun f P0 hS (Nat.find (Puis.extRun_halts f P0 hS))).get
    (Nat.find_spec (Puis.extRun_halts f P0 hS))

/-- **The bound**: from the built branch data if they pass the check, else from the branch data of
the field-extension loop. -/
def brBound (P0 : CurveProb (NF f)) (hS : P0.shapeOK = true) : ℕ :=
  match (autoBrK f P0).bind (BrK.run f P0) with
  | some m => m
  | none =>
    let a := brAns f P0 hS
    haveI : Fact (Irreducible (toPoly a.1)) := ⟨Kron.irredQ_sound _ a.2.1⟩
    resBound a.1 (P0.baseChange (embC f a.1
      (Puis.extRun_valid f P0 hS (Option.some_get _).symm).fst) P0.k a.2.2.2.1 a.2.2.2.2)

theorem brBound_spec (P0 : CurveProb (NF f)) (hS : P0.shapeOK = true) :
    ∃ (M : CPoly ℚ) (hM : Kron.irredQ M = true),
      haveI : Fact (Irreducible (toPoly M)) := ⟨Kron.irredQ_sound M hM⟩
      ∃ (r : NF M) (hr : aeval r (toPoly f) = 0) (pts : List (NF M × BranchCert (NF M)))
        (inf : BranchCert (NF M)), (P0.baseChange (embC f M hr) P0.k pts inf).valid = true ∧
        brBound f P0 hS = resBound M (P0.baseChange (embC f M hr) P0.k pts inf) := by
  unfold brBound
  split
  · rename_i m hm
    obtain ⟨⟨⟨M, hM⟩, r, pts, inf⟩, -, hc⟩ := Option.bind_eq_some_iff.mp hm
    have : Fact (Irreducible (toPoly M)) := ⟨Kron.irredQ_sound _ hM⟩
    unfold BrK.run at hc
    split_ifs at hc with hr0
    dsimp only at hc
    split_ifs at hc with hv
    exact ⟨M, hM, r, (by rwa [EllQuad.evalQK_eq] at hr0), pts, inf, hv, (Option.some.inj hc).symm⟩
  · have h := Puis.extRun_valid f P0 hS (Option.some_get (Nat.find_spec (Puis.extRun_halts f P0 hS))).symm
    exact ⟨_, (brAns f P0 hS).2.1, _, h.fst, _, _, h.snd, rfl⟩

end CurveNF
