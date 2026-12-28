import VerifiedRisch.R2DerivSolve
import VerifiedRisch.ParSpan
import VerifiedRisch.ConstNull

/-!
# `Z′ = Σ xⱼ gⱼ` for unknown constants `xⱼ` on a curve over a level

`derivSolve` fixes `c₀ = 1`. Here the constants are unknown: `derivSpan` runs `rdeAuto` with `f = 0`, takes a basis of the constant
solutions of its conditions (`constNull`) and cuts the vectors to the first `gs.length` entries, the constants of the `gⱼ`
(`spanSpec_take`): the `x` with `Σ xⱼ gⱼ` a derivative in `L` are exactly the constant combinations (`derivSpan_spec`).
-/

open Polynomial Differential

set_option linter.unusedSectionVars false

namespace VerifiedRisch.R2

open GPoly Ech

/-- A basis of the constants `x` for which `Σ xⱼ gⱼ` has an antiderivative in `L`. -/
def derivSpan {α : Type*} (n : ℕ) (fs : Row α) (P : RischOps α)
    (orc : ℕ → Row α → Ord α → List ℤ → α → List (List α) → List (List α) × List (List α))
    (exp : Bool) (η : α) (gs : List (El α)) : List (List α) :=
  match normBasis P.O n fs with
  | none => []
  | some (o, e) =>
    let r := rdeAuto n fs P (orc n fs o e) exp η o e ([], [P.O.one]) gs
    (constNull P.O (stWidth P.O gs.length r.2) r.2.rows).map (List.take gs.length)


section Spec

variable (T : XLevel) {L : Type} [Field L] [Differential L] [Algebra T.K[X] L]
  [FaithfulSMul T.K[X] L] [Algebra T.K L] [IsScalarTower T.K T.K[X] L]
  (F : Type) [Field F] [Algebra T.K[X] F] [IsFractionRing T.K[X] F] [Algebra F L]
  [IsScalarTower T.K[X] F L] [Algebra.IsSeparable F L] [FiniteDimensional F L]
  {θ : L} {k : ℕ}

local notation "tp" => GPoly.toPoly T.R.M

include F in
/-- **`derivSpan` spans the constants `x` for which `Σ xⱼ gⱼ` is a derivative.** -/
theorem derivSpan_spec {fs : Row T.α} (S : Setup T.R.M θ k fs)
    (hsp : ⊤ ≤ Submodule.span F (Set.range fun i : Fin (k + 1) ↦ θ ^ (i : ℕ)))
    (exp : Bool) (η : T.α)
    (hD : ∀ p : T.K[X], (algebraMap T.K[X] L p)′ =
      algebraMap T.K[X] L (implicitDeriv (tp (ktW T.P.O exp η)) p))
    (hW : NoNewConst (tp (ktW T.P.O exp η)))
    (hηok : exp = true → T.R.ldrOk (T.R.M.sem η))
    (gs : List (El T.α)) (hgs : ∀ g ∈ gs, ElOk T.R.M k g) :
    SpanSpec T.R.M gs.length (fun x ↦ ∃ Z : L, Z′ = ∑ m ∈ Finset.range gs.length,
        algebraMap T.K[X] L (C (x m)) * esem T.R.M θ k (gs.getD m ([], [])))
      (derivSpan (k + 1) fs T.P (T.orc exp η) exp η gs) := by
  have : NzUnit T.K L := nzUnit_field
  have hinv := invOk_of_sep T.R.M F S
  obtain ⟨o, e, hnb, hd, -, ⟨hl, hs⟩, -, hli, -⟩ := normBasis_spec F S hsp
  have hfr : tp ([T.P.O.one] : GPoly T.α) ≠ 0 := by simp [T.R.M.sem_one]
  unfold derivSpan
  rw [hnb]
  simp only
  set r := rdeAuto (k + 1) fs T.P (T.orc exp η (k + 1) fs o e) exp η o e ([], [T.P.O.one]) gs with hr
  set m := stWidth T.P.O gs.length r.2 with hm
  obtain ⟨k', hk'⟩ : ∃ k', m = gs.length + k' := ⟨m - gs.length, by
    have : gs.length ≤ m := le_max_left _ _
    omega⟩
  have hnull := spanSpec_null (M := T.R.M) (O := T.P.O) m r.2.rows
  rw [hk'] at hnull ⊢
  refine (spanSpec_take hnull).congr fun x hx ↦ ?_
  have hlen : ∀ ρ ∈ r.2.rows, ρ.length ≤ gs.length + k' := fun ρ hρ ↦ by
    rw [← hk']; exact rows_le_stWidth gs.length r.2 hρ
  have hrapp : ∀ ρ ∈ r.2.rows, ∀ π : ℕ → T.K,
      rapp T.R.M (gs.length + k') ρ π = VerifiedRisch.ev T.R.M ρ π := fun ρ hρ π ↦
    (VerifiedRisch.ev_eq_sum T.R.M ρ π _ (hlen ρ hρ)).symm
  constructor
  · rintro ⟨Z, hZ⟩
    obtain ⟨y, -, π, hπc, hπm, -, hπρ⟩ := XLevel.rde_complete T F S hsp exp η o e hnb
      ([], [T.P.O.one]) gs hD hW hηok hinv hgs hfr Z x hx (by simpa using hZ)
    refine ⟨fun j ↦ π (j + gs.length), fun j ↦ hπc _, fun ρ hρ ↦ ?_⟩
    rw [hrapp ρ hρ]
    have : (fun j ↦ if j < gs.length then x j else π (j - gs.length + gs.length)) = π := by
      funext j
      split_ifs with hj
      · exact (hπm j hj).symm
      · rw [Nat.sub_add_cancel (by omega)]
    rw [this]
    exact hπρ ρ hρ
  · rintro ⟨y, hy, hrows⟩
    set π : ℕ → T.K := fun j ↦ if j < gs.length then x j else y (j - gs.length) with hπdef
    have hπ : ∀ p, (π p)′ = 0 := fun p ↦ by
      by_cases hp : p < gs.length
      · simp only [hπdef, hp, ite_true]; exact hx p hp
      · simp only [hπdef, hp, ite_false]; exact hy _
    have hrows' : ∀ ρ ∈ (rdeT T.P.O (k + 1) fs (T.orc exp η (k + 1) fs o e) exp η o e
        ([], [T.P.O.one]) gs (rdeBounds (k + 1) T.P exp η o e ([], [T.P.O.one]) gs).1
        (rdeBounds (k + 1) T.P exp η o e ([], [T.P.O.one]) gs).2.1
        (rdeBounds (k + 1) T.P exp η o e ([], [T.P.O.one]) gs).2.2).2.rows,
        VerifiedRisch.ev T.R.M ρ π = 0 := fun ρ hρ ↦ by
      rw [← hrapp ρ hρ]; exact hrows ρ hρ
    obtain ⟨hQ, hZ⟩ := rdeT_sound T.R.M θ k fs (T.orc exp η (k + 1) fs o e) exp η o e
      ([], [T.P.O.one]) gs _ _ _ S.hfs S.hθ hD hinv hl hs hd hli hgs hfr π hπ hrows'
    refine ⟨stY T.R.M θ k o (rdeT T.P.O (k + 1) fs (T.orc exp η (k + 1) fs o e) exp η o e
      ([], [T.P.O.one]) gs (rdeBounds (k + 1) T.P exp η o e ([], [T.P.O.one]) gs).1
      (rdeBounds (k + 1) T.P exp η o e ([], [T.P.O.one]) gs).2.1
      (rdeBounds (k + 1) T.P exp η o e ([], [T.P.O.one]) gs).2.2).2 π /
      algebraMap T.K[X] L (tp (rdeT T.P.O (k + 1) fs (T.orc exp η (k + 1) fs o e) exp η o e
      ([], [T.P.O.one]) gs (rdeBounds (k + 1) T.P exp η o e ([], [T.P.O.one]) gs).1
      (rdeBounds (k + 1) T.P exp η o e ([], [T.P.O.one]) gs).2.1
      (rdeBounds (k + 1) T.P exp η o e ([], [T.P.O.one]) gs).2.2).1), ?_⟩
    simp only [toPoly_nil, map_zero, zero_div, zero_mul, add_zero] at hZ
    rw [hZ]
    exact Finset.sum_congr rfl fun j hj ↦ by
      rw [show π j = x j by simp only [hπdef, Finset.mem_range.1 hj, ite_true]]

end Spec

end VerifiedRisch.R2
