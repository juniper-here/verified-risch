import VerifiedRisch.ExtHaltN
import VerifiedRisch.T3LiftMargin

/-!
# N7b halting, step 4: the special points satisfy `PtsOK`

For the answer of the field loop (`extRunN`) on a problem `P0`, the problem with its points lifted
above the margin (`liftMargin`) satisfies `PlCert.PtsOK` for the roots of unity
`ζf ac = ζ ^ (nLcm pts / N_ac)`:

* `nd`: the points are distinct (`certsOf_nodup`, `extLoopN_nodup`);
* `ζ`: `pow_of_dvd` and `dvd_nLcm`;
* `M`: `liftMargin_margin`;
* `inf0`: the one hypothesis, `NoResInf P0`: no valid certificates over any field give a residue
  above infinity (what a Möbius shift at a point with `D(e) ≠ 0` provides, `resInf_mob_eq_zero`).
-/

open Polynomial

namespace Puis

open CPoly Sup NFC Curves

set_option linter.unusedSectionVars false

section Nodup

variable {F : Type*} [Field F] [DecidableEq F] [CharZero F] {rm : RootsM F}

/-- **The built points are distinct.** -/
theorem certsOf_nodup {P : CurveProb F} {hS : P.shapeOK = true} (hrm : RMSpec rm)
    {pts : List (F × BranchCert F)} {inf : BranchCert F}
    (h : certsOf rm P hS hrm = .ok (pts, inf)) : (pts.map Prod.fst).Nodup := by
  unfold certsOf at h
  rcases hL : rm (mul P.D (discRC P.Fc P.n P.k)) with _ | L <;> simp only [hL] at h
  · cases h
  rcases hp : ptsOf (fun a ↦ certAt rm P.Fc P.n a (pminFin P a) (hexFin P hS hrm a))
      (L.map Prod.fst) with e | pts' <;>
    rcases hi : certAt rm (invB P.Fc P.k (P.k * P.n)) P.n 0 (pminInf P) (hexInf P hS hrm) with
      e' | inf' <;> simp only [hp, hi] at h <;> try cases h
  obtain ⟨hpf, -⟩ := ptsOf_ok _ _ _ hp
  rw [hpf]
  exact (hrm _ L hL).1

end Nodup

section Loop

variable (f : CPoly ℚ) [Fact (Irreducible (toPoly f))]

/-- **The loop's points are distinct.** -/
theorem extLoopN_nodup (P0 : CurveProb (NF f)) (hS : P0.shapeOK = true) :
    ∀ (fuel : ℕ) (M : CPoly ℚ) (hM : Kron.irredQ M = true) (r : NF M) (a : ExtAnsN),
      extLoopN f P0 hS fuel M hM r = some a → (a.2.2.2.1.map Prod.fst).Nodup
  | 0, _, _, _, _, h => by cases h
  | fuel + 1, M, hM, r, a, h => by
    have : Fact (Irreducible (toPoly M)) := ⟨Kron.irredQ_sound M hM⟩
    unfold extLoopN at h
    split_ifs at h with hr
    split at h
    · rename_i pts inf hc
      split at h
      · cases h
      · rename_i Q hQ
        split at h
        · rename_i ζ l hl
          split_ifs at h with hpos
          obtain rfl := (Option.some.inj h).symm
          exact certsOf_nodup (rmNF_spec M) hc
        · split at h
          · cases h
          · split at h
            · cases h
            · exact extLoopN_nodup P0 hS fuel _ _ _ a h
    · split at h
      · cases h
      · split at h
        · cases h
        · exact extLoopN_nodup P0 hS fuel _ _ _ a h

/-- **No residues above infinity**, for every valid choice of branch data over every field
`ℚ[θ]/(M)` of the loop: the hypothesis of the halting theorem (a Möbius shift supplies it). -/
def NoResInf (P0 : CurveProb (NF f)) : Prop :=
  ∀ (M : CPoly ℚ) (hM : Kron.irredQ M = true),
    haveI : Fact (Irreducible (toPoly M)) := ⟨Kron.irredQ_sound M hM⟩
    ∀ (r : NF M) (hr : aeval r (toPoly f) = 0) (pts : List (NF M × BranchCert (NF M)))
      (inf : BranchCert (NF M)), (P0.baseChange (CurveNF.embC f M hr) P0.k pts inf).valid = true →
      ∀ wt ∈ inf.ys, (P0.baseChange (CurveNF.embC f M hr) P0.k pts inf).resInf wt = 0

/-- **The loop's answer satisfies `PtsOK`** after lifting above the margin. -/
theorem ptsOK_run (P0 : CurveProb (NF f)) (hS : P0.shapeOK = true) (hno : NoResInf f P0)
    {fuel : ℕ} {M : CPoly ℚ} {hM : Kron.irredQ M = true} {r : NF M}
    {pts : List (NF M × BranchCert (NF M))} {inf : BranchCert (NF M)} {ζ : NF M}
    (h : extRunN f P0 hS fuel = some ⟨M, hM, r, pts, inf, ζ⟩)
    (hr : haveI : Fact (Irreducible (toPoly M)) := ⟨Kron.irredQ_sound M hM⟩
      aeval r (toPoly f) = 0) :
    haveI : Fact (Irreducible (toPoly M)) := ⟨Kron.irredQ_sound M hM⟩
    PlCert.PtsOK (liftMargin (P0.baseChange (CurveNF.embC f M hr) P0.k pts inf))
      (fun ac ↦ ζ ^ (nLcm pts / ac.2.N)) := by
  haveI : Fact (Irreducible (toPoly M)) := ⟨Kron.irredQ_sound M hM⟩
  obtain ⟨⟨_, hv, hpos, hζ⟩, -⟩ := extRunN_valid f P0 hS h
  obtain ⟨s, -, hs⟩ := Option.bind_eq_some_iff.mp h
  have hnd := extLoopN_nodup f P0 hS _ _ _ _ _ hs
  set P := P0.baseChange (CurveNF.embC f M hr) P0.k pts inf with hP
  have hV := P.valid_spec hv
  refine ⟨?_, fun wt hwt ↦ hno M hM r hr pts inf hv wt hwt, fun ac' hac' ↦ ?_,
    liftMargin_margin hV⟩
  · rw [liftMargin, liftP_fst]; exact hnd
  · obtain ⟨ac, hac, rfl⟩ := List.mem_map.mp hac'
    have hN : 0 < ac.2.N := PlCert.N_pos P hV hac
    have hd : ac.2.N ∣ nLcm pts := dvd_nLcm hac
    have hq : 0 < nLcm pts / ac.2.N := Nat.div_pos (Nat.le_of_dvd hpos hd) hN
    have := hζ.pow_of_dvd hq.ne' (Nat.div_dvd_of_dvd hd)
    rwa [Nat.div_div_self hd hpos.ne'] at this

end Loop

end Puis
