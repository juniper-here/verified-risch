import VerifiedRisch.T3PlEq

/-!
# T3b (4): the local place data of a fibre, computed

`PlComp.locOf Γf`: RTB's `LocPlaces` for the fibre of a branch certificate `c`, all computed: the
places are the representatives `reps`, with ramification `per π`, the place series truncated to
`m_π = prec / s_π` coefficients (`s_π = N / per π`, the coefficients of index `s_π i` of the
approximation of `π`) checked at precision `m_π − D` (`D = dmax`), the roots `ζ^{cexp k}`-conjugates
of their places, the multiplicities `Γf π`, and the test precision `D + 1 + tx`.

The access lemmas (`loc_e`, `loc_y`, `loc_pp`, `loc_idx`, `loc_s`, `loc_ζ`, `loc_Γ`) read this data
through `Φ` when `Fits Φ c`.
-/

open Polynomial

namespace Curves

open CPoly Sup

lemma idxOf_map_of_inj {α β : Type*} [DecidableEq α] [DecidableEq β] {f : α → β}
    (hf : Function.Injective f) (x : α) : ∀ l : List α, (l.map f).idxOf (f x) = l.idxOf x
  | [] => by simp
  | b :: l => by
    rw [List.map_cons, List.idxOf_cons, List.idxOf_cons, idxOf_map_of_inj hf x l]
    by_cases h : b = x
    · simp [h]
    · have : f b ≠ f x := fun e ↦ h (hf e)
      simp [h, this]

variable {F : Type*} [Field F] [DecidableEq F]

namespace PlComp

variable (Fc : BPoly F) (n : ℕ) (a : F) (c : BranchCert F) (ζ : F)

/-- The reparametrization exponent `N / e` of the place of `π`. -/
def sOf (π : ℕ) : ℕ := c.N / per Fc n a c ζ π

/-- The number of place-series coefficients known. -/
def mOf (π : ℕ) : ℕ := c.prec / sOf Fc n a c ζ π

/-- The truncated place series of `π`. -/
def yF (π : ℕ) : CPoly F :=
  (List.range (mOf Fc n a c ζ π)).map fun i ↦ (c.ys.getD π []).getD (sOf Fc n a c ζ π * i) 0

/-- **The local place data** with multiplicities `Γf`. -/
def locOf (tx : ℕ) (Γf : ℕ → ℕ) : LocPlaces F where
  α := a
  N := c.N
  pls := (reps Fc n a c ζ).map fun π ↦
    (per Fc n a c ζ π, yF Fc n a c ζ π, mOf Fc n a c ζ π - dmax Fc n a c)
  rts := (List.range n).map fun k ↦
    ((reps Fc n a c ζ).idxOf (rep Fc n a c ζ k), sOf Fc n a c ζ (rep Fc n a c ζ k),
      ζ ^ cexp Fc n a c ζ k)
  Γ := (reps Fc n a c ζ).map Γf
  cf := ((reps Fc n a c ζ).map Γf).sum
  tp := dmax Fc n a c + 1 + tx

end PlComp

namespace SplitFibre

variable {Fc : BPoly F} {n : ℕ}
variable {Φ : SplitFibre (C := F) (K := F) (Gid Fc) n} {c : BranchCert F} (hF : Φ.Fits c)
  {ζ : F} (hζ : IsPrimitiveRoot ζ Φ.N) (tx : ℕ) (Γf : ℕ → ℕ)
include hF hζ

local notation "L" => PlComp.locOf Fc n Φ.a c ζ tx Γf
local notation "R" => Φ.repL hζ

lemma Fits.sOf_eq (k : Fin n) : PlComp.sOf Fc n Φ.a c ζ k = Φ.sIdx hζ k := by
  rw [PlComp.sOf, hF.per_eq hζ, ← hF.N]; rfl

lemma loc_pls_length : (L).pls.length = (R).length := by
  simp [PlComp.locOf, hF.reps_eq hζ]

lemma loc_pls_getD (t : ℕ) (ht : t < (R).length) :
    (L).pls.getD t (1, [], 0) = (Φ.period hζ (R)[t], PlComp.yF Fc n Φ.a c ζ (R)[t],
      PlComp.mOf Fc n Φ.a c ζ (R)[t] - PlComp.dmax Fc n Φ.a c) := by
  simp only [PlComp.locOf, hF.reps_eq hζ, List.map_map]
  rw [List.getD_eq_getElem _ _ (by simpa using ht), List.getElem_map, Function.comp_apply,
    hF.per_eq hζ]

lemma loc_e (t : ℕ) (ht : t < (R).length) : (L).e t = Φ.period hζ (R)[t] := by
  rw [LocPlaces.e, loc_pls_getD hF hζ tx Γf t ht]

lemma loc_y (t : ℕ) (ht : t < (R).length) : (L).y t = PlComp.yF Fc n Φ.a c ζ (R)[t] := by
  rw [LocPlaces.y, loc_pls_getD hF hζ tx Γf t ht]

lemma loc_pp (t : ℕ) (ht : t < (R).length) :
    (L).pp t = PlComp.mOf Fc n Φ.a c ζ (R)[t] - PlComp.dmax Fc n Φ.a c := by
  rw [LocPlaces.pp, loc_pls_getD hF hζ tx Γf t ht]

lemma loc_rts_getD (k : ℕ) (hk : k < n) :
    (L).rts.getD k (0, 1, 1) = ((R).idxOf (Φ.rep hζ ⟨k, hk⟩), Φ.sIdx hζ (Φ.rep hζ ⟨k, hk⟩),
      ζ ^ PlComp.cexp Fc n Φ.a c ζ k) := by
  simp only [PlComp.locOf]
  rw [List.getD_eq_getElem _ _ (by simpa using hk), List.getElem_map, List.getElem_range]
  have hr := hF.rep_eq hζ ⟨k, hk⟩
  simp only at hr
  rw [hr, hF.reps_eq hζ, idxOf_map_of_inj Fin.val_injective, hF.sOf_eq hζ]

lemma loc_idx (k : ℕ) (hk : k < n) : (L).idx k = (R).idxOf (Φ.rep hζ ⟨k, hk⟩) := by
  rw [LocPlaces.idx, loc_rts_getD hF hζ tx Γf k hk]

lemma loc_s (k : ℕ) (hk : k < n) : (L).s k = Φ.sIdx hζ (Φ.rep hζ ⟨k, hk⟩) := by
  rw [LocPlaces.s, loc_rts_getD hF hζ tx Γf k hk]

lemma loc_ζ (k : ℕ) (hk : k < n) : (L).ζ k = ζ ^ PlComp.cexp Fc n Φ.a c ζ k := by
  rw [LocPlaces.ζ, loc_rts_getD hF hζ tx Γf k hk]

lemma loc_Γ (t : ℕ) (ht : t < (R).length) : (L).Γ.getD t 0 = Γf (R)[t] := by
  simp only [PlComp.locOf, hF.reps_eq hζ, List.map_map]
  rw [List.getD_eq_getElem _ _ (by simpa using ht), List.getElem_map, Function.comp_apply]

end SplitFibre

end Curves
