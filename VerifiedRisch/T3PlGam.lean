import VerifiedRisch.T3PlRes
import RischTragerBronstein.Torsion.RamRes

/-!
# T3b (8): the multiplicities of the places of a fibre, from residues

For the `j₀`-coordinate of the residues and a common denominator `s`, the place `π` of a fibre gets
the multiplicity `Γ π = z π + eL e_π`, where `z π = s ρ_π` (`ρ_π = coord_{j₀}(res_π) / s_π`, the
residue in the place's own uniformizer, an integer once scaled by `s`) and `eL = ∑ |z|` makes it
non-negative; all computed (`PlComp.ΓOf`, `PlComp.locR`).

* **`Fits.locR_eq`**: along every root `k`, `s coord(r_k) = s_k Γ(π_k) − eL N`, the equation of
  RTB's residue check `torsResCheckP`;
* **`Fits.locR_sum`**: `N ∑ Γ = s ∑_k coord(r_k) + N n eL`, from it and `LocPlaces.OK.dsum`.
-/

open Polynomial

namespace Curves

open CPoly Sup LaurentSeries Differential EllQuad.QCoords

/-- `(s / q.den) q.num`, the integer `s q` when `q.den ∣ s`. -/
def zScale (s : ℕ) (q : ℚ) : ℤ := ((s / q.den : ℕ) : ℤ) * q.num

lemma zScale_eq {s : ℕ} {q : ℚ} (h : q.den ∣ s) : (zScale s q : ℚ) = s * q := by
  obtain ⟨m, hm⟩ := h
  have hq : (q.num : ℚ) = q * q.den := (Rat.mul_den_eq_num q).symm
  rw [zScale, hm, Nat.mul_div_cancel_left _ q.den_pos]
  push_cast
  rw [hq]; ring

variable {F : Type*} [Field F] [DecidableEq F] [CharZero F] [EllQuad.QCoords F]

namespace PlComp

variable (P : CurveProb F) (Fc : BPoly F) (n : ℕ) (a : F) (c : BranchCert F) (ζ : F) (tx : ℕ)
  (j₀ : Fin (dim F)) (s : ℕ)

/-- The approximation of the root `k` (it does not depend on the multiplicities). -/
def apxOf (k : ℕ) : CPoly F :=
  conjC ((locOf Fc n a c ζ tx fun _ ↦ 0).ζ k) ((locOf Fc n a c ζ tx fun _ ↦ 0).s k)
    ((locOf Fc n a c ζ tx fun _ ↦ 0).y ((locOf Fc n a c ζ tx fun _ ↦ 0).idx k))

/-- The computed residue along the root `k`. -/
def resOf (k : ℕ) : F := P.resFin a ⟨c.N, [], dmax Fc n a c + 1 + tx⟩ (apxOf Fc n a c ζ tx k)

/-- The `j₀`-coordinate of the residue at the place of `π`, in the place's uniformizer. -/
def crOf (π : ℕ) : ℚ := coord j₀ (resOf P Fc n a c ζ tx π) / sOf Fc n a c ζ π

/-- The common denominator of the fibre. -/
def denOf : ℕ := ((reps Fc n a c ζ).map fun π ↦ (crOf P Fc n a c ζ tx j₀ π).den).prod

/-- The scaled coordinate. -/
def zOf (π : ℕ) : ℤ := zScale s (crOf P Fc n a c ζ tx j₀ π)

/-- The shift of the fibre. -/
def eLOf : ℕ := ((reps Fc n a c ζ).map fun π ↦ (zOf P Fc n a c ζ tx j₀ s π).natAbs).sum

/-- The multiplicity of the place of `π`. -/
def ΓOf (π : ℕ) : ℕ :=
  (zOf P Fc n a c ζ tx j₀ s π + eLOf P Fc n a c ζ tx j₀ s * per Fc n a c ζ π).toNat

/-- **The local place data of the fibre with its multiplicities.** -/
def locR : LocPlaces F := locOf Fc n a c ζ tx (ΓOf P Fc n a c ζ tx j₀ s)

lemma den_dvd_denOf {π : ℕ} (hπ : π ∈ reps Fc n a c ζ) :
    (crOf P Fc n a c ζ tx j₀ π).den ∣ denOf P Fc n a c ζ tx j₀ :=
  List.dvd_prod (List.mem_map.mpr ⟨π, hπ, rfl⟩)

lemma natAbs_le_eLOf {π : ℕ} (hπ : π ∈ reps Fc n a c ζ) :
    (zOf P Fc n a c ζ tx j₀ s π).natAbs ≤ eLOf P Fc n a c ζ tx j₀ s :=
  List.le_sum_of_mem (List.mem_map.mpr ⟨π, hπ, rfl⟩)

end PlComp

namespace SplitFibre

variable {Fc : BPoly F} {n : ℕ}
variable {Φ : SplitFibre (C := F) (K := F) (Gid Fc) n} {c : BranchCert F} (hF : Φ.Fits c)
  {ζ : F} (hζ : IsPrimitiveRoot ζ Φ.N) (tx : ℕ) (j₀ : Fin (dim F)) (s : ℕ)
variable {C E : Type*} [Field C] [CharZero C] [Field E] [CharZero E] [Algebra C E]
  (S : CurveData C E) (P : CurveProb F) {ψ₀ : F →+* C}
  (hSF : S.F = (toB P.Fc).map (mapRingHom ψ₀)) (hFc : Fc = P.Fc)

local notation "D" => PlComp.dmax Fc n Φ.a c
local notation "LR" => PlComp.locR P Fc n Φ.a c ζ tx j₀ s

omit [EllQuad.QCoords F] in
include hF hζ hSF hFc in
/-- The computed residue only depends on the place. -/
lemma Fits.resOf_rep (hV : P.ValidFacts) (hM : c.N * (2 * D + 3 + tx) ≤ c.prec)
    (hμ : P.mufFin Φ.a c.N < D + 1 + tx + c.N) (hQ : P.mufFin Φ.a c.N < (P.QfFin Φ.a c.N).length)
    (k : Fin n) :
    PlComp.resOf P Fc n Φ.a c ζ tx k = PlComp.resOf P Fc n Φ.a c ζ tx (Φ.rep hζ k) :=
  hF.resFin_rep hζ tx (fun _ ↦ 0) S P hSF hFc hV hM hμ hQ k

include hF hζ hSF hFc in
/-- **The residue equation along every root.** -/
theorem Fits.locR_eq (hV : P.ValidFacts) (hM : c.N * (2 * D + 3 + tx) ≤ c.prec)
    (hμ : P.mufFin Φ.a c.N < D + 1 + tx + c.N) (hQ : P.mufFin Φ.a c.N < (P.QfFin Φ.a c.N).length)
    (hs : PlComp.denOf P Fc n Φ.a c ζ tx j₀ ∣ s) (k : ℕ) (hk : k < n) :
    (s : ℚ) * coord j₀ (PlComp.resOf P Fc n Φ.a c ζ tx k) =
      ((((LR).s k * (LR).Γ.getD ((LR).idx k) 0 : ℕ) : ℤ) -
        (PlComp.eLOf P Fc n Φ.a c ζ tx j₀ s : ℤ) * c.N : ℤ) := by
  set kk : Fin n := ⟨k, hk⟩
  set π := Φ.rep hζ kk with hπ
  set Γf := PlComp.ΓOf P Fc n Φ.a c ζ tx j₀ s
  have hlt := Φ.idxOf_lt hζ kk
  have e1 : (LR).s k = Φ.sIdx hζ π := loc_s hF hζ tx Γf k hk
  have e2 : (LR).Γ.getD ((LR).idx k) 0 = Γf π := by
    change (PlComp.locOf Fc n Φ.a c ζ tx Γf).Γ.getD
      ((PlComp.locOf Fc n Φ.a c ζ tx Γf).idx k) 0 = _
    rw [loc_idx hF hζ tx Γf k hk, loc_Γ hF hζ tx Γf _ hlt, Φ.getElem_idxOf hζ]
  have hmem : (π : ℕ) ∈ PlComp.reps Fc n Φ.a c ζ := by
    rw [hF.reps_eq hζ]; exact List.mem_map.mpr ⟨π, Φ.rep_mem_repL hζ kk, rfl⟩
  have hz := zScale_eq ((PlComp.den_dvd_denOf P Fc n Φ.a c ζ tx j₀ hmem).trans hs)
  have hle := PlComp.natAbs_le_eLOf P Fc n Φ.a c ζ tx j₀ s hmem
  have hper : PlComp.per Fc n Φ.a c ζ π = Φ.period hζ π := hF.per_eq hζ π
  have hpp := Φ.period_pos hζ π
  have hsp := Φ.sIdx_pos hζ π
  have hN : c.N = Φ.sIdx hζ π * Φ.period hζ π := by rw [Φ.sIdx_mul hζ, hF.N]
  have hΓ : ((Γf π : ℕ) : ℤ) = PlComp.zOf P Fc n Φ.a c ζ tx j₀ s π +
      PlComp.eLOf P Fc n Φ.a c ζ tx j₀ s * Φ.period hζ π := by
    change ((PlComp.zOf P Fc n Φ.a c ζ tx j₀ s π +
      PlComp.eLOf P Fc n Φ.a c ζ tx j₀ s * PlComp.per Fc n Φ.a c ζ π).toNat : ℤ) = _
    rw [hper, Int.toNat_of_nonneg]
    have : (PlComp.eLOf P Fc n Φ.a c ζ tx j₀ s : ℤ) ≤
        PlComp.eLOf P Fc n Φ.a c ζ tx j₀ s * (Φ.period hζ π : ℤ) :=
      le_mul_of_one_le_right (by positivity) (by exact_mod_cast hpp)
    have h1 := Int.le_natAbs (a := -PlComp.zOf P Fc n Φ.a c ζ tx j₀ s π)
    rw [Int.natAbs_neg] at h1
    have h2 : ((PlComp.zOf P Fc n Φ.a c ζ tx j₀ s π).natAbs : ℤ) ≤
        PlComp.eLOf P Fc n Φ.a c ζ tx j₀ s := by exact_mod_cast hle
    omega
  have hΓq : ((Γf π : ℕ) : ℚ) = (PlComp.zOf P Fc n Φ.a c ζ tx j₀ s π : ℚ) +
      (PlComp.eLOf P Fc n Φ.a c ζ tx j₀ s : ℚ) * (Φ.period hζ π : ℚ) := by
    have := congrArg (Int.cast (R := ℚ)) hΓ
    push_cast at this; exact this
  rw [hF.resOf_rep hζ tx S P hSF hFc hV hM hμ hQ kk, e1, e2]
  push_cast
  rw [hΓq, hN]
  push_cast
  rw [PlComp.zOf, hz, PlComp.crOf, hF.sOf_eq hζ]
  have : (Φ.sIdx hζ π : ℚ) ≠ 0 := by exact_mod_cast hsp.ne'
  field_simp
  ring

include hF hζ hSF hFc in
/-- **The degree of the fibre's divisor**, from the residue equation. -/
theorem Fits.locR_sum (hV : P.ValidFacts) (hM : c.N * (2 * D + 3 + tx) ≤ c.prec)
    (hμ : P.mufFin Φ.a c.N < D + 1 + tx + c.N) (hQ : P.mufFin Φ.a c.N < (P.QfFin Φ.a c.N).length)
    (hs : PlComp.denOf P Fc n Φ.a c ζ tx j₀ ∣ s) :
    (c.N : ℚ) * (LR).Γ.sum = s * ∑ k ∈ Finset.range n,
      coord j₀ (PlComp.resOf P Fc n Φ.a c ζ tx k) +
        n * PlComp.eLOf P Fc n Φ.a c ζ tx j₀ s * c.N := by
  have hd := (hF.locOf_OK hζ tx (PlComp.ΓOf P Fc n Φ.a c ζ tx j₀ s) hM).dsum
  have hdq : ((∑ k ∈ Finset.range n, (LR).s k * (LR).Γ.getD ((LR).idx k) 0 : ℕ) : ℚ) =
      c.N * (LR).Γ.sum := by exact_mod_cast hd
  have hc : (n : ℚ) * PlComp.eLOf P Fc n Φ.a c ζ tx j₀ s * c.N =
      ∑ _k ∈ Finset.range n, (PlComp.eLOf P Fc n Φ.a c ζ tx j₀ s * c.N : ℚ) := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_assoc]
  rw [← hdq, Nat.cast_sum, Finset.mul_sum, hc, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have e := hF.locR_eq hζ tx j₀ s S P hSF hFc hV hM hμ hQ hs k (Finset.mem_range.mp hk)
  push_cast at e ⊢
  linarith

end SplitFibre

end Curves
