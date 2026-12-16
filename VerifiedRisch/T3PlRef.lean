import VerifiedRisch.T3PlGam
import RischTragerBronstein.Torsion.PcERefine

/-!
# T3c (4): two fitting branch certificates give refining local data

For a split fibre `Φ` that fits two branch certificates `c` and `c'` with `c.prec ≤ c'.prec`, the
computed local data agree on everything but the place series, which `c'` extends:

* `Fits.dmax_eq2`, `Fits.cj_eq2`, `Fits.cexp_eq2`: the orders, the conjugations and the exponents
  agree;
* **`Fits.locOf_ref2`**: `locOf c'` refines `locOf c` (`LocRef`), for multiplicities agreeing on
  the representatives.
-/

open Polynomial

namespace Curves

open CPoly Sup EllQuad.QCoords

variable {F : Type*} [Field F] [DecidableEq F]

namespace SplitFibre

variable {Fc : BPoly F} {n : ℕ}
variable {Φ : SplitFibre (C := F) (K := F) (Gid Fc) n} {c c' : BranchCert F} (hF : Φ.Fits c)
  (hF' : Φ.Fits c')
include hF hF'

lemma Fits.N_eq2 : c'.N = c.N := hF'.N.symm.trans hF.N

lemma Fits.dAt_eq2 (k : Fin n) :
    dAt Fc Φ.a Φ.N c'.prec (c'.ys.getD k []) = dAt Fc Φ.a Φ.N c.prec (c.ys.getD k []) := by
  obtain ⟨a0, a1⟩ := dser_coeff (hF.dvd k) (hF.rc k)
  obtain ⟨b0, b1⟩ := dser_coeff (hF'.dvd k) (hF'.rc k)
  exact le_antisymm (not_lt.mp fun h ↦ a1 (b0 _ h)) (not_lt.mp fun h ↦ b1 (a0 _ h))

lemma Fits.dmax_eq2 : PlComp.dmax Fc n Φ.a c' = PlComp.dmax Fc n Φ.a c := by
  unfold PlComp.dmax
  congr 1
  refine List.map_congr_left fun k hk ↦ ?_
  have h := hF.dAt_eq2 hF' ⟨k, List.mem_range.mp hk⟩
  rw [← hF.N, ← hF'.N]
  exact h

variable {ζ : F} (hζ : IsPrimitiveRoot ζ Φ.N)
include hζ

lemma Fits.cj_eq2 (i : ℕ) (l k : Fin n) :
    PlComp.cj Fc n Φ.a c' ζ i l k = PlComp.cj Fc n Φ.a c ζ i l k :=
  Bool.eq_iff_iff.mpr ((hF'.cj_iff hζ i l k).trans (hF.cj_iff hζ i l k).symm)

lemma Fits.cexp_eq2 (k : Fin n) :
    PlComp.cexp Fc n Φ.a c' ζ k = PlComp.cexp Fc n Φ.a c ζ k := by
  unfold PlComp.cexp
  rw [hF'.rep_eq hζ k, hF.rep_eq hζ k, hF.N_eq2 hF']
  congr 1
  funext i
  exact hF.cj_eq2 hF' hζ i (Φ.rep hζ k) k

lemma Fits.per_eq2 (k : Fin n) : PlComp.per Fc n Φ.a c' ζ k = PlComp.per Fc n Φ.a c ζ k := by
  rw [hF'.per_eq hζ, hF.per_eq hζ]

lemma Fits.rep_eq2 (k : Fin n) : PlComp.rep Fc n Φ.a c' ζ k = PlComp.rep Fc n Φ.a c ζ k := by
  rw [hF'.rep_eq hζ, hF.rep_eq hζ]

lemma Fits.reps_eq2 : PlComp.reps Fc n Φ.a c' ζ = PlComp.reps Fc n Φ.a c ζ := by
  rw [hF'.reps_eq hζ, hF.reps_eq hζ]

lemma Fits.sOf_eq2 (k : Fin n) : PlComp.sOf Fc n Φ.a c' ζ k = PlComp.sOf Fc n Φ.a c ζ k := by
  rw [hF'.sOf_eq hζ, hF.sOf_eq hζ]

omit hF' in
lemma lt_of_mem_reps {π : ℕ} (h : π ∈ PlComp.reps Fc n Φ.a c ζ) : π < n := by
  rw [hF.reps_eq hζ] at h
  obtain ⟨k, -, rfl⟩ := List.mem_map.mp h
  exact k.2

variable (hp : c.prec ≤ c'.prec)
include hp

lemma Fits.yF_prefix (k : Fin n) :
    PlComp.yF Fc n Φ.a c ζ k <+: PlComp.yF Fc n Φ.a c' ζ k := by
  unfold PlComp.yF PlComp.mOf
  rw [hF.sOf_eq2 hF' hζ k]
  set s := PlComp.sOf Fc n Φ.a c ζ k
  have hm : c.prec / s ≤ c'.prec / s := Nat.div_le_div_right hp
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hm
  rw [hd, List.range_add, List.map_append]
  refine (List.map_congr_left fun i hi ↦ ?_ :
    (List.range (c.prec / s)).map _ = (List.range (c.prec / s)).map _) ▸
    List.prefix_append _ _
  have hi' : i < c.prec / s := List.mem_range.mp hi
  have hs : 0 < s := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hi'
  have hsi : s * i < c.prec := by
    calc s * i < s * (i + 1) := Nat.mul_lt_mul_of_pos_left (by omega) hs
      _ ≤ s * (c.prec / s) := Nat.mul_le_mul_left _ hi'
      _ ≤ c.prec := Nat.mul_div_le _ _
  rw [← hF.coeff k hsi, ← hF'.coeff k (by omega)]

/-- **The local data of `c'` refine those of `c`.** -/
theorem Fits.locOf_ref2 (tx tx' : ℕ) (Γf Γf' : ℕ → ℕ)
    (hΓ : ∀ π ∈ PlComp.reps Fc n Φ.a c ζ, Γf' π = Γf π) :
    LocRef (PlComp.locOf Fc n Φ.a c' ζ tx' Γf') (PlComp.locOf Fc n Φ.a c ζ tx Γf) := by
  have hR := hF.reps_eq2 hF' hζ
  refine ⟨rfl, hF.N_eq2 hF', ?_, ?_, ?_⟩
  · simp only [PlComp.locOf, hR]
    refine List.map_congr_left fun k hk ↦ ?_
    have hk' : k < n := List.mem_range.mp hk
    have h1 := hF.rep_eq2 hF' hζ ⟨k, hk'⟩
    simp only at h1
    have h2 : PlComp.rep Fc n Φ.a c ζ k < n := by
      rw [hF.rep_eq hζ ⟨k, hk'⟩]; exact (Φ.rep hζ ⟨k, hk'⟩).2
    rw [h1, hF.cexp_eq2 hF' hζ ⟨k, hk'⟩]
    rw [show PlComp.sOf Fc n Φ.a c' ζ (PlComp.rep Fc n Φ.a c ζ k) =
      PlComp.sOf Fc n Φ.a c ζ (PlComp.rep Fc n Φ.a c ζ k) from
      hF.sOf_eq2 hF' hζ ⟨_, h2⟩]
  · simp only [PlComp.locOf, hR]
    exact List.map_congr_left hΓ
  · simp only [PlComp.locOf, hR]
    rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]
    intro π hπ
    have hk := lt_of_mem_reps hF hζ hπ
    refine ⟨hF.per_eq2 hF' hζ ⟨π, hk⟩, ?_, hF.yF_prefix hF' hζ hp ⟨π, hk⟩⟩
    rw [hF.dmax_eq2 hF']
    unfold PlComp.mOf
    rw [show PlComp.sOf Fc n Φ.a c' ζ π = PlComp.sOf Fc n Φ.a c ζ π from
      hF.sOf_eq2 hF' hζ ⟨π, hk⟩]
    exact Nat.sub_le_sub_right (Nat.div_le_div_right hp) _

end SplitFibre

section Res

namespace SplitFibre

variable [CharZero F] [EllQuad.QCoords F]
variable {Fc : BPoly F} {n : ℕ}
variable {Φ : SplitFibre (C := F) (K := F) (Gid Fc) n} {c c' : BranchCert F} (hF : Φ.Fits c)
  (hF' : Φ.Fits c') {ζ : F} (hζ : IsPrimitiveRoot ζ Φ.N) (tx tx' : ℕ)
variable {C E : Type*} [Field C] [CharZero C] [Field E] [CharZero E] [Algebra C E]
  (S : CurveData C E) (P : CurveProb F) {ψ₀ : F →+* C}
  (hSF : S.F = (toB P.Fc).map (mapRingHom ψ₀)) (hFc : Fc = P.Fc) (hV : P.ValidFacts)
include hF hF' hζ hSF hFc hV

/-- The precision side conditions of the residues of a fitting certificate. -/
abbrev _root_.Curves.PlComp.ResOK (P : CurveProb F) (Fc : BPoly F) (n : ℕ) (a : F)
    (c : BranchCert F) (tx : ℕ) : Prop :=
  c.N * (2 * PlComp.dmax Fc n a c + 3 + tx) ≤ c.prec ∧
    P.mufFin a c.N < PlComp.dmax Fc n a c + 1 + tx + c.N ∧
    P.mufFin a c.N < (P.QfFin a c.N).length

variable (h : PlComp.ResOK P Fc n Φ.a c tx) (h' : PlComp.ResOK P Fc n Φ.a c' tx')
include h h'

omit [EllQuad.QCoords F] in
/-- The computed residues agree. -/
lemma Fits.resOf_eq2 (k : Fin n) :
    PlComp.resOf P Fc n Φ.a c' ζ tx' k = PlComp.resOf P Fc n Φ.a c ζ tx k := by
  have hN : 0 < c.N := hF.N ▸ Φ.hN
  have hN' : 0 < c'.N := hF'.N ▸ Φ.hN
  apply ψ₀.injective
  have h1 := hF.resFin_eq hζ tx (fun _ ↦ 0) S P hSF hFc hV h.1 h.2.1 h.2.2 hN k
  have h2 := hF'.resFin_eq hζ tx' (fun _ ↦ 0) S P hSF hFc hV h'.1 h'.2.1 h'.2.2 hN' k
  refine (h2.trans ?_).trans h1.symm
  have e := hF.N_eq2 hF'
  congr 1

variable (j₀ : Fin (dim F)) (s : ℕ)

lemma Fits.crOf_eq2 {π : ℕ} (hπ : π ∈ PlComp.reps Fc n Φ.a c ζ) :
    PlComp.crOf P Fc n Φ.a c' ζ tx' j₀ π = PlComp.crOf P Fc n Φ.a c ζ tx j₀ π := by
  have hk := lt_of_mem_reps hF hζ hπ
  unfold PlComp.crOf
  rw [show π = ((⟨π, hk⟩ : Fin n) : ℕ) from rfl,
    hF.resOf_eq2 hF' hζ tx tx' S P hSF hFc hV h h', hF.sOf_eq2 hF' hζ]

lemma Fits.denOf_eq2 :
    PlComp.denOf P Fc n Φ.a c' ζ tx' j₀ = PlComp.denOf P Fc n Φ.a c ζ tx j₀ := by
  unfold PlComp.denOf
  rw [hF.reps_eq2 hF' hζ]
  congr 1
  exact List.map_congr_left fun π hπ ↦ by
    rw [hF.crOf_eq2 hF' hζ tx tx' S P hSF hFc hV h h' j₀ hπ]

lemma Fits.zOf_eq2 {π : ℕ} (hπ : π ∈ PlComp.reps Fc n Φ.a c ζ) :
    PlComp.zOf P Fc n Φ.a c' ζ tx' j₀ s π = PlComp.zOf P Fc n Φ.a c ζ tx j₀ s π := by
  unfold PlComp.zOf
  rw [hF.crOf_eq2 hF' hζ tx tx' S P hSF hFc hV h h' j₀ hπ]

lemma Fits.eLOf_eq2 :
    PlComp.eLOf P Fc n Φ.a c' ζ tx' j₀ s = PlComp.eLOf P Fc n Φ.a c ζ tx j₀ s := by
  unfold PlComp.eLOf
  rw [hF.reps_eq2 hF' hζ]
  congr 1
  exact List.map_congr_left fun π hπ ↦ by
    rw [hF.zOf_eq2 hF' hζ tx tx' S P hSF hFc hV h h' j₀ s hπ]

lemma Fits.ΓOf_eq2 {π : ℕ} (hπ : π ∈ PlComp.reps Fc n Φ.a c ζ) :
    PlComp.ΓOf P Fc n Φ.a c' ζ tx' j₀ s π = PlComp.ΓOf P Fc n Φ.a c ζ tx j₀ s π := by
  unfold PlComp.ΓOf
  rw [hF.zOf_eq2 hF' hζ tx tx' S P hSF hFc hV h h' j₀ s hπ,
    hF.eLOf_eq2 hF' hζ tx tx' S P hSF hFc hV h h' j₀ s,
    show PlComp.per Fc n Φ.a c' ζ π = PlComp.per Fc n Φ.a c ζ π from
      hF.per_eq2 hF' hζ ⟨π, lt_of_mem_reps hF hζ hπ⟩]

/-- **The local place data of `c'` refine those of `c`.** -/
theorem Fits.locR_ref2 (hp : c.prec ≤ c'.prec) :
    LocRef (PlComp.locR P Fc n Φ.a c' ζ tx' j₀ s) (PlComp.locR P Fc n Φ.a c ζ tx j₀ s) :=
  hF.locOf_ref2 hF' hζ hp tx tx' _ _ fun _ hπ ↦
    hF.ΓOf_eq2 hF' hζ tx tx' S P hSF hFc hV h h' j₀ s hπ

end SplitFibre

end Res

end Curves
