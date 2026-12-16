import VerifiedRisch.T3PlGam
import RischTragerBronstein.Torsion.TorsResExist4

/-!
# T3b (9): the residue theorem for the computed fibres

* `exists_fits`: a valid branch certificate has a fibre that fits it;
* **`sum_resOf`**: for a valid problem whose computed residues at infinity vanish, the computed
  residues along the roots of all special fibres satisfy `∑_j N_j⁻¹ ∑_k r_{jk} = 0`
  (RTB's `res_theorem_fibres`, through `Fits.resFin_eq`).
-/

open Polynomial HahnSeries

namespace Curves

open CPoly Sup LaurentSeries Differential

variable {F : Type*} [Field F] [DecidableEq F]

/-- A valid branch certificate has a fibre that fits it. -/
theorem exists_fits {Fc : BPoly F} {n : ℕ} (hmon : (toB Fc).Monic) (hn : (toB Fc).natDegree = n)
    (a : F) (c : BranchCert F) (h : certCheck Fc n a c = true) :
    ∃ Φ : SplitFibre (C := F) (K := F) (Gid Fc) n, Φ.a = a ∧ Φ.Fits c := by
  obtain ⟨Φ, ha, hN, hdvd⟩ := exists_fibre_of_cert hmon hn a c h
  refine ⟨Φ, ha, ⟨hN, hdvd, fun k ↦ ?_⟩⟩
  simp only [certCheck, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  rw [ha, hN]
  exact h.1.2 _ (by
    rw [List.getD_eq_getElem _ _ (by rw [h.1.1.2]; exact k.2)]; exact List.getElem_mem _)

section Sum

variable [CharZero F] {C E : Type*} [Field C] [CharZero C] [IsAlgClosed C] [Field E]
  [CharZero E] [Algebra C E] (S : CurveData C E) (P : CurveProb F) {ψ₀ : F →+* C}
  (hSF : S.F = (toB P.Fc).map (mapRingHom ψ₀)) (hV : P.ValidFacts)
  (ζf : F × BranchCert F → F) (txf : F × BranchCert F → ℕ)

/-- The computed residue along the root `k` above the special point `ac`. -/
abbrev resP (ac : F × BranchCert F) (k : ℕ) : F :=
  PlComp.resOf P P.Fc P.n ac.1 ac.2 (ζf ac) (txf ac) k

include hSF hV in
/-- **The residue theorem for the computed fibres.** -/
theorem sum_resOf (hnd : (P.pts.map Prod.fst).Nodup)
    (hinf0 : ∀ wt ∈ P.inf.ys, P.resInf wt = 0)
    (hζ : ∀ ac ∈ P.pts, IsPrimitiveRoot (ζf ac) ac.2.N)
    (hM : ∀ ac ∈ P.pts,
      ac.2.N * (2 * PlComp.dmax P.Fc P.n ac.1 ac.2 + 3 + txf ac) ≤ ac.2.prec)
    (hμ : ∀ ac ∈ P.pts,
      P.mufFin ac.1 ac.2.N < PlComp.dmax P.Fc P.n ac.1 ac.2 + 1 + txf ac + ac.2.N) :
    ∑ j : Fin P.pts.length, ((P.pts[j].2.N : F))⁻¹ *
      ∑ k ∈ Finset.range P.n, resP P ζf txf P.pts[j] k = 0 := by
  classical
  have hn := S.natDegree_F_eq P ψ₀ hSF hV
  -- the fibres
  have hfib : ∀ j : Fin P.pts.length, ∃ Φ : SplitFibre (C := F) (K := F) (Gid P.Fc) P.n,
      Φ.a = P.pts[j].1 ∧ Φ.Fits P.pts[j].2 := fun j ↦
    exists_fits hV.mon hV.deg _ _ (hV.certs _ (List.getElem_mem _))
  choose Φ hΦa hΦ using hfib
  have hNj : ∀ j : Fin P.pts.length, 0 < P.pts[j].2.N := fun j ↦ (hΦ j).N ▸ (Φ j).hN
  -- the residues along the mapped roots
  have hres : ∀ (j : Fin P.pts.length) (k : Fin P.n), ψ₀ (resP P ζf txf P.pts[j] k) =
      S.resAlong P.pts[j].2.N (hNj j) (ψ₀ P.pts[j].1) (PowerSeries.map ψ₀ ((Φ j).y k))
        (by rw [← hΦa j]; exact (hΦ j).root_S S P hSF rfl k) (S.fE P ψ₀) := by
    intro j k
    have hmem := List.getElem_mem (l := P.pts) j.2
    have hz : IsPrimitiveRoot (ζf P.pts[j]) (Φ j).N := by rw [(hΦ j).N]; exact hζ _ hmem
    have h := (hΦ j).resFin_eq hz (txf P.pts[j]) (fun _ ↦ 0) S P hSF rfl hV
      (by rw [hΦa j]; exact hM _ hmem) (by rw [hΦa j]; exact hμ _ hmem)
      (by rw [hΦa j]; exact (hV.prec _ hmem).2.2.2) (hNj j) k
    simp only [hΦa j] at h
    exact h
  have hsum : ∀ j : Fin P.pts.length,
      ∑ k ∈ Finset.range P.n, ψ₀ (resP P ζf txf P.pts[j] k) =
        ∑ k : Fin S.F.natDegree, S.resAlong P.pts[j].2.N (hNj j) (ψ₀ P.pts[j].1)
          (PowerSeries.map ψ₀ ((Φ j).y (Fin.cast hn k)))
          (by rw [← hΦa j]; exact (hΦ j).root_S S P hSF rfl _) (S.fE P ψ₀) := by
    intro j
    rw [← Fin.sum_univ_eq_sum_range (fun k ↦ ψ₀ (resP P ζf txf P.pts[j] k)),
      ← Fin.sum_congr' _ hn]
    exact Finset.sum_congr rfl fun k _ ↦ hres j (Fin.cast hn k)
  apply ψ₀.injective
  rw [map_zero, map_sum]
  simp only [map_mul, map_inv₀, map_natCast, map_sum]
  simp only [hsum]
  -- the residue theorem
  set W := ((toB P.A).map (mapRingHom ψ₀)) %ₘ S.F
  have hW : W.natDegree < S.F.natDegree :=
    natDegree_modByMonic_lt _ S.monic (fun h ↦ S.natDegree_F_ne_zero (by rw [h, natDegree_one]))
  set Q := (toPoly P.D).map ψ₀
  have hQ : Q ≠ 0 := (Polynomial.map_ne_zero_iff ψ₀.injective).mpr hV.D0
  have hs : Multiset.card Q.roots = Q.natDegree :=
    Polynomial.splits_iff_card_roots.mp (IsAlgClosed.splits Q)
  set a : Fin P.pts.length → C := fun j ↦ ψ₀ (P.pts[j]).1
  have ha : Function.Injective a := by
    intro j j' h
    have h1 : (P.pts.map Prod.fst)[j]'(by simp) = (P.pts.map Prod.fst)[j']'(by simp) := by
      simpa using ψ₀.injective h
    exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp h1)
  have hR : ∀ b, Q.IsRoot b → ∃ j, a j = b := by
    intro b hb
    obtain ⟨a', ha', hb'⟩ := coverCheck_spec _ _ hV.cover ψ₀ b (by
      rw [CPoly.toPoly_mul, Polynomial.map_mul, eval_mul]
      rw [IsRoot.def] at hb; rw [hb, zero_mul])
    obtain ⟨ac, hac, rfl⟩ := List.mem_map.mp ha'
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hac
    exact ⟨⟨j, hj⟩, hb'.symm⟩
  set y : Fin P.pts.length → Fin S.F.natDegree → LaurentSeries C := fun j k ↦
    ofPowerSeries ℤ C (PowerSeries.map ψ₀ ((Φ j).y (Fin.cast hn k)))
  have hy : ∀ j, S.F.map (branchSub (K := C) P.pts[j].2.N (a j)) =
      ∏ k, (X - Polynomial.C (y j k)) := by
    intro j
    refine Eq.trans ?_ (Fin.prod_congr' (fun k : Fin P.n ↦ X - Polynomial.C
      (ofPowerSeries ℤ C (PowerSeries.map ψ₀ ((Φ j).y k)))) hn).symm
    rw [hSF, ← (hΦ j).N, ← SplitFibre.split_map (Φ := Φ j) ψ₀, hΦa j]
  have hyr : ∀ j k, (S.F.map (branchSub (K := C) P.pts[j].2.N (a j))).eval (y j k) = 0 := by
    intro j k
    rw [hy j, eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp)
  obtain ⟨w, happ, hroot, hinj⟩ := S.inf_roots_F_approx P hSF hV
  have key := S.res_theorem_fibres W hW Q hQ hs a ha hR (fun j ↦ P.pts[j].2.N) hNj y hy hyr
    P.inf.N hV.infN _ (S.inf_split_approx P hSF hV w hroot hinj) (fun k ↦ hroot _)
  rw [← S.fE_eq_fnWQ P] at key
  have hinf : ∀ k : Fin S.F.natDegree, LaurentSeries.res (S.embG (infSub P.inf.N)
      (infSub_injective _ hV.infN) _ (hroot (Fin.cast hn k)) (S.fE P ψ₀) *
        LaurentSeries.derivation (single (-(P.inf.N : ℤ)) (1 : C))) = 0 := fun k ↦
    S.res_inf_root P hSF hV w happ hroot hinf0 _
  rw [Finset.sum_congr rfl fun k _ ↦ hinf k, Finset.sum_const_zero, mul_zero, add_zero] at key
  rw [← key]
  rfl

end Sum

end Curves
