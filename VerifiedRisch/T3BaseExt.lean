import VerifiedRisch.T3BaseSearch
import VerifiedRisch.T3Transport
import VerifiedRisch.CurveNonTors

/-!
# T3c (13): characteristic-0 base data in a larger number field

For a global certificate `T` over `K = ℚ[θ]/(f)` (the algorithm's field), base fibres with integer
abscissas exist over the constants (`exists_basepointsR`, for `T`'s own integral basis); their
ordinates are algebraic (`rootK_pre`), so a number field `ℚ[γ]/(M)` contains them and `θ`
(`exists_nf_int`). Over it, `T` carried along `θ ↦ r` has RTB's characteristic-0 base data
(`base_descend_core`, `exists_char0Base`):

* **`exists_char0Base_ext`**: `Char0Base (T.mapR (embC f M hr)) xs …` with `xs` natural numbers.
-/

open Polynomial

namespace CurveNF

open CPoly Sup NFC Curves

variable (f : CPoly ℚ) [Fact (Irreducible (toPoly f))]
variable {Kc E : Type*} [Field Kc] [Field E] [Algebra Kc E] [CharZero Kc] [IsAlgClosed Kc]

lemma getD_Bc_mapR {F F' : Type*} [Field F] [DecidableEq F] [Field F'] [DecidableEq F']
    (ι : F →+* F') (T : GlobalCert F) (j : ℕ) :
    (T.mapR ι).I.Bc.getD j [] = (T.I.Bc.getD j []).map (·.map ι) := by
  simpa [GlobalCert.mapR, IntBasisCert.mapP] using getD_map_list (·.map (·.map ι)) T.I.Bc [] j

lemma det_fin_cast {R : Type*} [CommRing R] {n m : ℕ} (h : n = m) (c : ℕ → ℕ → R) :
    (Matrix.of fun i j : Fin n ↦ c i j).det = (Matrix.of fun i j : Fin m ↦ c i j).det := by
  subst h; rfl

/-- **Characteristic-0 base data in a larger number field.** -/
theorem exists_char0Base_ext {z : QB} (hz : aeval z (toPoly f) = 0) (S : CurveData Kc E)
    (T : GlobalCert (NF f)) (hT : T.globalCheck = true) (hαL : T.αL = []) (hyL : T.yL = [])
    (hSF : S.F = (toB T.Fc).map (mapRingHom ((liftK (Kc := Kc)).comp (rho f hz))))
    (hg0 : 0 < baseGenus T) (bad : Finset Kc) :
    ∃ (M : CPoly ℚ) (hM : Irreducible (toPoly M)) (mZ : ℤ[X]),
      toPoly M = mZ.map (Int.castRingHom ℚ) ∧
      haveI : Fact (Irreducible (toPoly M)) := ⟨hM⟩
      ∃ (r : NF M) (hr : aeval r (toPoly f) = 0) (xs : List (NF M)) (ys lam : List (List (NF M)))
        (Ls : List (List (List (NF M)))) (irrP : ℕ),
        Char0Base (T.mapR (embC f M hr)) xs ys lam Ls irrP ∧
          ∀ x ∈ xs, ∃ m : ℕ, x = m ∧ (m : Kc) ∉ bad := by
  classical
  have hTf := globalCheck_spec hT
  obtain ⟨hn0, hmon, hdeg, -⟩ := hTf.shape
  set ψ0 : NF f →+* Kc := (liftK (Kc := Kc)).comp (rho f hz) with hψ0
  have hnS : T.n = S.F.natDegree := by
    rw [hSF, natDegree_map_eq_of_injective (Polynomial.map_injective _ ψ0.injective), hdeg]
  have hn : 0 < S.F.natDegree := hnS ▸ hn0
  have hB0 := ibCheckR_spec (K := Kc) S T.Fc ψ0 hSF T.n T.k hnS T.I T.G hTf.ib
    (dvd_of_eq hTf.G_eq.symm)
  set B0 : Fin S.F.natDegree → Kc[X][X] := fun j ↦ (toB (T.I.Bc.getD j [])).map (mapRingHom ψ0)
  set D0 : Kc[X] := (toPoly T.I.Dc).map ψ0
  set δ0 : Fin S.F.natDegree → ℕ := fun j ↦ T.I.δL.getD j 0
  have hnorm := hTf.norm
  simp only [normCheck, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range] at hnorm
  obtain ⟨⟨hBn0, hδn0⟩, hδs0⟩ := hnorm
  have hB00 : B0 ⟨0, hn⟩ = Polynomial.C D0 := by
    simp only [B0, D0, hBn0]
    rw [toB_cons, toB_nil, mul_zero, add_zero, Polynomial.map_C]; rfl
  have hδ00 : δ0 ⟨0, hn⟩ = 0 := hδn0
  have hδ0 : ∀ j, j ≠ ⟨0, hn⟩ → 1 ≤ δ0 j := fun j hj ↦ by
    rcases hδs0 j (by rw [hnS]; exact j.2) with h | h
    · exact absurd (Fin.ext h) hj
    · exact h
  set g := baseGenus T with hgdef
  have hsumR : (∑ j, δ0 j) = ∑ j ∈ Finset.range T.n, T.I.δL.getD j 0 := by
    rw [hnS]; exact Fin.sum_univ_eq_sum_range (fun j ↦ T.I.δL.getD j 0) _
  have hgen : (∑ j ∈ Finset.range T.n, T.I.δL.getD j 0) + 1 = g + T.n := by
    simp only [hgdef, baseGenus] at hg0 ⊢; omega
  have hsum : ∑ j, δ0 j = g + S.F.natDegree - 1 := by rw [hsumR, ← hnS]; omega
  -- base fibres over the constants, with integer abscissas, avoiding `D₀ · det`
  set dP : Kc[X] := (Matrix.of fun (i j : Fin S.F.natDegree) ↦ (B0 j).coeff i).det with hdP
  have hRn : ∀ s : Finset Kc, ∃ x, x ∉ s ∧ ∃ m : ℕ, (m : Kc) = x := fun s ↦ by
    obtain ⟨m, hm⟩ :=
      (Set.infinite_range_of_injective (Nat.cast_injective (R := Kc))).exists_notMem_finset s
    obtain ⟨m', rfl⟩ := hm.1
    exact ⟨_, hm.2, m', rfl⟩
  obtain ⟨f0, hinj0, hbad0, hDd0, hroot0, hsimple0, hns0, hRm⟩ :=
    exists_basepointsR (fun x ↦ ∃ m : ℕ, (m : Kc) = x) hRn S.F S.monic rfl hn B0 hB0.deg
      (D0 * dP) (mul_ne_zero hB0.hD hB0.det) S.discR_ne_zero hB0.det δ0 hδ00 hδ0 hsum bad
  have hD0x : ∀ l, D0.eval (f0 l).x ≠ 0 := fun l h ↦ hDd0 l (by rw [eval_mul, h, zero_mul])
  have hdPx : ∀ l, dP.eval (f0 l).x ≠ 0 := fun l h ↦ hDd0 l (by rw [eval_mul, h, mul_zero])
  choose mx hmx using hRm
  have hpre_y : ∀ l k, ∃ w : QB, liftK w = (f0 l).ys k := fun l k ↦ by
    refine rootK_pre f T.Fc hmon hz (mx l) _ ?_
    rw [← hSF, hmx]; exact hroot0 l k
  choose zy hzy using hpre_y
  -- a number field with `θ` and the ordinates
  obtain ⟨M, hM, hMint, γ, hγ, hSM⟩ := exists_nf_int (insert z
    (Finset.univ.image fun lk : Fin g × Fin S.F.natDegree ↦ zy lk.1 lk.2))
  have hMi : Irreducible (toPoly M) := Kron.irredQ_sound M hM
  have : Fact (Irreducible (toPoly M)) := ⟨hMi⟩
  set mZ : ℤ[X] := toPoly (M.map Rat.num) with hmZdef
  have hmZ : toPoly M = mZ.map (Int.castRingHom ℚ) := by
    rw [hmZdef, ← Sup.toPoly_mapHom, List.map_map]
    congr 1
    conv_lhs => rw [← List.map_id M]
    refine List.map_congr_left fun q hq ↦ ?_
    simp [Function.comp_apply, Rat.coe_int_num_of_den_eq_one (hMint q hq)]
  refine ⟨M, hMi, mZ, hmZ, ?_⟩
  set ψM : NF M →+* QB := rho M hγ with hψM
  set pre : QB → NF M := preOf ψM with hpredef
  have hpre : ∀ x ∈ insert z (Finset.univ.image fun lk : Fin g × Fin S.F.natDegree ↦
      zy lk.1 lk.2), ψM (pre x) = x := fun x hx ↦ preOf_spec ψM (hSM x hx)
  have hzS := hpre z (Finset.mem_insert_self _ _)
  have hr : aeval (pre z) (toPoly f) = 0 := aeval_pre_root f M ψM hz hzS
  have hψι : ψM.comp (embC f M hr) = rho f hz :=
    comp_embC f M ψM (rho f hz) hr (by rw [hzS, rho_gen])
  set ι := embC f M hr with hι
  set ψ : NF M →+* Kc := (liftK (Kc := Kc)).comp ψM with hψ
  have hψq : ψ.comp ι = ψ0 := by rw [hψ, RingHom.comp_assoc, hψι]
  set T' := T.mapR ι with hT'
  have hT'c : T'.globalCheck = true := globalCheck_mapR ι T hT hαL
  have hT'f := globalCheck_spec hT'c
  have hSF' : S.F = (toB T'.Fc).map (mapRingHom ψ) := by
    rw [hSF, show T'.Fc = T.Fc.map (·.map ι) from rfl, toB_mapL, Polynomial.map_map,
      mapRingHom_comp, hψq]
  have hIB' := ibCheckR_spec (K := Kc) S T'.Fc ψ hSF' T'.n T'.k hnS T'.I T'.G hT'f.ib
    (dvd_of_eq hT'f.G_eq.symm)
  have hnorm' := hT'f.norm
  simp only [normCheck, Bool.and_eq_true, decide_eq_true_eq] at hnorm'
  -- the fibres in the number field
  set xF : Fin g → NF M := fun l ↦ (mx l : NF M) with hxFdef
  have hxF : ∀ l, ψ (xF l) = (f0 l).x := fun l ↦ by rw [hxFdef, map_natCast, hmx]
  set yF : Fin g → Fin S.F.natDegree → NF M := fun l k ↦ pre (zy l k) with hyFdef
  have hyF : ∀ l k, ψ (yF l k) = (f0 l).ys k := fun l k ↦ by
    rw [hyFdef, hψ, RingHom.comp_apply, hpre _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem
      (fun lk : Fin g × Fin S.F.natDegree ↦ zy lk.1 lk.2) (Finset.mem_univ (l, k)))), hzy]
  have hevψ : ∀ (c : CPoly (NF f)) (x : NF M), ψ (Kron.evalC (c.map ι) x) =
      ((toPoly c).map ψ0).eval (ψ x) := fun c x ↦ by
    rw [Kron.evalC_eq, Sup.toPoly_mapHom, eval_map, Polynomial.hom_eval₂, hψq, ← eval_map]
  have hDx : ∀ l, Kron.evalC T'.I.Dc (xF l) ≠ 0 := fun l h ↦ hD0x l (by
    have := congrArg ψ h
    rwa [map_zero, show T'.I.Dc = T.I.Dc.map ι from rfl, hevψ, hxF] at this)
  have hcoef : ∀ i j : ℕ, ((toB (T'.I.Bc.getD j [])).coeff i).map ψ =
      ((toB (T.I.Bc.getD j [])).map (mapRingHom ψ0)).coeff i := fun i j ↦ by
    rw [getD_Bc_mapR, toB_mapL, Polynomial.coeff_map, Polynomial.coeff_map, coe_mapRingHom,
      coe_mapRingHom, Polynomial.map_map, hψq]
  have hdetx : ∀ l, ((Matrix.of fun (i j : Fin T'.n) ↦ (toB (T'.I.Bc.getD j [])).coeff i).det).eval
      (xF l) ≠ 0 := fun l h ↦ hdPx l (by
    have hm := RingHom.map_det (mapRingHom ψ)
      (Matrix.of fun (i j : Fin T'.n) ↦ (toB (T'.I.Bc.getD j [])).coeff i)
    have e : (mapRingHom ψ).mapMatrix
        (Matrix.of fun (i j : Fin T'.n) ↦ (toB (T'.I.Bc.getD j [])).coeff i) =
        Matrix.of fun (i j : Fin T'.n) ↦
          ((toB (T.I.Bc.getD j [])).map (mapRingHom ψ0)).coeff i := by
      refine Matrix.ext fun i j ↦ ?_
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, coe_mapRingHom]
      exact hcoef i j
    rw [e] at hm
    rw [hdP, show (Matrix.of fun (i j : Fin S.F.natDegree) ↦ (B0 j).coeff i).det =
      (Matrix.of fun (i j : Fin T'.n) ↦
        ((toB (T.I.Bc.getD j [])).map (mapRingHom ψ0)).coeff i).det from
      (det_fin_cast hnS (fun i j ↦ ((toB (T.I.Bc.getD j [])).map (mapRingHom ψ0)).coeff i)).symm,
      ← hm, coe_mapRingHom, ← hxF, eval_map, eval₂_at_apply, h, map_zero])
  obtain ⟨hn', fF, hfx, hfy, hker⟩ := base_descend_core S ψ hB0 hn hB00 f0 hns0 hD0x xF hxF yF hyF
    T'.n hnS T'.I.Bc T'.I.Dc T'.I.δL hIB' hnorm'.1.1 hDx hdetx
  have hroot : ∀ l k, evalB T'.Fc (fF l).x ((fF l).ys k) = 0 := fun l k ↦ by
    apply ψ.injective
    rw [map_zero, evalB_eq, ← GTors.evalW_mapG, ← hSF', hfy, hfx, hxF]
    exact hroot0 l _
  have hsimple : ∀ l k, evalB (derivYB T'.Fc) (fF l).x ((fF l).ys k) ≠ 0 := fun l k h0 ↦ by
    have := congrArg ψ h0
    rw [map_zero, evalB_eq, toB_derivYB, ← GTors.evalW_mapG, ← Polynomial.derivative_map, ← hSF',
      hfy, hfx, hxF] at this
    exact hsimple0 l _ this
  have hinj : Function.Injective fun l ↦ (fF l).x := fun l l' h ↦ hinj0 (by
    simp only at h ⊢; rw [← hxF, ← hxF, ← hfx, ← hfx, h])
  obtain ⟨xs, ys, lam, Ls, irrP, hC, hxs⟩ := exists_char0Base S ψ T' hT'c
    (by simp [hT', GlobalCert.mapR, hαL]) (by simp [hT', GlobalCert.mapR, hyL]) hSF' hn0 hg0
    hgen fF hinj hroot hsimple (fun l ↦ by rw [hfx]; exact hDx l) hker
  refine ⟨pre z, hr, xs, ys, lam, Ls, irrP, hC, fun x hx ↦ ?_⟩
  rw [hxs, List.mem_ofFn] at hx
  obtain ⟨l, rfl⟩ := hx
  exact ⟨mx l, by rw [hfx], by rw [hmx]; exact hbad0 l⟩

end CurveNF
