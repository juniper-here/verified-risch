import RischTragerBronstein.Curves.ProcRFSound4

/-!
# The residue of `f dx` along any branch is a computed one, scaled

For a valid curve problem `P` with integrand `f = A/D`, the residue of `f dx` along any branch
(above a finite point, parameter `T` with `x = a + Tᴺ`, or above infinity with `x = T⁻ᴺ`) is
either `0` or `N/N₀` times one of the residues `allRes` computed along the certified branches,
`N₀` being the certified branch's ramification. Above a point that is not a root of `D · disc`
`f` is regular; above the others the branch is a reparametrization of a certified one
(RTB's `fin_rel_list`/`inf_rel_list`), and residues scale with the parameter (`transfer_res`).
-/

open Polynomial HahnSeries IntermediateField Curves CPoly Sup LaurentSeries Differential

namespace VerifiedRisch

variable {F : Type*} [Field F] [DecidableEq F] [CharZero F]
variable {C L K : Type*} [Field C] [CharZero C] [Field L] [CharZero L] [Algebra C L] [Field K]
  [CharZero K] [Algebra C K]

variable (S : CurveData C L) (P : CurveProb F) (ψ₀ : F →+* C)
  (hSF : S.F = (toB P.Fc).map (mapRingHom ψ₀)) (hV : P.ValidFacts) (f : C⟮S.x⟯⟮S.y⟯)
  (hf : (f : L) * aeval S.x ((toPoly P.D).map ψ₀) = S.evXY ((toB P.A).map (mapRingHom ψ₀)))

include hSF hV hf

/-- **Residues along finite branches.** -/
theorem res_branch_fin (a : K) (N : ℕ) (hN : N ≠ 0) (l : List (LaurentSeries K))
    (hl : S.F.map (branchSub N a) = (l.map fun r ↦ X - Polynomial.C r).prod)
    (x : LaurentSeries K) (hx : x ∈ l) :
    LaurentSeries.res (S.embG (branchSub N a) (branchSub_injective N (Nat.pos_of_ne_zero hN) a) x
        (S.root_of_mem hl hx) f *
        LaurentSeries.derivation (HahnSeries.C a + single (N : ℤ) (1 : K))) = 0 ∨
      ((toPoly (mul P.D (discRC P.Fc P.n P.k))).map ((algebraMap C K).comp ψ₀)).eval a = 0 ∧
      ∃ r ∈ P.allRes, ∃ N₀ : ℕ, 0 < N₀ ∧
        (N₀ : K) * LaurentSeries.res (S.embG (branchSub N a)
          (branchSub_injective N (Nat.pos_of_ne_zero hN) a) x (S.root_of_mem hl hx) f *
          LaurentSeries.derivation (HahnSeries.C a + single (N : ℤ) (1 : K))) =
          (N : K) * algebraMap C K (ψ₀ r) := by
  have hNp := Nat.pos_of_ne_zero hN
  by_cases hsp : ((toPoly (mul P.D (discRC P.Fc P.n P.k))).map
      ((algebraMap C K).comp ψ₀)).eval a = 0
  · refine Or.inr ⟨hsp, ?_⟩
    obtain ⟨a0, ha0, hae⟩ := coverCheck_spec _ _ hV.cover ((algebraMap C K).comp ψ₀) a hsp
    obtain ⟨⟨a1, c⟩, hac, rfl⟩ := List.mem_map.mp ha0
    rw [RingHom.comp_apply] at hae
    subst hae
    obtain ⟨hl0, hN0⟩ := CurveProb.length_ys_of_cert (hV.certs _ hac)
    obtain ⟨y, hy, hs0⟩ := S.certFinSys (K := K) P ψ₀ hSF hV a1 c hac
    obtain ⟨k, hk⟩ := S.fin_rel_list _ c.N hN0 _ hs0 N hN l hl x hx
    have ht := transfer_res c.N N hN0 hNp _ _
      (HahnSeries.C (algebraMap C K (ψ₀ a1)) + single (c.N : ℤ) (1 : K))
      (HahnSeries.C (algebraMap C K (ψ₀ a1)) + single (N : ℤ) (1 : K)) (hk f)
      (by rw [CurveData.lsub_Xfin, CurveData.lsub_Xfin, mul_comm])
    obtain ⟨-, hμf, -, hQfl⟩ := hV.prec _ hac
    rw [S.resFin_sem P ψ₀ hSF a1 c hN0 (y k) (S.root_of_split _ _ hs0 k) _ (hy k) hμf hQfl f hf]
      at ht
    exact ⟨_, List.mem_append_left _ (List.mem_flatMap.mpr ⟨(a1, c), hac,
      List.mem_map.mpr ⟨_, S.getD_mem_ys P ψ₀ hSF hV c.ys hl0 k, rfl⟩⟩), c.N, hN0, ht⟩
  · left
    have hDd : toPoly P.D ∣ toPoly (mul P.D (discRC P.Fc P.n P.k)) := ⟨_, toPoly_mul _ _⟩
    have h1 := (S.lb_regular P ψ₀ hSF hV P.D hDd hV.D0 f P.A hf a hsp N hNp x
      (S.root_of_mem hl hx)).mul (lowerBd_single ((N : ℤ) - 1) (N : K))
    rw [SuperData.derivation_branchX N hNp, LaurentSeries.res]
    exact h1 (-1) (by omega)

/-- **Residues along branches above infinity.** -/
theorem res_branch_inf (N : ℕ) (hN : N ≠ 0) (l : List (LaurentSeries K))
    (hl : S.F.map (infSub N) = (l.map fun r ↦ X - Polynomial.C r).prod)
    (x : LaurentSeries K) (hx : x ∈ l) :
    ∃ r ∈ P.allRes, ∃ N₀ : ℕ, 0 < N₀ ∧
      (N₀ : K) * LaurentSeries.res (S.embG (infSub N) (infSub_injective N (Nat.pos_of_ne_zero hN))
        x (S.root_of_mem hl hx) f * LaurentSeries.derivation (single (-(N : ℤ)) (1 : K))) =
        (N : K) * algebraMap C K (ψ₀ r) := by
  obtain ⟨hl0, -⟩ := CurveProb.length_ys_of_cert hV.certInf
  obtain ⟨w, hw, hs0⟩ := S.certInfSys (K := K) P ψ₀ hSF hV
  obtain ⟨k, hk⟩ := S.inf_rel_list P.inf.N hV.infN _ hs0 N hN l hl x hx
  have ht := transfer_res P.inf.N N hV.infN (Nat.pos_of_ne_zero hN) _ _
    (single (-(P.inf.N : ℤ)) (1 : K)) (single (-(N : ℤ)) (1 : K)) (hk f)
    (by rw [CurveData.lsub_Xinf, CurveData.lsub_Xinf, mul_comm])
  rw [S.resInf_sem P ψ₀ hSF hV.infN (w k) (S.root_of_split _ _ hs0 k) _ (hw k) hV.sf hV.Dl
    hV.okA f hf] at ht
  exact ⟨_, List.mem_append_right _
    (List.mem_map.mpr ⟨_, S.getD_mem_ys P ψ₀ hSF hV P.inf.ys hl0 k, rfl⟩), P.inf.N, hV.infN, ht⟩

end VerifiedRisch
