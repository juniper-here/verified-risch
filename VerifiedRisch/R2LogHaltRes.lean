import VerifiedRisch.R2LogPartTSpec

/-!
# N7b halting, step 7: the computed residues are among the found roots

If every nonzero root of the residue polynomial `R` (in the constants) is the image of one of the
codes `rs`, then each computed residue `resFin / N` of the place certificate is `0` or `emb r`
for some `r ∈ rs` (the `hres` check of `certOK`).
-/

open Polynomial HahnSeries Curves Differential IntermediateField

namespace VerifiedRisch.R2

set_option linter.unusedSectionVars false

open GPoly Ech Round2 CPoly Sup EllQuad.QCoords

variable {α K : Type*} [Field K] [CharZero K] [Differential K] {O : COps α} {M : CField α K O}
variable {L : Type*} [Field L] [CharZero L] [Algebra K[X] L] [FaithfulSMul K[X] L]
  [NoZeroSMulDivisors K[X] L] [Algebra K L] [IsScalarTower K K[X] L] {θ : L} {k : ℕ}
  {fs : Row α}

local notation "QK" => AlgebraicClosure K

variable (S : Setup M θ k fs) {oW : Ord α} (G : Good M k oW) (Ob : Subalgebra K[X] L)
  (hO : ∀ x, x ∈ Ob ↔ x ∈ ordOf M θ k oW)
  (hOF : ∀ x ∈ Ob, x ∈ K⟮(S.curve fs).x⟯⟮(S.curve fs).y⟯)
  (hreg : ∀ v : K⟮(S.curve fs).x⟯⟮(S.curve fs).y⟯, (v : L) ∈ Ob ↔ RegAll (AlgebraicClosure K) v)

section Res

variable {F : Type*} [Field F] [DecidableEq F] [CharZero F] [EllQuad.QCoords F]
variable (D : GPoly α) (Gr : Row α) (R : K[X])
  (hc : IsCoprime (toPoly M D) (derivative (toPoly M D)))
  (hroot : ∀ β : Br (S.curve fs) (AlgebraicClosure K), evA β.a (toPoly M D) = 0 →
    evA (bev S Ob hOF hreg β (elt S G Ob hO (rsem M Gr)) /
      evA β.a (derivative (toPoly M D))) R = 0)

include hreg hc hroot in
/-- **The computed residues are `0` or among the found roots.** -/
theorem hres_of_roots (P : CurveProb F) (ψ : F →+* K)
    (hSF : (S.curve fs).F = (toB P.Fc).map (mapRingHom ψ)) (hV : P.ValidFacts)
    (hfE : (S.curve fs).fE P ψ = toFF S Ob hOF (elt S G Ob hO (rsem M Gr)) *
      (⟨aeval (S.curve fs).x (toPoly M D), (S.curve fs).aeval_mem _⟩ :
        K⟮(S.curve fs).x⟯⟮(S.curve fs).y⟯)⁻¹)
    {T : GlobalCert F} {Pc : PlaceCert F} (hPc : Pc.Facts T.Fc T.n) {eL : List ℕ} {s : ℕ}
    {j₀ : Fin (dim F)} (hTR : TorsResFactsP P T Pc (eL.map (↑)) s j₀)
    (rs : List α) (emb : α → F)
    (hrsc : ∀ ρ : F, ρ ≠ 0 → R.IsRoot (ψ ρ) → ∃ r ∈ rs, ρ = emb r) :
    ∀ j < Pc.fib.length, ∀ kk < T.n,
      P.resFin (Pc.fα j) (Pc.fc j) (Pc.apx j kk) / Pc.fN j = 0 ∨
        ∃ r ∈ rs, P.resFin (Pc.fα j) (Pc.fc j) (Pc.apx j kk) / Pc.fN j = emb r := by
  classical
  intro j hj kk hkk
  have hnS : (S.curve fs).F.natDegree = T.n := by
    rw [(S.curve fs).natDegree_F_eq P ψ hSF hV, hTR.n]
  have hmon : (toB T.Fc).Monic := by rw [hTR.Fc]; exact hV.mon
  have hSF' : (S.curve fs).F = (toB T.Fc).map (mapRingHom ψ) := by rw [hTR.Fc]; exact hSF
  have hdegT : (toB T.Fc).natDegree = T.n := by rw [hTR.Fc, hV.deg, hTR.n]
  have hPc' : Pc.Facts T.Fc (toB T.Fc).natDegree := by rw [hdegT]; exact hPc
  have hsplit := split_places_map (S.curve fs) ψ T.Fc hmon hSF' Pc hPc' j hj
  have hn0 : 0 < T.n := by
    have : (S.curve fs).F.natDegree = k + 1 := curveF_natDegree fs
    omega
  have hN0 : 0 < Pc.fN j := by
    obtain ⟨-, hrt⟩ := hPc.rt j hj
    obtain ⟨hπ, -, hs, hNe, -⟩ := hrt 0 hn0
    rw [hNe]; exact Nat.mul_pos hs (hPc.pl _ hπ).2.1
  obtain ⟨hμf, hQfl, -⟩ := hTR.Γpt j hj
  set kF : Fin (S.curve fs).F.natDegree := ⟨kk, by rw [hnS]; exact hkk⟩ with hkF
  have hsC : (S.curve fs).F.map (branchSub (C := K) (K := K) (Pc.fN j) (ψ (Pc.fα j))) =
      ∏ kk : Fin (S.curve fs).F.natDegree, (X - Polynomial.C (rCC ψ T.Fc Pc j kk)) := hsplit.1
  have hlf := (S.curve fs).split_lmap (K := QK) (Pc.fN j) (ψ (Pc.fα j))
    (fun kk ↦ rCC ψ T.Fc Pc j kk) hsC
  have hr : ((S.curve fs).F.map (branchSub (Pc.fN j) (algebraMap K QK (ψ (Pc.fα j))))).eval
      (lmap (algebraMap K QK) (rCC ψ T.Fc Pc j kF)) = 0 := by
    rw [hlf, eval_list_prod]
    refine List.prod_eq_zero ?_
    simp only [List.map_map, List.mem_map, List.mem_ofFn]
    exact ⟨_, ⟨kF, rfl⟩, by simp⟩
  set ρf := P.resFin (Pc.fα j) (Pc.fc j) (Pc.apx j kk) with hρf
  have hNF : (Pc.fN j : F) ≠ 0 := by exact_mod_cast hN0.ne'
  set β : Br (S.curve fs) QK := ⟨algebraMap K QK (ψ (Pc.fα j)), Pc.fN j, hN0.ne', _, hr⟩ with hβ
  have hG : 0 ≤ ((S.curve fs).embG (branchSub (Pc.fN j) (algebraMap K QK (ψ (Pc.fα j))))
      (branchSub_injective _ hN0 _) (lmap (algebraMap K QK) (rCC ψ T.Fc Pc j kF)) hr
      (toFF S Ob hOF (elt S G Ob hO (rsem M Gr)))).order :=
    (hreg _).1 (elt S G Ob hO (rsem M Gr)).2 β
  by_cases hDa : ((toPoly M D).map (algebraMap K QK)).eval (algebraMap K QK (ψ (Pc.fα j))) = 0
  · have hD' := deriv_ne_of_coprime hc (algebraMap K QK) _ hDa
    have hval := (S.curve fs).coeff_rCC P ψ hSF hV hTR.n hPc j hj kF hμf hQfl _ rfl hr hN0
      (toFF S Ob hOF (elt S G Ob hO (rsem M Gr))) (toPoly M D) hfE hG hDa hD'
    have hbev : bev S Ob hOF hreg β (elt S G Ob hO (rsem M Gr)) =
        algebraMap K QK (ψ ρf) / (Pc.fN j : QK) *
          ((derivative (toPoly M D)).map (algebraMap K QK)).eval
            (algebraMap K QK (ψ (Pc.fα j))) := hval
    have h1 := hroot β hDa
    have hq : evA β.a (derivative (toPoly M D)) ≠ 0 := hD'
    have hβa : β.a = algebraMap K QK (ψ (Pc.fα j)) := rfl
    have hNQ : (Pc.fN j : QK) ≠ 0 := by exact_mod_cast hN0.ne'
    have hdiv : bev S Ob hOF hreg β (elt S G Ob hO (rsem M Gr)) /
        evA β.a (derivative (toPoly M D)) = algebraMap K QK (ψ (ρf / Pc.fN j)) := by
      rw [hbev, div_eq_iff hq, map_div₀, map_div₀, map_natCast, map_natCast]
    rw [hdiv] at h1
    have hroot' : R.IsRoot (ψ (ρf / Pc.fN j)) := by
      have : algebraMap K QK (R.eval (ψ (ρf / Pc.fN j))) = 0 := by
        rw [← h1, evA, Polynomial.eval_map, Polynomial.eval₂_at_apply]
      exact (map_eq_zero_iff _ (algebraMap K QK).injective).1 this
    by_cases h0 : ρf / Pc.fN j = 0
    · exact Or.inl h0
    · exact Or.inr (hrsc _ h0 hroot')
  · have hDa' : (algebraMap K QK).comp (RingHom.id K) = algebraMap K QK := rfl
    have := (S.curve fs).resFin_eq_zero P ψ hSF hV hTR.n hPc j hj kF hμf hQfl _ rfl hr hN0
      (toFF S Ob hOF (elt S G Ob hO (rsem M Gr))) (toPoly M D) hfE hG hDa
    left
    have h0 : ρf = 0 := this
    rw [h0, zero_div]

end Res

end VerifiedRisch.R2

namespace VerifiedRisch.R2

section Dedup

variable {α : Type*} {K : Type*} [Field K] [Differential K] {O : COps α} (M : CField α K O)

lemma dedupO_comp_aux : ∀ (rs acc : List α) (r : α),
    ((∃ s ∈ acc, M.sem s = M.sem r) ∨ r ∈ rs) →
    ∃ r' ∈ rs.foldl (fun acc r ↦ if acc.any fun s ↦ O.isZero (O.add s (O.neg r)) then acc
      else acc ++ [r]) acc, M.sem r' = M.sem r := by
  intro rs
  induction rs with
  | nil =>
    intro acc r h
    rcases h with h | h
    · exact h
    · simp at h
  | cons x rs ih =>
    intro acc r h
    rw [List.foldl_cons]
    split_ifs with hx
    · refine ih acc r ?_
      rcases h with h | h
      · exact Or.inl h
      · rcases List.mem_cons.1 h with rfl | h
        · rw [List.any_eq_true] at hx
          obtain ⟨s, hs, hz⟩ := hx
          rw [M.isZero_iff, M.sem_add, M.sem_neg, add_neg_eq_zero] at hz
          exact Or.inl ⟨s, hs, hz⟩
        · exact Or.inr h
    · refine ih _ r ?_
      rcases h with ⟨s, hs, he⟩ | h
      · exact Or.inl ⟨s, List.mem_append_left _ hs, he⟩
      · rcases List.mem_cons.1 h with rfl | h
        · exact Or.inl ⟨r, List.mem_append_right _ (List.mem_singleton_self _), rfl⟩
        · exact Or.inr h

/-- **`dedupO` loses no value.** -/
lemma dedupO_complete {rs : List α} {r : α} (h : r ∈ rs) :
    ∃ r' ∈ dedupO O rs, M.sem r' = M.sem r :=
  dedupO_comp_aux M rs [] r (Or.inr h)

end Dedup

end VerifiedRisch.R2
