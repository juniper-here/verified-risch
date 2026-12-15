import VerifiedRisch.NfRootsCode

/-!
# Roots in a number field: the proof

`nfRoots_spec`: for `P ≠ 0` over `NF f`, `nfRoots f P` lists exactly the roots of `P` in `NF f`.

Completeness follows Trager: with `Q` the squarefree part and `s` a good shift, a root `c` of `P`
gives the root `γ = c + s θ` of `Q_s = Q(z − s θ)` and of its norm `N`; some irreducible factor `g`
of `N` over `ℚ` vanishes at `γ`, and `gcd(Q_s, g)` is then linear with root `γ` (`gcd_linear`).
-/

open Polynomial CPoly

namespace VerifiedRisch.Nf

variable (f : CPoly ℚ) [hf : Fact (Irreducible (toPoly f))]

/-- The norm of `Q_s` is separable exactly when the conjugates of `Q_s` are. -/
lemma normPoly_separable_iff (Q : CPoly (NFK.NF f)) (s : ℕ) :
    squarefreeCheck (normPoly f (qShift f Q s)) = true ↔ (conjProd f Q s).Separable := by
  rw [squarefreeCheck_iff, conjProd, ← normPoly_map]
  exact (separable_map _).symm

/-- The shift that the code picks is good. -/
lemma goodShift_spec (Q : CPoly (NFK.NF f)) (hQ : Squarefree (toPoly Q)) :
    (conjProd f Q (goodShift f Q)).Separable := by
  obtain ⟨s₀, hs₀, hsep⟩ := exists_good_shift f Q hQ
  rw [← normPoly_separable_iff]
  have hmem : s₀ ∈ List.range ((degT f * degT Q) ^ 2 + 1) := by
    rw [List.mem_range, degT_eq, degT_eq]; exact hs₀
  have hsome := List.find?_isSome (p := fun s ↦ squarefreeCheck (normPoly f (qShift f Q s)))
    (xs := List.range ((degT f * degT Q) ^ 2 + 1))
  obtain ⟨s, hs⟩ := Option.isSome_iff_exists.1
    (hsome.2 ⟨s₀, hmem, (normPoly_separable_iff f Q s₀).2 hsep⟩)
  have := List.find?_some hs
  rw [goodShift, hs, Option.getD_some]
  exact this

lemma card_emb_pos : 0 < Fintype.card (A f →ₐ[ℚ] E) := by
  rw [card_emb]; exact Irreducible.natDegree_pos hf.out

/-- A root of `Ps` in `NF f` is a root of its norm. -/
lemma aeval_normPoly_eq_zero (Ps : CPoly (NFK.NF f)) {γ : NFK.NF f}
    (hγ : (toPoly Ps).eval γ = 0) : aeval γ (toPoly (normPoly f Ps)) = 0 := by
  obtain ⟨φ₀⟩ := Fintype.card_pos_iff.1 (card_emb_pos f)
  apply sig_injective f φ₀
  rw [map_zero, aeval_def, hom_eval₂, sig_algebraMap, ← eval_map, normPoly_map, eval_prod]
  refine Finset.prod_eq_zero (Finset.mem_univ φ₀) ?_
  rw [eval_map, eval₂_at_apply, hγ, map_zero]

/-- A positive-degree polynomial over `ℚ` with a root `γ` has an irreducible factor in the
factor list with root `γ`. -/
lemma exists_factor_root (N : CPoly ℚ) (hN : toPoly N ≠ 0) {γ : NFK.NF f}
    (hγ : aeval γ (toPoly N) = 0) :
    ∃ g ∈ Kron.factorQ (degT N) N, Irreducible (toPoly g) ∧ aeval γ (toPoly g) = 0 := by
  have hpos : 0 < (toPoly N).natDegree := by
    by_contra h0
    obtain ⟨a, ha⟩ := natDegree_eq_zero.1 (by omega : (toPoly N).natDegree = 0)
    rw [← ha, aeval_C] at hγ
    have ha0 : a ≠ 0 := fun h0 ↦ hN (by rw [← ha, h0, C_0])
    exact ha0 ((algebraMap ℚ (NFK.NF f)).injective (by rw [hγ, map_zero]))
  obtain ⟨hirr, k, hk, hprod⟩ := Kron.factorQ_spec (degT N) N hpos (degT_eq N).ge
  rw [hprod, map_mul, aeval_C, map_list_prod, List.map_map] at hγ
  have hk' : algebraMap ℚ (NFK.NF f) k ≠ 0 := (_root_.map_ne_zero _).2 hk
  obtain ⟨x, hx, hx0⟩ := List.mem_map.1 (List.prod_eq_zero_iff.1 ((mul_eq_zero.1 hγ).resolve_left hk'))
  exact ⟨x, hx, Kron.irredQ_sound x (hirr x hx), hx0⟩

/-- **The number-field root finder finds exactly the roots.** -/
theorem nfRoots_spec (P : CPoly (NFK.NF f)) (hP : toPoly P ≠ 0) (c : NFK.NF f) :
    c ∈ nfRoots f P ↔ (toPoly P).eval c = 0 := by
  unfold nfRoots
  rw [List.mem_filter, decide_eq_true_iff, Kron.evalC_eq]
  refine ⟨fun h ↦ h.2, fun hc ↦ ⟨?_, hc⟩⟩
  set Q := sqfreePart P with hQdef
  have hQ0 : toPoly Q ≠ 0 := fun h0 ↦ hP (by rw [sqfreePart_mul P hP, ← hQdef, h0, zero_mul])
  have hQsq : Squarefree (toPoly Q) := squarefree_sqfreePart P hP
  have hQc : (toPoly Q).eval c = 0 := eval_sqfreePart_eq_zero P hP hc
  set s := goodShift f Q with hsdef
  have hsep : (conjProd f Q s).Separable := goodShift_spec f Q hQsq
  set Ps := qShift f Q s with hPsdef
  set γ := c + (s : NFK.NF f) * theta f with hγdef
  have hγ : (toPoly Ps).eval γ = 0 := by
    rw [hPsdef, qShift, shiftP, toPoly_shiftP, eval_comp, eval_sub, eval_X, eval_C, hγdef,
      add_sub_cancel_right, hQc]
  set N := normPoly f Ps with hNdef
  have hN0 : toPoly N ≠ 0 := by
    intro h0
    have := hsep.ne_zero
    rw [conjProd, ← normPoly_map, ← hPsdef, ← hNdef, h0, Polynomial.map_zero] at this
    exact this rfl
  obtain ⟨g, hg, hgirr, hgγ⟩ := exists_factor_root f N hN0 (aeval_normPoly_eq_zero f Ps hγ)
  set G := g.map fun q : ℚ ↦ (q : NFK.NF f) with hGdef
  have hGt : toPoly G = (toPoly g).map (algebraMap ℚ _) := toPoly_map_ratCast g
  obtain ⟨hd1, hd2⟩ := egcd_dvd Ps G
  rw [hGt] at hd2
  obtain ⟨hdeg, hroot⟩ := gcd_linear f hsep hγ hgirr hgγ hd1 hd2
    (fun k hk1 hk2 ↦ dvd_egcd Ps G hk1 (hGt ▸ hk2))
  have hne : trim (egcd Ps G).1 ≠ [] := fun h0 ↦ by
    rw [(trim_eq_nil_iff _).1 h0] at hdeg; simp at hdeg
  have hlen : (trim (egcd Ps G).1).length = 2 := by rw [length_trim hne, hdeg]
  have hlin : linRoot f Ps g = some γ := by
    simp only [linRoot, ← hGdef, hlen, ↓reduceIte, ← root_of_length_two _ hlen hroot]
  show c ∈ (Kron.factorQ (degT N) N).filterMap fun g ↦
    (linRoot f Ps g).map (· - (s : NFK.NF f) * theta f)
  rw [List.mem_filterMap]
  exact ⟨g, hg, by rw [hlin, Option.map_some, hγdef, add_sub_cancel_right]⟩

end VerifiedRisch.Nf
