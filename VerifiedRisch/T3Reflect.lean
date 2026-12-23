import VerifiedRisch.T3GlobalMap

/-!
# Basis checks descend along an injective field map (N7b, step 5)

RTB's integral-basis completeness (`basisCheckAt_complete`) is over the field of constants of the
curve. Our certificates live over a number field `F'` that embeds into the constants `K` by
`ψ`. `T3GlobalMap` carries a passing check *forward* along an embedding; here the *reverse*, for
the two checks that involve a left inverse:

* `basisCheckAt_reflect`, `basisCheckInfS_reflect`: if the `ψ`-image of the data passes the check
  over `K` (with some left inverse `Lmk`), then the data passes it over `F'` (with some `Lm`).

The expansions commute with `ψ` (RTB's `serTrunc_pext`, `serInf_pext` with the subring `⊤`), so
the equations descend by injectivity; a left inverse over `F'` exists because the columns are
independent over `K`, hence over `F'` (`exists_leftInvCheck`).
-/

open Polynomial

namespace Curves

open CPoly Sup

section Reflect

variable {F K : Type*} [Field F] [DecidableEq F] [Field K] [DecidableEq K] (ψ : F →+* K)

omit [DecidableEq F] [DecidableEq K] in
lemma getD_map_hom (l : List F) (i : ℕ) : (l.map ψ).getD i 0 = ψ (l.getD i 0) := by
  have := List.getD_map ψ (d := (0 : F)) (l := l) (n := i)
  rwa [map_zero] at this

omit [DecidableEq F] [DecidableEq K] in
private lemma hm (x : F) : x ∈ (⊤ : Subring F) := Subring.mem_top x

omit [DecidableEq F] [DecidableEq K] in
private lemma hinS (l : List F) : InS (⊤ : Subring F) l := fun x _ ↦ Subring.mem_top x

omit [DecidableEq F] [DecidableEq K] in
private lemma hinSB (W : List (List F)) : InSB (⊤ : Subring F) W := fun P _ ↦ hinS P

/-- The order of `D(a + Tᴺ)` is unchanged by `ψ`. -/
lemma muD_map (Dc : CPoly F) (a : F) (N : ℕ) :
    muD (Dc.map ψ) (ψ a) N = muD Dc a N ∧
      compC (Dc.map ψ) (shiftC (ψ a) N) = (compC Dc (shiftC a N)).map ψ := by
  set g := ψ.comp (⊤ : Subring F).subtype
  obtain ⟨hs, hs'⟩ := shiftC_pext (g := g) (hm a) N
  obtain ⟨hc, hc'⟩ := compC_pext (g := g) _ hs Dc (hinS Dc)
  rw [pext_top_fun] at hs' hc'
  have e : compC (Dc.map ψ) (shiftC (ψ a) N) = (compC Dc (shiftC a N)).map ψ := by
    rw [hc', hs']
  refine ⟨?_, e⟩
  rw [muD, muD, e]
  have := ordC_pext (g := g) (compC Dc (shiftC a N)) (hinS _) (ordUnit_top ψ _)
  rwa [pext_top_fun] at this

/-- Independence over `F` from a left inverse over `K` of the image. -/
lemma exists_leftInv_of_map (M : ℕ → ℕ → F) (R n : ℕ) {Lmk : List (List K)}
    (h : leftInvCheck Lmk (fun r j ↦ ψ (M r j)) R n = true) :
    ∃ Lm, leftInvCheck Lm M R n = true := by
  refine exists_leftInvCheck M R n fun c hc ↦ ?_
  have := eq_zero_of_leftInvCheck (RingHom.id K) h (fun i ↦ ψ (c i)) (fun r hr ↦ by
    simp only [RingHom.id_apply]
    rw [← map_zero ψ, ← hc r hr, map_sum]
    exact Finset.sum_congr rfl fun j _ ↦ (map_mul ψ _ _).symm)
  funext i
  exact ψ.injective (by simpa using congrFun this i)

/-- **The basis check at a point descends along `ψ`.** -/
theorem basisCheckAt_reflect {n : ℕ} {Bc : List (BPoly F)} {Dc : CPoly F} {a : F}
    {c : BranchCert F} {Lmk : List (List K)}
    (h : basisCheckAt n (Bc.map (·.map (·.map ψ))) (Dc.map ψ) (ψ a)
      ⟨c.N, c.ys.map (·.map ψ), c.prec⟩ Lmk = true) :
    ∃ Lm, basisCheckAt n Bc Dc a c Lm = true := by
  set g := ψ.comp (⊤ : Subring F).subtype
  obtain ⟨hmu, hce⟩ := muD_map ψ Dc a c.N
  simp only [basisCheckAt, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range] at h
  obtain ⟨⟨⟨hlt, hle⟩, hz⟩, hinv⟩ := h
  rw [hmu, hce, List.length_map] at hlt
  rw [hmu] at hle
  have hser : ∀ j k, (serTrunc (Bc.getD j []) Dc a c.N c.prec (c.ys.getD k [])).map ψ =
      serTrunc ((Bc.map (·.map (·.map ψ))).getD j []) (Dc.map ψ) (ψ a) c.N c.prec
        ((c.ys.map (·.map ψ)).getD k []) := fun j k ↦ by
    have := (serTrunc_pext (g := g) (B := Bc.getD j []) (Dc := Dc) (a := a) (N := c.N)
      (prec := c.prec) (yt := c.ys.getD k []) (hinSB _) (hinS _) (hm a) (hinS _) hlt
      (hm _)).2
    rw [pext_top_fun] at this
    rw [getD_mapLLL, getD_mapLL, this]
  have hmat : ∀ r j, matEntry (Bc.map (·.map (·.map ψ))) (Dc.map ψ) (ψ a)
      ⟨c.N, c.ys.map (·.map ψ), c.prec⟩ r j = ψ (matEntry Bc Dc a c r j) := by
    intro r j
    simp only [matEntry]
    rw [hmu, ← hser j (r / c.N), getD_map_hom]
  obtain ⟨Lm, hLm⟩ := exists_leftInv_of_map ψ (matEntry Bc Dc a c) (n * c.N) n (Lmk := Lmk) (by
    have : (fun r j ↦ ψ (matEntry Bc Dc a c r j)) = matEntry (Bc.map (·.map (·.map ψ)))
        (Dc.map ψ) (ψ a) ⟨c.N, c.ys.map (·.map ψ), c.prec⟩ := funext fun r ↦ funext fun j ↦
      (hmat r j).symm
    rw [this]; exact hinv)
  refine ⟨Lm, ?_⟩
  simp only [basisCheckAt, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range]
  refine ⟨⟨⟨hlt, hle⟩, fun j hj k hk t ht ↦ ?_⟩, hLm⟩
  have := hz j hj k hk t (by rw [hmu]; exact ht)
  rw [← hser j k, getD_map_hom] at this
  exact ψ.injective (by rw [this, map_zero])

/-- **The basis check above infinity descends along `ψ`.** -/
theorem basisCheckInfS_reflect {n k : ℕ} {Bc : List (BPoly F)} {Dc : CPoly F} {δ : List ℕ}
    {c : BranchCert F} {Lmk : List (List K)} (hDl : Dc.getLast? = some 1) (hN : 0 < c.N)
    (h : basisCheckInfS n k (Bc.map (·.map (·.map ψ))) (Dc.map ψ) δ
      ⟨c.N, c.ys.map (·.map ψ), c.prec⟩ Lmk = true) :
    ∃ Lm, basisCheckInfS n k Bc Dc δ c Lm = true := by
  set g := ψ.comp (⊤ : Subring F).subtype
  have hU0 : (compC (reflectC (Dc.length - 1) Dc) (shiftC 0 c.N)).getD 0 0 ≠ 0 :=
    infU0_ne_zero (⟨Bc, Dc, δ, [], c, []⟩ : IntBasisCert F) hDl hN
  have hlast : Dc.getD (Dc.length - 1) 0 = 1 := by
    rw [List.getLast?_eq_getElem?] at hDl
    rw [List.getD_eq_getElem?_getD, hDl]; rfl
  have hlen : 0 < Dc.length := by
    rcases Nat.eq_zero_or_pos Dc.length with h0 | h0
    · rw [List.length_eq_zero_iff.1 h0] at hDl; simp at hDl
    · exact h0
  simp only [basisCheckInfS, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range] at h
  obtain ⟨⟨⟨-, -⟩, hj⟩, hinv⟩ := h
  have hser : ∀ j m, (serInf (Bc.getD j []) Dc k (synDelta k Dc (Bc.getD j [])) c.N c.prec
      (c.ys.getD m [])).map ψ =
      serInf ((Bc.map (·.map (·.map ψ))).getD j []) (Dc.map ψ) k
        (synDelta k (Dc.map ψ) ((Bc.map (·.map (·.map ψ))).getD j [])) c.N c.prec
        ((c.ys.map (·.map ψ)).getD m []) := fun j m ↦ by
    have := (serInf_pext (g := g) (B := Bc.getD j []) (Dc := Dc) (k := k)
      (δ := synDelta k Dc (Bc.getD j [])) (N := c.N) (prec := c.prec) (wt := c.ys.getD m [])
      (hinSB _) (hinS _) (hinS _) hU0 (hm _)).2
    rw [pext_top_fun] at this
    rw [getD_mapLLL, getD_mapLL, synDelta_map, this]
  have hmat : ∀ r j, matInfS (Bc.map (·.map (·.map ψ))) (Dc.map ψ) k δ
      ⟨c.N, c.ys.map (·.map ψ), c.prec⟩ r j = ψ (matInfS Bc Dc k δ c r j) := by
    intro r j
    have e := hser j (r / c.N)
    simp only [getD_mapLL, synDelta_map] at e
    simp only [matInfS, getD_mapLL, synDelta_map]
    rw [← e, getD_map_hom]
  obtain ⟨Lm, hLm⟩ := exists_leftInv_of_map ψ (matInfS Bc Dc k δ c) (n * c.N) n (Lmk := Lmk) (by
    have : (fun r j ↦ ψ (matInfS Bc Dc k δ c r j)) = matInfS (Bc.map (·.map (·.map ψ)))
        (Dc.map ψ) k δ ⟨c.N, c.ys.map (·.map ψ), c.prec⟩ := funext fun r ↦ funext fun j ↦
      (hmat r j).symm
    rw [this]; exact hinv)
  refine ⟨Lm, ?_⟩
  simp only [basisCheckInfS, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range]
  refine ⟨⟨⟨hlen, by rw [hlast]; exact one_ne_zero⟩, fun j hjn ↦ ?_⟩, hLm⟩
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hj j hjn
  simp only [getD_mapLLL, synDelta_map, invOKb_map, List.length_map] at h1 h2 h3 h4
  refine ⟨⟨⟨h1, h2⟩, h3⟩, fun m hm' t ht ↦ ?_⟩
  have := h4 m hm' t ht
  have e := hser j m
  simp only [getD_mapLL, synDelta_map] at e this
  rw [← e, getD_map_hom] at this
  exact ψ.injective (by rw [this, map_zero])

end Reflect

end Curves
