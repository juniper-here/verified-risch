import VerifiedRisch.PadicCands
import RischTragerBronstein.Computable.SquarefreePart
import RischTragerBronstein.Algebraic.NFRoots

/-!
# Roots in a number field: guessed roots first, the norm method for the rest

`rootsF M g`: the candidates of `PadicC.padicCands` that are roots of `g` (checked exactly), then
RTB's `rootsIn` (Trager's norm method with Kronecker factoring, slow on large norms) on what is
left, `g / ∏ (X − r)`, and only if that has positive degree. Usually the guesses are all the
roots and the norm method is not run. Both theorems hold whatever the guesses are:

* `rootsF_sound`: every returned element is a root;
* `rootsF_complete`: for squarefree `g`, the answer exists and contains every root.
-/

open Polynomial

namespace Puis

open CPoly

set_option linter.unusedSectionVars false

section Lin

variable {F : Type*} [Field F] [DecidableEq F]

lemma toPoly_lin (r : F) : toPoly ([-r, 1] : CPoly F) = X - Polynomial.C r := by
  simp [toPoly_cons]; ring

/-- `∏ (X − r)`. -/
def prodLin : List F → CPoly F
  | [] => [1]
  | r :: rs => mul [-r, 1] (prodLin rs)

lemma toPoly_prodLin : ∀ rs : List F, toPoly (prodLin rs) = (rs.map fun r ↦ X - Polynomial.C r).prod
  | [] => by simp [prodLin, toPoly_cons]
  | r :: rs => by rw [prodLin, toPoly_mul, toPoly_lin, toPoly_prodLin rs]; simp

lemma prodLin_dvd {Q : F[X]} (rs : List F) (hrs : ∀ r ∈ rs, Q.eval r = 0) :
    (rs.dedup.map fun r ↦ X - Polynomial.C r).prod ∣ Q := by
  rw [← List.prod_toFinset _ (List.nodup_dedup rs)]
  exact Finset.prod_dvd_of_coprime
    (fun a _ b _ hab ↦ pairwise_coprime_X_sub_C (s := id) Function.injective_id hab)
    (fun r hr ↦ dvd_iff_isRoot.mpr (hrs r (List.mem_dedup.mp (List.mem_toFinset.mp hr))))

lemma toPoly_prodLin_ne (rs : List F) : toPoly (prodLin rs) ≠ 0 := by
  rw [toPoly_prodLin]
  exact List.prod_ne_zero (by simp [X_sub_C_ne_zero])

lemma eval_prodLin_ne (rs : List F) {a : F} (ha : a ∉ rs) : (toPoly (prodLin rs)).eval a ≠ 0 := by
  rw [toPoly_prodLin, eval_list_prod]
  refine List.prod_ne_zero fun h0 ↦ ?_
  obtain ⟨r, hr, e⟩ := List.mem_map.mp h0
  obtain ⟨r', hr', rfl⟩ := List.mem_map.mp hr
  simp only [eval_sub, eval_X, eval_C] at e
  exact ha (sub_eq_zero.mp e ▸ hr')

end Lin

section Fast

variable (M : CPoly ℚ) [Fact (Irreducible (toPoly M))]

/-- The guessed roots of `g`, checked. Irreducible, so that unification never runs the guess. -/
@[irreducible] def guessRoots (g : CPoly (NFC.NF M)) : List (NFC.NF M) :=
  ((PadicC.padicCands M (g.map (·.1)) fun l ↦ Kron.evalC g (NFC.mk M l) == 0).map
    (NFC.mk M)).filter (fun r ↦ Kron.evalC g r == 0) |>.dedup

/-- **Roots in the number field**: the checked guesses, then the norm method on the rest. -/
def rootsF (g : CPoly (NFC.NF M)) : Option (List (NFC.NF M)) :=
  let rs := guessRoots M g
  let q := div g (prodLin rs)
  if degT q = 0 then some rs else (NFC.rootsIn M q).map (rs ++ ·)

lemma guessRoots_nodup (g : CPoly (NFC.NF M)) : (guessRoots M g).Nodup := by
  unfold guessRoots; exact List.nodup_dedup _

lemma guessRoots_root (g : CPoly (NFC.NF M)) {r : NFC.NF M} (h : r ∈ guessRoots M g) :
    (toPoly g).eval r = 0 := by
  unfold guessRoots at h
  have := (List.mem_filter.mp (List.mem_dedup.mp h)).2
  rwa [beq_iff_eq, Kron.evalC_eq] at this

lemma rootsF_split (g : CPoly (NFC.NF M)) :
    toPoly g = toPoly (div g (prodLin (guessRoots M g))) * toPoly (prodLin (guessRoots M g)) := by
  refine div_mul_of_dvd _ _ (toPoly_prodLin_ne _) ?_
  have hd := prodLin_dvd (guessRoots M g) fun r hr ↦ guessRoots_root M g hr
  rw [(guessRoots_nodup M g).dedup] at hd
  rw [toPoly_prodLin]
  exact hd

/-- **Soundness.** -/
theorem rootsF_sound (g : CPoly (NFC.NF M)) {rs : List (NFC.NF M)} (h : rootsF M g = some rs) :
    ∀ r ∈ rs, (toPoly g).eval r = 0 := by
  intro r hr
  unfold rootsF at h
  dsimp only at h
  split_ifs at h with hq
  · obtain rfl := Option.some.inj h
    exact guessRoots_root M g hr
  · obtain ⟨l, hl, rfl⟩ := Option.map_eq_some_iff.mp h
    rcases List.mem_append.mp hr with hr | hr
    · exact guessRoots_root M g hr
    · by_cases hg : toPoly g = 0
      · rw [hg, eval_zero]
      rw [rootsF_split M g, eval_mul, NFC.rootsIn_sound M _ hl r hr, zero_mul]

/-- **Completeness** on squarefree polynomials. -/
theorem rootsF_complete (g : CPoly (NFC.NF M)) (hgsq : Squarefree (toPoly g)) :
    ∃ rs, rootsF M g = some rs ∧ ∀ α : NFC.NF M, (toPoly g).eval α = 0 → α ∈ rs := by
  have hg := hgsq.ne_zero
  have hsplit := rootsF_split M g
  have hroot : ∀ α, (toPoly g).eval α = 0 → α ∉ guessRoots M g →
      (toPoly (div g (prodLin (guessRoots M g)))).eval α = 0 := by
    intro α hα hn
    rw [hsplit, eval_mul] at hα
    exact (mul_eq_zero.mp hα).resolve_right (eval_prodLin_ne _ hn)
  unfold rootsF
  dsimp only
  split_ifs with hd
  · refine ⟨_, rfl, fun α hα ↦ ?_⟩
    by_contra hn
    have hqα := hroot α hα hn
    rw [degT_eq] at hd
    rw [eq_C_of_natDegree_eq_zero hd, eval_C] at hqα
    have hq0 : toPoly (div g (prodLin (guessRoots M g))) = 0 := by
      rw [eq_C_of_natDegree_eq_zero hd, hqα, C_0]
    exact hg (by rw [hsplit, hq0, zero_mul])
  · have hqsq : Squarefree (toPoly (div g (prodLin (guessRoots M g)))) :=
      hgsq.squarefree_of_dvd (Dvd.intro _ hsplit.symm)
    obtain ⟨l, hl, hc⟩ := NFC.rootsIn_complete M _ hqsq
    refine ⟨guessRoots M g ++ l, by rw [hl]; rfl, fun α hα ↦ ?_⟩
    by_cases hn : α ∈ guessRoots M g
    · exact List.mem_append_left _ hn
    · exact List.mem_append_right _ (hc α (hroot α hα hn))

end Fast

end Puis
