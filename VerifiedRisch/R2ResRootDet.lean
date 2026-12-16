import VerifiedRisch.R2ResRoot
import VerifiedRisch.R2OneW

/-!
# Branch values are roots of the residue polynomial: the determinant (step 6e, bridge T2e)

Row `d i + j` of `resRows` holds the coordinates of `xʲ wᵢ (Z D′ − G)` in `Ō / D Ō`
(`getD_resRows`). Applying the covector `cvec` of `bev` (`flat_sum`) to that row at
`Z = v = bev(G)/D′(a)` gives `aʲ bev(wᵢ) (v D′(a) − bev(G)) = 0`; `cvec` is nonzero because
`bev 1 = 1`. So the matrix `v Δ + Γ` is singular, and `v` is a root of `resPoly`
(`resPoly_root`).
-/

open Polynomial HahnSeries Curves Differential IntermediateField

namespace VerifiedRisch.R2

set_option linter.unusedSectionVars false

open GPoly Ech Round2

section Rows

variable {α : Type*} (O : COps α) (n : ℕ)

/-- The code of `xʲ`. -/
def xPow (j : ℕ) : GPoly α := List.replicate j O.zero ++ [O.one]

lemma toPoly_xPow {K : Type*} [Field K] [Differential K] {O : COps α} (M : CField α K O) (j : ℕ) :
    toPoly M (xPow O j) = X ^ j := by
  have h0 : ∀ j, toPoly M (List.replicate j O.zero) = 0 := fun j ↦ by
    induction j with
    | zero => rfl
    | succ j ih => simp [List.replicate_succ, ih, M.sem_zero]
  rw [xPow, GPoly.toPoly_append, h0, List.length_replicate]
  simp [M.sem_one]

/-- **Row `d i + j` of `resRows`**, entry `m`: `[−gₘ, δₘ]` for `xʲ wᵢ G` and `xʲ D′ wᵢ`. -/
lemma getD_resRows (T : List (List (Row α))) (D : GPoly α) (G : Row α) {i j m : ℕ} (hi : i < n)
    (hj : j < D.length - 1) (hm : m < n * (D.length - 1)) :
    (((resRows O n T D G).getD ((D.length - 1) * i + j) []).getD m []) =
      [O.neg ((flatMod O n D (D.length - 1) (mkRow n fun l ↦
          GPoly.mul O (xPow O j) (ent l (mulW O n T i G)))).getD m O.zero),
        (flatMod O n D (D.length - 1) (mkRow n fun l ↦
          if l = i then GPoly.mul O (xPow O j) (GPoly.derivX O D) else [])).getD m O.zero] := by
  rw [resRows, getD_flatMap_len (D.length - 1) _ (fun _ ↦ by simp) _ _ (by simpa using hi) hj]
  simp only [List.getElem_range, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range hj, List.getElem?_range hm, Option.map_some, Option.getD_some]
  rfl

end Rows

variable {α K : Type*} [Field K] [CharZero K] [Differential K] {O : COps α} {M : CField α K O}
variable {L : Type*} [Field L] [CharZero L] [Algebra K[X] L] [FaithfulSMul K[X] L]
  [NoZeroSMulDivisors K[X] L] [Algebra K L] [IsScalarTower K K[X] L] {θ : L} {k : ℕ}
  {fs : Row α} (S : Setup M θ k fs)
variable {K' : Type*} [Field K'] [CharZero K'] [Algebra K K']
variable (Ob : Subalgebra K[X] L)
  (hOF : ∀ x ∈ Ob, x ∈ K⟮(S.curve fs).x⟯⟮(S.curve fs).y⟯)
  (hreg : ∀ v : K⟮(S.curve fs).x⟯⟮(S.curve fs).y⟯, (v : L) ∈ Ob ↔ RegAll K' v)
  (β : Br (S.curve fs) K') {o : Ord α} (G : Good M k o) (hO : ∀ x, x ∈ Ob ↔ x ∈ ordOf M θ k o)

/-- `bev (xʲ D′ wᵢ) = aʲ D′(a) bev(wᵢ)`. -/
lemma bev_rowD (D : GPoly α) {i : ℕ} (hi : i < k + 1) (j : ℕ) :
    bev S Ob hOF hreg β (elt S G Ob hO (rsem M (mkRow (k + 1) fun l ↦
      if l = i then GPoly.mul O (xPow O j) (GPoly.derivX O D) else []))) =
      β.a ^ j * evA β.a (derivative (toPoly M D)) * bw S Ob hOF hreg β G hO i := by
  rw [bev_elt, Finset.sum_eq_single i]
  · rw [rsem_mkRow]
    simp [hi, toPoly_xPow]
  · intro l _ hl
    rw [rsem_mkRow]
    simp [hl]
  · intro h; exact absurd (Finset.mem_range.2 hi) h

/-- `bev (xʲ wᵢ G) = aʲ bev(wᵢ) bev(G)`. -/
lemma bev_rowG (Gr : Row α) {i : ℕ} (hi : i < k + 1) (j : ℕ) :
    bev S Ob hOF hreg β (elt S G Ob hO (rsem M (mkRow (k + 1) fun l ↦
      GPoly.mul O (xPow O j) (ent l (mulW O (k + 1) (table O (k + 1) fs o) i Gr))))) =
      β.a ^ j * bw S Ob hOF hreg β G hO i * bev S Ob hOF hreg β (elt S G Ob hO (rsem M Gr)) := by
  have h : elt S G Ob hO (rsem M (mkRow (k + 1) fun l ↦
      GPoly.mul O (xPow O j) (ent l (mulW O (k + 1) (table O (k + 1) fs o) i Gr)))) =
      (X ^ j : K[X]) • elt S G Ob hO (rsem M (mulW O (k + 1) (table O (k + 1) fs o) i Gr)) := by
    rw [← elt_smul]
    exact elt_congr S G Ob hO fun l hl ↦ by
      rw [rsem_mkRow]; simp [hl, toPoly_xPow, rsem]
  rw [h, bev_smul, elt_mulW S G Ob hO ⟨i, hi⟩, map_mul, bw]
  simp [hi, mul_assoc]

include hreg in
/-- **Branch values are roots of the residue polynomial.** Over a root `a` of `D` with
`D′(a) ≠ 0`, the value `bev(G)/D′(a)` of `G/D′` at the branch `β` is a root of `resPoly`. -/
theorem resPoly_root (D : GPoly α) (hD0 : toPoly M D ≠ 0)
    (hdeg : (toPoly M D).natDegree = D.length - 1) (hDa : evA β.a (toPoly M D) = 0)
    (hD' : evA β.a (derivative (toPoly M D)) ≠ 0) (Gr : Row α) :
    evA (bev S Ob hOF hreg β (elt S G Ob hO (rsem M Gr)) / evA β.a (derivative (toPoly M D)))
      (toPoly M (resPoly O (k + 1) (table O (k + 1) fs o) D Gr)) = 0 := by
  set d := D.length - 1
  set T := table O (k + 1) fs o
  set v := bev S Ob hOF hreg β (elt S G Ob hO (rsem M Gr)) / evA β.a (derivative (toPoly M D))
  set f : K[X] →+* K' := (evalRingHom v).comp (mapRingHom (algebraMap K K'))
  have hf : ∀ p, evA v p = f p := fun _ ↦ rfl
  set cv : Fin ((k + 1) * d) → K' := fun m ↦ cvec S Ob hOF hreg β G hO d m
  rw [hf, toPoly_resPoly, RingHom.map_det]
  refine (Matrix.exists_mulVec_eq_zero_iff).1 ⟨cv, ?_, ?_⟩
  · intro h0
    have h1 := flat_sum S Ob hOF hreg β G hO D hD0 hdeg hDa (oneW O (k + 1) o)
    rw [elt_oneW, map_one] at h1
    obtain ⟨m, hm, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero (h1 ▸ one_ne_zero)
    apply hne
    have : cvec S Ob hOF hreg β G hO d m = 0 := congrFun h0 ⟨m, Finset.mem_range.1 hm⟩
    rw [this, mul_zero]
  · funext r
    obtain ⟨r, hr⟩ := r
    have hr' : r < (k + 1) * d := hr
    have hd : 0 < d := Nat.pos_of_ne_zero fun h ↦ by rw [h, mul_zero] at hr'; omega
    set i := r / d
    set j := r % d
    have hi : i < k + 1 := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
    have hj : j < d := Nat.mod_lt _ hd
    have hrij : r = d * i + j := (Nat.div_add_mod r d).symm
    simp only [Matrix.mulVec, dotProduct, RingHom.mapMatrix_apply, Matrix.map_apply,
      Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, map_add, map_mul, f,
      RingHom.comp_apply, coe_mapRingHom, Polynomial.map_X, Polynomial.map_C, coe_evalRingHom,
      eval_X, eval_C, Pi.zero_apply, cv]
    unfold resMat
    simp only [Matrix.of_apply]
    rw [Fin.sum_univ_eq_sum_range (fun m ↦ (v * algebraMap K K' (M.sem
      ((((resRows O (k + 1) T D Gr).getD r []).getD m []).getD 1 O.zero)) + algebraMap K K'
      (M.sem ((((resRows O (k + 1) T D Gr).getD r []).getD m []).getD 0 O.zero))) *
        cvec S Ob hOF hreg β G hO d m)]
    rw [Finset.sum_congr rfl fun m hm ↦ by
      rw [hrij, getD_resRows O (k + 1) T D Gr hi hj (Finset.mem_range.1 hm)]]
    simp only [List.getD_cons_succ, List.getD_cons_zero, M.sem_neg, map_neg, add_mul (R := K'),
      neg_mul, Finset.sum_add_distrib, Finset.sum_neg_distrib, mul_assoc, ← Finset.mul_sum]
    rw [flat_sum S Ob hOF hreg β G hO D hD0 hdeg hDa, flat_sum S Ob hOF hreg β G hO D hD0 hdeg hDa,
      bev_rowD S Ob hOF hreg β G hO D hi, bev_rowG S Ob hOF hreg β G hO Gr hi]
    rw [show v * (β.a ^ j * evA β.a (derivative (toPoly M D)) * bw S Ob hOF hreg β G hO i) =
      β.a ^ j * bw S Ob hOF hreg β G hO i * (v * evA β.a (derivative (toPoly M D))) by ring,
      div_mul_cancel₀ _ hD']
    ring

end VerifiedRisch.R2
