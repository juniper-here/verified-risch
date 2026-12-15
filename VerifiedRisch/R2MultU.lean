import VerifiedRisch.R2Mult

/-!
# Round 2: the multiplier kernel (milestone 2, step 4c)

`mem_U_iff`: `c` lies in the span of the rows `U` that `step` computes exactly when `z = elt c`
maps the radical `I` of `pŌ` into `pI`.
-/

open Polynomial

set_option linter.unusedSectionVars false

namespace VerifiedRisch.R2

open GPoly Ech Round2

variable {α K : Type*} [Field K] [Differential K] {O : COps α} {M : CField α K O}
variable {L : Type*} [Field L] [Algebra K[X] L] [NoZeroSMulDivisors K[X] L] {θ : L} {k : ℕ}
variable {fs : Row α} (S : Setup M θ k fs) {o : Ord α} (G : Good M k o)
  (Ob : Subalgebra K[X] L) (hO : ∀ x, x ∈ Ob ↔ x ∈ ordOf M θ k o)

lemma ent_mkRow (len : ℕ) (f : ℕ → GPoly α) {s : ℕ} (hs : s < len) : ent s (mkRow len f) = f s := by
  simp [ent, mkRow, List.getD_eq_getElem?_getD, hs]

lemma mat_multRows (T : List (List (Row α))) (Tr Gs : List (Row α)) {i t s : ℕ}
    (hi : i < k + 1) (ht : t < Gs.length) (hs : s < 2 * (k + 1)) :
    mat (multRows O (k + 1) T Tr Gs) i (2 * (k + 1) * t + s) =
      if s < k + 1 then ent s (mulW O (k + 1) T i Gs[t])
      else xTr O (k + 1) Tr (mulW O (k + 1) T i Gs[t]) (s - (k + 1)) := by
  rw [mat, multRows, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi]
  simp only [Option.map_some, Option.getD_some]
  rw [ent_flatMap (2 * (k + 1)) _ (fun g ↦ by simp [mkRow]) Gs ht hs, ent_mkRow _ _ hs]

variable (p : K[X]) [IsReduced (K[X] ⧸ Ideal.span {p})] [Algebra ℚ (K[X] ⧸ Ideal.span {p})]

lemma elt_zero : elt S G Ob hO 0 = 0 := by simp [elt]

lemma solve_length (Ls : List (Row α)) (v : Row α) : (solve O Ls v).length = Ls.length := by
  obtain ⟨N, hN⟩ : ∃ N, Ls.length = N := ⟨_, rfl⟩
  induction N generalizing Ls v with
  | zero => rw [List.length_eq_zero_iff.1 hN]; simp [solve]
  | succ N ih =>
    obtain _ | ⟨r, rs⟩ := Ls
    · simp at hN
    · rw [solve, List.length_cons, List.length_cons, ih _ _ (by simpa using hN), List.length_map]

include G in
lemma tab_length (i l : ℕ) : (tab (table O (k + 1) fs o) i l).length ≤ k + 1 := by
  simp only [tab, table, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases o.2[i]? with
  | none => simp
  | some a =>
    simp only [Option.map_some, Option.getD_some, List.getElem?_map]
    cases o.2[l]? with
    | none => simp
    | some b => simp [solve_length, G.length]

include G in
lemma mulW_supp (i : ℕ) (g : Row α) :
    rsem M (mulW O (k + 1) (table O (k + 1) fs o) i g) ∈ supp (k + 1) := by
  rw [mulW, rsem_eq_sum_getD]
  refine Submodule.sum_mem _ fun l _ ↦ Submodule.smul_mem _ _ fun j hj ↦ ?_
  apply rsem_of_length_le
  rw [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases (List.range (k + 1))[l]? with
  | none => simp
  | some l' => simpa using (tab_length G i l').trans hj

/-- `z ↦ z x ∈ pI` for all `x ∈ I` can be checked on the rows that span `I`. -/
lemma forall_rad_iff (pc : GPoly α) (hpc : toPoly M pc = p) (z : Ob) :
    (∀ x ∈ rad Ob p, z * x ∈ pRad Ob p) ↔
      ∀ g ∈ kerMod O (k + 1) (k + 1) (traceM O (k + 1) (table O (k + 1) fs o)) (fun _ ↦ pc),
        z * elt S G Ob hO (rsem M g) ∈ pRad Ob p := by
  set Gs := kerMod O (k + 1) (k + 1) (traceM O (k + 1) (table O (k + 1) fs o)) (fun _ ↦ pc)
  have hsupp : ∀ g ∈ Gs, rsem M g ∈ supp (k + 1) := fun g hg ↦
    ((mem_kerMod M _ _ _ _ _).1 (mem_spanR M Gs hg)).1
  constructor
  · intro h g hg
    exact h _ ((mem_rad_iff_ker S G Ob hO p pc hpc (hsupp g hg)).2 (mem_spanR M Gs hg))
  · intro h x hx
    rw [← elt_crd S G Ob hO x] at hx ⊢
    have hm := (mem_rad_iff_ker S G Ob hO p pc hpc (crd_supp S G Ob hO x)).1 hx
    rw [spanR_eq_span] at hm
    generalize crd S G Ob hO x = v at hm ⊢
    induction hm using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨g, hg, rfl⟩ := hv
      exact h g hg
    | zero => exact ⟨0, zero_mem _, by rw [elt_zero, mul_zero, smul_zero]⟩
    | add v w _ _ hv hw =>
      obtain ⟨u1, hu1, e1⟩ := hv
      obtain ⟨u2, hu2, e2⟩ := hw
      exact ⟨u1 + u2, add_mem hu1 hu2, by rw [elt_add, mul_add, e1, e2, smul_add]⟩
    | smul a v _ hv =>
      obtain ⟨u, hu, e⟩ := hv
      refine ⟨a • u, ?_, by rw [elt_smul, mul_smul_comm, e, smul_comm]⟩
      rw [Algebra.smul_def]; exact Ideal.mul_mem_left _ _ hu

/-- **The multiplier kernel.** -/
theorem mem_U_iff (hp : p ≠ 0) (pc : GPoly α) (hpc : toPoly M pc = p) {c : ℕ → K[X]}
    (hc : c ∈ supp (k + 1)) :
    c ∈ spanR M (let T := table O (k + 1) fs o
      let Tr := traceM O (k + 1) T
      let Gs := kerMod O (k + 1) (k + 1) Tr fun _ ↦ pc
      kerMod O (2 * (k + 1) * Gs.length) (k + 1) (multRows O (k + 1) T Tr Gs)
        (multMod O (k + 1) pc)) ↔
      ∀ x ∈ rad Ob p, elt S G Ob hO c * x ∈ pRad Ob p := by
  rw [forall_rad_iff S G Ob hO p pc hpc]
  set T := table O (k + 1) fs o
  set Tr := traceM O (k + 1) T
  set Gs := kerMod O (k + 1) (k + 1) Tr fun _ ↦ pc
  have hsupp : ∀ g ∈ Gs, rsem M g ∈ supp (k + 1) := fun g hg ↦
    ((mem_kerMod M _ _ _ _ _).1 (mem_spanR M Gs hg)).1
  simp only
  rw [mem_kerMod]
  -- the coordinates of `elt c · elt g`
  set y : Row α → ℕ → K[X] := fun g ↦ ∑ i ∈ Finset.range (k + 1),
    c i • rsem M (mulW O (k + 1) T i g)
  have hy : ∀ g, elt S G Ob hO (y g) = elt S G Ob hO c * elt S G Ob hO (rsem M g) := by
    intro g
    rw [elt_sum, elt, Finset.sum_mul, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [elt_mulW S G Ob hO i, smul_mul_assoc]
  have hysupp : ∀ g, y g ∈ supp (k + 1) := fun g ↦ Submodule.sum_mem _ fun i _ ↦
    Submodule.smul_mem _ _ (mulW_supp G i _)
  have hmod : ∀ t s, s < 2 * (k + 1) → toPoly M (multMod O (k + 1) pc (2 * (k + 1) * t + s)) =
      if s < k + 1 then p else p * p := by
    intro t s hs
    rw [multMod, show (2 * (k + 1) * t + s) % (2 * (k + 1)) = s by
      rw [Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hs]]
    split_ifs <;> simp [hpc]
  have hcol1 : ∀ t (ht : t < Gs.length) s, s < k + 1 →
      ∑ i ∈ Finset.range (k + 1), c i * toPoly M (mat (multRows O (k + 1) T Tr Gs) i
        (2 * (k + 1) * t + s)) = y Gs[t] s := by
    intro t ht s hs
    simp only [y, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [mat_multRows T Tr Gs (Finset.mem_range.1 hi) ht (by omega)]
    simp only [hs, ite_true]; rfl
  have hcol2 : ∀ t (ht : t < Gs.length) j, j < k + 1 →
      ∑ i ∈ Finset.range (k + 1), c i * toPoly M (mat (multRows O (k + 1) T Tr Gs) i
        (2 * (k + 1) * t + (k + 1 + j))) = ∑ i ∈ Finset.range (k + 1),
          y Gs[t] i * trP (M := M) (fs := fs) (k := k) o i j := by
    intro t ht j hj
    simp only [y, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hn : ¬ (k + 1 + j < k + 1) := by omega
    rw [mat_multRows T Tr Gs (Finset.mem_range.1 hi) ht (by omega)]
    simp only [hn, ite_false]
    rw [show k + 1 + j - (k + 1) = j by omega, xTr, toPoly_sumN, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [toPoly_mul, trP, ← mul_assoc]; rfl
  have key : ∀ t (ht : t < Gs.length), (∀ s < 2 * (k + 1),
      toPoly M (multMod O (k + 1) pc (2 * (k + 1) * t + s)) ∣ ∑ i ∈ Finset.range (k + 1),
        c i * toPoly M (mat (multRows O (k + 1) T Tr Gs) i (2 * (k + 1) * t + s))) ↔
      elt S G Ob hO c * elt S G Ob hO (rsem M Gs[t]) ∈ pRad Ob p := by
    intro t ht
    rw [← hy, mem_pRad_iff S G Ob hO p hp _ (hysupp _)]
    constructor
    · intro h
      refine ⟨fun s hs ↦ ?_, fun j hj ↦ ?_⟩
      · have := h s (by omega)
        rwa [hmod t s (by omega), ite_eq_left_iff.2 (fun h ↦ absurd hs h), hcol1 t ht s hs]
          at this
      · have := h (k + 1 + j) (by omega)
        have hn : ¬ (k + 1 + j < k + 1) := by omega
        rwa [hmod t _ (by omega), ite_eq_right_iff.2 (fun h ↦ absurd h hn), hcol2 t ht j hj]
          at this
    · rintro ⟨h1, h2⟩ s hs
      rw [hmod t s hs]
      split_ifs with hs'
      · rw [hcol1 t ht s hs']; exact h1 s hs'
      · obtain ⟨j, rfl⟩ : ∃ j, s = k + 1 + j := ⟨s - (k + 1), by omega⟩
        rw [hcol2 t ht j (by omega)]; exact h2 j (by omega)
  constructor
  · rintro ⟨-, h⟩ g hg
    obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem hg
    exact (key t ht).1 fun s hs ↦ h _ (by nlinarith)
  · intro h
    refine ⟨hc, fun j hj ↦ ?_⟩
    have hpos : 0 < 2 * (k + 1) := by omega
    have ht : j / (2 * (k + 1)) < Gs.length := by
      rw [Nat.div_lt_iff_lt_mul hpos]; linarith
    have := (key _ ht).2 (h _ (List.getElem_mem ht)) (j % (2 * (k + 1))) (Nat.mod_lt _ hpos)
    rwa [Nat.div_add_mod] at this

end VerifiedRisch.R2
