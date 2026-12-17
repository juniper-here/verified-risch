import VerifiedRisch.R2AnsAsm
import VerifiedRisch.R2CheckSpec

/-!
# Step 7 proofs: the columns and rows of `prdeAns`

* `ofW_ok`, `negEl_ok`, `fracEl_ok`: the elements `prdeAns` builds are well formed;
* `cols_spec`: the columns are `−gₘ` and `hₖ′ + f hₖ`;
* `elRows_iff_L`: the rows vanish on constant values `xs` exactly when `Σ xⱼ colⱼ = 0`.
-/

open Polynomial Differential

namespace VerifiedRisch.R2

set_option linter.unusedSectionVars false

open GPoly Ech

variable {α K : Type*} [Field K] [Differential K] {O : COps α} (M : CField α K O)
variable {L : Type*} [Field L] [Algebra K[X] L] [FaithfulSMul K[X] L] (θ : L) (k : ℕ)

local notation "tp" => GPoly.toPoly M

lemma ofW_ok (o : Ord α) (hs : ∀ r ∈ o.2, rsem M r ∈ supp (k + 1)) (ho : tp o.1 ≠ 0)
    (q : GPoly α) (c : Row α) (hq : tp q ≠ 0) : ElOk M k (ofW O o (q, c)) := by
  refine ⟨by rw [ofW, GPoly.toPoly_mul]; exact mul_ne_zero hq ho, ?_⟩
  rw [ofW, rsem_eq_sum_getD]
  refine Submodule.sum_mem _ fun m hm ↦ Submodule.smul_mem _ _ ?_
  rw [List.getD_eq_getElem _ _ (Finset.mem_range.1 hm)]
  exact hs _ (List.getElem_mem _)

lemma negEl_ok (g : El α) (hg : ElOk M k g) :
    ElOk M k (g.1, rSmul O [O.neg O.one] g.2) :=
  ⟨hg.1, by rw [rsem_rSmul]; exact Submodule.smul_mem _ _ hg.2⟩

lemma esem_negEl (g : El α) :
    esem M θ k (g.1, rSmul O [O.neg O.one] g.2) = -esem M θ k g := by
  simp only [esem, ev_rSmul, GPoly.toPoly_cons, GPoly.toPoly_nil, M.sem_neg, M.sem_one]
  simp [neg_div]

lemma fracEl_ok (a d : GPoly α) (hd : tp d ≠ 0) : ElOk M k (d, [a]) := by
  refine ⟨hd, fun j hj ↦ ?_⟩
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ j by omega)
  simp [rsem, ent]

lemma esem_fracEl (a d : GPoly α) :
    esem M θ k (d, [a]) = algebraMap K[X] L (tp a) / algebraMap K[X] L (tp d) := by
  rw [esem_eq_div, ev, Finset.sum_eq_single 0]
  · simp [rsem, ent]
  · intro j _ hj
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj
    simp [rsem, ent]
  · simp


variable {fs : Row α}

lemma alg_C_eq [Algebra K L] [IsScalarTower K K[X] L] (c : K) :
    algebraMap K[X] L (Polynomial.C c) = algebraMap K L c := by
  rw [IsScalarTower.algebraMap_apply K K[X] L, Polynomial.algebraMap_apply,
    Algebra.algebraMap_self, RingHom.id_apply]

/-- **The rows, over `L`**: with constant values `xs = κ`, the rows of `elRows` vanish on `xs`
exactly when `Σ xⱼ colⱼ = 0`. -/
theorem elRows_iff_L [Algebra K L] [IsScalarTower K K[X] L] (S : Setup M θ k fs)
    (cols : List (El α)) (hc : ∀ c ∈ cols, ElOk M k c) (xs : List L)
    (hlen : xs.length = cols.length) (κ : ℕ → K)
    (hκ : ∀ j < cols.length, xs.getD j 0 = algebraMap K L (κ j)) :
    (∀ ρ ∈ elRows O (k + 1) cols, combo (ρ.map fun a ↦ algebraMap K L (M.sem a)) xs = 0) ↔
      combo xs (cols.map (esem M θ k)) = 0 := by
  have inj := (algebraMap K L).injective
  have h0 : algebraMap K L (M.sem O.zero) = 0 := by rw [M.sem_zero, map_zero]
  have hL : ∀ ρ : List α, combo (ρ.map fun a ↦ algebraMap K L (M.sem a)) xs =
      algebraMap K L (∑ j ∈ Finset.range cols.length, M.sem (ρ.getD j O.zero) * κ j) := by
    intro ρ
    rw [combo_eq_sum, hlen, map_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [show (0 : L) = algebraMap K L (M.sem O.zero) from h0.symm, List.getD_map, h0,
      hκ j (Finset.mem_range.1 hj), map_mul]
  have hR : combo xs (cols.map (esem M θ k)) = ∑ j ∈ Finset.range cols.length,
      algebraMap K[X] L (Polynomial.C (κ j)) * esem M θ k (cols.getD j ([], [])) := by
    rw [combo_eq_sum, List.length_map]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj' := Finset.mem_range.1 hj
    rw [hκ j hj', alg_C_eq, List.getD_eq_getElem _ _ (by simpa using hj'),
      List.getD_eq_getElem _ _ hj', List.getElem_map]
  rw [hR, ← elRows_iff M S cols hc κ]
  refine forall₂_congr fun ρ _ ↦ ?_
  rw [hL, map_eq_zero_iff _ inj]

variable [Differential L]

/-- **The columns of `prdeAns`'s rows**: `−gₘ`, then `hₖ′ + f hₖ`. -/
theorem cols_spec (S : Setup M θ k fs)
    (hD : ∀ p : K[X], (algebraMap K[X] L p)′ =
      algebraMap K[X] L (Differential.implicitDeriv (toPoly M [O.one]) p))
    (hinv : invOk O (k + 1) fs ([O.one], fYRow O (k + 1) fs) = true)
    (f : El α) (hf : ElOk M k f) (gs hs : List (El α)) (hgs : ∀ g ∈ gs, ElOk M k g)
    (hhs : ∀ h ∈ hs, ElOk M k h) :
    let cols := gs.map (fun g ↦ (g.1, rSmul O [O.neg O.one] g.2)) ++
      hs.map fun h ↦ elAdd O (elDeriv O (k + 1) fs (ktW O false O.one)
        (thetaD O (k + 1) fs (ktW O false O.one)) h) (elMul O (k + 1) fs f h)
    (∀ c ∈ cols, ElOk M k c) ∧ cols.map (esem M θ k) =
      gs.map (fun g ↦ -esem M θ k g) ++
        hs.map fun h ↦ (esem M θ k h)′ + esem M θ k f * esem M θ k h := by
  intro cols
  obtain ⟨ht, htd⟩ := thetaD_spec M θ k fs S.hfs S.hθ hD hinv
  have hDh : ∀ h, ElOk M k h →
      ElOk M k (elAdd O (elDeriv O (k + 1) fs (ktW O false O.one)
        (thetaD O (k + 1) fs (ktW O false O.one)) h) (elMul O (k + 1) fs f h)) ∧
      esem M θ k (elAdd O (elDeriv O (k + 1) fs (ktW O false O.one)
        (thetaD O (k + 1) fs (ktW O false O.one)) h) (elMul O (k + 1) fs f h)) =
        (esem M θ k h)′ + esem M θ k f * esem M θ k h := fun h hh ↦ by
    simp only [show ktW O false O.one = [O.one] from rfl]
    obtain ⟨d1, d2⟩ := elDeriv_spec M θ k [O.one] hD fs S.hfs S.hθ _ h ht htd hh
    obtain ⟨m1, m2⟩ := elMul_spec M θ k fs S.hfs S.hθ f h hf hh
    obtain ⟨a1, a2⟩ := elAdd_spec M θ k _ _ d1 m1
    exact ⟨a1, by rw [a2, d2, m2]⟩
  refine ⟨fun c hc ↦ ?_, ?_⟩
  · rcases List.mem_append.1 hc with hc | hc
    · obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hc
      exact negEl_ok M k g (hgs g hg)
    · obtain ⟨h, hh, rfl⟩ := List.mem_map.1 hc
      exact (hDh h (hhs h hh)).1
  · rw [List.map_append, List.map_map, List.map_map]
    congr 1
    · exact List.map_congr_left fun g _ ↦ esem_negEl M θ k g
    · exact List.map_congr_left fun h hh ↦ (hDh h (hhs h hh)).2

end VerifiedRisch.R2
