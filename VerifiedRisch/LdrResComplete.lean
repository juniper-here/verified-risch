import VerifiedRisch.NormMono
import VerifiedRisch.LdrResCode
import VerifiedRisch.LdrRatRes
import VerifiedRisch.LdrKrylov
import RischTragerBronstein.Liouville.ResidueTest

/-!
# The residue step of the log-derivative test: completeness (DESIGN D7)

If `fy = B / R + c` (`R` squarefree with normal factors, `deg B < deg R`) is with rational residues at
every factor of `R`, then `ldrResStep` returns an answer (`ldrResStep_complete`): the Krylov system
has a constant solution with a nonzero polynomial (a rational annihilator of `r` modulo `R`
exists, `exists_ratAnnihilator`), every residue of `fy` is among its rational roots
(`eval_eq_zero_of_dvd_comp`), and `m fy - V′ / V` then lies in `K` (`res_step_const`).
-/

open Polynomial Differential

namespace VerifiedRisch

variable {α : Type*} {O : COps α} {K : Type*} [Field K] [Differential K] (M : CField α K O)

local notation "tp" => GPoly.toPoly M
local notation "φ" => algebraMap K[X] (RatFunc K)
local notation "ι" => algebraMap K (RatFunc K)

lemma sum_mod_iff (R : GPoly α) (hR : tp R ≠ 0) (N : ℕ) (A : ℕ → GPoly α) (x : ℕ → K) :
    ∑ j ∈ Finset.range N, tp (GPoly.divMod O (A j) R).2 * C (x j) = 0 ↔
      tp R ∣ ∑ j ∈ Finset.range N, tp (A j) * C (x j) := by
  have e : ∑ j ∈ Finset.range N, tp (GPoly.divMod O (A j) R).2 * C (x j) =
      ∑ j ∈ Finset.range N, tp (A j) * C (x j) -
        tp R * ∑ j ∈ Finset.range N, tp (GPoly.divMod O (A j) R).1 * C (x j) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [GPoly.divMod_spec M (A j) R]; ring
  constructor
  · intro h; rw [h, eq_comm, sub_eq_zero] at e; rw [e]; exact dvd_mul_right _ _
  · intro h
    have hd : tp R ∣ ∑ j ∈ Finset.range N, tp (GPoly.divMod O (A j) R).2 * C (x j) := by
      rw [e]; exact dvd_sub h (dvd_mul_right _ _)
    refine eq_zero_of_dvd_of_degree_lt hd ?_
    refine lt_of_le_of_lt (degree_sum_le _ _) ((Finset.sup_lt_iff
      (WithBot.bot_lt_iff_ne_bot.mpr (degree_ne_bot.mpr hR))).mpr fun j _ ↦ ?_)
    by_cases hx : x j = 0
    · rw [hx, C_0, mul_zero, degree_zero]
      exact WithBot.bot_lt_iff_ne_bot.mpr (degree_ne_bot.mpr hR)
    · rw [degree_mul_C hx]; exact GPoly.divMod_degree_lt M _ _ hR

/-- **The Krylov rows.** -/
lemma krylov_iff (r R : GPoly α) (hR : tp R ≠ 0) (N : ℕ) (x : ℕ → K) :
    (∀ ρ ∈ krylovRows O r R N, rapp M N ρ x = 0) ↔
      tp R ∣ ∑ j ∈ Finset.range N, tp r ^ j * C (x j) := by
  unfold krylovRows
  rw [show (∀ ρ ∈ expandRows O N _, rapp M N ρ x = 0) ↔ _ from expandRows_iff M N _ x]
  have e : ∀ j ∈ Finset.range N,
      tp (((List.range N).map fun i ↦ (GPoly.divMod O (gpow O r i) R).2).getD j []) * C (x j) =
        tp (GPoly.divMod O (gpow O r j) R).2 * C (x j) := fun j hj ↦ by
    rw [getD_map_lt _ _ 0 [] (by simpa using hj), List.getD_eq_getElem _ _ (by simpa using hj),
      List.getElem_range]
  rw [Finset.sum_congr rfl e, sum_mod_iff M R hR N _ x]
  simp only [toPoly_gpow]

omit [Differential K] in
lemma comp_eq_sum (Pc r : K[X]) {N : ℕ} (hN : Pc.natDegree < N) :
    Pc.comp r = ∑ j ∈ Finset.range N, r ^ j * C (Pc.coeff j) := by
  rw [comp, eval₂_eq_sum_range' C hN]
  exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

lemma coeff_toPoly_take (v : List α) (N j : ℕ) (hj : j < N) :
    (tp (v.take N)).coeff j = M.sem (v.getD j O.zero) := by
  rw [coeff_toPoly_sem, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hj,
    ← List.getD_eq_getElem?_getD]

lemma length_trim_le_one (l : GPoly α) (h : (tp l).natDegree = 0) : (GPoly.trim O l).length ≤ 1 := by
  by_cases h0 : GPoly.trim O l = []
  · rw [h0]; simp
  · rw [GPoly.length_trim M h0, h]

lemma getD_mem_of_lt {β : Type*} (l : List β) (d : β) {j : ℕ} (hj : j < l.length) :
    l.getD j d ∈ l := by
  rw [List.getD_eq_getElem _ _ hj]; exact List.getElem_mem hj

section Complete

variable [CharZero K] {P : RischOps α} (RF : RischField K P)

local notation "tq" => GPoly.toPoly RF.M

/-- **The residue step succeeds** on an element `B / R + c` with rational residues. -/
theorem ldrResStep_complete (w B R : GPoly α) (fy : GFrac α) (c : K)
    (hR0 : tq R ≠ 0) (hsq : Squarefree (tq R))
    (hnorm : ∀ p : K[X], Irreducible p → p ∣ tq R → ¬p ∣ implicitDeriv (tq w) p)
    (hdeg : (tq B).degree < (tq R).degree)
    (hfy : GFrac.sem RF.M fy = φ (tq B) / φ (tq R) + φ (C c))
    (hP : letI := ratFuncOfDeriv (tq w)
      ∀ u : RatFunc K, u ≠ 0 → ∃ κ : K, IsProperFrac K (logDeriv u - φ (C κ)))
    (hrat : RatRes (tq w) (tq R) (φ (tq B) / φ (tq R))) :
    ∃ X m ge, ldrResStep P w B R fy = some (X, m, ge) := by
  let _ : Differential K[X] := polynomialOfDeriv (tq w)
  let _ : Differential (RatFunc K) := ratFuncOfDeriv (tq w)
  have _ : DifferentialAlgebra K[X] (RatFunc K) := differentialAlgebra_ofFractionRing _ _
  have hD : ∀ Q : K[X], Q′ = implicitDeriv (tq w) Q := fun Q ↦ rfl
  have hnorm' : ∀ p : K[X], Irreducible p → p ∣ tq R → ¬p ∣ p′ := fun p hp h ↦ by
    rw [hD]; exact hnorm p hp h
  set r := GPoly.residuePoly P.O w B R with hrdef
  have hcop : IsCoprime (implicitDeriv (tq w) (tq R)) (tq R) := by
    rw [← hD]; exact isCoprime_deriv_of_squarefree hsq hnorm'
  have hr : tq R ∣ tq r * (tq R)′ - tq B := by
    have := GPoly.residuePoly_spec RF.M w B R hR0 hcop; rwa [← hD] at this
  have hrat' : ∀ p : K[X], Irreducible p → p ∣ tq R → ∃ q : ℚ, p ∣ tq r - C (q : K) :=
    fun p hp hpR ↦ let ⟨q, _, h⟩ := res_rat_dvd hsq hnorm' hr hrat hp hpR; ⟨q, h⟩
  obtain ⟨F, hFm, hFd, hFdvd⟩ := exists_ratAnnihilator hR0 hrat'
  set N := R.length with hNdef
  have hRN : (tq R).natDegree < N :=
    (natDegree_lt_iff_degree_lt hR0).mpr (GPoly.degree_toPoly_lt RF.M R)
  have hFN : F.natDegree < N := lt_of_le_of_lt hFd hRN
  set vs := constNull P.O N (krylovRows P.O r R N) with hvsdef
  obtain ⟨-, hvsol, hvall⟩ := constNull_spec RF.M N (krylovRows P.O r R N)
  set xF : ℕ → K := fun j ↦ ((F.coeff j : ℚ) : K)
  have hxF : ∀ ρ ∈ krylovRows P.O r R N, rapp RF.M N ρ xF = 0 := by
    rw [krylov_iff RF.M r R hR0 N xF]
    rw [comp_eq_sum _ _ (by rwa [natDegree_map])] at hFdvd
    simpa [xF, coeff_map] using hFdvd
  obtain ⟨z, -, hz⟩ := hvall xF (fun j _ ↦ deriv_ratCast _) hxF
  obtain ⟨v, hv⟩ : ∃ v, vs.find? (fun v ↦ !GPoly.isZero P.O (v.take N)) = some v := by
    by_contra hnone
    push Not at hnone
    have hfind := List.find?_eq_none.mp (Option.eq_none_iff_forall_ne_some.mpr hnone)
    have hzero : ∀ v ∈ vs, ∀ j < N, RF.M.sem (v.getD j P.O.zero) = 0 := fun v hv j hj ↦ by
      have h1 := hfind v hv
      simp only [Bool.not_eq_true', Bool.not_eq_false] at h1
      rw [← coeff_toPoly_take RF.M v N j hj, (GPoly.isZero_iff RF.M _).mp h1, coeff_zero]
    have h1 := hz F.natDegree hFN
    simp only [xF, hFm.coeff_natDegree, Rat.cast_one, bval] at h1
    rw [Finset.sum_eq_zero fun l hl ↦ by
      rw [vec, hzero _ (getD_mem_of_lt _ _ (Finset.mem_range.mp hl)) _ hFN, mul_zero]] at h1
    exact one_ne_zero h1
  have hvmem : v ∈ vs := List.mem_of_find?_eq_some hv
  have hvnz : tq (v.take N) ≠ 0 := by
    have h1 := List.find?_some hv
    intro h0
    rw [(GPoly.isZero_iff RF.M _).mpr h0] at h1
    exact Bool.noConfusion h1
  have hPv : tq R ∣ (tq (v.take N)).comp (tq r) := by
    have h := (krylov_iff RF.M r R hR0 N (vec RF.M v)).mp (hvsol v hvmem)
    have hdegv : (tq (v.take N)).natDegree < N := by
      by_cases h0 : tq (v.take N) = 0
      · rw [h0, natDegree_zero]; exact lt_of_le_of_lt (Nat.zero_le _) hRN
      · exact lt_of_lt_of_le ((natDegree_lt_iff_degree_lt h0).mpr
          (GPoly.degree_toPoly_lt RF.M _)) (List.length_take_le _ _)
    rw [comp_eq_sum _ _ hdegv]
    convert h using 2 with j hj
    rw [coeff_toPoly_take RF.M v N j (Finset.mem_range.mp hj), vec]
  set roots := (P.ratRoots (v.take N)).dedup with hrootsdef
  have hroots : ∀ p : K[X], Irreducible p → p ∣ tq R → ∀ q : ℚ, p ∣ tq r - C (q : K) →
      q ∈ roots := fun p hp hpR q hpq ↦ by
    rw [hrootsdef, List.mem_dedup, RF.ratRoots_spec _ hvnz]
    exact eval_eq_zero_of_dvd_comp hp.not_isUnit hpq (hpR.trans hPv)
  set m := denLcm roots with hmdef
  have hsub : ∀ q : ℚ, tq (GPoly.sub P.O r [ratCode P.O q]) = tq r - C (q : K) := fun q ↦ by
    simp [GPoly.toPoly_sub, sem_ratCode]
  set g : ℚ → K[X] := fun q ↦ tq (GPoly.gcd P.O (GPoly.sub P.O r [ratCode P.O q]) R) with hgdef
  have hg1 : ∀ q : ℚ, g q ∣ tq r - C (q : K) := fun q ↦ by
    rw [hgdef]; dsimp only; rw [GPoly.toPoly_gcd, ← hsub]; exact (GPoly.egcd_dvd RF.M _ _).1
  have hg2 : ∀ q : ℚ, g q ∣ tq R := fun q ↦ by
    rw [hgdef]; dsimp only; rw [GPoly.toPoly_gcd]; exact (GPoly.egcd_dvd RF.M _ _).2
  have hg3 : ∀ (q : ℚ) (d : K[X]), d ∣ tq r - C (q : K) → d ∣ tq R → d ∣ g q := fun q d h1 h2 ↦ by
    rw [hgdef]; dsimp only; rw [GPoly.toPoly_gcd]
    exact GPoly.dvd_egcd RF.M _ _ (by rwa [hsub]) h2
  obtain ⟨κ, hκ⟩ := res_step_const hP hR0 hsq hnorm' hdeg hr c hrat roots (List.nodup_dedup _)
    hroots m (fun q ↦ ((m : ℚ) * q).num) (fun q hq ↦ num_mul_eq (den_dvd_denLcm hq)) g hg1 hg2 hg3
  -- the code
  unfold ldrResStep
  dsimp only
  rw [← hrdef, ← hNdef, ← hvsdef, hv]
  dsimp only
  rw [← hrootsdef, ← hmdef]
  set ge := roots.map fun q ↦ (GPoly.gcd P.O (GPoly.sub P.O r [ratCode P.O q]) R, ((m : ℚ) * q).num)
  set V := zcode P.O ge
  set M' := CField.nmonomial RF.M w
  set Xc := (P.O.nmonomial w).add ((P.O.nmonomial w).mul ((P.O.nmonomial w).natCast m) fy)
    ((P.O.nmonomial w).neg ((P.O.nmonomial w).mul ((P.O.nmonomial w).deriv V)
      ((P.O.nmonomial w).inv V)))
  have hX : GFrac.sem RF.M Xc = φ (C κ) := by
    have e1 : M'.sem Xc = (m : RatFunc K) * GFrac.sem RF.M fy - logDeriv (GFrac.sem RF.M V) := by
      simp only [Xc, M'.sem_add, M'.sem_mul, M'.sem_natCast, M'.sem_neg, M'.sem_deriv,
        M'.sem_inv, Differential.logDeriv, div_eq_mul_inv, ← sub_eq_add_neg]
      rfl
    rw [← hκ, ← hfy]
    refine e1.trans ?_
    rw [sem_zcode, List.map_map]
    rfl
  obtain ⟨hnf, hmon, hcp⟩ := normFrac_spec RF.M Xc
  replace hnf : φ (tq (normFrac P.O Xc).1) / φ (tq (normFrac P.O Xc).2) = φ (C κ) := hnf.trans hX
  have hd0 : tq (normFrac P.O Xc).2 ≠ 0 := hmon.ne_zero
  have hn : tq (normFrac P.O Xc).1 = C κ * tq (normFrac P.O Xc).2 := by
    apply IsFractionRing.injective K[X] (RatFunc K)
    rw [map_mul, ← hnf]
    field_simp [RatFunc.algebraMap_ne_zero hd0]
  have hunit : IsUnit (tq (normFrac P.O Xc).2) :=
    hcp.isUnit_of_dvd' (by rw [hn]; exact dvd_mul_left _ _) dvd_rfl
  have hd1 : tq (normFrac P.O Xc).2 = 1 := hmon.eq_one_of_isUnit hunit
  rw [hd1, mul_one] at hn
  have hcond : (GPoly.trim P.O (normFrac P.O Xc).1).length ≤ 1 ∧
      (GPoly.trim P.O (normFrac P.O Xc).2).length ≤ 1 :=
    ⟨length_trim_le_one RF.M _ (by rw [hn, natDegree_C]),
      length_trim_le_one RF.M _ (by rw [hd1, natDegree_one])⟩
  rw [ite_eq_left hcond]
  exact ⟨_, _, _, rfl⟩

end Complete

end VerifiedRisch
