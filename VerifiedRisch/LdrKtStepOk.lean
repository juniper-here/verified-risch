import VerifiedRisch.NormMono
import VerifiedRisch.LdrKtSound
import VerifiedRisch.LdrResComplete
import VerifiedRisch.StepComplete
import VerifiedRisch.LdrKtStar
import RischTragerBronstein.Rational.SquarefreePart

/-!
# The residue step answers on every solution of the conditions (DESIGN D7)

`decomp_sum`: a rational combination of the inputs, in the split form `B / D + L / tᴷ`.
`combo_facts`: for `y` solving `ldrRows`, `R = D / gcd(D, D′)` is squarefree with normal factors,
and `Σ yⱼ xⱼ = B'' / R + c` with `deg B'' < deg R`.
`ldrKt_step_complete`: when `Σ yⱼ xⱼ` also has rational residues, the residue step answers.
`cst_of_isEC_combo`: when `Σ yⱼ xⱼ` is `G′ + Σ cⱼ vⱼ′ / vⱼ`, its residues are constants, roots of its
residue polynomial.
-/

open Polynomial Differential

namespace VerifiedRisch

variable {α : Type*} {K : Type*} [Field K] [Differential K] [CharZero K]

local notation "φ" => algebraMap K[X] (RatFunc K)
local notation "ι" => algebraMap K (RatFunc K)

omit [Differential K] [CharZero K] in
/-- `Σ yⱼ (Bⱼ / D + Lⱼ / tᴷ) = (Σ yⱼ Bⱼ) / D + (Σ yⱼ Lⱼ) / tᴷ`. -/
lemma decomp_sum (N : ℕ) (x : ℕ → RatFunc K) (B L : ℕ → K[X]) (D T : K[X]) (y : ℕ → ℚ)
    (hx : ∀ j, x j = φ (B j) / φ D + φ (L j) / φ T) :
    ∑ j ∈ Finset.range N, (y j : RatFunc K) * x j =
      φ (∑ j ∈ Finset.range N, B j * C ((y j : ℚ) : K)) / φ D +
        φ (∑ j ∈ Finset.range N, L j * C ((y j : ℚ) : K)) / φ T := by
  simp only [hx, map_sum, map_mul, φ_C, map_ratCast, Finset.sum_div, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

omit [Differential K] in
lemma ratApp_congr (N : ℕ) (ρ : List K) {x x' : ℕ → ℚ} (h : ∀ j < N, x j = x' j) :
    ratApp N ρ x = ratApp N ρ x' :=
  Finset.sum_congr rfl fun j hj ↦ by rw [h j (Finset.mem_range.mp hj)]

omit [Differential K] in
lemma ratApp_lin (N : ℕ) (ρ : List K) (a b : ℚ) (x x' : ℕ → ℚ) :
    ratApp N ρ (fun j ↦ a * x j + b * x' j) = a * ratApp N ρ x + b * ratApp N ρ x' := by
  simp only [ratApp, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ by push_cast; ring

omit [CharZero K] in
/-- `deg Σ yⱼ Bⱼ < deg D` when every `deg Bⱼ < deg D`. -/
lemma sumB_degree_lt {O : COps α} (M : CField α K O) (Bs : List (GPoly α)) (D : K[X])
    (hD0 : D ≠ 0) (hB : ∀ B ∈ Bs, (GPoly.toPoly M B).degree < D.degree) (N : ℕ)
    (hN : Bs.length = N) (y : ℕ → ℚ) :
    (∑ j ∈ Finset.range N, GPoly.toPoly M (Bs.getD j []) * C ((y j : ℚ) : K)).degree <
      D.degree := by
  refine lt_of_le_of_lt (degree_sum_le _ _) ((Finset.sup_lt_iff
    (WithBot.bot_lt_iff_ne_bot.mpr (degree_ne_bot.mpr hD0))).mpr fun j hj ↦ ?_)
  by_cases hy0 : ((y j : ℚ) : K) = 0
  · rw [hy0, C_0, mul_zero, degree_zero]
    exact WithBot.bot_lt_iff_ne_bot.mpr (degree_ne_bot.mpr hD0)
  · rw [degree_mul_C hy0]
    have hjl : j < Bs.length := by rw [hN]; exact Finset.mem_range.mp hj
    rw [List.getD_eq_getElem _ _ hjl]
    exact hB _ (List.getElem_mem hjl)

variable {P : RischOps α}

/-- **A combination of the form `q v′ / v` solves the conditions** `ldrRows`. -/
theorem rows_of_star (RF : RischField K P) (exp : Bool) (η : α) (xs : List (GFrac α))
    (y : ℕ → ℚ) (q : K) (u : RatFunc K) (hu : u ≠ 0)
    (h : letI := ratFuncOfDeriv (GPoly.toPoly RF.M (ktW P.O exp η))
      ∑ j ∈ Finset.range xs.length, (y j : RatFunc K) * (xs.map (GFrac.sem RF.M)).getD j 0 =
        φ (C q) * logDeriv u) :
    ∀ ρ ∈ (ldrRows P.O xs.length (ldrQ P.O (ldrDecomp P.O exp xs).1)
        (ldrDecomp P.O exp xs).2.1 (ldrDecomp P.O exp xs).2.2.1
        (ldrDecomp P.O exp xs).2.2.2).map (List.map RF.M.sem), ratApp xs.length ρ y = 0 := by
  obtain ⟨hD0, hBlen, hLlen, hBdeg, hXD, hK0, hx⟩ := ldrDecomp_spec RF.M exp xs
  obtain ⟨hQ0, -, hDRQ⟩ := ldrQR_spec RF.M (ldrDecomp P.O exp xs).1 hD0
  let _ : Differential K[X] := polynomialOfDeriv (GPoly.toPoly RF.M (ktW P.O exp η))
  let _ := ratFuncOfDeriv (GPoly.toPoly RF.M (ktW P.O exp η))
  have _ : DifferentialAlgebra K[X] (RatFunc K) := differentialAlgebra_ofFractionRing _ _
  have hQD' : GPoly.toPoly RF.M (ldrQ P.O (ldrDecomp P.O exp xs).1) ∣
      derivative (GPoly.toPoly RF.M (ldrDecomp P.O exp xs).1) := by
    rw [ldrQ, GPoly.toPoly_gcd, ← GPoly.toPoly_derivX]; exact (GPoly.egcd_dvd RF.M _ _).2
  refine (ldrRows_iff RF.M xs.length _ hQ0 _ _ hBlen hLlen _ y).mpr
    (star_rows exp (RF.M.sem η) (fun he p ↦ ?_) (fun he p ↦ ?_) _ hD0 (hDRQ.trans (mul_comm _ _))
      hQD' (sumB_degree_lt RF.M _ _ hD0 hBdeg _ hBlen y) hXD hK0 q u hu
      ((decomp_sum _ _ _ _ _ _ y hx).symm.trans h))
  · subst he; show implicitDeriv _ p = _; rw [toPoly_ktW_prim]
  · subst he; show implicitDeriv _ p = _; rw [toPoly_ktW_exp]

lemma sum_eq_fcombo (RF : RischField K P) (exp : Bool) (η : α) (xs : List (GFrac α))
    (y : List ℚ) (hy : y.length = xs.length) :
    letI := ratFuncOfDeriv (GPoly.toPoly RF.M (ktW P.O exp η))
    ∑ j ∈ Finset.range xs.length, (y.getD j 0 : RatFunc K) * (xs.map (GFrac.sem RF.M)).getD j 0 =
      GFrac.sem RF.M (fcombo (P.O.nmonomial (ktW P.O exp η)) y xs) := by
  let _ := ratFuncOfDeriv (GPoly.toPoly RF.M (ktW P.O exp η))
  refine ((sem_fcombo (CField.nmonomial RF.M (ktW P.O exp η)) y xs hy.ge).trans
    (Finset.sum_congr rfl fun j _ ↦ ?_)).symm
  rw [← getD_map_sem (CField.nmonomial RF.M (ktW P.O exp η))]; rfl

/-- **A solution of the conditions**: `Σ yⱼ xⱼ = B'' / R + c` with `R` squarefree with normal factors
and `deg B'' < deg R`. -/
theorem combo_facts (RF : RischField K P) (exp : Bool) (η : α)
    (hconst : letI := ratFuncOfDeriv (GPoly.toPoly RF.M (ktW P.O exp η))
      ∀ a : RatFunc K, a′ = 0 → a ∈ Set.range (algebraMap K (RatFunc K)))
    (xs : List (GFrac α)) (y : List ℚ) (hy : y.length = xs.length)
    (hrows : ∀ ρ ∈ (ldrRows P.O xs.length (ldrQ P.O (ldrDecomp P.O exp xs).1)
        (ldrDecomp P.O exp xs).2.1 (ldrDecomp P.O exp xs).2.2.1
        (ldrDecomp P.O exp xs).2.2.2).map (List.map RF.M.sem),
      ratApp xs.length ρ (fun j ↦ y.getD j 0) = 0) :
    GPoly.toPoly RF.M (ldrR P.O (ldrDecomp P.O exp xs).1) ≠ 0 ∧
    Squarefree (GPoly.toPoly RF.M (ldrR P.O (ldrDecomp P.O exp xs).1)) ∧
    (∀ p : K[X], Irreducible p → p ∣ GPoly.toPoly RF.M (ldrR P.O (ldrDecomp P.O exp xs).1) →
      ¬p ∣ implicitDeriv (GPoly.toPoly RF.M (ktW P.O exp η)) p) ∧
    (GPoly.toPoly RF.M (GPoly.divMod P.O (gcombo P.O y (ldrDecomp P.O exp xs).2.1)
      (ldrQ P.O (ldrDecomp P.O exp xs).1)).1).degree <
      (GPoly.toPoly RF.M (ldrR P.O (ldrDecomp P.O exp xs).1)).degree ∧
    ∃ c : K, GFrac.sem RF.M (fcombo (P.O.nmonomial (ktW P.O exp η)) y xs) =
      φ (GPoly.toPoly RF.M (GPoly.divMod P.O (gcombo P.O y (ldrDecomp P.O exp xs).2.1)
        (ldrQ P.O (ldrDecomp P.O exp xs).1)).1) /
        φ (GPoly.toPoly RF.M (ldrR P.O (ldrDecomp P.O exp xs).1)) + φ (C c) := by
  obtain ⟨hD0, hBlen, hLlen, hBdeg, hXD, -, hx⟩ := ldrDecomp_spec RF.M exp xs
  obtain ⟨hQ0, hR0, hDRQ⟩ := ldrQR_spec RF.M (ldrDecomp P.O exp xs).1 hD0
  obtain ⟨hdvd, hcoef⟩ := (ldrRows_iff RF.M xs.length _ hQ0 _ _ hBlen hLlen _
    (fun j ↦ y.getD j 0)).mp hrows
  let _ := ratFuncOfDeriv (GPoly.toPoly RF.M (ktW P.O exp η))
  set d := ldrDecomp P.O exp xs with hd
  set N := xs.length with hN
  set D := GPoly.toPoly RF.M d.1 with hDdef
  set Q := ldrQ P.O d.1 with hQ
  set R := ldrR P.O d.1 with hR
  set SB := ∑ j ∈ Finset.range N, GPoly.toPoly RF.M (d.2.1.getD j []) * C ((y.getD j 0 : ℚ) : K)
    with hSB
  set SL := ∑ j ∈ Finset.range N, GPoly.toPoly RF.M (d.2.2.1.getD j []) * C ((y.getD j 0 : ℚ) : K)
    with hSL
  have hgc : GPoly.toPoly RF.M (gcombo P.O y d.2.1) = SB := by
    rw [toPoly_gcombo RF.M y d.2.1 (by omega), hBlen, hSB]
    exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  set B'' := (GPoly.divMod P.O (gcombo P.O y d.2.1) Q).1 with hB''
  have hSBQ : SB = GPoly.toPoly RF.M B'' * GPoly.toPoly RF.M Q := by
    rw [← hgc]; exact GPoly.div_mul_of_dvd RF.M _ Q hQ0 (hgc ▸ hdvd)
  set c := SL.coeff d.2.2.2
  have hSLc : SL = C c * X ^ d.2.2.2 := by
    ext k
    rw [coeff_C_mul_X_pow]
    split_ifs with hk
    · rw [hk]
    · exact hcoef k hk
  have hinj := IsFractionRing.injective K[X] (RatFunc K)
  have hφ : ∀ a : K[X], a ≠ 0 → φ a ≠ 0 := fun a ha ↦ (map_ne_zero_iff _ hinj).mpr ha
  -- the combination, in the form `B'' / R + c`
  have hfy : GFrac.sem RF.M (fcombo (P.O.nmonomial (ktW P.O exp η)) y xs) =
      φ (GPoly.toPoly RF.M B'') / φ (GPoly.toPoly RF.M R) + φ (C c) := by
    refine (sem_fcombo (CField.nmonomial RF.M (ktW P.O exp η)) y xs hy.ge).trans ?_
    have hsum := decomp_sum N (fun j ↦ (xs.map (GFrac.sem RF.M)).getD j 0) _ _ D _
      (fun j ↦ y.getD j 0) hx
    have e1 : ∑ j ∈ Finset.range xs.length, ((y.getD j 0 : ℚ) : RatFunc K) *
        (CField.nmonomial RF.M (ktW P.O exp η)).sem (xs.getD j (P.O.nmonomial (ktW P.O exp η)).zero) =
        ∑ j ∈ Finset.range N, ((y.getD j 0 : ℚ) : RatFunc K) *
          (xs.map (GFrac.sem RF.M)).getD j 0 :=
      Finset.sum_congr rfl fun j _ ↦ by rw [← getD_map_sem (CField.nmonomial RF.M (ktW P.O exp η))]; rfl
    rw [e1, hsum, ← hSB, ← hSL, hSBQ, hSLc, hDRQ, map_mul, map_mul, map_mul, map_pow]
    have hQ' := hφ _ hQ0
    have hR' := hφ _ hR0
    have hX' : (φ X) ^ d.2.2.2 ≠ 0 := pow_ne_zero _ (hφ _ X_ne_zero)
    field_simp
  -- squarefree, via the gcd
  have hQD' : GPoly.toPoly RF.M Q ∣ derivative D := by
    rw [hQ, ldrQ, GPoly.toPoly_gcd, ← GPoly.toPoly_derivX]; exact (GPoly.egcd_dvd RF.M _ _).2
  have hsq : Squarefree (GPoly.toPoly RF.M R) :=
    squarefree_of_gcd_derivative hD0 (by rw [hDRQ, mul_comm]) hQD' fun h h1 h2 ↦ by
      rw [hQ, ldrQ, GPoly.toPoly_gcd]
      exact GPoly.dvd_egcd RF.M _ _ h1 (by rwa [GPoly.toPoly_derivX])
  have hRD : GPoly.toPoly RF.M R ∣ D := ⟨_, hDRQ⟩
  -- the degree bound
  have hSBdeg : SB.degree < D.degree := sumB_degree_lt RF.M _ _ hD0 hBdeg _ hBlen _
  have hdeg : (GPoly.toPoly RF.M B'').degree < (GPoly.toPoly RF.M R).degree := by
    by_cases hB0 : GPoly.toPoly RF.M B'' = 0
    · rw [hB0, degree_zero]; exact WithBot.bot_lt_iff_ne_bot.mpr (degree_ne_bot.mpr hR0)
    · rw [hSBQ, hDRQ] at hSBdeg
      have := natDegree_lt_natDegree (mul_ne_zero hB0 hQ0) hSBdeg
      rw [natDegree_mul hB0 hQ0, natDegree_mul hR0 hQ0] at this
      exact degree_lt_degree (by omega)
  -- normal factors, and the Liouville facts
  have hnorm : ∀ p : K[X], Irreducible p → p ∣ GPoly.toPoly RF.M R →
      ¬p ∣ implicitDeriv (GPoly.toPoly RF.M (ktW P.O exp η)) p := by
    intro p hp hpR
    cases exp
    · rw [toPoly_ktW_prim] at hconst ⊢; exact normal_prim _ hconst hp
    · rw [toPoly_ktW_exp] at hconst ⊢
      exact normal_exp _ hconst hp fun hXp ↦ hXD rfl (hXp.trans (hpR.trans hRD))
  exact ⟨hR0, hsq, hnorm, hdeg, c, hfy⟩

/-- **The residue step answers.** -/
theorem ldrKt_step_complete (RF : RischField K P) (exp : Bool) (η : α)
    (hconst : letI := ratFuncOfDeriv (GPoly.toPoly RF.M (ktW P.O exp η))
      ∀ a : RatFunc K, a′ = 0 → a ∈ Set.range (algebraMap K (RatFunc K)))
    (xs : List (GFrac α)) (y : List ℚ) (hy : y.length = xs.length)
    (hrows : ∀ ρ ∈ (ldrRows P.O xs.length (ldrQ P.O (ldrDecomp P.O exp xs).1)
        (ldrDecomp P.O exp xs).2.1 (ldrDecomp P.O exp xs).2.2.1
        (ldrDecomp P.O exp xs).2.2.2).map (List.map RF.M.sem),
      ratApp xs.length ρ (fun j ↦ y.getD j 0) = 0)
    (hres : RatRes (GPoly.toPoly RF.M (ktW P.O exp η))
      (GPoly.toPoly RF.M (ldrR P.O (ldrDecomp P.O exp xs).1))
      (∑ j ∈ Finset.range xs.length,
        (y.getD j 0 : RatFunc K) * (xs.map (GFrac.sem RF.M)).getD j 0)) :
    ∃ r, ldrResStep P (ktW P.O exp η)
      (GPoly.divMod P.O (gcombo P.O y (ldrDecomp P.O exp xs).2.1)
        (ldrQ P.O (ldrDecomp P.O exp xs).1)).1 (ldrR P.O (ldrDecomp P.O exp xs).1)
      (fcombo (P.O.nmonomial (ktW P.O exp η)) y xs) = some r := by
  obtain ⟨hR0, hsq, hnorm, hdeg, c, hfy⟩ := combo_facts RF exp η hconst xs y hy hrows
  let _ := ratFuncOfDeriv (GPoly.toPoly RF.M (ktW P.O exp η))
  have hP : letI := ratFuncOfDeriv (GPoly.toPoly RF.M (ktW P.O exp η))
      ∀ u : RatFunc K, u ≠ 0 → ∃ κ : K, IsProperFrac K (logDeriv u - φ (C κ)) := by
    cases exp
    · rw [toPoly_ktW_prim]
      let _ := ratFuncOfDeriv (C (RF.M.sem η))
      let _ : Differential K[X] := polynomialOfDeriv (C (RF.M.sem η))
      have _ : DifferentialAlgebra K[X] (RatFunc K) := differentialAlgebra_ofFractionRing _ _
      intro u hu
      obtain ⟨e, -, hp⟩ := logDeriv_sub_isProperFrac
        (show ∀ P : K[X], P′ = implicitDeriv (C (RF.M.sem η)) P from fun _ ↦ rfl) u hu
      exact ⟨_, hp⟩
    · rw [toPoly_ktW_exp]
      let _ := ratFuncOfDeriv (C (RF.M.sem η) * X)
      let _ : Differential K[X] := polynomialOfDeriv (C (RF.M.sem η) * X)
      have _ : DifferentialAlgebra K[X] (RatFunc K) := differentialAlgebra_ofFractionRing _ _
      intro u hu
      obtain ⟨e, n, -, hp⟩ := logDeriv_sub_isProperFrac_exp
        (show ∀ P : K[X], P′ = implicitDeriv (C (RF.M.sem η) * X) P from fun _ ↦ rfl) u hu
      exact ⟨_, hp⟩
  obtain ⟨X', m, ge, h⟩ := ldrResStep_complete RF (ktW P.O exp η) _ _ _ c hR0 hsq hnorm hdeg hfy
    hP (by
      rw [← ratRes_add_const _ _ _ c, ← hfy, (sum_eq_fcombo RF exp η xs y hy).symm]
      exact hres)
  exact ⟨_, h⟩

/-- **A combination `G′ + Σ cⱼ vⱼ′ / vⱼ` has constant residues**, roots of its residue
polynomial at every factor of `R`. -/
theorem cst_of_isEC_combo (RF : RischField K P) (exp : Bool) (η : α)
    (hconst : letI := ratFuncOfDeriv (GPoly.toPoly RF.M (ktW P.O exp η))
      ∀ a : RatFunc K, a′ = 0 → a ∈ Set.range (algebraMap K (RatFunc K)))
    (xs : List (GFrac α)) (y : List ℚ) (hy : y.length = xs.length)
    (hrows : ∀ ρ ∈ (ldrRows P.O xs.length (ldrQ P.O (ldrDecomp P.O exp xs).1)
        (ldrDecomp P.O exp xs).2.1 (ldrDecomp P.O exp xs).2.2.1
        (ldrDecomp P.O exp xs).2.2.2).map (List.map RF.M.sem),
      ratApp xs.length ρ (fun j ↦ y.getD j 0) = 0)
    (hE : letI := ratFuncOfDeriv (GPoly.toPoly RF.M (ktW P.O exp η))
      IsEC (RatFunc K) (∑ j ∈ Finset.range xs.length,
        (y.getD j 0 : RatFunc K) * (xs.map (GFrac.sem RF.M)).getD j 0)) :
    ∀ p : K[X], Irreducible p → p ∣ GPoly.toPoly RF.M (ldrR P.O (ldrDecomp P.O exp xs).1) →
      ∃ c : K, c′ = 0 ∧ p ∣ GPoly.toPoly RF.M (GPoly.residuePoly P.O (ktW P.O exp η)
        (GPoly.divMod P.O (gcombo P.O y (ldrDecomp P.O exp xs).2.1)
          (ldrQ P.O (ldrDecomp P.O exp xs).1)).1 (ldrR P.O (ldrDecomp P.O exp xs).1)) - C c := by
  obtain ⟨hR0, hsq, hnorm, -, c₀, hfy⟩ := combo_facts RF exp η hconst xs y hy hrows
  let _ : Differential K[X] := polynomialOfDeriv (GPoly.toPoly RF.M (ktW P.O exp η))
  let _ := ratFuncOfDeriv (GPoly.toPoly RF.M (ktW P.O exp η))
  have _ : DifferentialAlgebra K[X] (RatFunc K) := differentialAlgebra_ofFractionRing _ _
  have _ := differentialAlgebra_ratFuncOfDeriv (GPoly.toPoly RF.M (ktW P.O exp η))
  have hD : ∀ Q : K[X], Q′ = implicitDeriv (GPoly.toPoly RF.M (ktW P.O exp η)) Q := fun Q ↦ rfl
  set R := GPoly.toPoly RF.M (ldrR P.O (ldrDecomp P.O exp xs).1) with hRdef
  set B := GPoly.toPoly RF.M (GPoly.divMod P.O (gcombo P.O y (ldrDecomp P.O exp xs).2.1)
    (ldrQ P.O (ldrDecomp P.O exp xs).1)).1 with hBdef
  have hnorm' : ∀ p : K[X], Irreducible p → p ∣ R → ¬p ∣ p′ := fun p hp h ↦ hnorm p hp h
  have hcop : IsCoprime (implicitDeriv (GPoly.toPoly RF.M (ktW P.O exp η)) R) R := by
    rw [← hD]; exact isCoprime_deriv_of_squarefree hsq hnorm'
  have hr := GPoly.residuePoly_spec RF.M (ktW P.O exp η)
    (GPoly.divMod P.O (gcombo P.O y (ldrDecomp P.O exp xs).2.1)
      (ldrQ P.O (ldrDecomp P.O exp xs).1)).1 (ldrR P.O (ldrDecomp P.O exp xs).1) hR0 hcop
  rw [← hD, ← hRdef, ← hBdef] at hr
  rw [sum_eq_fcombo RF exp η xs y hy, hfy] at hE
  intro p hp hpR
  obtain ⟨R₁, hR⟩ := hpR
  have hR₁ := not_dvd_cofactor hp (hR ▸ hsq)
  have hs : φ p * (φ B / φ R + φ (C c₀)) ∈ regularAt (RatFunc K) p hp.prime := by
    have hp0 : φ p ≠ 0 := phi_ne_zero hp.ne_zero
    rw [hR, mul_add, map_mul, show φ p * (φ B / (φ p * φ R₁)) = φ B / φ R₁ by field_simp,
      ← map_mul]
    exact add_mem (phi_div_mem hp.prime hR₁) (algebraMap_mem_regularAt _ _)
  obtain ⟨c, hc, e⟩ := res_isEC hp.prime (hnorm' p hp ⟨R₁, hR⟩) hconst hE hs
  have e2 := res_sub hp.prime e (res_of_mem hp.prime (algebraMap_mem_regularAt hp.prime (C c₀)))
  rw [add_sub_cancel_right, sub_zero] at e2
  refine ⟨c, ?_, ?_⟩
  · rw [DifferentialAlgebra.deriv_algebraMap] at hc
    exact (algebraMap K (RatFunc K)).injective (by rw [hc, map_zero])
  · rw [hR] at hr e2
    exact res_dvd_sub hp.prime (hnorm' p hp ⟨R₁, hR⟩) hR₁ hr e2

end VerifiedRisch
