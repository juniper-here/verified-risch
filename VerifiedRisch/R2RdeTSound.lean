import VerifiedRisch.R2RdeTComplete
import VerifiedRisch.R2InfLoopSound

/-!
# `rdeT` is sound (milestone 2, step 8(a))

`rdeT_sound`: for any constant parameters `π` meeting the conditions `rdeT` returns, and any
bounds `N`, `μ`, `Bi`, the element `Z = (Σ yᵢ wᵢ) / Q`, `yᵢ = polyOf (ysᵢ) π`, solves
`Z′ + f Z = Σ πₘ gₘ`. With `rdeT_complete` this makes `rdeT` (and `rdeAuto`) an exact description
of the solutions: the integrator on `L` can solve the system and trust the answer.

The proof is `infPrde_sound` (the equation for `Y = Q Z`) and the change of variables `QZ_eq`,
read backwards: `(H fq) (Q Z)′ + b (Q Z) = H Q (fq Z′ + fa Z)` for every `Z`.
-/

open Polynomial Differential

set_option linter.unusedSectionVars false

namespace VerifiedRisch.R2

open GPoly Ech

variable {α K : Type*} [Field K] [Differential K] {O : COps α} (M : CField α K O)
variable {L : Type*} [Field L] [Algebra K[X] L] [FaithfulSMul K[X] L] [Differential L] (θ : L)
  (k : ℕ) (fs : Row α)

local notation "tp" => GPoly.toPoly M
local notation "alg" => algebraMap K[X] L

/-- The element `Σ yᵢ wᵢ` an `rdeT` state denotes at parameters `π`. -/
noncomputable def stY (o : Ord α) (st : ISt α) (π : ℕ → K) : L :=
  ∑ i ∈ Finset.range (k + 1), alg (polyOf M (st.ys.getD i []) π) * wv M θ k o i

/-- **`rdeT` is sound**: constant parameters meeting its conditions give a solution
`Z = (Σ yᵢ wᵢ) / Q` of `Z′ + f Z = Σ πₘ gₘ`, whatever the bounds and the oracle. -/
theorem rdeT_sound (prdeR : α → List (List α) → List (List α) × List (List α)) (exp : Bool)
    (η : α) (o : Ord α) (e : List ℤ) (fr : GPoly α × GPoly α) (gs : List (El α)) (N : ℤ)
    (μ Bi : ℕ) (hfs : rsem M fs ∈ supp (k + 1))
    (hθ : θ ^ (k + 1) = -∑ j ∈ Finset.range (k + 1), alg (rsem M fs j) * θ ^ j)
    (hD : ∀ p : K[X], (alg p)′ = alg (implicitDeriv (tp (ktW O exp η)) p))
    (hinv : invOk O (k + 1) fs ([O.one], fYRow O (k + 1) fs) = true)
    (hl : o.2.length = k + 1) (hs : ∀ r ∈ o.2, rsem M r ∈ supp (k + 1)) (hd : tp o.1 ≠ 0)
    (hli : LinearIndependent K[X] fun i : Fin (k + 1) ↦ wv M θ k o i)
    (hgs : ∀ g ∈ gs, ElOk M k g) (hfr : tp fr.2 ≠ 0)
    (π : ℕ → K) (hπ : ∀ p, (π p)′ = 0)
    (hrows : ∀ ρ ∈ (rdeT O (k + 1) fs prdeR exp η o e fr gs N μ Bi).2.rows,
      VerifiedRisch.ev M ρ π = 0) :
    tp (rdeT O (k + 1) fs prdeR exp η o e fr gs N μ Bi).1 ≠ 0 ∧
    let Z := stY M θ k o (rdeT O (k + 1) fs prdeR exp η o e fr gs N μ Bi).2 π /
      alg (tp (rdeT O (k + 1) fs prdeR exp η o e fr gs N μ Bi).1)
    Z′ + alg (tp fr.1) / alg (tp fr.2) * Z =
      ∑ m ∈ Finset.range gs.length, alg (C (π m)) * esem M θ k (gs.getD m ([], [])) := by
  have hdet := det_ne_zero_of_li M hl hs hd hli
  obtain ⟨hE, hW⟩ := derivMat_spec M θ k (ktW O exp η) fs hfs hθ hD hinv hl hs hd hdet
  have hq : ∀ g ∈ gs, tp (toW O (k + 1) o g).1 ≠ 0 ∧
      esem M θ k g * alg (tp (toW O (k + 1) o g).1) = ∑ i ∈ Finset.range (k + 1),
        alg (rsem M (toW O (k + 1) o g).2 i) * wv M θ k o i :=
    fun g hg ↦ toW_spec' M hl hs hd hdet g (hgs g hg)
  set w := ktW O exp η with hw
  set EM := derivMat O (k + 1) fs w o with hEM
  set ff := fracF O exp fr with hff
  set fa := ff.1 with hfa
  set fq := ff.2.1 with hfq
  set F := ff.2.2 with hF
  set qs := gs.map (toW O (k + 1) o) with hqs
  set H := qs.foldl (fun h q ↦ lcmP O h q.1) [O.one] with hH
  set As := qs.map fun q ↦ rSmul O (GPoly.div O H q.1) q.2 with hAs
  set H0 := (if exp then (GPoly.splitX O H).2 else H) with hH0
  set D := GPoly.gcd O H0 (GPoly.derivX O H0) with hDdef
  set Q0 := GPoly.mul O D (gpow O F Bi) with hQ0
  set Q := (if exp then GPoly.mul O Q0 (GPoly.monomial O μ O.one) else Q0) with hQ
  set Hq := GPoly.mul O H fq with hHq
  set b := GPoly.sub O (GPoly.mul O H fa) (GPoly.add O
    (GPoly.mul O (GPoly.mul O fq (GPoly.div O H D)) (GPoly.derivT O w D)) (GPoly.add O
    (GPoly.mul O (GPoly.mul O [O.natCast Bi] (GPoly.mul O H (GPoly.div O fq F)))
      (GPoly.derivT O w F))
    (GPoly.mul O Hq [O.mul (O.natCast μ) (ktW1 O exp η)]))) with hb
  set Gs := As.map (rSmul O (GPoly.mul O fq Q)) with hGs
  have hR : rdeT O (k + 1) fs prdeR exp η o e fr gs N μ Bi = (Q, infPrde O (k + 1) prdeR
      (ktW0 O exp η) (ktW1 O exp η) EM e (GPoly.trim O Hq) (GPoly.trim O b) Gs
      (N + degZ O Q)) := rfl
  rw [hR] at hrows ⊢
  -- the polynomial facts
  obtain ⟨hnf1, hmon, -⟩ := normFrac_spec M fr
  have hfq0 : tp fq ≠ 0 := hmon.ne_zero
  have hFdvd : tp fq = tp (GPoly.div O fq F) * tp F ∧ tp F ≠ 0 := by
    have h1 : tp F ∣ tp fq := by
      cases exp
      · exact dvd_refl _
      · exact ⟨_, (toPoly_splitX M fq).trans (mul_comm _ _)⟩
    have h0 : tp F ≠ 0 := fun h ↦ hfq0 (zero_dvd_iff.mp (h ▸ h1))
    exact ⟨div_mul_of_dvd M fq F h0 h1, h0⟩
  obtain ⟨hH0', -, hHq'⟩ := foldl_lcmP M qs [O.one] (by simp [M.sem_one])
    (fun q hmq ↦ by
      obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hmq
      exact (hq g hg).1)
  have hDdvd : tp H = tp (GPoly.div O H D) * tp D ∧ tp D ≠ 0 := by
    have h1 : tp H0 ∣ tp H := by
      cases exp
      · exact dvd_refl _
      · exact ⟨_, (toPoly_splitX M H).trans (mul_comm _ _)⟩
    have h2 : tp D ∣ tp H0 := by
      rw [hDdef, toPoly_gcd]; exact (egcd_dvd M _ _).1
    have h0 : tp D ≠ 0 := fun h ↦ hH0' (zero_dvd_iff.mp (h ▸ h2.trans h1))
    exact ⟨div_mul_of_dvd M H D h0 (h2.trans h1), h0⟩
  set P : K[X] := if exp then X ^ μ else 1 with hPdef
  have hQp : tp Q = tp D * tp F ^ Bi * P := by
    cases exp <;> simp [hQ, hQ0, hPdef, toPoly_gpow, M.sem_one]
  have hP0 : P ≠ 0 := by
    rw [hPdef]; split_ifs
    · exact pow_ne_zero _ X_ne_zero
    · exact one_ne_zero
  have hQ0' : tp Q ≠ 0 := by
    rw [hQp]; exact mul_ne_zero (mul_ne_zero hDdvd.2 (pow_ne_zero _ hFdvd.2)) hP0
  refine ⟨hQ0', ?_⟩
  have hw' : tp w = C (M.sem (ktW0 O exp η)) + C (M.sem (ktW1 O exp η)) * X := toPoly_ktW M exp η
  have hP : implicitDeriv (tp w) P = C ((μ : K) * M.sem (ktW1 O exp η)) * P := by
    rw [hw']
    cases exp
    · simp [hPdef, ktW1, M.sem_zero]
    · simp only [hPdef, ktW0, ktW1, M.sem_zero, C_0, zero_add, ↓reduceIte]
      rw [Derivation.leibniz_pow, implicitDeriv_X]
      rcases μ with _ | m
      · simp
      · simp only [nsmul_eq_mul, smul_eq_mul, Nat.add_sub_cancel, pow_succ, map_mul]
        push_cast; simp only [map_add, map_one, map_natCast]; ring
  have hbp : tp b = tp H * tp fa - (tp fq * tp (GPoly.div O H D) * implicitDeriv (tp w) (tp D) +
      (Bi : K[X]) * tp H * tp (GPoly.div O fq F) * implicitDeriv (tp w) (tp F) +
      tp H * tp fq * C ((μ : K) * M.sem (ktW1 O exp η))) := by
    simp only [hb, hHq, toPoly_sub, toPoly_add, toPoly_mul, toPoly_derivT, toPoly_cons,
      toPoly_nil, M.sem_natCast, M.sem_mul, mul_zero, add_zero, map_natCast, map_mul]
    ring
  have hinj := FaithfulSMul.algebraMap_injective K[X] L
  have hne : ∀ {p : K[X]}, p ≠ 0 → alg p ≠ 0 := fun hp ↦ (map_ne_zero_iff _ hinj).2 hp
  have hcross : tp fa * tp fr.2 = tp fr.1 * tp fq := by
    have hφ := IsFractionRing.injective K[X] (RatFunc K)
    have h1 : algebraMap K[X] (RatFunc K) (tp fq) ≠ 0 := (map_ne_zero_iff _ hφ).mpr hfq0
    have h2 : algebraMap K[X] (RatFunc K) (tp fr.2) ≠ 0 := (map_ne_zero_iff _ hφ).mpr hfr
    have h3 : algebraMap K[X] (RatFunc K) (tp fa) / algebraMap K[X] (RatFunc K) (tp fq) =
        algebraMap K[X] (RatFunc K) (tp fr.1) / algebraMap K[X] (RatFunc K) (tp fr.2) := hnf1
    rw [div_eq_div_iff h1 h2, ← map_mul, ← map_mul] at h3
    exact hφ h3
  have hlen : Gs.length = gs.length := by simp [hGs, hAs, hqs]
  have hHdv : ∀ q ∈ qs, tp q.1 ∣ tp H := hHq'
  have hHne : tp H ≠ 0 := hH0'
  -- the right-hand side, in the basis
  have hGsum : ∀ m < gs.length, ∑ j ∈ Finset.range (k + 1),
      alg (tp (Ech.ent j (Gs.getD m []))) * wv M θ k o j =
      alg (tp H * tp Q * tp fq) * esem M θ k (gs.getD m ([], [])) := by
    intro m hm'
    have hgm : gs.getD m ([], []) = gs[m] := List.getD_eq_getElem _ _ hm'
    have hmem : gs[m] ∈ gs := List.getElem_mem hm'
    set q := toW O (k + 1) o gs[m] with hqdef
    have hGm : Gs.getD m [] = rSmul O (GPoly.mul O fq Q) (rSmul O (GPoly.div O H q.1) q.2) := by
      simp [hGs, hAs, hqs, hm', hqdef]
    obtain ⟨hq0, hqg⟩ := hq _ hmem
    have hdiv : tp H = tp (GPoly.div O H q.1) * tp q.1 :=
      div_mul_of_dvd M H q.1 hq0 (hHdv q (by rw [hqs]; exact List.mem_map_of_mem hmem))
    have hsum : ∑ j ∈ Finset.range (k + 1), alg (tp (Ech.ent j (Gs.getD m []))) * wv M θ k o j =
        alg (tp fq * tp Q * tp (GPoly.div O H q.1)) * (esem M θ k gs[m] * alg (tp q.1)) := by
      rw [hqg, Finset.mul_sum, hGm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have : tp (Ech.ent j (rSmul O (GPoly.mul O fq Q) (rSmul O (GPoly.div O H q.1) q.2))) =
          tp (GPoly.mul O fq Q) * (tp (GPoly.div O H q.1) * rsem M q.2 j) := by
        show rsem M _ j = _
        rw [rsem_rSmul, rsem_rSmul]; simp only [Pi.smul_apply, smul_eq_mul]
      rw [this, toPoly_mul]; simp only [map_mul]; ring
    rw [hsum, hgm, hdiv]; simp only [map_mul]; ring
  have hD' : ∀ p : K[X], (alg p)′ =
      alg (implicitDeriv (C (M.sem (ktW0 O exp η)) + C (M.sem (ktW1 O exp η)) * X) p) := by
    rw [← hw']; exact hD
  have hY := infPrde_sound M (k + 1) prdeR (ktW0 O exp η) (ktW1 O exp η) EM e
    (GPoly.trim O Hq) (GPoly.trim O b) Gs (N + degZ O Q) π hπ hD' (wv M θ k o) hE hW hrows
  -- `Y = Q Z`
  set Y := stY M θ k o (infPrde O (k + 1) prdeR (ktW0 O exp η) (ktW1 O exp η) EM e
    (GPoly.trim O Hq) (GPoly.trim O b) Gs (N + degZ O Q)) π with hYdef
  set Z := Y / alg (tp Q) with hZdef
  have hQZ : alg (tp Q) * Z = Y := by rw [hZdef]; field_simp [hne hQ0']
  rw [toPoly_trim, toPoly_trim, hlen] at hY
  change alg (tp Hq) * Y′ + alg (tp b) * Y = _ at hY
  rw [Finset.sum_congr rfl fun m hm ↦ by rw [hGsum m (Finset.mem_range.1 hm)]] at hY
  rw [← hQZ, hbp, hHq, toPoly_mul, hQp, QZ_eq (implicitDeriv (tp w)) hD (tp H) (tp fq) (tp F)
    (tp D) (tp (GPoly.div O H D)) (tp (GPoly.div O fq F)) P (tp fa) Bi _ hDdvd.1 hFdvd.1 hP Z,
    ← hQp] at hY
  -- divide by `H Q`
  have hHQ : alg (tp H * tp Q) ≠ 0 := hne (mul_ne_zero hHne hQ0')
  have hkey : alg (tp fq) * Z′ + alg (tp fa) * Z = alg (tp fq) *
      ∑ m ∈ Finset.range gs.length, alg (C (π m)) * esem M θ k (gs.getD m ([], [])) := by
    apply mul_left_cancel₀ hHQ
    rw [hY, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    simp only [map_mul]; ring
  have hfq' : alg (tp fq) ≠ 0 := hne hfq0
  have hfr' : alg (tp fr.2) ≠ 0 := hne hfr
  have hfa : alg (tp fr.1) / alg (tp fr.2) = alg (tp fa) / alg (tp fq) := by
    rw [div_eq_div_iff hfr' hfq', ← map_mul, ← map_mul, hcross]
  rw [hfa]
  apply mul_left_cancel₀ hfq'
  rw [← hkey]; field_simp

end VerifiedRisch.R2
