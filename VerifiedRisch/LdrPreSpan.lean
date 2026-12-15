import VerifiedRisch.LdrPreSpec

/-!
# The pre-step keeps exactly the combinations with rational residues (DESIGN D7)

`ldrPre_ratRes`: every vector of the pre-step has a combination with a rational residue at every
factor of `R` (each factor lies in a piece, where the residue is `Σ ζₗ uₗ = ρⱼ`).
`ldrPre_span`: every combination of the basis with rational residues is a combination of the
pre-step's vectors (its residues on the pieces give a rational solution of `preRows`).
-/

open Polynomial Differential

namespace VerifiedRisch

variable {α : Type*} {K : Type*} [Field K] [Differential K] [CharZero K]

local notation "φ" => algebraMap K[X] (RatFunc K)

section
variable [Differential K[X]] [Differential (RatFunc K)] [DifferentialAlgebra K[X] (RatFunc K)]

omit [CharZero K] in
/-- Residues of a rational combination. -/
lemma res_comb {p : K[X]} (hp : Prime p) (k : ℕ) (H : ℕ → RatFunc K) (c : ℕ → K) (ζ : ℕ → ℚ)
    (e : ∀ l < k, Res p hp (H l) (c l)) :
    Res p hp (∑ l ∈ Finset.range k, (ζ l : RatFunc K) * H l)
      (∑ l ∈ Finset.range k, (ζ l : K) * c l) :=
  res_sum hp _ _ _ fun l hl ↦ by
    have := res_smul hp (ζ l : K) (e l (Finset.mem_range.mp hl))
    rwa [RatFunc.algebraMap_C, ← RatFunc.algebraMap_eq_C, map_ratCast] at this

end

variable {P : RischOps α} (RF : RischField K P)

local notation "tp" => GPoly.toPoly RF.M

/-- **The residue of a basis combination** at a factor `p` of `R` with `p ∣ r - c` is `c`. -/
theorem pre_res {cr : List α → List α} {w : GPoly α} {N : ℕ} {Bs : List (GPoly α)} {Q R : GPoly α}
    {vs : List (List ℚ)} {xx : ℕ → RatFunc K} (h : PreHyp RF cr w N Bs Q R vs xx) {v : List ℚ}
    (hv : v ∈ vs) {p : K[X]} (hp : Irreducible p) (hpR : p ∣ tp R) {c : K}
    (hc : p ∣ tp (preRes P w N Bs Q R v) - C c) :
    letI : Differential K[X] := polynomialOfDeriv (tp w)
    letI : Differential (RatFunc K) := ratFuncOfDeriv (tp w)
    haveI : DifferentialAlgebra K[X] (RatFunc K) := differentialAlgebra_ofFractionRing _ _
    Res p hp.prime (∑ j ∈ Finset.range N, (v.getD j 0 : RatFunc K) * xx j) c := by
  let _ : Differential K[X] := polynomialOfDeriv (tp w)
  let _ : Differential (RatFunc K) := ratFuncOfDeriv (tp w)
  have _ : DifferentialAlgebra K[X] (RatFunc K) := differentialAlgebra_ofFractionRing _ _
  have hD : ∀ Q : K[X], Q′ = implicitDeriv (tp w) Q := fun Q ↦ rfl
  have hnorm' : ∀ p : K[X], Irreducible p → p ∣ tp R → ¬p ∣ p′ := fun p hp h' ↦ by
    rw [hD]; exact h.hnorm p hp h'
  have hcop : IsCoprime (implicitDeriv (tp w) (tp R)) (tp R) := by
    rw [← hD]; exact isCoprime_deriv_of_squarefree h.hsq hnorm'
  have hr := GPoly.residuePoly_spec RF.M w (GPoly.divMod P.O (gcombo P.O (cutN N v) Bs) Q).1 R
    h.hR0 hcop
  rw [← hD] at hr
  unfold preRes at hc
  obtain ⟨c₀, hc₀⟩ := h.hH v hv
  rw [hc₀]
  obtain ⟨R₁, hR⟩ := hpR
  have hR₁ := not_dvd_cofactor hp (hR ▸ h.hsq)
  have e1 : Res p hp.prime (φ (tp (GPoly.divMod P.O (gcombo P.O (cutN N v) Bs) Q).1) /
      φ (tp R)) c := by
    rw [hR] at hr ⊢
    exact res_of_dvd_sub hp.prime hR₁ hr hc
  simpa using res_add hp.prime e1 (res_of_mem hp.prime (algebraMap_mem_regularAt hp.prime (C c₀)))

/-- **Every vector of the pre-step has rational residues.** -/
theorem ldrPre_ratRes {cr : List α → List α} {w : GPoly α} {N : ℕ} {Bs : List (GPoly α)}
    {Q R : GPoly α} {vs : List (List ℚ)} {xx : ℕ → RatFunc K} (h : PreHyp RF cr w N Bs Q R vs xx)
    {vs' : List (List ℚ)} (e : ldrPre P cr w N Bs Q R vs = some vs') (v' : List ℚ)
    (hv' : v' ∈ vs') :
    RatRes (tp w) (tp R) (∑ j ∈ Finset.range N, (v'.getD j 0 : RatFunc K) * xx j) := by
  obtain ⟨ks, hkl, hkp, rfl⟩ := ldrPre_eq cr w N Bs Q R vs vs' e
  obtain ⟨ζ, hζ, rfl⟩ := List.mem_map.mp hv'
  let _ : Differential K[X] := polynomialOfDeriv (tp w)
  let _ : Differential (RatFunc K) := ratFuncOfDeriv (tp w)
  have _ : DifferentialAlgebra K[X] (RatFunc K) := differentialAlgebra_ofFractionRing _ _
  set rl := preRes P w N Bs Q R with hrl
  set done := (vs.map rl).zip (ks.map cr) with hdone
  set pcs := refineAll P.O R done with hpcs
  set k := vs.length with hk
  have hdl : done.length = k := by simp [hdone, hkl, hk]
  have hdg : ∀ l < k, done.getD l ([], []) = (rl (vs.getD l []), cr (ks.getD l [])) := by
    intro l hl
    rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem vs _ hl,
      List.getD_eq_getElem ks _ (by omega)]
    simp [hdone]
  obtain ⟨hinv, hcov⟩ := refineAll_spec RF.M R h.hR0 done
  have hrow := (RF.ratNull_spec (k + pcs.length) (preRows P.O pcs)).1 ζ hζ
  have hH : ∑ j ∈ Finset.range N, ((preOut N vs ζ).getD j 0 : RatFunc K) * xx j =
      ∑ l ∈ Finset.range k, (ζ.getD l 0 : RatFunc K) *
        ∑ j ∈ Finset.range N, ((vs.getD l []).getD j 0 : RatFunc K) * xx j := by
    rw [← sum_comb]
    exact Finset.sum_congr rfl fun j hj ↦ by rw [preOut_getD N vs ζ (Finset.mem_range.mp hj)]
  rw [hH]
  intro p hp hpR
  obtain ⟨x, hx, hpx⟩ := hcov p hp hpR fun l hl ↦ by
    rw [hdl] at hl
    rw [hdg l hl]
    obtain ⟨c, hc0, hpc⟩ := h.hcst _ (getD_mem_of_lt _ _ hl) p hp hpR
    obtain ⟨hk0, hkc, hkd⟩ := krylovPoly_sound RF.M _ R _ h.hR0 (hkp l hl)
    have hev := eval_eq_zero_of_dvd_comp hp.not_isUnit hpc (hpR.trans hkd)
    obtain ⟨u, hu, hsu⟩ := h.hcr _ hk0 hkc c hc0 hev
    exact ⟨u, hu, by rw [hsu]; exact hpc⟩
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hx
  obtain ⟨-, hlen, hdv, -⟩ := hinv _ hx
  have hres : ∀ l < k, Res p hp.prime
      (∑ j ∈ Finset.range N, ((vs.getD l []).getD j 0 : RatFunc K) * xx j)
      (RF.M.sem (pcs[j].2.getD l P.O.zero)) := fun l hl ↦
    pre_res RF h (getD_mem_of_lt _ _ hl) hp hpR (by
      have := hdv l (by omega); rw [hdg l hl] at this; exact hpx.trans this)
  have e1 := res_comb hp.prime k _ _ (fun l ↦ ζ.getD l 0) hres
  have hgj : pcs.getD j ([], []) = pcs[j] := List.getD_eq_getElem _ _ hj
  have hrj := hrow _ (List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩, rfl⟩)
  rw [preRow_app RF.M pcs k j (by rw [hgj, hlen, hdl]) hj, hgj, sub_eq_zero] at hrj
  exact ⟨ζ.getD (k + j) 0, res_congr hp.prime e1 hrj⟩

/-- **Every combination with rational residues is a combination of the pre-step's vectors.** -/
theorem ldrPre_span {cr : List α → List α} {w : GPoly α} {N : ℕ} {Bs : List (GPoly α)}
    {Q R : GPoly α} {vs : List (List ℚ)} {xx : ℕ → RatFunc K} (h : PreHyp RF cr w N Bs Q R vs xx)
    {vs' : List (List ℚ)} (e : ldrPre P cr w N Bs Q R vs = some vs') (x ζ : ℕ → ℚ)
    (hx : ∀ j < N, x j = ∑ l ∈ Finset.range vs.length, ζ l * (vs.getD l []).getD j 0)
    (hres : RatRes (tp w) (tp R) (∑ j ∈ Finset.range N, (x j : RatFunc K) * xx j)) :
    ∃ z : ℕ → ℚ, ∀ j < N,
      x j = ∑ m ∈ Finset.range vs'.length, z m * (vs'.getD m []).getD j 0 := by
  obtain ⟨ks, hkl, hkp, rfl⟩ := ldrPre_eq cr w N Bs Q R vs vs' e
  let _ : Differential K[X] := polynomialOfDeriv (tp w)
  let _ : Differential (RatFunc K) := ratFuncOfDeriv (tp w)
  have _ : DifferentialAlgebra K[X] (RatFunc K) := differentialAlgebra_ofFractionRing _ _
  have hnorm' : ∀ p : K[X], Irreducible p → p ∣ tp R → ¬p ∣ p′ := fun p hp h' ↦ h.hnorm p hp h'
  set rl := preRes P w N Bs Q R with hrl
  set done := (vs.map rl).zip (ks.map cr) with hdone
  set pcs := refineAll P.O R done with hpcs
  set k := vs.length with hk
  have hdl : done.length = k := by simp [hdone, hkl, hk]
  have hdg : ∀ l < k, done.getD l ([], []) = (rl (vs.getD l []), cr (ks.getD l [])) := by
    intro l hl
    rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem vs _ hl,
      List.getD_eq_getElem ks _ (by omega)]
    simp [hdone]
  obtain ⟨hinv, -⟩ := refineAll_spec RF.M R h.hR0 done
  have hH : ∑ j ∈ Finset.range N, (x j : RatFunc K) * xx j =
      ∑ l ∈ Finset.range k, (ζ l : RatFunc K) *
        ∑ j ∈ Finset.range N, ((vs.getD l []).getD j 0 : RatFunc K) * xx j := by
    rw [← sum_comb]
    exact Finset.sum_congr rfl fun j hj ↦ by rw [hx j (Finset.mem_range.mp hj)]
  rw [hH] at hres
  have hlen : ∀ j < pcs.length, (pcs.getD j ([], [])).2.length = k := fun j hj ↦ by
    rw [(hinv _ (getD_mem_of_lt _ _ hj)).2.1, hdl]
  -- the residue on each piece is rational
  have hρ : ∀ j, ∃ q : ℚ, j < pcs.length →
      ∑ l ∈ Finset.range k, (ζ l : K) * RF.M.sem ((pcs.getD j ([], [])).2.getD l P.O.zero) = q := by
    intro j
    by_cases hj : j < pcs.length
    swap
    · exact ⟨0, fun h' ↦ absurd h' hj⟩
    obtain ⟨hxR, -, hdv, hdeg⟩ := hinv _ (getD_mem_of_lt _ _ hj)
    by_cases hk0 : k = 0
    · exact ⟨0, fun _ ↦ by simp [hk0]⟩
    have hpos := hdeg fun h' ↦ hk0 (by rw [← hdl, h', List.length_nil])
    have hx0 : tp (pcs.getD j ([], [])).1 ≠ 0 := fun h0 ↦
      h.hR0 (zero_dvd_iff.mp (h0 ▸ hxR))
    obtain ⟨p, hp, hpx⟩ := WfDvdMonoid.exists_irreducible_factor (fun hu ↦
      (Nat.pos_iff_ne_zero.mp hpos) (natDegree_eq_zero_of_isUnit hu)) hx0
    have hpR := hpx.trans hxR
    obtain ⟨q, hq⟩ := hres p hp hpR
    have hres_l : ∀ l < k, Res p hp.prime
        (∑ j ∈ Finset.range N, ((vs.getD l []).getD j 0 : RatFunc K) * xx j)
        (RF.M.sem ((pcs.getD j ([], [])).2.getD l P.O.zero)) := fun l hl ↦
      pre_res RF h (getD_mem_of_lt _ _ hl) hp hpR (by
        have := hdv l (by omega); rw [hdg l hl] at this; exact hpx.trans this)
    exact ⟨q, fun _ ↦ res_unique hp.prime (hnorm' p hp hpR) (res_comb hp.prime k _ _ ζ hres_l) hq⟩
  choose ρ hρ using hρ
  -- so `(ζ, ρ)` solves the rows
  set X : ℕ → ℚ := fun i ↦ if i < k then ζ i else ρ (i - k) with hX
  have hXrows : ∀ r ∈ (preRows P.O pcs).map (List.map RF.M.sem),
      ratApp (k + pcs.length) r X = 0 := by
    intro r hr
    obtain ⟨j, hj, rfl⟩ := mem_preRows RF.M hr
    rw [preRow_app RF.M pcs k j (hlen j hj) hj X]
    have e2 : ∑ l ∈ Finset.range k, (X l : K) * RF.M.sem ((pcs.getD j ([], [])).2.getD l P.O.zero) =
        ∑ l ∈ Finset.range k, (ζ l : K) * RF.M.sem ((pcs.getD j ([], [])).2.getD l P.O.zero) :=
      Finset.sum_congr rfl fun l hl ↦ by simp [hX, Finset.mem_range.mp hl]
    rw [e2, hρ j hj]
    simp [hX]
  obtain ⟨ξ, hξ⟩ := (RF.ratNull_spec (k + pcs.length) (preRows P.O pcs)).2 X hXrows
  set zs := P.ratNull (k + pcs.length) (preRows P.O pcs) with hzs
  refine ⟨ξ, fun j hj ↦ ?_⟩
  rw [List.length_map, hx j hj]
  calc ∑ l ∈ Finset.range k, ζ l * (vs.getD l []).getD j 0
      = ∑ l ∈ Finset.range k, (∑ m ∈ Finset.range zs.length, ξ m * (zs.getD m []).getD l 0) *
          (vs.getD l []).getD j 0 :=
        Finset.sum_congr rfl fun l hl ↦ by
          have hl' := Finset.mem_range.mp hl
          rw [← hξ l (by omega)]
          simp [hX, hl']
    _ = ∑ m ∈ Finset.range zs.length, ξ m *
          ∑ l ∈ Finset.range k, (zs.getD m []).getD l 0 * (vs.getD l []).getD j 0 := by
        simp only [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
    _ = ∑ m ∈ Finset.range zs.length, ξ m * ((zs.map (preOut N vs)).getD m []).getD j 0 :=
        Finset.sum_congr rfl fun m hm ↦ by
          have hm' := Finset.mem_range.mp hm
          rw [List.getD_eq_getElem (zs.map (preOut N vs)) _ (by simpa using hm'),
            List.getElem_map, preOut_getD N vs _ hj, List.getD_eq_getElem zs _ hm']

end VerifiedRisch
