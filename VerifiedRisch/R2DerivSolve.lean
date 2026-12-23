import VerifiedRisch.R2RdeTSound
import VerifiedRisch.R2XTower
import VerifiedRisch.LinSolve
import VerifiedRisch.R2AnsCols

/-!
# `Z′ = Σ cₘ gₘ` with `c₀ = 1` on a curve over a level (milestone 2, step 8(a))

The last step of the integrator on `L = K(t)(θ)`: once the log part has proposed its log
derivatives `v₁, …, v_r`, the integrand `f` is elementary with those logs exactly when
`f = Z′ + Σ cᵢ vᵢ` for some `Z ∈ L` and constants `cᵢ`. That is the parametric Risch equation
`Z′ = Σ cₘ gₘ` (`f = 0` in `rdeAuto`) with `g = (f, −v₁, …, −v_r)` and `c₀ = 1`.

`derivSolve` runs `rdeAuto` with `f = 0`, then solves its conditions in constants with
`c₀ = 1` (`linSolve`), and builds `Z` from the solution.

* `derivSolve_sound`: an answer `(Z, c)` has `c₀ = 1`, constant `cₘ`, and `Z′ = Σ cₘ gₘ`
  (by `rdeT_sound`), for any oracle.
* `derivSolve_complete`: on a curve over a level of a tower (`XLevel`, the level's own oracle),
  if some `Z ∈ L` and constants with `c₀ = 1` solve it, `derivSolve` answers
  (by `XLevel.rde_complete` and the exactness of `linSolve`).
-/

open Polynomial Differential

set_option linter.unusedSectionVars false

namespace VerifiedRisch.R2

open GPoly Ech

variable {α : Type*} (O : COps α)

/-- The largest number of parameters a list of forms mentions. -/
def formsWidth (us : List (List α)) : ℕ := us.foldl (fun a u ↦ max a u.length) 0

/-- The number of parameters the conditions and coordinates of `st` mention, at least `m`. -/
def stWidth (m : ℕ) (st : ISt α) : ℕ :=
  max m (max (formsWidth st.rows) (formsWidth (st.ys.map formsWidth |>.map fun w ↦
    List.replicate w O.zero)))

/-- `polyOf` at code parameters `πc`: the coefficient `l` is `Σ_{j<N} uₗⱼ πcⱼ`. -/
def polyAt (N : ℕ) (p : List (List α)) (πc : List α) : GPoly α := p.map fun u ↦ dotC O N u πc

/-- **`Z′ = Σ cₘ gₘ` with `c₀ = 1`**: `some (Z, c)` (`c` the constants, one per `gₘ`), or `none`
when there is no solution (`derivSolve_complete`). -/
def derivSolve (n : ℕ) (fs : Row α) (P : RischOps α)
    (prdeR : α → List (List α) → List (List α) × List (List α)) (exp : Bool) (η : α)
    (o : Ord α) (e : List ℤ) (gs : List (El α)) : Option (El α × List α) :=
  if gs.isEmpty then none else
  let r := rdeAuto n fs P prdeR exp η o e ([], [P.O.one]) gs
  let m := stWidth P.O gs.length r.2
  match linSolve P.O m r.2.rows with
  | some (some ds) =>
    let πc := P.O.one :: ds
    some (ofW P.O o (r.1, mkRow n fun i ↦ polyAt P.O (m + 1) (r.2.ys.getD i []) πc),
      πc.take gs.length)
  | _ => none

section Widths

variable {O}

lemma foldl_maxLen_le (us : List (List α)) (a : ℕ) :
    a ≤ us.foldl (fun a u ↦ max a u.length) a ∧
      ∀ u ∈ us, u.length ≤ us.foldl (fun a u ↦ max a u.length) a := by
  induction us generalizing a with
  | nil => simp
  | cons u us ih =>
    obtain ⟨h1, h2⟩ := ih (max a u.length)
    refine ⟨le_trans (le_max_left _ _) h1, fun v hv ↦ ?_⟩
    rcases List.mem_cons.1 hv with rfl | hv
    · exact le_trans (le_max_right _ _) h1
    · exact h2 v hv

lemma length_le_formsWidth {us : List (List α)} {u : List α} (hu : u ∈ us) :
    u.length ≤ formsWidth us := (foldl_maxLen_le us 0).2 u hu

lemma rows_le_stWidth (m : ℕ) (st : ISt α) {ρ : List α} (hρ : ρ ∈ st.rows) :
    ρ.length ≤ stWidth O m st :=
  le_trans (length_le_formsWidth hρ) (le_trans (le_max_left _ _) (le_max_right _ _))

lemma ys_le_stWidth (m : ℕ) (st : ISt α) {p : List (List α)} (hp : p ∈ st.ys) {u : List α}
    (hu : u ∈ p) : u.length ≤ stWidth O m st := by
  refine le_trans (length_le_formsWidth hu) (le_trans ?_ (le_max_right _ _))
  refine le_trans ?_ (le_max_right _ _)
  have : List.replicate (formsWidth p) O.zero ∈
      (st.ys.map formsWidth).map fun w ↦ List.replicate w O.zero :=
    List.mem_map.2 ⟨formsWidth p, List.mem_map_of_mem hp, rfl⟩
  simpa using length_le_formsWidth this

lemma ys_getD_le (m : ℕ) (st : ISt α) (i : ℕ) {u : List α} (hu : u ∈ st.ys.getD i []) :
    u.length ≤ stWidth O m st := by
  by_cases hi : i < st.ys.length
  · rw [List.getD_eq_getElem _ _ hi] at hu
    exact ys_le_stWidth m st (List.getElem_mem hi) hu
  · rw [List.getD_eq_default _ _ (by omega)] at hu; simp at hu

end Widths

section Semantics

variable {O} {K : Type*} [Field K] [Differential K] (M : CField α K O)

local notation "tp" => GPoly.toPoly M

/-- Code parameters as a function. -/
noncomputable def parF (πc : List α) (j : ℕ) : K := M.sem (πc.getD j O.zero)

lemma ev_eq_dotN (N : ℕ) (u : List α) (πc : List α) (hu : u.length ≤ N) :
    VerifiedRisch.ev M u (parF M πc) = dotN N (u.map M.sem) (πc.map M.sem) := by
  rw [VerifiedRisch.ev_eq_sum M u _ N hu, dotN]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [getD_map_sem, getD_map_sem, parF]

lemma toPoly_polyAt (N : ℕ) (p : List (List α)) (πc : List α) (hp : ∀ u ∈ p, u.length ≤ N) :
    tp (polyAt O N p πc) = polyOf M p (parF M πc) := by
  ext l
  rw [coeff_toPoly_sem, coeff_polyOf, polyAt]
  by_cases hl : l < p.length
  · rw [List.getD_eq_getElem _ _ (by simpa using hl), List.getElem_map, sem_dotC,
      List.getD_eq_getElem _ _ hl, ev_eq_dotN M N _ _ (hp _ (List.getElem_mem hl))]
  · rw [List.getD_eq_default _ _ (by simpa using hl), List.getD_eq_default _ _ (by omega),
      M.sem_zero, VerifiedRisch.ev]
    simp

/-- `ρ` at `1 :: ds` is `combo`, when `ρ` mentions at most `m + 1` parameters. -/
lemma ev_cons_one (m : ℕ) (ρ : List α) (ds : List α) (hds : ds.length = m)
    (hρ : ρ.length ≤ m + 1) :
    VerifiedRisch.ev M ρ (parF M (O.one :: ds)) =
      combo (ρ.map M.sem) (1 :: ds.map M.sem) := by
  rw [ev_eq_dotN M (m + 1) _ _ hρ, combo_eq_dotN _ _ (m + 1) (by simp [hds])]
  simp [M.sem_one]

end Semantics

section Sound

variable {O} {K : Type*} [Field K] [Differential K] (M : CField α K O)
  {L : Type*} [Field L] [Algebra K[X] L] [FaithfulSMul K[X] L] [Differential L] (θ : L) (k : ℕ)

local notation "tp" => GPoly.toPoly M
local notation "alg" => algebraMap K[X] L

/-- **`derivSolve` is sound**: an answer `(Z, c)` has `c₀ = 1`, constant `cₘ`, and
`Z′ = Σ cₘ gₘ`, whatever the oracle. -/
theorem derivSolve_sound {P : RischOps α} (hPM : P.O = O) (fs : Row α)
    (prdeR : α → List (List α) → List (List α) × List (List α)) (exp : Bool) (η : α)
    (o : Ord α) (e : List ℤ) (gs : List (El α)) (hfs : rsem M fs ∈ supp (k + 1))
    (hθ : θ ^ (k + 1) = -∑ j ∈ Finset.range (k + 1), alg (rsem M fs j) * θ ^ j)
    (hD : ∀ p : K[X], (alg p)′ = alg (implicitDeriv (tp (ktW O exp η)) p))
    (hinv : invOk O (k + 1) fs ([O.one], fYRow O (k + 1) fs) = true)
    (hl : o.2.length = k + 1) (hs : ∀ r ∈ o.2, rsem M r ∈ supp (k + 1)) (hd : tp o.1 ≠ 0)
    (hli : LinearIndependent K[X] fun i : Fin (k + 1) ↦ wv M θ k o i)
    (hgs : ∀ g ∈ gs, ElOk M k g) {Z : El α} {cs : List α}
    (h : derivSolve (k + 1) fs P prdeR exp η o e gs = some (Z, cs)) :
    ElOk M k Z ∧ cs.length = gs.length ∧ M.sem (cs.getD 0 O.zero) = 1 ∧
      (∀ m, (M.sem (cs.getD m O.zero))′ = 0) ∧
      (esem M θ k Z)′ = ∑ m ∈ Finset.range gs.length,
        alg (C (M.sem (cs.getD m O.zero))) * esem M θ k (gs.getD m ([], [])) := by
  subst hPM
  unfold derivSolve at h
  split_ifs at h with hgE
  dsimp only at h
  have hg0 : 0 < gs.length := by
    rcases gs with _ | ⟨g, gs⟩
    · simp at hgE
    · simp
  set r := rdeAuto (k + 1) fs P prdeR exp η o e ([], [P.O.one]) gs with hr
  set m := stWidth P.O gs.length r.2 with hm
  split at h
  · rename_i ds hds
    obtain ⟨hlen, hrow, hdc⟩ := linSolve_sound_some M hds
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    set πc := P.O.one :: ds with hπc
    have hπ : ∀ p, (parF M πc p)′ = 0 := by
      intro p
      rcases p with _ | p
      · simp [parF, hπc, M.sem_one]
      · simp only [parF, hπc, List.getD_cons_succ]
        by_cases hp : p < ds.length
        · rw [List.getD_eq_getElem _ _ hp]; exact hdc _ (List.getElem_mem hp)
        · rw [List.getD_eq_default _ _ (by omega), M.sem_zero, map_zero]
    have hrows : ∀ ρ ∈ r.2.rows, VerifiedRisch.ev M ρ (parF M πc) = 0 := by
      intro ρ hρ
      rw [hπc, ev_cons_one M m ρ ds hlen (le_trans (rows_le_stWidth gs.length r.2 hρ)
        (Nat.le_succ _))]
      exact hrow ρ hρ
    have hR : r = rdeT P.O (k + 1) fs prdeR exp η o e ([], [P.O.one]) gs
        (rdeBounds (k + 1) P exp η o e ([], [P.O.one]) gs).1
        (rdeBounds (k + 1) P exp η o e ([], [P.O.one]) gs).2.1
        (rdeBounds (k + 1) P exp η o e ([], [P.O.one]) gs).2.2 := rfl
    have hfr : GPoly.toPoly M ([P.O.one] : GPoly α) ≠ 0 := by simp [M.sem_one]
    have hrows' : ∀ ρ ∈ (rdeT P.O (k + 1) fs prdeR exp η o e ([], [P.O.one]) gs
        (rdeBounds (k + 1) P exp η o e ([], [P.O.one]) gs).1
        (rdeBounds (k + 1) P exp η o e ([], [P.O.one]) gs).2.1
        (rdeBounds (k + 1) P exp η o e ([], [P.O.one]) gs).2.2).2.rows,
        VerifiedRisch.ev M ρ (parF M πc) = 0 := by
      rw [← hR]; exact hrows
    obtain ⟨hQ, hZ⟩ := rdeT_sound M θ k fs prdeR exp η o e ([], [P.O.one]) gs _ _ _ hfs hθ hD
      hinv hl hs hd hli hgs hfr (parF M πc) hπ hrows'
    rw [← hR] at hQ hZ
    have hcoord : ∀ i ∈ Finset.range (k + 1), rsem M (mkRow (k + 1) fun i ↦
        polyAt P.O (m + 1) (r.2.ys.getD i []) πc) i = polyOf M (r.2.ys.getD i []) (parF M πc) :=
      fun i hi ↦ by
        rw [rsem_mkRow, ite_eq_left_iff.2 (fun h ↦ absurd (Finset.mem_range.1 hi) h), toPoly_polyAt M (m + 1) _ _
          fun u hu ↦ le_trans (ys_getD_le gs.length r.2 i hu) (Nat.le_succ _)]
    have hZe : esem M θ k (ofW P.O o (r.1, mkRow (k + 1) fun i ↦
        polyAt P.O (m + 1) (r.2.ys.getD i []) πc)) = stY M θ k o r.2 (parF M πc) / algebraMap K[X] L (GPoly.toPoly M r.1) := by
      have := esem_ofW M (θ := θ) o hl r.1 (mkRow (k + 1) fun i ↦
        polyAt P.O (m + 1) (r.2.ys.getD i []) πc) hQ hd
      rw [Finset.sum_congr rfl fun i hi ↦ by rw [hcoord i hi]] at this
      have hne : algebraMap K[X] L (GPoly.toPoly M r.1) ≠ 0 :=
        (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective K[X] L)).2 hQ
      rw [eq_div_iff hne, this, stY]
    have hok : ElOk M k (ofW P.O o (r.1, mkRow (k + 1) fun i ↦
        polyAt P.O (m + 1) (r.2.ys.getD i []) πc)) := ofW_ok M k o hs hd _ _ hQ
    have hgl : gs.length ≤ m := le_max_left _ _
    have hcs : ∀ j < gs.length, (πc.take gs.length).getD j P.O.zero = πc.getD j P.O.zero :=
      fun j hj ↦ by
        rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take]
        simp [hj]
    refine ⟨hok, ?_, ?_, fun j ↦ ?_, ?_⟩
    · simp [hπc, hlen]; omega
    · rw [hcs 0 hg0]; simp [hπc, M.sem_one]
    · by_cases hj : j < gs.length
      · rw [hcs j hj]; exact hπ j
      · rw [List.getD_eq_default _ _ (by simp; omega), M.sem_zero, map_zero]
    · rw [hZe]
      simp only [toPoly_nil, map_zero, zero_div, zero_mul, add_zero] at hZ
      rw [hZ]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [hcs j (Finset.mem_range.1 hj)]
      rfl
  · simp at h

end Sound

section Complete

variable {O} {K : Type*} [Field K] [Differential K] (M : CField α K O)

lemma ev_eq_combo_range (m : ℕ) (ρ : List α) (π : ℕ → K) (hρ : ρ.length ≤ m + 1) :
    VerifiedRisch.ev M ρ π = combo (ρ.map M.sem) ((List.range (m + 1)).map π) := by
  rw [VerifiedRisch.ev_eq_sum M ρ π (m + 1) hρ, combo_eq_dotN _ _ (m + 1) (by simp), dotN]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [getD_map_sem, List.getD_eq_getElem ((List.range (m + 1)).map π) 0
    (by simpa using Finset.mem_range.1 hj)]
  simp

lemma range_map_eq_cons (m : ℕ) (π : ℕ → K) (h0 : π 0 = 1) :
    (List.range (m + 1)).map π = 1 :: (List.range m).map fun j ↦ π (j + 1) := by
  rw [List.range_succ_eq_map, List.map_cons, List.map_map, h0]
  rfl

end Complete

section CompleteX

variable (T : XLevel) {L : Type} [Field L] [Differential L] [Algebra T.K[X] L]
  [FaithfulSMul T.K[X] L] [Algebra T.K L] [IsScalarTower T.K T.K[X] L]
  (F : Type) [Field F] [Algebra T.K[X] F] [IsFractionRing T.K[X] F] [Algebra F L]
  [IsScalarTower T.K[X] F L] [Algebra.IsSeparable F L] [FiniteDimensional F L]
  {θ : L} {k : ℕ}

local notation "tp" => GPoly.toPoly T.R.M

/-- A field is a `NzUnit` algebra. -/
lemma nzUnit_field {K : Type*} [Field K] {L : Type*} [Field L] [Algebra K[X] L]
    [FaithfulSMul K[X] L] : NzUnit K L :=
  ⟨fun _ hp ↦ IsUnit.mk0 _
    ((map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective K[X] L)).2 hp)⟩

/-- **`derivSolve` is complete on a curve over a level**: if some `Z ∈ L` and constants `cₘ`
with `c₀ = 1` solve `Z′ = Σ cₘ gₘ`, `derivSolve` with the level's oracle answers. -/
theorem derivSolve_complete {fs : Row T.α} (S : Setup T.R.M θ k fs)
    (hsp : ⊤ ≤ Submodule.span F (Set.range fun i : Fin (k + 1) ↦ θ ^ (i : ℕ)))
    (exp : Bool) (η : T.α) (o : R2.Ord T.α) (e : List ℤ)
    (hnb : normBasis T.P.O (k + 1) fs = some (o, e)) (gs : List (El T.α))
    (hD : ∀ p : T.K[X], (algebraMap T.K[X] L p)′ =
      algebraMap T.K[X] L (implicitDeriv (tp (ktW T.P.O exp η)) p))
    (hW : NoNewConst (tp (ktW T.P.O exp η))) (hηok : exp = true → T.R.ldrOk (T.R.M.sem η))
    (hinv : invOk T.P.O (k + 1) fs ([T.P.O.one], fYRow T.P.O (k + 1) fs) = true)
    (hgs : ∀ g ∈ gs, ElOk T.R.M k g) (hg0 : gs ≠ [])
    (Z : L) (c : ℕ → T.K) (hc0 : c 0 = 1) (hc' : ∀ m < gs.length, (c m)′ = 0)
    (hZ : Z′ = ∑ m ∈ Finset.range gs.length,
      algebraMap T.K[X] L (C (c m)) * esem T.R.M θ k (gs.getD m ([], []))) :
    (derivSolve (k + 1) fs T.P (T.orc exp η (k + 1) fs o e) exp η o e gs).isSome := by
  have : NzUnit T.K L := nzUnit_field
  have hfr : tp ([T.P.O.one] : GPoly T.α) ≠ 0 := by simp [T.R.M.sem_one]
  obtain ⟨y, -, π, hπc, hπm, -, hρ⟩ := XLevel.rde_complete T F S hsp exp η o e hnb
    ([], [T.P.O.one]) gs hD hW hηok hinv hgs hfr Z c hc' (by simpa using hZ)
  have hgl : 0 < gs.length := List.length_pos_iff.2 hg0
  have hπ0 : π 0 = 1 := by rw [hπm 0 hgl, hc0]
  unfold derivSolve
  rw [ite_eq_right_iff.2 (fun h ↦ absurd h (by simpa using hg0))]
  simp only
  set r := rdeAuto (k + 1) fs T.P (T.orc exp η (k + 1) fs o e) exp η o e ([], [T.P.O.one]) gs
  set m := stWidth T.P.O gs.length r.2
  rcases hls : linSolve T.P.O m r.2.rows with _ | _ | ds
  · exact absurd hls (linSolve_ne_none _ _ _)
  · exfalso
    obtain ⟨ρ, hρm, hne⟩ := linSolve_sound_none T.R.M hls
      ((List.range m).map fun j ↦ π (j + 1)) (by simp) (by
        intro d hd
        obtain ⟨j, -, rfl⟩ := List.mem_map.1 hd
        exact hπc _)
    apply hne
    rw [← range_map_eq_cons m π hπ0, ← ev_eq_combo_range T.R.M m ρ π
      (le_trans (rows_le_stWidth gs.length r.2 hρm) (Nat.le_succ _))]
    exact hρ ρ hρm
  · simp

end CompleteX

end VerifiedRisch.R2
