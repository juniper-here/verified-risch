import VerifiedRisch.ParProj
import VerifiedRisch.ExpShape
import VerifiedRisch.ExpIntegrate
import VerifiedRisch.KtDen

/-!
# Parametric elementary integration at an exponential level

`K(t)`, `t = exp u`, integrands `f₀, …, f_{m-1} ∈ K(t)`: all constants `x` for which `Σ xⱼ fⱼ` has
an elementary integral. After step 1.5 over a common denominator (`par_shape`) the combination is
`G′ + Λ_x(t)/tᵏ + b_x/s`, linear in `x`, and `exp_decides` says it is elementary exactly when

* the residue conditions hold (a linear system, `resRows`),
* `y′ + (j − k) u′ y = (Λ_x)ⱼ` has a solution in `K` for every `j ≠ k` (one parametric Risch
  equation per coefficient, `prdeAdm`), and
* `(Λ_x)ₖ ∈ K` has an elementary integral over `K`: the same parametric problem one level down.

`expProj` treats the first two conditions and returns a basis of the constants together with the
elements `(Λ_x)ₖ` of `K`: the one-step projection from `K(t)` to `K` (`expProj_spec`).
-/

universe u

open Polynomial Differential

namespace VerifiedRisch

variable {α : Type*}

section Exp

variable (P : RischOps α)

/-- Common denominator `H = tᵏ d` of `fs`: the numerators, `k`, `d`, and the Laurent numerators
`Λⱼ` left by step 1.5. -/
def expData (u : α) (fs : List (GFrac α)) : ℕ × List (List α) × List (GPoly α) :=
  let O := P.O
  let cd := comDen O (fs.map (normFrac O))
  let w := expW O u
  let kd := GPoly.splitX O cd.1
  (kd.1, resRows O w kd.2 (cd.2.map fun G ↦ (GPoly.expSplit O G cd.1).1),
    cd.2.map fun G ↦ GPoly.add O (GPoly.mul O (parCore O w kd.2 (GPoly.expSplit O G cd.1).1).2.1
      (GPoly.monomial O kd.1 O.one)) (GPoly.expSplit O G cd.1).2.1)

/-- **The projection from `K(t)` to `K`**, `t = exp u`: a basis of the constants `x` for which
`Σ xⱼ fⱼ` is elementary up to an element of `K`, and for each basis vector that element. -/
def expProj (u : α) (fs : List (GFrac α)) : List (List α × α) :=
  let r := expData P u fs
  let N := (r.2.2.map List.length).foldr max 0
  let Bs := parLoop P.O fs.length
    (fun j Bs ↦ prdeAdm P (expCoef P.O u j r.1) (Bs.map (coefAt P.O r.2.2 j)))
    ((List.range N).filter (· ≠ r.1)) (constNull P.O fs.length r.2.1)
  Bs.map fun β ↦ (β, coefAt P.O r.2.2 r.1 β)

variable {P} {K : Type u} [Field K] [Differential K] [CharZero K] (R : RischField K P)

local notation "φ" => algebraMap K[X] (RatFunc K)

include R in
lemma length_expData (u : α) (fs : List (GFrac α)) : (expData P u fs).2.2.length = fs.length := by
  simp only [expData, List.length_map]
  exact (comDen_normFrac_spec R fs).2.1

/-- **One exponential level, for a constant combination**: residue conditions, Risch equations in
`K`, and one integral over `K`. -/
theorem expData_iff (u : α)
    (hconst : letI := ratFuncOfDeriv (GPoly.toPoly R.M (expW P.O u))
      ∀ a : RatFunc K, a′ = 0 → a ∈ Set.range (algebraMap K (RatFunc K)))
    (fs : List (GFrac α)) (x : ℕ → K) (hx : ∀ j, (x j)′ = 0) (g : K) :
    letI := ratFuncOfDeriv (GPoly.toPoly R.M (expW P.O u))
    HasElementaryIntegral (lin (GFrac.sem R.M) fs x - algebraMap K (RatFunc K) g) ↔
      ((∀ ρ ∈ (expData P u fs).2.1, rapp R.M fs.length ρ x = 0) ∧
        ∀ j, j ≠ (expData P u fs).1 → ∃ y : K,
          y′ + ((j : K) - (expData P u fs).1) * (R.M.sem u)′ * y =
          (lin (GPoly.toPoly R.M) (expData P u fs).2.2 x).coeff j) ∧
      HasElementaryIntegral
        ((lin (GPoly.toPoly R.M) (expData P u fs).2.2 x).coeff (expData P u fs).1 - g) := by
  obtain ⟨hH, hlen, hsem⟩ := comDen_normFrac_spec R fs
  simp only [expData]
  set cd := comDen P.O (fs.map (normFrac P.O))
  set kd := GPoly.splitX P.O cd.1 with hkd
  set us := cd.2.map fun G ↦ (GPoly.expSplit P.O G cd.1).1 with hus
  have hw := toPoly_expW R.M u
  have hd : GPoly.toPoly R.M kd.2 ≠ 0 := fun h0 ↦ hH (by
    rw [GPoly.toPoly_splitX R.M cd.1, ← hkd, h0, mul_zero])
  have hXd : ¬X ∣ GPoly.toPoly R.M kd.2 := GPoly.not_X_dvd_splitX R.M cd.1 hH
  have hn : ∀ p : K[X], Irreducible p → p ∣ GPoly.toPoly R.M kd.2 →
      ¬p ∣ implicitDeriv (GPoly.toPoly R.M (expW P.O u)) p := fun p hp hpd ↦ by
    rw [hw] at hconst ⊢
    exact normal_exp _ hconst hp fun hX ↦ hXd (hX.trans hpd)
  obtain ⟨G, b, r, hsq, hdeg, hbez, hres, hf⟩ :=
    par_shape R.M (expW P.O u) kd.2 us hn hd x hx
  have hsd : GPoly.toPoly R.M (parS P.O (expW P.O u) kd.2) ∣ GPoly.toPoly R.M kd.2 :=
    by rw [parS, hermiteS_s]; exact GPoly.hermite_s_dvd R.M _ [] kd.2 hd
  have hXs : ¬X ∣ GPoly.toPoly R.M (parS P.O (expW P.O u) kd.2) := fun h ↦ hXd (h.trans hsd)
  have hlus : us.length = fs.length := by rw [hus, List.length_map, hlen]
  set Λs := cd.2.map fun G ↦ GPoly.add P.O (GPoly.mul P.O
    (parCore P.O (expW P.O u) kd.2 (GPoly.expSplit P.O G cd.1).1).2.1
      (GPoly.monomial P.O kd.1 P.O.one)) (GPoly.expSplit P.O G cd.1).2.1 with hΛs
  set Λ := lin (GPoly.toPoly R.M) Λs x with hΛ
  rw [hlus] at hres
  rw [hres]
  -- the combination, split
  have hφ : ∀ (l : List (GPoly α)) (f : GPoly α → K[X]) (k : ℕ),
      lin (fun G ↦ φ (f G) / RatFunc.X ^ k) l x = φ (lin f l x) / RatFunc.X ^ k := fun l f k ↦
    (map_lin (fun p : K[X] ↦ φ p / RatFunc.X ^ k) (by simp) l f x fun j a c ↦ by
      rw [map_add, smul_eq_C_mul, map_mul, smul_ratFunc, add_div, mul_div_assoc]).symm
  have hkX : (RatFunc.X : RatFunc K) ^ kd.1 ≠ 0 := pow_ne_zero _ RatFunc.X_ne_zero
  have hcomb : lin (GFrac.sem R.M) fs x = lin (fun G ↦ GFrac.sem R.M (G, cd.1)) cd.2 x := by
    have h1 : lin (GFrac.sem R.M) fs x = lin id (fs.map (GFrac.sem R.M)) x := by rw [lin_map]; rfl
    rw [h1, hsem, lin_map]
    rfl
  have hsplit : lin (GFrac.sem R.M) fs x = lin (fun v ↦ GFrac.sem R.M (v, kd.2)) us x +
      φ (lin (fun G ↦ GPoly.toPoly R.M (GPoly.expSplit P.O G cd.1).2.1) cd.2 x) /
        RatFunc.X ^ kd.1 := by
    rw [hcomb, hus, lin_map, ← hφ, ← lin_add]
    exact lin_congr (fun G _ ↦ expSplit_sem R.M G cd.1 hH) fun _ _ ↦ rfl
  have hΛe : Λ = lin (fun v ↦ GPoly.toPoly R.M (parCore P.O (expW P.O u) kd.2 v).2.1) us x *
      X ^ kd.1 + lin (fun G ↦ GPoly.toPoly R.M (GPoly.expSplit P.O G cd.1).2.1) cd.2 x := by
    rw [hΛ, hΛs, hus, lin_map, lin_map, map_lin (fun p : K[X] ↦ p * X ^ kd.1) (zero_mul _) _ _ x
      (fun j a b ↦ by rw [add_mul, smul_mul_assoc]), ← lin_add]
    exact lin_congr (fun G _ ↦ by simp [R.M.sem_one]) fun _ _ ↦ rfl
  have hfinal : lin (GFrac.sem R.M) fs x - algebraMap K (RatFunc K) g =
      (letI := ratFuncOfDeriv (GPoly.toPoly R.M (expW P.O u)); G′) +
        φ (Λ - C g * X ^ kd.1) / RatFunc.X ^ kd.1 +
        φ b / φ (GPoly.toPoly R.M (parS P.O (expW P.O u) kd.2)) := by
    rw [hsplit, hf, hΛe]
    simp only [map_add, map_sub, map_mul, map_pow, RatFunc.algebraMap_X, RatFunc.algebraMap_C,
      RatFunc.algebraMap_eq_C]
    field_simp
    ring
  rw [hfinal]
  clear hfinal hsplit hcomb hf hres hn
  revert hconst hbez
  generalize GPoly.toPoly R.M (parS P.O (expW P.O u) kd.2) = s at *
  generalize GPoly.toPoly R.M (expW P.O u) = W at *
  subst hw
  intro hconst hbez
  rw [exp_decides (R.M.sem u) hconst G (Λ - C g * X ^ kd.1) b s r kd.1 hsq hXs hdeg
    (by simpa [implicitDeriv] using hbez), and_assoc]
  refine and_congr_right fun _ ↦ and_congr (forall_congr' fun j ↦ imp_congr_right fun hj ↦ ?_) ?_
  · rw [coeff_sub, coeff_C_mul_X_pow, ite_eq_right hj, sub_zero]
  · rw [coeff_sub, coeff_C_mul_X_pow, ite_eq_left rfl]

/-- **`expProj` is correct.** -/
theorem expProj_spec (u : α)
    (hconst : letI := ratFuncOfDeriv (GPoly.toPoly R.M (expW P.O u))
      ∀ a : RatFunc K, a′ = 0 → a ∈ Set.range (algebraMap K (RatFunc K)))
    (fs : List (GFrac α)) :
    letI := ratFuncOfDeriv (GPoly.toPoly R.M (expW P.O u))
    ProjSpec R.M fs (expProj P u fs) := by
  let _ := ratFuncOfDeriv (GPoly.toPoly R.M (expW P.O u))
  have hiff := expData_iff R u hconst fs
  have hlen := length_expData R u fs
  simp only [expProj]
  set k := (expData P u fs).1
  set Λs := (expData P u fs).2.2
  set rows := (expData P u fs).2.1
  set N := (Λs.map List.length).foldr max 0 with hN
  set js := (List.range N).filter (· ≠ k)
  set Q : ℕ → (ℕ → K) → Prop := fun j x ↦ ∃ y : K, y′ + ((j : K) - k) * (R.M.sem u)′ * y =
    (lin (GPoly.toPoly R.M) Λs x).coeff j with hQ
  set Bs := parLoop P.O fs.length
    (fun j Bs ↦ prdeAdm P (expCoef P.O u j k) (Bs.map (coefAt P.O Λs j))) js
    (constNull P.O fs.length rows)
  have hcongr : ∀ x y : ℕ → K, (∀ i < fs.length, x i = y i) →
      lin (GPoly.toPoly R.M) Λs x = lin (GPoly.toPoly R.M) Λs y := fun x y h ↦
    lin_congr (fun _ _ ↦ rfl) (hlen ▸ h)
  have hloop : SpanSpec R.M fs.length
      (fun x ↦ (∀ ρ ∈ rows, rapp R.M fs.length ρ x = 0) ∧ ∀ j ∈ js, Q j x) Bs := by
    refine parLoop_spec (P := Q) (fun j x y h ↦ by simp only [hQ, hcongr x y h]) (fun j Bs ↦ ?_)
      js _ _ (spanSpec_null _ _)
    have := prdeAdm_spec R (expCoef P.O u j k) (Bs.map (coefAt P.O Λs j))
    rw [List.length_map] at this
    refine this.congr fun z _ ↦ ?_
    simp only [hQ, lsum_coefAt, sem_expCoef]
  -- beyond the lengths, the equations have the solution `0`
  have hall : ∀ x, (∀ j ∈ js, Q j x) ↔ ∀ j, j ≠ k → Q j x := fun x ↦ by
    refine ⟨fun h j hj ↦ ?_, fun h j hj ↦ h j (by simpa using (List.mem_filter.1 hj).2)⟩
    by_cases hjN : j < N
    · exact h j (List.mem_filter.2 ⟨List.mem_range.2 hjN, by simpa using hj⟩)
    · refine ⟨0, ?_⟩
      rw [map_zero, mul_zero, add_zero, coeff_lin]
      refine (lin_induction (p := fun v : K ↦ v = 0) rfl
        (fun c a b ha hb ↦ by rw [ha, hb]; simp) (fun Λ hΛ ↦ ?_) x).symm
      rw [List.getD_eq_default _ _ ((le_foldr_max' _ 0 _ (List.mem_map_of_mem hΛ)).trans
        (not_lt.1 hjN)), R.M.sem_zero]
  have hfst : (Bs.map fun β ↦ (β, coefAt P.O Λs k β)).map Prod.fst = Bs := by
    rw [List.map_map]; exact List.map_id _
  have hsnd : (Bs.map fun β ↦ (β, coefAt P.O Λs k β)).map Prod.snd = Bs.map (coefAt P.O Λs k) := by
    rw [List.map_map]; rfl
  have hzero : HasElementaryIntegral (0 : K) := by
    simpa using hasElementaryIntegral_of_deriv (0 : K)
  refine ⟨?_, fun z hz ↦ ?_⟩
  · rw [hfst]
    refine hloop.congr fun x hx ↦ ?_
    set x' := trunc fs.length x
    have hxx : ∀ i < fs.length, x i = x' i := fun i hi ↦ by
      simp only [x', trunc]; rw [ite_eq_left hi]
    have h1 : lin (GFrac.sem R.M) fs x = lin (GFrac.sem R.M) fs x' := lin_congr (fun _ _ ↦ rfl) hxx
    have h2 : ∀ j, Q j x ↔ Q j x' := fun j ↦ by simp only [hQ, hcongr x x' hxx]
    have h3 : (∀ ρ ∈ rows, rapp R.M fs.length ρ x = 0) ↔ ∀ ρ ∈ rows, rapp R.M fs.length ρ x' = 0 :=
      forall₂_congr fun ρ _ ↦ by rw [rapp_congr R.M _ ρ x x' hxx]
    rw [hall, h1, h3]
    simp only [h2]
    constructor
    · rintro ⟨g, hg⟩
      exact ((hiff x' (trunc_const hx) g).1 hg).1
    · intro h
      exact ⟨_, (hiff x' (trunc_const hx) _).2 ⟨h, by rw [sub_self]; exact hzero⟩⟩
  · rw [hfst, hsnd, lsum_coefAt]
    have hx := deriv_bval hloop.1 hz
    refine (hiff _ hx _).2 ⟨?_, by rw [sub_self]; exact hzero⟩
    have := (hloop.2 _ fun j _ ↦ hx j).2 ⟨z, hz, fun _ _ ↦ rfl⟩
    exact ⟨this.1, (hall _).1 this.2⟩

end Exp

end VerifiedRisch
