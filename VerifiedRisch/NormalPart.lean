import VerifiedRisch.MapCode
import VerifiedRisch.NormMono
import VerifiedRisch.LogPart
import RischTragerBronstein.Computable.CFrac
import RischTragerBronstein.Computable.GHermite
import RischTragerBronstein.Computable.GResidueTest

/-!
# Hermite reduction and the residue-form log part, as one computable step (step 1.5)

At a tower level `K(t)`, `t′ = W` with `W = η + e t`, the integrand `A / D` (codes over a
computable model of `K`) is processed by

1. Hermite reduction (RTB's `GPoly.hermite`, with its certificate `hermiteCheck`):
   `A / D = g′ + b / s` with `s` squarefree;
2. division `b = q s + b₀`, so `b / s = q + b₀ / s` with `q ∈ K[t]`;
3. the residue polynomial `r` (`r · Ds ≡ b₀ mod s`, checked by a division);
4. the residue test (RTB's `residueCheck`).

`normalPart` returns `none` when one of its own checks fails, `some none` when the residue test
fails, and otherwise `some (some (g, logs, q))`. `normalPart_sound`: in the last case
`A / D − q = g′ + (log part)′` in the sense of `Holds`, with the log part in residue form
(`VerifiedRisch.LogPart`). The polynomial `q` is left for the polynomial-part steps.

The "not elementary" reading of `some none`, and the fact that the checks always pass, are not
proved here: they need the tower's constants to stay those of `K`, under any extension of the
constants (the constants bridge, docs/MILESTONES.md step 1.5).
-/

universe u

open Polynomial Differential

namespace VerifiedRisch

variable {α : Type*} (O : COps α)

/-- A code of `K` as a code of `K(t)`. -/
def liftC (a : α) : GFrac α := ([a], [O.one])

/-- The code of `t`. -/
def tC : GFrac α := ([O.zero, O.one], [O.one])

/-- The residue-form log terms `(s, r, t − z)` and `(s, −r, θ)`, as codes over `K(t)`. -/
def residueLogCodes (s r : GPoly α) (θ : GFrac α) : List (LogTerm (GFrac α)) :=
  [⟨s.map (liftC O), r.map (liftC O), [tC O, liftC O (O.neg O.one)]⟩,
   ⟨s.map (liftC O), (GPoly.neg O r).map (liftC O), [θ]⟩]

/-- Hermite reduction, division and the residue polynomial, with their checks: returns
`(g, q, b₀, s, r)` with `A / D = g′ + q + b₀ / s`, `s` squarefree, `r · Ds ≡ b₀ mod s`. -/
def normalCore (w A D : GPoly α) : Option (GFrac α × GPoly α × GPoly α × GPoly α × GPoly α) :=
  let h := GPoly.hermite O w A D
  if !GPoly.hermiteCheck O w A D h then none else
  let qb := GPoly.divMod O h.b h.s
  let r := GPoly.residuePoly O w qb.2 h.s
  if !GPoly.isZero O (GPoly.divMod O
      (GPoly.sub O (GPoly.mul O r (GPoly.derivT O w h.s)) qb.2) h.s).2 then none else
  some ((h.gn, h.gd), qb.1, qb.2, h.s, r)

/-- One step of the integrator at a tower level: Hermite reduction and the residue-form log
part. -/
def normalPart (w A D : GPoly α) (θ : GFrac α) :
    Option (Option (GFrac α × List (LogTerm (GFrac α)) × GPoly α)) :=
  match normalCore O w A D with
  | none => none
  | some (g, q, b₀, s, r) =>
    if GPoly.residueCheck O w b₀ s then some (some (g, residueLogCodes O s r θ, q)) else some none

section Semantics

variable {O} {K : Type u} [Field K] [Differential K] (M : CField α K O)

lemma sem_liftC (a : α) : GFrac.sem M (liftC O a) = algebraMap K (RatFunc K) (M.sem a) := by
  simp [GFrac.sem, liftC, M.sem_one, RatFunc.algebraMap_C, RatFunc.algebraMap_eq_C]

lemma sem_tC : GFrac.sem M (tC O) = RatFunc.X := by
  simp [GFrac.sem, tC, M.sem_one, M.sem_zero, RatFunc.algebraMap_X]

lemma toPoly_map_liftC {Dk : Differential (RatFunc K)} {O₁ : COps (GFrac α)}
    (M₁ : CField (GFrac α) (RatFunc K) O₁)
    (hM₁ : ∀ q, M₁.sem q = GFrac.sem M q) (p : GPoly α) :
    GPoly.toPoly M₁ (p.map (liftC O)) = (GPoly.toPoly M p).map (algebraMap K (RatFunc K)) :=
  toPoly_map_hom M M₁ _ (fun a ↦ by rw [hM₁, sem_liftC]) p

/-- Adding a derivative to the integrand adds it to the rational part. -/
lemma holds_add_deriv {F : Type u} [Field F] [Differential F] {f : F} {logs : List (LogPoly F)}
    (h : Holds f 0 logs) (g : F) : Holds (f + g′) g logs := by
  intro E _ _ _ _ hs
  obtain ⟨hc, he⟩ := h E hs
  refine ⟨hc, ?_⟩
  rw [map_add, he]
  simp only [deriv_algebraMap, map_zero, zero_add]
  ring

/-- **What `normalCore` guarantees.** -/
theorem normalCore_spec (w A D : GPoly α) {g : GFrac α} {q b₀ s r : GPoly α}
    (h : normalCore O w A D = some (g, q, b₀, s, r)) :
    letI := ratFuncOfDeriv (GPoly.toPoly M w)
    Squarefree (GPoly.toPoly M s) ∧ (GPoly.toPoly M b₀).degree < (GPoly.toPoly M s).degree ∧
      GPoly.toPoly M s ∣ GPoly.toPoly M r * implicitDeriv (GPoly.toPoly M w) (GPoly.toPoly M s) -
        GPoly.toPoly M b₀ ∧
      r = GPoly.residuePoly O w b₀ s ∧
      GFrac.sem M (A, D) = (GFrac.sem M g)′ + algebraMap K[X] (RatFunc K) (GPoly.toPoly M q) +
        algebraMap K[X] (RatFunc K) (GPoly.toPoly M b₀) /
          algebraMap K[X] (RatFunc K) (GPoly.toPoly M s) := by
  let _ := ratFuncOfDeriv (GPoly.toPoly M w)
  set H := GPoly.hermite O w A D with hH
  set qb := GPoly.divMod O H.b H.s with hqb
  simp only [normalCore, ← hH, ← hqb] at h
  by_cases hc : GPoly.hermiteCheck O w A D H = true
  swap; · simp [hc] at h
  by_cases hb : GPoly.isZero O (GPoly.divMod O (GPoly.sub O (GPoly.mul O
      (GPoly.residuePoly O w qb.2 H.s) (GPoly.derivT O w H.s)) qb.2) H.s).2 = true
  swap; · simp [hc, hb] at h
  simp only [hc, hb, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Option.some.injEq,
    Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h
  obtain ⟨hherm, hsq⟩ := GPoly.hermiteCheck_sound M w A D H hc
  have hs0 : GPoly.toPoly M H.s ≠ 0 := hsq.ne_zero
  have hdiv := GPoly.divMod_spec M H.b H.s
  refine ⟨hsq, GPoly.divMod_degree_lt M H.b H.s hs0, ?_, rfl, ?_⟩
  · have h0 := (GPoly.isZero_iff M _).1 hb
    have hd := GPoly.divMod_spec M (GPoly.sub O (GPoly.mul O (GPoly.residuePoly O w qb.2 H.s)
      (GPoly.derivT O w H.s)) qb.2) H.s
    rw [h0, add_zero, GPoly.toPoly_sub, GPoly.toPoly_mul, GPoly.toPoly_derivT] at hd
    exact ⟨_, hd.trans (mul_comm _ _)⟩
  · have hs' : algebraMap K[X] (RatFunc K) (GPoly.toPoly M H.s) ≠ 0 :=
      RatFunc.algebraMap_ne_zero hs0
    simp only [GFrac.sem] at hherm ⊢
    rw [hherm, hdiv, map_add, map_mul, add_div, mul_div_cancel_right₀ _ hs']
    ring

/-- **Soundness of `normalPart`.** -/
theorem normalPart_sound [CharZero K] (w A D : GPoly α) (θ : GFrac α) (η e : K)
    (hw : GPoly.toPoly M w = C η + C e * X)
    (hθ : letI := ratFuncOfDeriv (GPoly.toPoly M w)
      logDeriv (GFrac.sem M θ) = algebraMap K (RatFunc K) e)
    {g : GFrac α} {logs : List (LogTerm (GFrac α))} {q : GPoly α}
    (h : normalPart O w A D θ = some (some (g, logs, q))) :
    letI := ratFuncOfDeriv (GPoly.toPoly M w)
    Holds (GFrac.sem M (A, D) - algebraMap K[X] (RatFunc K) (GPoly.toPoly M q)) (GFrac.sem M g)
      (logs.map fun l ↦ ⟨GPoly.toPoly (CField.nmonomial M w) l.R,
        GPoly.toPoly (CField.nmonomial M w) l.C, GPoly.toPoly (CField.nmonomial M w) l.S⟩) := by
  let _ := ratFuncOfDeriv (GPoly.toPoly M w)
  simp only [normalPart] at h
  split at h
  · simp at h
  rename_i g' q' b₀ s r hcore
  by_cases ht : GPoly.residueCheck O w b₀ s = true
  swap; · simp [ht] at h
  simp only [ht, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl⟩ := h
  obtain ⟨hsq, hdeg, hbez, hr, hf⟩ := normalCore_spec M w A D hcore
  have hs0 : GPoly.toPoly M s ≠ 0 := hsq.ne_zero
  have hT := (GPoly.residueCheck_iff M w b₀ s hs0).1 ht
  rw [← hr] at hT
  have hsep : (GPoly.toPoly M s).Separable := PerfectField.separable_iff_squarefree.2 hsq
  have hlogs : (residueLogCodes O s r θ).map (fun l ↦ (⟨GPoly.toPoly (CField.nmonomial M w) l.R,
      GPoly.toPoly (CField.nmonomial M w) l.C, GPoly.toPoly (CField.nmonomial M w) l.S⟩ :
        LogPoly (RatFunc K))) =
      residueLogs (GPoly.toPoly M s) (GPoly.toPoly M r) (GFrac.sem M θ) := by
    have hm := toPoly_map_liftC M (CField.nmonomial M w) (fun _ ↦ rfl)
    simp only [residueLogCodes, residueLogs, List.map_cons, List.map_nil, hm, GPoly.toPoly_neg,
      Polynomial.map_neg, List.cons.injEq, LogPoly.mk.injEq, and_true, true_and]
    refine ⟨?_, ?_⟩
    · change C (GFrac.sem M (tC O)) + X * (C (GFrac.sem M (liftC O (O.neg O.one))) + X * 0) = _
      rw [sem_tC, sem_liftC, M.sem_neg, M.sem_one]
      simp [sub_eq_add_neg]
    · change C (GFrac.sem M θ) + X * 0 = _
      simp
  rw [hlogs]
  have hf' : GFrac.sem M (A, D) - algebraMap K[X] (RatFunc K) (GPoly.toPoly M q') =
      algebraMap K[X] (RatFunc K) (GPoly.toPoly M b₀) /
        algebraMap K[X] (RatFunc K) (GPoly.toPoly M s) + (GFrac.sem M g')′ := by
    rw [hf]; ring
  rw [hf']
  refine holds_add_deriv ?_ _
  clear hf hf' hlogs ht
  revert hθ hbez
  generalize GPoly.toPoly M w = W at *
  subst hw
  intro hθ hbez
  have hbez' : GPoly.toPoly M s ∣ GPoly.toPoly M r * (mapCoeffs (GPoly.toPoly M s) +
      (C η + C e * X) * derivative (GPoly.toPoly M s)) - GPoly.toPoly M b₀ := by
    simpa [implicitDeriv] using hbez
  exact holds_residueLogs η e _ hθ _ _ _ hsep hdeg hbez' hT

end Semantics

end VerifiedRisch
