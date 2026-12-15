import VerifiedRisch.LdrDecomp
import VerifiedRisch.LdrResCode

/-!
# The log-derivative test over `K(t)`: the code (DESIGN D7)

`ldrKt P exp η f ws` looks for `n f = v′ / v + Σ cᵢ wᵢ` over `K(t)` (`t′ = η t` or `η`):

1. write `xs = f :: ws` as `xᵢ = Bᵢ / D + Lᵢ / t^K` (`ldrDecomp`), `D = Q R` with
   `Q = gcd(D, D′)`;
2. the rational `y` with `Q ∣ Σ yᵢ Bᵢ` and `Σ yᵢ Lᵢ ∈ K t^K` (`ldrRows`, `ratNull`): a relation's
   `(1, -c/n)` is one of them. Pick a basis vector with `y₀ ≠ 0`, scaled to `y⁰₀ = 1`, and the
   directions `bₗ` (`bₗ₀ = 0`);
3. the residue step (`ldrResStep`) on `Σ y⁰ᵢ xᵢ` and on each `Σ bₗᵢ xᵢ`: `Xᵧ = mᵧ Σ yᵢ xᵢ - Vᵧ′ / Vᵧ`
   in `K`;
4. the test over `K` on `X⁰` with `[Xₗ] ++ [η]` (`η` at an exponential level, `= t′ / t`);
5. the answer, from `n′ X⁰ = v′′ / v′ + Σ c′ₗ Xₗ (+ c′_η η)` (`ldrAssemble`).
-/

open Polynomial Differential

namespace VerifiedRisch

variable {α β : Type*}

/-- All of a list of options, or `none`. -/
def seqOpt : List (Option β) → Option (List β)
  | [] => some []
  | none :: _ => none
  | some b :: l => (seqOpt l).map (b :: ·)

/-- Exponents scaled by `k`. -/
def zscale (k : ℤ) (l : List (GPoly α × ℤ)) : List (GPoly α × ℤ) := l.map fun x ↦ (x.1, k * x.2)

variable (O : COps α)

/-- The answer from the test over `K`. -/
def ldrAssemble (exp : Bool) (nws : ℕ) (y0 : List ℚ) (bls : List (List ℚ))
    (r0 : α × ℕ × List (GPoly α × ℤ)) (rs : List (α × ℕ × List (GPoly α × ℤ)))
    (n' : ℤ) (cs' : List ℚ) (v' : α) : ℤ × List ℚ × GFrac α :=
  let L := denLcm cs'
  let k := rs.length
  let dflt : α × ℕ × List (GPoly α × ℤ) := (O.zero, 1, [])
  let cs := (List.range nws).map fun i ↦ (L : ℚ) *
    (∑ l ∈ Finset.range k, cs'.getD l 0 * (rs.getD l dflt).2.1 * (bls.getD l []).getD (i + 1) 0 -
      n' * r0.2.1 * y0.getD (i + 1) 0)
  let big := zscale (L * n') r0.2.2 ++
    (List.range k).flatMap (fun l ↦ zscale (-((L : ℚ) * cs'.getD l 0).num) (rs.getD l dflt).2.2) ++
    [([v'], (L : ℤ))] ++
    (if exp then [([O.zero, O.one], ((L : ℚ) * cs'.getD k 0).num)] else [])
  ((L : ℤ) * n' * r0.2.1, cs, zcode O big)

/-- **The log-derivative test over `K(t)`.** -/
def ldrKt (P : RischOps α) (exp : Bool) (η : α) (f : GFrac α) (ws : List (GFrac α)) :
    Option (ℤ × List ℚ × GFrac α) :=
  let w := ktW P.O exp η
  let xs := f :: ws
  let N := xs.length
  let d := ldrDecomp P.O exp xs
  let Q := ldrQ P.O d.1
  let R := ldrR P.O d.1
  let vs := P.ratNull N (ldrRows P.O N Q d.2.1 d.2.2.1 d.2.2.2)
  match vs.find? (fun v ↦ decide (v.getD 0 0 ≠ 0)) with
  | none => none
  | some vstar =>
    let y0 := (List.range N).map fun j ↦ vstar.getD j 0 / vstar.getD 0 0
    let bls := vs.map fun v ↦ (List.range N).map fun j ↦
      v.getD j 0 - v.getD 0 0 / vstar.getD 0 0 * vstar.getD j 0
    let step := fun y : List ℚ ↦ ldrResStep P w (GPoly.divMod P.O (gcombo P.O y d.2.1) Q).1 R
      (fcombo (P.O.monomial w) y xs)
    match step y0, seqOpt (bls.map step) with
    | some r0, some rs =>
      match P.logDerivRel r0.1 (rs.map (·.1) ++ (if exp then [η] else [])) with
      | none => none
      | some (n', cs', v') => some (ldrAssemble P.O exp ws.length y0 bls r0 rs n' cs' v')
    | _, _ => none

/-! ### Lemmas about the pieces -/

lemma seqOpt_eq_some {l : List (Option β)} {bs : List β} (h : seqOpt l = some bs) :
    l = bs.map some := by
  induction l generalizing bs with
  | nil => simp [seqOpt] at h; simp [← h]
  | cons x l ih =>
    cases x with
    | none => simp [seqOpt] at h
    | some b =>
      simp only [seqOpt, Option.map_eq_some_iff] at h
      obtain ⟨bs', h1, rfl⟩ := h
      simp [ih h1]

lemma seqOpt_isSome {l : List (Option β)} (h : ∀ x ∈ l, ∃ b, x = some b) :
    ∃ bs, seqOpt l = some bs := by
  induction l with
  | nil => exact ⟨[], rfl⟩
  | cons x l ih =>
    obtain ⟨b, rfl⟩ := h x (List.mem_cons_self ..)
    obtain ⟨bs, hbs⟩ := ih fun y hy ↦ h y (List.mem_cons_of_mem _ hy)
    exact ⟨b :: bs, by simp [seqOpt, hbs]⟩

section Semantics

variable {O} {K : Type*} [Field K]

lemma sem_fcombo {O' : COps β} {L : Type*} [Field L] [Differential L] [CharZero L]
    (M' : CField β L O')
    (ys : List ℚ) (xs : List β) (hl : xs.length ≤ ys.length) :
    M'.sem (fcombo O' ys xs) =
      ∑ j ∈ Finset.range xs.length, (ys.getD j 0 : L) * M'.sem (xs.getD j O'.zero) := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp [fcombo, M'.sem_zero]
  | cons x xs ih =>
    match ys, hl with
    | y :: ys, hl =>
      simp only [List.length_cons, Nat.add_le_add_iff_right] at hl
      simp only [fcombo, M'.sem_add, M'.sem_mul, sem_ratCode, ih ys hl, List.length_cons,
        Finset.sum_range_succ', List.getD_cons_succ, List.getD_cons_zero]
      ring

local notation "φ" => algebraMap K[X] (RatFunc K)

lemma zprodPhi_append (l₁ l₂ : List (K[X] × ℤ)) :
    zprodPhi (l₁ ++ l₂) = zprodPhi l₁ * zprodPhi l₂ := by
  simp [zprodPhi]

/-- The terms of `logDeriv_zprodPhi`, as a function of the list. -/
noncomputable def ldSum [Differential (RatFunc K)] (l : List (K[X] × ℤ)) : RatFunc K :=
  (l.map fun x ↦ (x.2 : RatFunc K) * logDeriv (φ x.1)).sum

lemma ldSum_append [Differential (RatFunc K)] (l₁ l₂ : List (K[X] × ℤ)) :
    ldSum (l₁ ++ l₂) = ldSum l₁ + ldSum l₂ := by
  simp [ldSum]

lemma ldSum_scale [Differential (RatFunc K)] (k : ℤ) (l : List (K[X] × ℤ)) :
    ldSum (l.map fun x ↦ (x.1, k * x.2)) = (k : RatFunc K) * ldSum l := by
  induction l with
  | nil => simp [ldSum]
  | cons x l ih =>
    simp only [ldSum, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]; push_cast; ring

lemma ldSum_flatMap [Differential (RatFunc K)] (k : ℕ) (g : ℕ → List (K[X] × ℤ)) :
    ldSum ((List.range k).flatMap g) = ∑ l ∈ Finset.range k, ldSum (g l) := by
  induction k with
  | zero => simp [ldSum]
  | succ k ih => rw [List.range_succ, List.flatMap_append, ldSum_append, ih,
      Finset.sum_range_succ]; simp

end Semantics

/-! ### The assembly identity, in any differential field -/

section Algebra

variable {F : Type*} [Field F] [CharZero F]

/-- The relation over `K(t)` from the residue steps and the relation over `K`. -/
lemma assemble_eq (nws k : ℕ) (f : F) (w : ℕ → F) (y0 : ℕ → ℚ) (b : ℕ → ℕ → ℚ) (m0 : ℕ)
    (m : ℕ → ℕ) (lam0 ldV0 ldv' η : F) (lam ldV : ℕ → F) (c' : ℕ → ℚ) (e : ℚ) (n' : ℤ) (L : ℕ)
    (h0 : lam0 = m0 * (f + ∑ i ∈ Finset.range nws, (y0 (i + 1) : F) * w i) - ldV0)
    (hl : ∀ l < k, lam l = m l * ∑ i ∈ Finset.range nws, (b l (i + 1) : F) * w i - ldV l)
    (hrel : (n' : F) * lam0 = ldv' + ∑ l ∈ Finset.range k, (c' l : F) * lam l + e * η) :
    ((L * n' * m0 : ℤ) : F) * f = (L * n' : ℤ) * ldV0 +
      ∑ l ∈ Finset.range k, (-((L : ℚ) * c' l) : F) * ldV l + (L : F) * ldv' + ((L * e : ℚ) : F) * η +
      ∑ i ∈ Finset.range nws, ((((L : ℚ) * (∑ l ∈ Finset.range k, c' l * m l * b l (i + 1) -
        n' * m0 * y0 (i + 1))) : ℚ) : F) * w i := by
  have hs : ∑ l ∈ Finset.range k, (c' l : F) * lam l =
      ∑ i ∈ Finset.range nws, (∑ l ∈ Finset.range k, (c' l * m l * b l (i + 1) : ℚ) : F) * w i -
        ∑ l ∈ Finset.range k, (c' l : F) * ldV l := by
    rw [Finset.sum_congr rfl fun l hl' ↦ by rw [hl l (Finset.mem_range.mp hl')]]
    simp only [Finset.sum_mul, Finset.mul_sum, mul_sub, Finset.sum_sub_distrib]
    rw [Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
    push_cast; ring
  rw [hs, h0] at hrel
  have e2 : ∑ i ∈ Finset.range nws, ((((L : ℚ) * (∑ l ∈ Finset.range k, c' l * m l * b l (i + 1) -
        n' * m0 * y0 (i + 1))) : ℚ) : F) * w i =
      (L : F) * ∑ i ∈ Finset.range nws, (∑ l ∈ Finset.range k, (c' l * m l * b l (i + 1) : ℚ) : F)
        * w i - (L * n' * m0 : F) * ∑ i ∈ Finset.range nws, (y0 (i + 1) : F) * w i := by
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    push_cast; ring
  have e3 : ∑ l ∈ Finset.range k, (-((L : ℚ) * c' l) : F) * ldV l =
      -(L : F) * ∑ l ∈ Finset.range k, (c' l : F) * ldV l := by
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    push_cast; ring
  rw [e2, e3]
  push_cast at hrel ⊢
  linear_combination (L : F) * hrel

end Algebra

end VerifiedRisch
