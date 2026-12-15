import VerifiedRisch.LdrResCode

/-!
# The log-derivative test over `K(t)`: the pre-step (DESIGN D7)

Over `K(t)`, the inputs of the log-derivative test have residues in the constants of `K`, which
need not be rational. A relation `n f = v′ / v + Σ cᵢ wᵢ` has rational residues, and the residue
step works exactly on combinations with rational residues. So before it, `ldrPre` cuts the
rational solutions `vs` of the pole conditions down to those whose combination has a rational
residue at every factor of `R`:

1. for each `v ∈ vs`, the residue polynomial `rᵥ` of `Σ vᵢ xᵢ = Bᵥ / R + c` and its Krylov
   polynomial `Pᵥ` (constant coefficients, `R ∣ Pᵥ(rᵥ)`, `krylovPoly`); every residue is a root
   of `Pᵥ`, found by the constant field's root finder `cr`;
2. the pieces of `R` on which every `rᵥ` is a constant (successive gcds, `refineAll`), each with
   its residues `u₁, …, u_k`;
3. the rational `(z, ρ)` with `Σₗ zₗ uₗ = ρⱼ` on every piece `j` (`preRows`, `ratNull`);
4. the vectors `Σₗ zₗ vₗ`.

With rational constants (`cr` the rational roots) nothing is cut.
-/

namespace VerifiedRisch

variable {α β : Type*}

/-- All of a list of options, or `none`. -/
def seqOpt : List (Option β) → Option (List β)
  | [] => some []
  | none :: _ => none
  | some b :: l => (seqOpt l).map (b :: ·)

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

variable (O : COps α)

/-- The Krylov polynomial of `r` modulo `R`: constant coefficients and `R ∣ P(r)`. -/
def krylovPoly (r R : GPoly α) : Option (GPoly α) :=
  ((constNull O R.length (krylovRows O r R R.length)).find?
    (fun v ↦ !GPoly.isZero O (v.take R.length))).map (·.take R.length)

/-- Split each piece by the roots `us` of one residue polynomial `r`. -/
def refineStep (r : GPoly α) (us : List α) (pcs : List (GPoly α × List α)) :
    List (GPoly α × List α) :=
  pcs.flatMap fun x ↦ us.filterMap fun u ↦
    if 2 ≤ (GPoly.trim O (GPoly.gcd O x.1 (GPoly.sub O r [u]))).length then
      some (GPoly.gcd O x.1 (GPoly.sub O r [u]), x.2 ++ [u])
    else none

/-- All the splits, starting from `R`. -/
def refineAll (R : GPoly α) (rus : List (GPoly α × List α)) : List (GPoly α × List α) :=
  rus.foldl (fun pcs x ↦ refineStep O x.1 x.2 pcs) [(R, [])]

/-- The rows `Σₗ uₗ zₗ - ρⱼ = 0`, one per piece `j`, in the unknowns `z ++ ρ`. -/
def preRows (pcs : List (GPoly α × List α)) : List (List α) :=
  (List.range pcs.length).map fun j ↦ (pcs.getD j ([], [])).2 ++
    (List.range pcs.length).map fun i ↦ if i = j then O.neg O.one else O.zero

/-- A rational vector, cut to length `N`. -/
def cutN (N : ℕ) (v : List ℚ) : List ℚ := (List.range N).map fun j ↦ v.getD j 0

/-- The residue polynomial of the combination `Σ vᵢ xᵢ = B / R + c`. -/
def preRes (P : RischOps α) (w : GPoly α) (N : ℕ) (Bs : List (GPoly α)) (Q R : GPoly α)
    (v : List ℚ) : GPoly α :=
  GPoly.residuePoly P.O w (GPoly.divMod P.O (gcombo P.O (cutN N v) Bs) Q).1 R

/-- The vector `Σₗ ζₗ vsₗ`, cut to length `N`. -/
def preOut (N : ℕ) (vs : List (List ℚ)) (ζ : List ℚ) : List ℚ :=
  (List.range N).map fun i ↦ ∑ l ∈ Finset.range vs.length, ζ.getD l 0 * (vs.getD l []).getD i 0

/-- **The pre-step.** -/
def ldrPre (P : RischOps α) (cr : List α → List α) (w : GPoly α) (N : ℕ) (Bs : List (GPoly α))
    (Q R : GPoly α) (vs : List (List ℚ)) : Option (List (List ℚ)) :=
  let rsv := vs.map (preRes P w N Bs Q R)
  match seqOpt (rsv.map fun r ↦ krylovPoly P.O r R) with
  | none => none
  | some ks =>
    let pcs := refineAll P.O R (rsv.zip (ks.map cr))
    some ((P.ratNull (vs.length + pcs.length) (preRows P.O pcs)).map (preOut N vs))

end VerifiedRisch
