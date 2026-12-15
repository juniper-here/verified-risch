import VerifiedRisch.NormMono
import VerifiedRisch.LdrRows
import VerifiedRisch.LdrInK
import VerifiedRisch.ConstNull
import VerifiedRisch.KtFacts
import RischTragerBronstein.Computable.GResidueTest

/-!
# The residue step of the log-derivative test: the code (DESIGN D7)

`ldrResStep P w B R fy`, for `fy = B / R + c` with `R` squarefree:

1. the residue polynomial `r` (`R ∣ r R′ - B`);
2. a polynomial `P₀` with constant coefficients and `R ∣ P₀(r)`: a constant solution of the
   linear system `Σᵢ πᵢ (rⁱ mod R) = 0` in `deg R + 1` unknowns (`constNull`);
3. the rational roots `q` of `P₀` (`ratRoots`), their common denominator `m`, and
   `V = Π gcd(r - q, R) ^ (m q)`;
4. `X = m fy - V′ / V`, returned when it lies in `K`.

`ldrResStep_sound`: a returned `X` satisfies `X = m fy - V′ / V`.
-/

open Polynomial Differential

namespace VerifiedRisch

variable {α β : Type*} (O : COps α)

/-- `Π gᵢ ^ eᵢ` as a fraction code. -/
def zcode : List (GPoly α × ℤ) → GFrac α
  | [] => ([O.one], [O.one])
  | x :: l => (GPoly.mul O (gpow O x.1 x.2.toNat) (zcode l).1,
      GPoly.mul O (gpow O x.1 (-x.2).toNat) (zcode l).2)

/-- `Σⱼ yⱼ xⱼ` for rational `yⱼ`, in a field of codes. -/
def fcombo (O' : COps β) : List ℚ → List β → β
  | y :: ys, x :: xs => O'.add (O'.mul (ratCode O' y) x) (fcombo O' ys xs)
  | _, _ => O'.zero

/-- The Krylov rows: `Σᵢ πᵢ (rⁱ mod R) = 0`, `i < N`. -/
def krylovRows (r R : GPoly α) (N : ℕ) : List (List α) :=
  expandRows O N ((List.range N).map fun i ↦ (GPoly.divMod O (gpow O r i) R).2)

/-- The common denominator of a list of rationals. -/
def denLcm (l : List ℚ) : ℕ := (l.map Rat.den).foldr Nat.lcm 1

/-- **The residue step.** -/
def ldrResStep (P : RischOps α) (w B R : GPoly α) (fy : GFrac α) :
    Option (α × ℕ × List (GPoly α × ℤ)) :=
  let r := GPoly.residuePoly P.O w B R
  let N := R.length
  match (constNull P.O N (krylovRows P.O r R N)).find? (fun v ↦ !GPoly.isZero P.O (v.take N)) with
  | none => none
  | some v =>
    let roots := (P.ratRoots (v.take N)).dedup
    let m := denLcm roots
    let ge := roots.map fun q ↦
      (GPoly.gcd P.O (GPoly.sub P.O r [ratCode P.O q]) R, ((m : ℚ) * q).num)
    let V := zcode P.O ge
    let O' := P.O.nmonomial w
    let nf := normFrac P.O (O'.add (O'.mul (O'.natCast m) fy)
      (O'.neg (O'.mul (O'.deriv V) (O'.inv V))))
    if (GPoly.trim P.O nf.1).length ≤ 1 ∧ (GPoly.trim P.O nf.2).length ≤ 1 then
      some (P.O.mul ((GPoly.trim P.O nf.1).getD 0 P.O.zero)
        (P.O.inv ((GPoly.trim P.O nf.2).getD 0 P.O.zero)), m, ge)
    else none

section Semantics

variable {O} {K : Type*} [Field K] [Differential K] (M : CField α K O)

local notation "tp" => GPoly.toPoly M
local notation "φ" => algebraMap K[X] (RatFunc K)
local notation "ι" => algebraMap K (RatFunc K)

lemma sem_zcode (l : List (GPoly α × ℤ)) :
    GFrac.sem M (zcode O l) = zprodPhi (l.map fun x ↦ (tp x.1, x.2)) := by
  induction l with
  | nil => simp [zcode, zprodPhi, GFrac.sem, M.sem_one]
  | cons x l ih =>
    simp only [zcode, GFrac.sem, GPoly.toPoly_mul, toPoly_gpow, map_mul, map_pow] at ih ⊢
    rw [mul_div_mul_comm, ih]
    simp only [zprodPhi, List.map_cons, List.prod_cons]
    congr 1
    rcases le_or_gt 0 x.2 with h | h
    · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le h
      rw [hn]; simp
    · obtain ⟨n, hn⟩ := Int.exists_eq_neg_ofNat h.le
      rw [hn]; simp [zpow_neg]

lemma toPoly_of_length_le_one (l : GPoly α) (h : l.length ≤ 1) :
    tp l = C (M.sem (l.getD 0 O.zero)) := by
  match l, h with
  | [], _ => simp [M.sem_zero]
  | [a], _ => simp

lemma denLcm_ne_zero (l : List ℚ) : denLcm l ≠ 0 := by
  unfold denLcm
  induction l with
  | nil => simp
  | cons q l ih =>
    simp only [List.map_cons, List.foldr_cons]
    exact Nat.lcm_ne_zero q.den_nz ih

lemma den_dvd_denLcm {l : List ℚ} {q : ℚ} (hq : q ∈ l) : q.den ∣ denLcm l := by
  unfold denLcm
  induction l with
  | nil => simp at hq
  | cons a l ih =>
    simp only [List.map_cons, List.foldr_cons]
    rcases List.mem_cons.mp hq with rfl | h
    · exact Nat.dvd_lcm_left _ _
    · exact (ih h).trans (Nat.dvd_lcm_right _ _)

omit [Differential K] in
/-- `m q` is an integer when `q.den ∣ m`. -/
lemma num_mul_eq [CharZero K] {m : ℕ} {q : ℚ} (h : q.den ∣ m) :
    ((((m : ℚ) * q).num : ℤ) : K) = (m : K) * q := by
  have hden : ((m : ℚ) * q).den = 1 := by
    obtain ⟨k, rfl⟩ := h
    rw [show ((q.den * k : ℕ) : ℚ) * q = ((k * q.num : ℤ) : ℚ) by
      push_cast; rw [mul_comm (q.den : ℚ), mul_assoc, Rat.den_mul_eq_num]]
    exact Rat.den_intCast _
  have := Rat.num_div_den ((m : ℚ) * q)
  rw [hden, Nat.cast_one, div_one] at this
  rw [show (((m : ℚ) * q).num : K) = ((((m : ℚ) * q).num : ℚ) : K) by push_cast; rfl, this]
  push_cast; rfl

variable [CharZero K] {P : RischOps α} (MP : CField α K P.O)

omit [CharZero K] in
/-- **The residue step is sound.** -/
theorem ldrResStep_sound (w B R : GPoly α) (fy : GFrac α) {X : α} {m : ℕ}
    {ge : List (GPoly α × ℤ)} (h : ldrResStep P w B R fy = some (X, m, ge)) :
    letI := ratFuncOfDeriv (GPoly.toPoly MP w)
    m ≠ 0 ∧ (GPoly.toPoly MP R ≠ 0 → ∀ x ∈ ge, GPoly.toPoly MP x.1 ≠ 0) ∧
      algebraMap K (RatFunc K) (MP.sem X) = (m : RatFunc K) * GFrac.sem MP fy -
        logDeriv (zprodPhi (ge.map fun x ↦ (GPoly.toPoly MP x.1, x.2))) := by
  let _ := ratFuncOfDeriv (GPoly.toPoly MP w)
  unfold ldrResStep at h
  dsimp only at h
  split at h
  · exact absurd h (by simp)
  rename_i v _
  split_ifs at h with hlen
  simp only [Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl⟩ := h
  refine ⟨denLcm_ne_zero _, fun hR x hx ↦ ?_, ?_⟩
  · obtain ⟨q, -, rfl⟩ := List.mem_map.mp hx
    intro h0
    have := (GPoly.egcd_dvd MP (GPoly.sub P.O (GPoly.residuePoly P.O w B R) [ratCode P.O q]) R).2
    rw [← GPoly.toPoly_gcd, h0, zero_dvd_iff] at this
    exact hR this
  · set M' := CField.nmonomial MP w
    set V := zcode P.O _
    set Xc := (P.O.nmonomial w).add ((P.O.nmonomial w).mul ((P.O.nmonomial w).natCast _) fy)
      ((P.O.nmonomial w).neg ((P.O.nmonomial w).mul ((P.O.nmonomial w).deriv V)
        ((P.O.nmonomial w).inv V)))
    have hX : M'.sem Xc = ((denLcm (P.ratRoots (v.take R.length)).dedup : ℕ) : RatFunc K) * GFrac.sem MP fy -
        logDeriv (GFrac.sem MP V) := by
      simp only [Xc, M'.sem_add, M'.sem_mul, M'.sem_natCast, M'.sem_neg, M'.sem_deriv,
        M'.sem_inv, logDeriv, div_eq_mul_inv, ← sub_eq_add_neg]
      rfl
    rw [← sem_zcode, ← hX]
    obtain ⟨hnf, -, -⟩ := normFrac_spec MP Xc
    have e1 := toPoly_of_length_le_one MP _ hlen.1
    have e2 := toPoly_of_length_le_one MP _ hlen.2
    rw [GPoly.toPoly_trim] at e1 e2
    show _ = GFrac.sem MP Xc
    rw [GFrac.sem, ← hnf, e1, e2, MP.sem_mul, MP.sem_inv, map_mul, map_inv₀, φ_C, φ_C,
      div_eq_mul_inv]

end Semantics

end VerifiedRisch
