import VerifiedRisch.PuiseuxAt
import VerifiedRisch.CurveMob
import RischTragerBronstein.Torsion.ValidExist

/-!
# All branch certificates of a curve problem, built

`certsOf rm P hS hrm`: for a problem with valid shape over a field `F` of characteristic zero, the
points are the roots of `D · disc` found by `rm`, and each point and infinity gets the certificate
of `certAt`, at a precision above the orders of `R0` and `D` there. It reports a polynomial when a
root lies outside `F` (the caller then extends the field).

* `certsOf_valid`: when it succeeds, the problem with these certificates passes RTB's `valid`.
-/

open Polynomial

namespace Puis

open CPoly Sup NFC Curves

set_option linter.unusedSectionVars false

variable {F : Type*} [Field F] [DecidableEq F]

/-- Pair each point with its certificate. -/
def ptsOf {E B : Type*} (f : F → Except E B) : List F → Except E (List (F × B))
  | [] => .ok []
  | a :: as =>
    match f a, ptsOf f as with
    | .ok b, .ok bs => .ok ((a, b) :: bs)
    | .error e, _ => .error e
    | _, .error e => .error e

lemma ptsOf_ok {E B : Type*} (f : F → Except E B) : ∀ (as : List F) (l : List (F × B)),
    ptsOf f as = .ok l → l.map Prod.fst = as ∧ ∀ p ∈ l, f p.1 = .ok p.2
  | [], l, h => by cases h; simp
  | a :: as, l, h => by
    simp only [ptsOf] at h
    rcases ha : f a with e | b <;> rcases hs : ptsOf f as with e' | bs <;> simp [ha, hs] at h
    subst h
    obtain ⟨h1, h2⟩ := ptsOf_ok f as bs hs
    refine ⟨by simp [h1], fun p hp ↦ ?_⟩
    rcases List.mem_cons.mp hp with rfl | hp
    · exact ha
    · exact h2 p hp

/-- The precision needed at a finite point. -/
def pminFin (P : CurveProb F) (a : F) (N : ℕ) : ℕ := P.muFin a N + P.mufFin a N

/-- The precision needed above infinity. -/
def pminInf (P : CurveProb F) (N : ℕ) : ℕ := N * (P.DWb + P.DA + 1)

section Build

variable [CharZero F] {rm : RootsM F}

lemma hexFin (P : CurveProb F) (hS : P.shapeOK = true) (hrm : RMSpec rm) (a : F) :
    ∃ k, stopAt rm P.Fc P.n a (pminFin P a) k = true := by
  obtain ⟨-, ⟨hmon, hn, -⟩, -, -, -⟩ := CurveNF.shapeFacts P hS
  obtain ⟨R, A, B, hR, hAB⟩ := CurveNF.sep_of_shape P hS
  exact stopAt_exists hrm P.Fc P.n a _ hmon hn R hR A B hAB

lemma hexInf (P : CurveProb F) (hS : P.shapeOK = true) (hrm : RMSpec rm) :
    ∃ k, stopAt rm (invB P.Fc P.k (P.k * P.n)) P.n 0 (pminInf P) k = true := by
  obtain ⟨-, -, ⟨hmon, hn⟩, -, -⟩ := CurveNF.shapeFacts P hS
  obtain ⟨R, A, B, hR, hAB⟩ := CurveNF.sepInf_of_shape P hS
  exact stopAt_exists hrm _ P.n 0 _ hmon hn R hR A B hAB

/-- The branch data of a problem: certificates at the roots of `D · disc` and above infinity. -/
def certsOf (rm : RootsM F) (P : CurveProb F) (hS : P.shapeOK = true) (hrm : RMSpec rm) :
    Except (CPoly F) (List (F × BranchCert F) × BranchCert F) :=
  match rm (mul P.D (discRC P.Fc P.n P.k)) with
  | none => .error (mul P.D (discRC P.Fc P.n P.k))
  | some L =>
    match ptsOf (fun a ↦ certAt rm P.Fc P.n a (pminFin P a) (hexFin P hS hrm a)) (L.map Prod.fst),
      certAt rm (invB P.Fc P.k (P.k * P.n)) P.n 0 (pminInf P) (hexInf P hS hrm) with
    | .ok pts, .ok inf => .ok (pts, inf)
    | .error e, _ => .error e
    | _, .error e => .error e

/-- The roots of a split polynomial, in an algebraic closure, are the listed ones. -/
lemma root_of_split {K : Type*} [Field K] (ψ : F →+* K) (Q : CPoly F) (hQ : toPoly Q ≠ 0)
    (L : List (F × ℕ)) (lc : F)
    (hL : toPoly Q = Polynomial.C lc * (L.map fun p ↦ (X - Polynomial.C p.1) ^ p.2).prod)
    (z : K) (hz : ((toPoly Q).map ψ).eval z = 0) : ∃ a ∈ L.map Prod.fst, z = ψ a := by
  have hlc : lc ≠ 0 := by
    rintro rfl; apply hQ; rw [hL]; simp
  rw [hL, Polynomial.map_mul, Polynomial.map_list_prod, eval_mul, eval_list_prod] at hz
  simp only [Polynomial.map_C, eval_C, List.map_map, mul_eq_zero, map_eq_zero, hlc, false_or,
    List.prod_eq_zero_iff, List.mem_map, Function.comp_apply, Polynomial.map_pow,
    Polynomial.map_sub, Polynomial.map_X, eval_pow, eval_sub, eval_X] at hz
  obtain ⟨p, hp, hz⟩ := hz
  exact ⟨p.1, List.mem_map.mpr ⟨p, hp, rfl⟩, (sub_eq_zero.mp (pow_eq_zero_iff'.mp hz).1)⟩

/-- **The built branch data are valid.** -/
theorem certsOf_valid {P : CurveProb F} {hS : P.shapeOK = true} (hrm : RMSpec rm)
    {pts : List (F × BranchCert F)} {inf : BranchCert F}
    (h : certsOf rm P hS hrm = .ok (pts, inf)) :
    ({ P with pts := pts, inf := inf } : CurveProb F).valid = true := by
  unfold certsOf at h
  rcases hL : rm (mul P.D (discRC P.Fc P.n P.k)) with _ | L <;> simp only [hL] at h
  · cases h
  rcases hp : ptsOf (fun a ↦ certAt rm P.Fc P.n a (pminFin P a) (hexFin P hS hrm a))
      (L.map Prod.fst) with e | pts' <;>
    rcases hi : certAt rm (invB P.Fc P.k (P.k * P.n)) P.n 0 (pminInf P) (hexInf P hS hrm) with
      e' | inf' <;> simp only [hp, hi] at h <;> try cases h
  obtain ⟨hpf, hpok⟩ := ptsOf_ok _ _ _ hp
  obtain ⟨hic, hip, hiN, -⟩ := certAt_ok hi
  obtain ⟨-, -, -, hR0, hQ0⟩ := CurveNF.shapeFacts P hS
  have hD0 : toPoly P.D ≠ 0 := by
    rw [CPoly.toPoly_mul] at hQ0; exact left_ne_zero_of_mul hQ0
  refine valid_of_shapeOK _ hS hiN (fun ac hac ↦ (certAt_ok (hpok ac hac)).1) hic ?_ ?_ ?_
  · -- the cover
    obtain ⟨-, lc, hlc⟩ := hrm _ L hL
    refine coverCheck_complete _ _ hQ0 (algebraMap F (AlgebraicClosure F)) fun z hz ↦ ?_
    show ∃ a ∈ pts.map Prod.fst, _
    rw [hpf]
    exact root_of_split _ _ hQ0 L lc hlc z hz
  · -- the orders at the points
    intro ac hac
    have hpr := (certAt_ok (hpok ac hac)).2.1
    have hN := (certAt_ok (hpok ac hac)).2.2.1
    simp only [pminFin] at hpr
    refine ⟨by show P.muFin _ _ < _; omega, by show P.mufFin _ _ < _; omega, ?_, ?_⟩
    · exact ordC_lt_length _ (by
        show toPoly (compC P.R0 (shiftC ac.1 ac.2.N)) ≠ 0
        rw [toPoly_compC_shiftC]; exact comp_shift_ne_zero _ hR0 _ hN)
    · exact ordC_lt_length _ (by
        show toPoly (compC P.D (shiftC ac.1 ac.2.N)) ≠ 0
        rw [toPoly_compC_shiftC]; exact comp_shift_ne_zero _ hD0 _ hN)
  · -- the precision at infinity
    simp only [pminInf] at hip
    have e1 : inf.N * P.DWb ≤ inf.N * (P.DWb + P.DA + 1) := Nat.mul_le_mul_left _ (by omega)
    have e2 : inf.N + inf.N * P.DA ≤ inf.N * (P.DWb + P.DA + 1) := by nlinarith
    show -(-((inf.N * P.DWb : ℕ) : ℤ) + ((inf.N * degT P.R0 : ℕ) : ℤ)) ≤ (inf.prec : ℤ) ∧
      (inf.N : ℤ) - (-((inf.N * P.DA : ℕ) : ℤ) + ((inf.N * degT P.D : ℕ) : ℤ)) < inf.prec
    constructor <;> omega

/-- **Every ramification index of the built branch data divides `lcm(1, …, n)`** (the search tries
only such `N`). -/
theorem certsOf_N_dvd {P : CurveProb F} {hS : P.shapeOK = true} (hrm : RMSpec rm)
    {pts : List (F × BranchCert F)} {inf : BranchCert F}
    (h : certsOf rm P hS hrm = .ok (pts, inf)) :
    (∀ ac ∈ pts, ac.2.N ∣ VerifiedRisch.R2.lcmUpTo P.n) ∧
      inf.N ∣ VerifiedRisch.R2.lcmUpTo P.n := by
  unfold certsOf at h
  rcases hL : rm (mul P.D (discRC P.Fc P.n P.k)) with _ | L <;> simp only [hL] at h
  · cases h
  rcases hp : ptsOf (fun a ↦ certAt rm P.Fc P.n a (pminFin P a) (hexFin P hS hrm a))
      (L.map Prod.fst) with e | pts' <;>
    rcases hi : certAt rm (invB P.Fc P.k (P.k * P.n)) P.n 0 (pminInf P) (hexInf P hS hrm) with
      e' | inf' <;> simp only [hp, hi] at h <;> try cases h
  obtain ⟨-, hpok⟩ := ptsOf_ok _ _ _ hp
  exact ⟨fun ac hac ↦ (certAt_ok (hpok ac hac)).2.2.2, (certAt_ok hi).2.2.2⟩

end Build

end Puis
