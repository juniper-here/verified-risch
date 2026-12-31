import VerifiedRisch.ConstExpr
import VerifiedRisch.ParamField
import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-!
# A tower of constants with independent generators

Constants built from rationals, field operations, roots, `log` and `exp` are read into a field
`C(a₁, …, a_r)`, where `C` is `ℚ` or a number field `ℚ(θ)` with `θ = exp (log a / n)`, and the
parameters `aⱼ` stand for

* `log bⱼ`, for a **coprime base** `b₁, …` of the rationals whose logarithms occur: numbers `> 1`,
  pairwise coprime, found by gcds alone (factor refinement, `coprimeBase`), so that no integer is
  factored. Every such rational `c` is `∏ bⱼ^eⱼ` (checked, `ratExps`), so `log c = Σ eⱼ log bⱼ`;
* `exp βₖ`, for a **lattice basis** `β₁, …` of the exponents in `C` that occur (`zBasis`), so that
  every such exponential is `∏ (exp βₖ)^mₖ` with integers `mₖ` (checked, `relZ`). So `e^(1/2)`
  after `e` makes `e^(1/2)` the parameter and `e` its square;
* `πi`, when a negative rational has a logarithm;
* `exp uᵢ`, for exponents `uᵢ` in the field of the parameters above, on a lattice basis modulo them;
* `log wₖ`, for arguments `wₖ` in the field of all those, when no product of integer powers of the
  `wₖ` is a monomial in the exponentials above over `C` (`logsOk`, by logarithmic derivatives).

Its codes and procedures are VR's parameter fields (`PT`, `ops`, built from `paramOps`), the
constant fields of the integration levels. `Tower.code` writes an expression as such a code;
`log 2 + log 3 − log 6` becomes `0`. `mkTower` builds the tower for given expressions.

The factor refinement and the lattice basis are unproved code; their results are checked (`okBase`,
the products in `ratExps`, `echelonFrom`, `upOk`, `logsOk`).
That the codes mean what they say, and that the parameters are independent given Schanuel's
conjecture, is `ConstTowerSem`.
-/

namespace VerifiedRisch.CTower

open VerifiedRisch.ExpLog

/-! ### Coprime bases -/

/-- Insert `n` into a list of pairwise coprime numbers, splitting by gcds. `fuel` bounds the work. -/
def insertN : ℕ → List ℕ → ℕ → List ℕ
  | 0, B, _ => B
  | fuel + 1, B, n =>
    if n ≤ 1 then B else
    match B.find? (fun b ↦ Nat.gcd b n != 1) with
    | none => n :: B
    | some b =>
      let g := Nat.gcd b n
      [b / g, g, n / g].foldl (insertN fuel) (B.erase b)

/-- A coprime base for the numbers of `l` (unproved; check with `okBase`). -/
def coprimeBase (l : List ℕ) : List ℕ :=
  let fuel := 16 * (l.foldl (fun s n ↦ s + Nat.log2 n + 1) 1)
  l.foldl (insertN fuel) []

/-- Pairwise coprime. -/
def pairCoprime : List ℕ → Bool
  | [] => true
  | b :: bs => bs.all (fun c ↦ Nat.gcd b c == 1) && pairCoprime bs

/-- A coprime base: numbers `> 1`, pairwise coprime. -/
def okBase (B : List ℕ) : Bool := B.all (1 < ·) && pairCoprime B

/-- How often `b` divides `n`. -/
def mult (b n : ℕ) : ℕ := go (Nat.log2 n + 1) n
where
  go : ℕ → ℕ → ℕ
    | 0, _ => 0
    | fuel + 1, n => if 1 < b ∧ 0 < n ∧ n % b = 0 then go fuel (n / b) + 1 else 0

/-- `∏ bⱼ^kⱼ`. -/
def pw (B : List ℕ) (k : List ℤ) : ℚ := (List.zipWith (fun (b : ℕ) (e : ℤ) ↦ (b : ℚ) ^ e) B k).prod

/-- The exponents of a positive rational over `B`, if it is a product of their powers. -/
def ratExps (B : List ℕ) (c : ℚ) : Option (List ℤ) :=
  let e := B.map fun b ↦ (mult b c.num.natAbs : ℤ) - mult b c.den
  if 0 < c ∧ pw B e = c then some e else none

lemma ratExps_spec {B : List ℕ} {c : ℚ} {e : List ℤ} (h : ratExps B c = some e) :
    e.length = B.length ∧ 0 < c ∧ pw B e = c := by
  simp only [ratExps] at h
  split_ifs at h with hc
  cases h
  exact ⟨by simp, hc⟩

/-! ### Independence of a coprime base -/

lemma pairCoprime_cons {b : ℕ} {bs : List ℕ} :
    pairCoprime (b :: bs) = true ↔ (∀ c ∈ bs, Nat.Coprime b c) ∧ pairCoprime bs = true := by
  simp [pairCoprime, Nat.Coprime]

lemma pw_ne_zero {B : List ℕ} (hB : ∀ c ∈ B, c ≠ 0) (k : List ℤ) : pw B k ≠ 0 := by
  induction B generalizing k with
  | nil => simp [pw]
  | cons c B ih =>
    cases k with
    | nil => simp [pw]
    | cons e k =>
      have e1 : pw (c :: B) (e :: k) = (c : ℚ) ^ e * pw B k := by simp [pw]
      rw [e1]
      exact mul_ne_zero (zpow_ne_zero _ (by exact_mod_cast hB c List.mem_cons_self))
        (ih (fun d hd ↦ hB d (List.mem_cons_of_mem _ hd)) k)

lemma padicValRat_pw {p : ℕ} [Fact p.Prime] {B : List ℕ} (hB : ∀ c ∈ B, c ≠ 0 ∧ ¬ p ∣ c)
    (k : List ℤ) : padicValRat p (pw B k) = 0 := by
  induction B generalizing k with
  | nil => simp [pw]
  | cons c B ih =>
    cases k with
    | nil => simp [pw]
    | cons e k =>
      have hc := hB c List.mem_cons_self
      have hc0 : (c : ℚ) ≠ 0 := by exact_mod_cast hc.1
      have e1 : pw (c :: B) (e :: k) = (c : ℚ) ^ e * pw B k := by simp [pw]
      rw [e1, padicValRat.mul (zpow_ne_zero _ hc0)
          (pw_ne_zero (fun d hd ↦ (hB d (List.mem_cons_of_mem _ hd)).1) k), padicValRat.zpow,
        padicValRat.of_nat, padicValNat.eq_zero_of_not_dvd hc.2,
        ih (fun d hd ↦ hB d (List.mem_cons_of_mem _ hd))]
      simp

/-- **A coprime base is multiplicatively independent.** -/
theorem pw_eq_one {B : List ℕ} (hB : okBase B = true) {k : List ℤ} (hl : k.length = B.length)
    (h : pw B k = 1) : ∀ e ∈ k, e = 0 := by
  induction B generalizing k with
  | nil => intro e he; cases k <;> simp_all
  | cons b B ih =>
    cases k with
    | nil => simp at hl
    | cons e k =>
      simp only [okBase, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hB
      obtain ⟨⟨hb1, hball⟩, hpc⟩ := hB
      obtain ⟨hcop, hpc'⟩ := pairCoprime_cons.1 hpc
      have hB' : okBase B = true := by simp [okBase, hball, hpc']
      have hl' : k.length = B.length := by simpa using hl
      set p := b.minFac
      have hp : p.Prime := Nat.minFac_prime (by omega)
      have := Fact.mk hp
      have hpb : p ∣ b := Nat.minFac_dvd b
      have hpos' : ∀ c ∈ B, c ≠ 0 := fun c hc ↦ by
        have := (List.all_eq_true.1 hball) c hc; simp at this; omega
      have hrest : padicValRat p (pw B k) = 0 := padicValRat_pw (fun c hc ↦ ⟨hpos' c hc, fun hpc ↦
        hp.not_dvd_one (by rw [← (hcop c hc).gcd_eq_one]; exact Nat.dvd_gcd hpb hpc)⟩) k
      have hb0 : (b : ℚ) ≠ 0 := by exact_mod_cast (show b ≠ 0 by omega)
      have e1 : pw (b :: B) (e :: k) = (b : ℚ) ^ e * pw B k := by simp [pw]
      have hpw0 : pw B k ≠ 0 := pw_ne_zero hpos' k
      have hv := congrArg (padicValRat p) h
      rw [e1, padicValRat.mul (zpow_ne_zero _ hb0) hpw0, padicValRat.zpow, hrest,
        padicValRat.of_nat, padicValRat.one, add_zero] at hv
      have hpos : (0 : ℤ) < padicValNat p b := by
        exact_mod_cast one_le_padicValNat_of_dvd (by omega) hpb
      have he : e = 0 := by
        rcases mul_eq_zero.1 hv with h' | h'
        · exact h'
        · exact absurd h' hpos.ne'
      subst he
      intro d hd
      rcases List.mem_cons.1 hd with rfl | hd
      · rfl
      · refine ih hB' hl' ?_ d hd
        simpa [e1] using h

/-! ### Codes of `C(a₁, …, a_r)` -/

variable {β : Type}

/-- Codes of `C(a₁, …, a_r)` over codes `β` of `C`: rational functions in `a_r` over the codes of
`C(a₁, …, a_{r−1})`. -/
def PT (β : Type) : ℕ → Type
  | 0 => β
  | r + 1 => GFrac (PT β r)

/-- The procedures of `C(a₁, …, a_r)`, VR's parameter fields over those of `C`. -/
def ops (P : RischOps β) : (r : ℕ) → RischOps (PT β r)
  | 0 => P
  | r + 1 => paramOps (ops P r)

variable (P : RischOps β)

/-- An element of the field below. -/
def lift (r : ℕ) (c : PT β r) : PT β (r + 1) := ([c], [(ops P r).O.one])

/-- An element of `C`. -/
def up : (r : ℕ) → β → PT β r
  | 0, b => b
  | r + 1, b => lift P r (up r b)

/-- A rational. -/
def cst (r : ℕ) (q : ℚ) : PT β r := up P r (ratCode P.O q)

/-- The parameter `a_{j+1}`. -/
def gen : (r : ℕ) → ℕ → PT β r
  | 0, _ => P.O.zero
  | r + 1, j => if j = r then ([(ops P r).O.zero, (ops P r).O.one], [(ops P r).O.one])
    else lift P r (gen r j)

/-- `a_{j+1}^k`, written as a monomial (no multiplications). -/
def genPow : (r : ℕ) → ℕ → ℤ → PT β r
  | 0, _, _ => P.O.one
  | r + 1, j, k => if j = r then
      match k with
      | .ofNat n => (GPoly.monomial (ops P r).O n (ops P r).O.one, [(ops P r).O.one])
      | .negSucc n => ([(ops P r).O.one], GPoly.monomial (ops P r).O (n + 1) (ops P r).O.one)
    else lift P r (genPow r j k)

/-- An element of `C`, if the code has no parameter. -/
def down : (r : ℕ) → PT β r → Option β
  | 0, b => some b
  | r + 1, c =>
    match GPoly.trim (ops P r).O c.1, GPoly.trim (ops P r).O c.2 with
    | [], _ => some P.O.zero
    | [a], [d] => down r ((ops P r).O.mul a ((ops P r).O.inv d))
    | _, _ => none

/-- `∏ eⱼ^kⱼ`. -/
def prodPow {α : Type} (O : COps α) : List α → List ℤ → α
  | e :: es, k :: ks => if k = 0 then prodPow O es ks else O.mul (CodeEval.zpowC O e k) (prodPow O es ks)
  | _, _ => O.one

/-- `Σ qⱼ eⱼ`. -/
def combo (r : ℕ) : List ℚ → List (PT β r) → PT β r
  | q :: qs, e :: es => (ops P r).O.add ((ops P r).O.mul (cst P r q) e) (combo r qs es)
  | _, _ => (ops P r).O.zero

/-- One parameter less, if the code has none. -/
def down1 (r : ℕ) (c : PT β (r + 1)) : Option (PT β r) :=
  match GPoly.trim (ops P r).O c.1, GPoly.trim (ops P r).O c.2 with
  | [], _ => some (ops P r).O.zero
  | [a], [d] => some ((ops P r).O.mul a ((ops P r).O.inv d))
  | _, _ => none

/-- `k` parameters less, if the code has none of them. -/
def downTo (r : ℕ) : (k : ℕ) → PT β (r + k) → Option (PT β r)
  | 0, c => some c
  | k + 1, c => (down1 P (r + k) c).bind (downTo r k)

/-- A rational relation `b = Σ qⱼ Eⱼ`, from the rational null space of `E₁, …, E_N, b`. -/
def relQ (r : ℕ) (E : List (PT β r)) (b : PT β r) : Option (List ℚ) :=
  let vs := (ops P r).ratNull (E.length + 1) [E ++ [b]]
  match vs.find? (fun v ↦ v.getD E.length 0 != 0) with
  | none => none
  | some v => some ((List.range E.length).map fun j ↦ -(v.getD j 0) / v.getD E.length 0)

/-- An integer relation `b = Σ mⱼ Eⱼ`. -/
def relZ (r : ℕ) (E : List (PT β r)) (b : PT β r) : Option (List ℤ) := do
  let q ← relQ P r E b
  if q.all (·.den == 1) then some (q.map (·.num)) else none

/-! ### Logarithmic derivatives, for new logarithms -/

/-- The derivation of `C(a₁, …, a_r)` that is zero on `C` and sends `aⱼ` to `wt j · aⱼ`. -/
def dW (wt : ℕ → ℕ) : (r : ℕ) → PT β r → PT β r
  | 0 => P.O.deriv
  | r + 1 => (COps.monomial { (ops P r).O with deriv := dW wt r }
      [(ops P r).O.zero, (ops P r).O.natCast (wt r)]).deriv

/-- The operations of `C(a₁, …, a_r)` with that derivation. -/
abbrev OW (wt : ℕ → ℕ) (r : ℕ) : COps (PT β r) := { (ops P r).O with deriv := dW P wt r }

/-- The logarithmic derivative `D w / w`. -/
def logD (wt : ℕ → ℕ) (r : ℕ) (w : PT β r) : PT β r :=
  (ops P r).O.mul (dW P wt r w) ((ops P r).O.inv w)

/-- The degree and coefficient of a monomial `c xᵏ`, if the polynomial is one. -/
def monoOf {α : Type} (O : COps α) (p : GPoly α) : Option (ℕ × α) :=
  let p := GPoly.trim O p
  if p.dropLast.all O.isZero then (p.getLast?).map fun c ↦ (p.length - 1, c) else none

/-- The exponents of a code that is a monomial in all the parameters, if it is one, read off the code
(unproved; `monoData` checks them). -/
def monoExps : (r : ℕ) → PT β r → Option (List ℤ)
  | 0, _ => some []
  | r + 1, c => do
    let (dp, a) ← monoOf (ops P r).O c.1
    let (dd, b) ← monoOf (ops P r).O c.2
    let ea ← monoExps r a
    let eb ← monoExps r b
    return List.zipWith (· - ·) ea eb ++ [(dp : ℤ) - dd]

/-- The weight `1` on `aᵢ` and `0` on the others: `D = aᵢ ∂/∂aᵢ`. -/
def unitWt (i : ℕ) (j : ℕ) : ℕ := if j = i then 1 else 0

/-- What `D = aᵢ₊₁ ∂/∂aᵢ₊₁` says about `w`: `D w / w` for `i < m`, and `D (D w / w)` for the others. -/
def logRow (m r i : ℕ) (w : PT β r) : PT β r :=
  if i < m then logD P (unitWt i) r w else dW P (unitWt i) r (logD P (unitWt i) r w)

/-- **Logarithms with independent arguments**: no product of integer powers of the `wₖ`, not all
zero, is a monomial in `a_{m+1}, …, a_r` over `C`. The parameters `a₁, …, a_m` are logarithms, whose
own logarithms are new: `log (log 2)`, `log π`. Such a product would give a rational relation
between the `logRow`s of the `wₖ`. -/
def logsOk (m r : ℕ) (ws : List (PT β r)) : Bool :=
  ws.isEmpty || ((ops P r).ratNull ws.length ((List.range r).map fun i ↦ ws.map (logRow P m r i))).all
    fun v ↦ (List.range ws.length).all fun k ↦ v.getD k 0 == 0

/-! ### Lattice bases (unproved; results are checked where they are used) -/

/-- Pad to length `n`. -/
def pad (n : ℕ) (v : List ℚ) : List ℚ := (List.range n).map (v.getD · 0)

/-- A `ℤ`-basis of the lattice spanned by rational vectors of length `n` (row echelon form by gcds). -/
def zBasis (n : ℕ) (vs : List (List ℚ)) : List (List ℚ) :=
  let D : ℕ := vs.foldl (fun d v ↦ v.foldl (fun d q ↦ Nat.lcm d q.den) d) 1
  let rows : List (List ℤ) := vs.map fun v ↦ (pad n v).map fun q ↦ (q * (D : ℚ)).num
  -- reduce column by column
  let red : List (List ℤ) × List (List ℤ) := (List.range n).foldl (fun (st : List (List ℤ) × List (List ℤ)) j ↦
    let (done, rest) := st
    let nz := rest.filter (fun r ↦ r.getD j 0 != 0)
    let z := rest.filter (fun r ↦ r.getD j 0 == 0)
    match nz with
    | [] => st
    | r0 :: rs =>
      -- combine all rows with nonzero entry j into one by the extended gcd
      let (piv, others) := rs.foldl (fun (acc : List ℤ × List (List ℤ)) r ↦
        let (p, os) := acc
        let a := p.getD j 0
        let b := r.getD j 0
        let g := Int.gcd a b
        let x := Int.gcdA a b
        let y := Int.gcdB a b
        let p' := List.zipWith (fun u v ↦ x * u + y * v) p r
        let o := List.zipWith (fun u v ↦ (b / g) * u - (a / g) * v) p r
        (p', o :: os)) (r0, [])
      (piv :: done, z ++ others)) ([], rows)
  let (done, _) := red
  done.reverse.map fun r ↦ r.map fun a ↦ (a : ℚ) / D

/-- The first nonzero coordinate below `n`. -/
def lead (n : ℕ) (v : List ℚ) : Option ℕ := (List.range n).find? fun i ↦ v.getD i 0 != 0

/-- Rows in echelon form below `n`, leads from `s` on: each row has a first nonzero coordinate, and
these increase strictly. Such rows are linearly independent (`indep_of_echelon`). -/
def echelonFrom (n : ℕ) : ℕ → List (List ℚ) → Bool
  | _, [] => true
  | s, v :: vs => match lead n v with
    | some l => decide (s ≤ l) && echelonFrom n (l + 1) vs
    | none => false

/-! ### The tower -/

/-- A tower of constants over a field `C` with codes `β`: a coprime base for the logarithms of rationals,
and a `ℤ`-basis `βₖ` (by rational coordinates) of the exponents of exponentials of elements of `C`.
The parameters are `log b` for `b ∈ logB`, then `πi = log (−1)` if `pi`, then `exp βₖ`, `exp uᵢ` and
`log wₖ`. -/
structure Tower (β : Type) where
  P : RischOps β
  /-- the element of `C` with given rational coordinates -/
  ofCoords : List ℚ → β
  /-- the dimension of `C` over `ℚ` -/
  dim : ℕ
  /-- roots `θ` of `Xⁿ = a` in `C`: `(a, n, θ)` -/
  roots : List (ℚ × ℕ × β)
  /-- `i`, if it is in `C` -/
  imag : Option β
  /-- other generators of `C` (roots of elements of `C` before them), with their degrees and balls: they only
  widen the monomials for coordinates (`pwC`, `pwNum`) -/
  xg : List (ℕ × β × CSeq)
  logB : List ℕ
  /-- whether `πi` is a parameter -/
  pi : Bool
  expB : List (List ℚ)
  /-- the exponents `uᵢ` of the parameters `exp uᵢ` above the others, elements of the field below -/
  upB : List (PT β (logB.length + (if pi then 1 else 0) + expB.length))
  /-- the arguments `wₖ` of the parameters `log wₖ` above the others, elements of the field below -/
  logW : List (PT β (logB.length + (if pi then 1 else 0) + expB.length + upB.length))

namespace Tower

variable (T : Tower β)

/-- The number of parameters before the exponentials. -/
def np : ℕ := T.logB.length + if T.pi then 1 else 0

/-- The number of parameters below the upper exponentials. -/
def r0 : ℕ := T.np + T.expB.length

/-- The number of parameters below the upper logarithms. -/
def r1 : ℕ := T.r0 + T.upB.length

/-- The number of parameters. -/
def r : ℕ := T.r1 + T.logW.length

/-- The arguments of the upper logarithms, in `C(a₁, …, a_{r₁})`. -/
def logL : List (PT β T.r1) := T.logW

/-- The upper exponents, in `C(a₁, …, a_{r₀})`. -/
def upL : List (PT β T.r0) := T.upB

/-- The exponents of the parameters, in `C(a₁, …, a_{r₀})`: `log bⱼ`, `πi`, `βₖ`, `uᵢ`. -/
def flatE : List (PT β T.r0) :=
  (List.range T.np).map (gen T.P T.r0) ++ T.expB.map (fun v ↦ up T.P T.r0 (T.ofCoords v)) ++ T.upL

/-- Their exponentials, in `C(a₁, …, a_r)`: `bⱼ`, `−1`, `exp βₖ`, `exp uᵢ`. -/
def flatX : List (PT β T.r) :=
  (List.range T.np).map (fun j ↦ cst T.P T.r (if j < T.logB.length then (T.logB.getD j 0 : ℚ) else -1)) ++
    (List.range (T.expB.length + T.upB.length)).map fun k ↦ gen T.P T.r (T.np + k)

/-- **The upper exponents are independent** modulo the others: every rational relation between the
exponents has zero coefficients at the `uᵢ` (checked with the rational null space). -/
def upOk : Bool :=
  T.upB.isEmpty || ((ops T.P T.r0).ratNull T.flatE.length [T.flatE]).all fun v ↦
    (List.range T.upB.length).all fun i ↦ v.getD (T.r0 + i) 0 == 0

/-- **The checks a tower must pass to mean what it says**: a coprime base, a lattice basis in echelon
form with rows of the right length, and independent upper exponents and logarithms. -/
def check : Bool :=
  okBase T.logB && echelonFrom T.dim 0 T.expB && T.expB.all (fun v ↦ decide (v.length ≤ T.dim)) &&
    T.upOk && logsOk T.P T.np T.r1 T.logL

/-- The exponential of an element `z` of `C(a₁, …, a_{r₀})` that is an integer combination of the
exponents: `∏ (exp Eⱼ)^mⱼ`. -/
def codeUp (c : PT β T.r) : Option (PT β T.r) := do
  let b1 ← downTo T.P T.r1 T.logW.length c
  let b ← downTo T.P T.r0 T.upB.length b1
  let m ← relZ T.P T.r0 T.flatE b
  return prodPow (ops T.P T.r).O T.flatX m

/-- `Σ eᵢ a_{j+i}`. -/
def logCodeAt : ℕ → List ℤ → PT β T.r
  | _, [] => (ops T.P T.r).O.zero
  | j, k :: e => if k = 0 then logCodeAt (j + 1) e else (ops T.P T.r).O.add ((ops T.P T.r).O.mul (cst T.P T.r k) (gen T.P T.r j))
      (logCodeAt (j + 1) e)

/-- `∏ a_{j+i}^mᵢ`. -/
def powCodeAt : ℕ → List ℤ → PT β T.r
  | _, [] => (ops T.P T.r).O.one
  | j, k :: m => if k = 0 then powCodeAt (j + 1) m else (ops T.P T.r).O.mul (genPow T.P T.r j k) (powCodeAt (j + 1) m)

/-- `Σ eⱼ log bⱼ`. -/
def logCode (e : List ℤ) : PT β T.r := T.logCodeAt 0 e

/-- `∏ (exp βₖ)^mₖ`. -/
def expCode (m : List ℤ) : PT β T.r := T.powCodeAt T.np m

/-- `exp (q log a)` for `a > 0` from the roots `θⱼ = bⱼ^(1/nⱼ)` of positive integers: `a = ∏ bⱼ^eⱼ` and
`exp (q log a) = ∏ θⱼ^(q eⱼ nⱼ)`, when the exponents are integers. -/
def rootProd (a q : ℚ) : Option β :=
  if T.roots.all (fun t ↦ t.1.den = 1 ∧ 0 < t.1) then
    match ratExps (T.roots.map fun t ↦ t.1.num.toNat) a with
    | none => none
    | some e =>
      if (List.zipWith (fun (ej : ℤ) t ↦ q * ej * t.2.1) e T.roots).all (fun k ↦ k.den = 1) then
        some ((List.zipWith (fun (k : ℚ) t ↦ CodeEval.zpowC T.P.O t.2.2 k.num)
          (List.zipWith (fun (ej : ℤ) t ↦ q * ej * t.2.1) e T.roots) T.roots).foldr T.P.O.mul T.P.O.one)
      else none
  else none

/-- `exp (q log a)` in `C`, for a root of the tower, a product of them, or an integer `q`. -/
def rootCode (a q : ℚ) : Option β :=
  if q.den = 1 ∧ a ≠ 0 then some (ratCode T.P.O (a ^ q.num)) else
  ((T.roots.find? fun t ↦ t.1 = a ∧ (q * t.2.1).den = 1).map fun t ↦
    CodeEval.zpowC T.P.O t.2.2 (q * t.2.1).num).orElse fun _ ↦ if 0 < a then T.rootProd a q else none

/-- The code of `exp z` from the code of `z`: `∏ (exp βₖ)^mₖ` when `z` lies in `C` on the lattice of
the `βₖ`, or a product of powers of the exponentials of the exponents (`codeUp`). -/
def codeExpGen (oc : Option (PT β T.r)) : Option (PT β T.r) :=
  (do
    let c ← oc
    let b ← down T.P _ c
    let m ← relZ T.P 0 (T.expB.map T.ofCoords) b
    return T.expCode m).orElse fun _ ↦ oc.bind T.codeUp

/-- The code of `exp z`, given the code of `z` (if any): a root `exp (log a · q)`, or `codeExpGen`. -/
def codeExp (z : CExpr) (oc : Option (PT β T.r)) : Option (PT β T.r) :=
  match z with
  | .mul (.log (.num a)) (.num q) =>
    if a.2 = 0 ∧ q.2 = 0 then (T.rootCode a.1 q.1).map (up T.P _) else T.codeExpGen oc
  | _ => T.codeExpGen oc

/-- The upper logarithm of an element of `C(a₁, …, a_{r₁})`, if it is one of the `wₖ`. -/
def logParam (c : PT β T.r) : Option (PT β T.r) := do
  let b ← downTo T.P T.r1 T.logW.length c
  let k ← (List.range T.logW.length).find? fun k ↦
    (ops T.P T.r1).O.isZero ((ops T.P T.r1).O.add b ((ops T.P T.r1).O.neg (T.logL.getD k b)))
  return gen T.P T.r (T.r1 + k)

/-- The imaginary part of an element of `C` as a rational: `b = x + y i`, checked, or `0` when `C` is
real (a root of a positive rational, or none). -/
def imPart (b : β) : Option ℚ :=
  match T.imag with
  | some ι => do
    let v ← relQ T.P 0 [T.P.O.one, ι] b
    let x := v.getD 0 0
    let y := v.getD 1 0
    if T.P.O.isZero (T.P.O.add b (T.P.O.neg
        (T.P.O.add (ratCode T.P.O x) (T.P.O.mul (ratCode T.P.O y) ι)))) then some y else none
  | none => if T.roots.all (fun r ↦ 0 < r.1) then some 0 else none

/-- The monomials `∏ θⱼ^kⱼ`, `kⱼ < nⱼ`, in the roots `rs`, with their exponents. -/
def monos (O : COps β) : List (ℚ × ℕ × β) → List (β × List ℕ)
  | [] => [(O.one, [])]
  | (_, n, θ) :: rs => (List.range n).flatMap fun (k : ℕ) ↦
      (monos O rs).map fun m ↦ (O.mul (CodeEval.zpowC O θ (k : ℤ)) m.1, k :: m.2)

/-- `b = q θᵏ` with `q ≠ 0` rational, checked, for the monomial `t = θᵏ`. -/
def rootTry (b : β) (t : β × List ℕ) : Option (ℚ × List ℕ) := do
  let v ← relQ T.P 0 [t.1] b
  let q := v.getD 0 0
  if q ≠ 0 ∧ T.P.O.isZero (T.P.O.add b (T.P.O.neg (T.P.O.mul (ratCode T.P.O q) t.1))) then some (q, t.2)
  else none

/-- `b = q ∏ θⱼ^kⱼ` in `C`, checked, with `q ≠ 0` rational and `θⱼ` the roots of `C`. -/
def rootMono (b : β) : Option (ℚ × List ℕ) := (monos T.P.O T.roots).findSome? (T.rootTry b)

/-- **A monomial over `C` in the exponential parameters**: `c = q ∏ θᵢ^kᵢ ∏ (exp βⱼ)^nⱼ`, checked
(`c ∏ (exp βⱼ)^(−nⱼ)` lies in `C` and is `q ∏ θᵢ^kᵢ` there). The `nⱼ` are read off the code (`monoExps`). -/
def monoData (c : PT β T.r) : Option (ℚ × List ℕ × List ℤ) := do
  let e ← monoExps T.P T.r c
  let ns : List ℤ := (List.range T.expB.length).map fun j ↦ e.getD (T.np + j) 0
  let b ← down T.P T.r ((ops T.P T.r).O.mul c (T.expCode (ns.map Neg.neg)))
  let (q, k) ← T.rootMono b
  return (q, k, ns)

/-- `Σ nⱼ Im βⱼ`, if each `Im βⱼ` with `nⱼ ≠ 0` is known (`imPart`). -/
def imSum : List ℤ → List (List ℚ) → Option ℚ
  | n :: ns, v :: vs => do
    let y ← if n = 0 then some 0 else (T.imPart (T.ofCoords v)).map ((n : ℚ) * ·)
    let s ← imSum ns vs
    return y + s
  | _, _ => some 0

/-- The integer `m` with `−π < π α + y − 2π m ≤ π`, if `3.141592 < π < 3.141593` tells it. -/
def branchOk (α y : ℚ) (m : ℤ) : Bool :=
  let s : ℚ := α - 2 * m
  if y = 0 then decide (-1 < s ∧ s ≤ 1) else
    decide (0 < (s + 1) * (3141592 / 1000000) + y ∧ 0 < (s + 1) * (3141593 / 1000000) + y ∧
      (s - 1) * (3141592 / 1000000) + y < 0 ∧ (s - 1) * (3141593 / 1000000) + y < 0)

/-- The integer `m` of `branchOk`, if it is found. -/
def branchM (α y : ℚ) : Option ℤ :=
  let m0 : ℤ := ⌈(α + y * (1000000 / 3141592) - 1) / 2⌉
  [m0, m0 - 1, m0 + 1].find? (branchOk α y)

/-- `Σ kᵢ [aᵢ < 0] / nᵢ` over the roots. -/
def rootSign : List ℕ → List (ℚ × ℕ × β) → ℚ
  | k :: ks, (a, n, _) :: rs => k * (if a < 0 then 1 else 0) / n + rootSign ks rs
  | _, _ => 0

/-- `Σ (kᵢ / nᵢ) log |aᵢ|` over the roots, as a code, if each `log |aᵢ|` with `kᵢ ≠ 0` has one. -/
def rootLogs : List ℕ → List (ℚ × ℕ × β) → Option (PT β T.r)
  | k :: ks, (a, n, _) :: rs => do
    let l ← if k = 0 then some (ops T.P T.r).O.zero else
      (ratExps T.logB |a|).map fun e ↦ (ops T.P T.r).O.mul (cst T.P T.r (k / n)) (T.logCode e)
    let s ← rootLogs ks rs
    return (ops T.P T.r).O.add l s
  | _, _ => some (ops T.P T.r).O.zero

/-- The code of `σ πi`. -/
def piCode (σ : ℚ) : Option (PT β T.r) :=
  if σ = 0 then some (ops T.P T.r).O.zero
  else if T.pi then some ((ops T.P T.r).O.mul (cst T.P T.r σ) (gen T.P T.r T.logB.length)) else none

/-- The data of the logarithm of a monomial: `(q, ks, ns, σ)` with `log c = log|q| + Σ (kᵢ/nᵢ) log|aᵢ|
+ Σ nⱼ βⱼ + σ πi`. -/
def logMonoData (c : PT β T.r) : Option (ℚ × List ℕ × List ℤ × ℚ) := do
  let (q, ks, ns) ← T.monoData c
  let y ← T.imSum ns T.expB
  let α : ℚ := (if q < 0 then 1 else 0) + rootSign ks T.roots
  let m ← branchM α y
  return (q, ks, ns, α - 2 * m)

/-- **The logarithm of a monomial over `C` in the exponential parameters**, its branch fixed by
`logMonoData`: `log c = log|q| + Σ (kᵢ/nᵢ) log|aᵢ| + Σ nⱼ βⱼ + σ πi`. -/
def logMono (c : PT β T.r) : Option (PT β T.r) := do
  let (q, ks, ns, σ) ← T.logMonoData c
  let eq ← ratExps T.logB |q|
  let ea ← T.rootLogs ks T.roots
  let L := (ops T.P T.r).O.add (T.logCode eq) ea
  let B := combo T.P T.r (ns.map (Int.cast : ℤ → ℚ)) (T.expB.map fun v ↦ up T.P T.r (T.ofCoords v))
  let Pc ← T.piCode σ
  return (ops T.P T.r).O.add L ((ops T.P T.r).O.add B Pc)

/-! ### Balls for the values, and logarithms that depend on earlier ones -/

/-- `log b` for a positive integer `b`. -/
def logNatNum (b : ℕ) : CSeq :=
  if h : 0 < b then logPos (CSeq.const ((b : ℚ), 0)) (exists_logSearch (CSeq.to_const _) (by
    simp [QI.toC]; exact_mod_cast h)) else CSeq.const 0

/-- `πi`. -/
def piNum : CSeq := (CSeq.const (-1, 0)).logNear (unitLogQ (-1, 0))

/-- `log a` for a rational `a ≠ 0`. -/
def logRatNum (a : ℚ) : CSeq :=
  let l := ((logNatNum a.num.natAbs).add (logNatNum a.den).neg).round
  if a < 0 then (l.add piNum).round else l

/-- `exp (log a / n)`. -/
def rootNum (a : ℚ) (n : ℕ) : CSeq := ((logRatNum a).mul (CSeq.const ((1 / n : ℚ), 0))).round.exp

/-- The generators of `C` for coordinates: the roots, then the other generators, with degrees and balls. -/
def pwL : List (ℕ × β × CSeq) := T.roots.map (fun t ↦ (t.2.1, t.2.2, rootNum t.1 t.2.1)) ++ T.xg

/-- The monomials `∏ θⱼ^kⱼ` in the generators of `C`, which span `C` over `ℚ`. -/
def pwC : List β := (monos T.P.O (T.pwL.map fun g ↦ ((0 : ℚ), g.1, g.2.1))).map (·.1)

/-- `Σ vᵢ xᵢ` in `C`. -/
def combC (v : List ℚ) (xs : List β) : β :=
  (List.zipWith (fun q x ↦ T.P.O.mul (ratCode T.P.O q) x) v xs).foldr T.P.O.add T.P.O.zero

/-- The coordinates of an element of `C` over `pwC`, checked. -/
def coordsOf (b : β) : Option (List ℚ) := do
  let v ← relQ T.P 0 T.pwC b
  if T.P.O.isZero (T.P.O.add b (T.P.O.neg (T.combC v T.pwC))) then some v else none

/-- `xⁱ`. -/
def powN (x : CSeq) : ℕ → CSeq
  | 0 => CSeq.const (1, 0)
  | i + 1 => (x.mul (powN x i)).round

/-- Balls for the monomials `monos`. -/
def monosN : List (ℚ × ℕ × β) → List CSeq
  | [] => [CSeq.const (1, 0)]
  | (a, n, _) :: rs => (List.range n).flatMap fun k ↦
      (monosN rs).map fun m ↦ ((powN (rootNum a n) k).mul m).round

/-- Balls for monomials in generators with degrees and balls. -/
def monosB : List (ℕ × CSeq) → List CSeq
  | [] => [CSeq.const (1, 0)]
  | (n, x) :: rs => (List.range n).flatMap fun k ↦
      (monosB rs).map fun m ↦ ((powN x k).mul m).round

/-- Balls for `pwC`. -/
def pwNum : List CSeq := monosB (T.pwL.map fun g ↦ (g.1, g.2.2))

/-- `Σ vᵢ xᵢ`, the `xᵢ` given by balls. -/
def combN (v : List ℚ) (xs : List CSeq) : CSeq :=
  (List.zipWith (fun q x ↦ ((CSeq.const (q, 0)).mul x).round) v xs).foldr (fun a b ↦ (a.add b).round)
    (CSeq.const 0)

/-- An element of `C`. -/
def cNum (b : β) : CSeq :=
  match T.coordsOf b with
  | some v => combN v T.pwNum
  | none => fun _ ↦ none

/-- **Balls for a code**, given balls for the parameters. -/
def codeNum (w : ℕ → CSeq) : (r : ℕ) → PT β r → CSeq
  | 0, b => T.cNum b
  | r + 1, c => ((CSeq.horner (codeNum w r) (w r) c.1).mul (CSeq.horner (codeNum w r) (w r) c.2).inv).round

/-- The codes whose balls are sure to work: coordinates found, no denominator `0`. -/
def codeWf : (r : ℕ) → PT β r → Bool
  | 0, b => (T.coordsOf b).isSome
  | r + 1, c => !GPoly.isZero (ops T.P r).O c.2 && c.1.all (codeWf r) && c.2.all (codeWf r)

/-- Balls for the parameters below the upper exponentials. -/
def paramNum0 (j : ℕ) : CSeq :=
  if j < T.logB.length then logNatNum (T.logB.getD j 0)
  else if T.pi ∧ j = T.logB.length then piNum
  else (T.cNum (T.ofCoords (T.expB.getD (j - T.np) []))).exp

/-- Balls for the parameters below the upper logarithms. -/
def paramNum1 (j : ℕ) : CSeq :=
  if j < T.r0 then T.paramNum0 j
  else (T.codeNum T.paramNum0 T.r0 (T.upL.getD (j - T.r0) (ops T.P T.r0).O.zero)).exp

/-- `Im log x`, from a ball, as `[lo + sπ, hi + sπ]`, away from the negative axis. -/
def _root_.VerifiedRisch.CTower.logIm (f : CSeq) (k : ℕ) : Option (ℚ × ℚ × ℚ) := do
  let b ← f (prec k)
  let c ← dirOf false b
  let t := (f.mul (CSeq.const (QI.inv c))).round
  let q ← (List.range 64).findSome? (searchStep (logGuess t) (logTestQ t))
  let l ← (t.logNear q) (prec k)
  let s : ℚ := if c = (0, 1) then 1 / 2 else if c = (0, -1) then -1 / 2 else 0
  return (l.1.2 - l.2, l.1.2 + l.2, s)

/-- A lower bound of `x / (2π)`, from `π < 3.141593`. -/
def _root_.VerifiedRisch.CTower.piLo (x : ℚ) : ℚ :=
  if 0 ≤ x then x / (2 * 3141593 / 1000000) else x / (2 * 3141592 / 1000000)

/-- An upper bound of `x / (2π)`, from `3.141592 < π`. -/
def _root_.VerifiedRisch.CTower.piHi (x : ℚ) : ℚ :=
  if 0 ≤ x then x / (2 * 3141592 / 1000000) else x / (2 * 3141593 / 1000000)

/-- The integer in `[(lo + sπ)/(2π), (hi + sπ)/(2π)]`, if `3.141592 < π < 3.141593` shows just one. -/
def _root_.VerifiedRisch.CTower.intIn (lo hi s : ℚ) : Option ℤ :=
  if (⌈piLo lo + s / 2⌉ : ℚ) ≤ piHi hi + s / 2 ∧ piHi hi + s / 2 < ⌈piLo lo + s / 2⌉ + 1 then
    some ⌈piLo lo + s / 2⌉ else none

/-- The real part of an element of `C` as a rational, checked (`0` only for `0` when `i ∉ C`). -/
def rePart (b : β) : Option ℚ :=
  match T.imag with
  | some ι => do
    let v ← relQ T.P 0 [T.P.O.one, ι] b
    let x := v.getD 0 0
    let y := v.getD 1 0
    if T.P.O.isZero (T.P.O.add b (T.P.O.neg
        (T.P.O.add (ratCode T.P.O x) (T.P.O.mul (ratCode T.P.O y) ι)))) then some x else none
  | none => if T.P.O.isZero b then some 0 else none

/-- `p(X)` has parity `t` (real for `false`, imaginary for `true`), for `X` of parity `w`: by Horner,
the coefficient of `X⁰` has parity `t` (or is `0`) and the rest has parity `t + w`. -/
def homPoly {α : Type} (f : Bool → α → Bool) (z : α → Bool) (w : Bool) : Bool → List α → Bool
  | _, [] => true
  | t, a :: p => (z a || f t a) && homPoly f z w (xor t w) p

/-- **Codes of parity `s`** (real for `false`, purely imaginary for `true`), given the parities of the
parameters (`pk`; `none` for a parameter of neither kind, in which the code must then be constant). -/
def parCode (pk : ℕ → Option Bool) : Bool → (r : ℕ) → PT β r → Bool
  | s, 0, b => if s then T.rePart b == some 0 else T.imPart b == some 0
  | s, r + 1, c =>
    let hom : Bool → GPoly (PT β r) → Bool := fun t p ↦ match pk r with
      | some w => homPoly (fun t a ↦ parCode pk t r a) (ops T.P r).O.isZero w t p
      | none => (p.drop 1).all (ops T.P r).O.isZero && p.all fun a ↦ (ops T.P r).O.isZero a || parCode pk t r a
    (hom s c.1 && hom false c.2) || (hom (!s) c.1 && hom true c.2)

/-- The parities of the parameters below the upper exponentials: `log bⱼ` real, `πi` imaginary, and
`exp βₖ` real for real `βₖ`. -/
def paramKind0 (j : ℕ) : Option Bool :=
  if j < T.logB.length then some false
  else if T.pi ∧ j = T.logB.length then some true
  else if T.imPart (T.ofCoords (T.expB.getD (j - T.np) [])) == some 0 then some false else none

/-- The parities of the parameters below the upper logarithms. -/
def paramKind1 (j : ℕ) : Option Bool :=
  if j < T.r0 then T.paramKind0 j
  else if T.parCode T.paramKind0 false T.r0 (T.upL.getD (j - T.r0) (ops T.P T.r0).O.zero) then some false
  else none

/-- `Im log x` for the code `x` of level `r₁`, as `[lo + sπ, hi + sπ]`: exact for a real code, from balls
otherwise. -/
def logImCode (x : PT β T.r1) : Option (ℚ × ℚ × ℚ) :=
  let f := T.codeNum T.paramNum1 T.r1 x
  if T.parCode T.paramKind1 false T.r1 x then do
    let b ← f (prec 2)
    if b.2 < b.1.1 then some (0, 0, 0) else if b.1.1 < -b.2 then some (0, 0, 1) else none
  else logIm f 2

/-- A rational relation `row(b) = Σ Gₖ row(wₖ)` of the rows of `logsOk`, if any (unproved; checked). -/
def depRel (b : PT β T.r1) : Option (List ℚ) :=
  let ws := T.logL
  let vs := (ops T.P T.r1).ratNull (ws.length + 1)
    ((List.range T.r1).map fun i ↦ (ws ++ [b]).map (logRow T.P T.np T.r1 i))
  match vs.find? (fun v ↦ v.getD ws.length 0 != 0) with
  | none => none
  | some v => some ((List.range ws.length).map fun k ↦ -(v.getD k 0) / v.getD ws.length 0)

/-- `∏ wₖ^(−nₖ)` over the upper logarithms from the `k`-th on. -/
def prodLogs : List ℤ → ℕ → PT β T.r1
  | [], _ => (ops T.P T.r1).O.one
  | n :: ns, k => (ops T.P T.r1).O.mul (CodeEval.zpowC (ops T.P T.r1).O (T.logL.getD k (ops T.P T.r1).O.zero) (-n))
      (prodLogs ns (k + 1))

/-- `Σ nₖ log wₖ` over the upper logarithms from the `k`-th on. -/
def linLogs : List ℤ → ℕ → PT β T.r
  | [], _ => (ops T.P T.r).O.zero
  | n :: ns, k => (ops T.P T.r).O.add ((ops T.P T.r).O.mul (cst T.P T.r n) (gen T.P T.r (T.r1 + k)))
      (linLogs ns (k + 1))

/-- `Σ nₖ Im log wₖ` over the upper logarithms from the `k`-th on, as `[lo + sπ, hi + sπ]`. -/
def partsIm : List ℤ → ℕ → Option (ℚ × ℚ × ℚ)
  | [], _ => some (0, 0, 0)
  | n :: ns, k => do
    let (l0, h0, s0) ← partsIm ns (k + 1)
    if n = 0 then return (l0, h0, s0) else
    let (l, h, s) ← T.logImCode (T.logL.getD k (ops T.P T.r1).O.zero)
    if 0 ≤ n then return ((n : ℚ) * l + l0, (n : ℚ) * h + h0, (n : ℚ) * s + s0)
    else return ((n : ℚ) * h + l0, (n : ℚ) * l + h0, (n : ℚ) * s + s0)

/-- A code of level `r` lifted to level `r + k`. -/
def liftK (r : ℕ) : (k : ℕ) → PT β r → PT β (r + k)
  | 0, c => c
  | k + 1, c => lift T.P (r + k) (liftK r k c)

/-- **The logarithm of a code that depends on the upper logarithms**: `b^d = ∏ wₖ^(d Gₖ) · q` with `q` a
monomial, checked, so `d log b = Σ d Gₖ log wₖ + log q + 2πi j`; the integer `j` from balls for the
imaginary parts. -/
def logDepData (c : PT β T.r) : Option (List ℤ × ℕ × PT β T.r × ℤ) := do
  let b ← downTo T.P T.r1 T.logW.length c
  let G ← T.depRel b
  let d : ℕ := G.foldr (fun g m ↦ Nat.lcm g.den m) 1
  let nG : List ℤ := G.map fun g ↦ (g * (d : ℚ)).num
  let q1 := (ops T.P T.r1).O.mul (CodeEval.zpowC (ops T.P T.r1).O b d) (T.prodLogs nG 0)
  let q : PT β T.r := T.liftK T.r1 T.logW.length q1
  let (_, _, ns, σ) ← T.logMonoData q
  let y ← T.imSum ns T.expB
  -- the balls
  guard (T.codeWf T.r1 b && T.logL.all (T.codeWf T.r1) && T.upL.all (T.codeWf T.r0) &&
    T.expB.all fun v ↦ (T.coordsOf (T.ofCoords v)).isSome)
  let (bl, bh, bs) ← T.logImCode b
  let (pl, ph, ps) ← T.partsIm nG 0
  let j ← intIn (d * bl - ph - y) (d * bh - pl - y) (d * bs - ps - σ)
  return (nG, d, q, j)

/-- **The logarithm of a code that depends on the upper logarithms**, from `logDepData`:
`log b = (Σ d Gₖ log wₖ + log q + 2πi j) / d`. -/
def logDep (c : PT β T.r) : Option (PT β T.r) := do
  let (nG, d, q, j) ← T.logDepData c
  let M ← T.logMono q
  let O := (ops T.P T.r).O
  let Pc ← if j = 0 then some O.zero else if T.pi then
    some (O.mul (cst T.P T.r (2 * j)) (gen T.P T.r T.logB.length)) else none
  return O.mul (cst T.P T.r (1 / d)) (O.add (T.linLogs nG 0) (O.add M Pc))

/-- The code of `log z`, given the code of `z` (if any): the upper logarithms, the logarithms of
monomials, rationals among them, and logarithms that depend on earlier ones (`logDep`). -/
def codeLog (oc : Option (PT β T.r)) : Option (PT β T.r) :=
  ((oc.bind T.logParam).orElse fun _ ↦ oc.bind T.logMono).orElse fun _ ↦ oc.bind T.logDep

/-- `uᵖ` for `q = p/n`, if `uⁿ = b` and `n log u = log b`, which balls for the imaginary parts show (`intIn`
finds `0`). -/
def nestChk (b : β) (q : ℚ) (u : β) : Option β :=
  if T.P.O.isZero (T.P.O.add (CodeEval.zpowC T.P.O u q.den) (T.P.O.neg b)) ∧ (T.coordsOf u).isSome then
    match logIm (T.cNum u) 2, logIm (T.cNum b) 2 with
    | some (ul, uh, us), some (bl, bh, bs) =>
      if intIn (q.den * ul - bh) (q.den * uh - bl) (q.den * us - bs) = some 0 then
        some (CodeEval.zpowC T.P.O u q.num) else none
    | _, _ => none
  else none

/-- **A root `exp (q log b)` of an element `b ≠ 0` of `C`, in `C`**: `uᵖ` for `q = p/n`, `u` one of the
generators of `C` that are roots of elements, or else a root in `C` of `yⁿ − b` (`cRoots`, unproved), that
passes `nestChk`; the factoring only while `n` times the degree of `C` is at most `16`. -/
def nestedRoot (b : β) (q : ℚ) : Option β :=
  -- factoring `yⁿ − b` costs much over a large field: up to degree 16 over `ℚ` in all
  if T.P.O.isZero b ∨ (T.coordsOf b).isNone then none else
  -- the generators that are roots `θ` of degree `m` with `q`'s denominator dividing `m`, as `θ^(m / den q)`
  ((T.xg.filterMap fun g ↦ if q.den ∣ g.1 then some (CodeEval.zpowC T.P.O g.2.1 ((g.1 / q.den : ℕ) : ℤ)) else none).findSome?
    (T.nestChk b q)).orElse fun _ ↦
    if 16 < T.dim * q.den then none else
    (T.P.cRoots (T.P.O.neg b :: GPoly.monomial T.P.O (q.den - 1) T.P.O.one)).findSome? (T.nestChk b q)

/-- `exp (q log z)` from the code of `z`, if `z` lies in `C` and `q` is a rational that is not an
integer (`nestedRoot`). -/
def nestedOf (oc : Option (PT β T.r)) (q : QI) : Option (PT β T.r) :=
  if q.2 = 0 ∧ q.1.den ≠ 1 then do
    let c ← oc
    let b ← down T.P _ c
    let u ← T.nestedRoot b q.1
    return up T.P _ u
  else none

/-- The code of `exp z`: a root of an element of `C` (`nestedOf`, given the code of `w` for `z = q log w`),
or `codeExp`. -/
def codeExpN (z : CExpr) (cz : Option (PT β T.r)) (nest : Option (Option (PT β T.r) × QI)) :
    Option (PT β T.r) :=
  (nest.bind fun p ↦ T.nestedOf p.1 p.2).orElse fun _ ↦ T.codeExp z cz

/-- **The code of an expression in the tower**: rationals, field operations, roots `exp (log a · q)`,
exponentials of integer combinations of the exponents (`codeExp`), and logarithms of monomials and
upper logarithms (`codeLog`). Nothing for anything else. -/
def code : CExpr → Option (PT β T.r)
  | .num q => if q.2 = 0 then some (cst T.P _ q.1) else
    T.imag.map fun ι ↦ (ops T.P _).O.add (cst T.P _ q.1) ((ops T.P _).O.mul (cst T.P _ q.2) (up T.P _ ι))
  | .add a b => do return (ops T.P _).O.add (← code a) (← code b)
  | .mul a b => do return (ops T.P _).O.mul (← code a) (← code b)
  | .neg a => do return (ops T.P _).O.neg (← code a)
  | .inv a => do return (ops T.P _).O.inv (← code a)
  -- a root of a rational needs no code of its exponent (whose logarithm may be costly to look for)
  | .exp z => T.codeExpN z (if (match z with | .mul (.log (.num a)) (.num q) => a.2 == 0 && q.2 == 0 | _ => false)
      then none else code z) (match z with
      | .mul (.log (.num _)) (.num _) => none
      | .mul (.log w) (.num q) => some (code w, q)
      | _ => none)
  | .log z => T.codeLog (code z)

/-- The code of an expression in `C(a₁, …, a_n)`, for `n` the number of parameters. Programs that
run the integrator over the tower can use it with a literal `n`, so that compiling them does not
compute the tower. -/
def codeIn (n : ℕ) (e : CExpr) : Option (PT β n) :=
  if h : T.r = n then (T.code e).map fun c ↦ h ▸ c else none

/-- A code with a literal number of parameters is a code. -/
theorem isSome_of_codeIn {n : ℕ} {e : CExpr} (h : (T.codeIn n e).isSome = true) :
    (T.code e).isSome = true := by
  unfold codeIn at h
  split at h
  · simpa using h
  · simp at h

end Tower

/-! ### Building a tower for given expressions -/

/-- The roots `(a, q)` of rationals, `exp (log a · q)`. -/
def rootsIn : CExpr → List (ℚ × ℚ)
  | .num _ => []
  | .add a b | .mul a b => rootsIn a ++ rootsIn b
  | .neg a | .inv a | .log a => rootsIn a
  | .exp (.mul (.log (.num a)) (.num q)) => if a.2 = 0 ∧ q.2 = 0 then [(a.1, q.1)] else []
  | .exp a => rootsIn a

/-- A number with an imaginary part, outside roots. -/
def hasImag : CExpr → Bool
  | .num q => q.2 != 0
  | .add a b | .mul a b => hasImag a || hasImag b
  | .neg a | .inv a | .log a => hasImag a
  | .exp (.mul (.log (.num a)) (.num q)) => !(a.2 == 0 && q.2 == 0)
  | .exp a => hasImag a

/-- A root `exp (log a · q)` of a rational, `q` rational. -/
def isRootPat : CExpr → Bool
  | .exp (.mul (.log (.num a)) (.num q)) => a.2 == 0 && q.2 == 0
  | _ => false

/-- The arguments of the logarithms of rationals, outside roots. -/
def logArgs : CExpr → List ℚ
  | .num _ => []
  | .add a b | .mul a b => logArgs a ++ logArgs b
  | .neg a | .inv a => logArgs a
  | .exp a => if isRootPat (.exp a) then [] else logArgs a
  | .log (.num q) => if q.2 = 0 then [q.1] else []
  | .log a => logArgs a

/-- The arguments of the logarithms that are not rationals. -/
def logArgsGen : CExpr → List CExpr
  | .num _ => []
  | .add a b | .mul a b => logArgsGen a ++ logArgsGen b
  -- the logarithm in a root `exp (q log w)` is not looked for: the root is a root of the field
  | .exp a => match h : a with
    | .mul (.log w) (.num q) => if q.2 = 0 ∧ q.1.den ≠ 1 then logArgsGen w else logArgsGen (.mul (.log w) (.num q))
    | _ => logArgsGen a
  | .neg a | .inv a => logArgsGen a
  | .log (.num q) => if q.2 = 0 then [] else [.num q]
  | .log a => a :: logArgsGen a
termination_by e => sizeOf e

/-- The arguments of the exponentials that are not roots. -/
def expArgs : CExpr → List CExpr
  | .num _ => []
  | .add a b | .mul a b => expArgs a ++ expArgs b
  | .neg a | .inv a | .log a => expArgs a
  -- a root `exp (q log w)` is a root of the field, not an exponential
  | .exp a => if isRootPat (.exp a) then [] else match h : a with
    | .mul (.log w) (.num q) => if q.2 = 0 ∧ q.1.den ≠ 1 then expArgs w else
        .mul (.log w) (.num q) :: expArgs (.mul (.log w) (.num q))
    | _ => a :: expArgs a
termination_by e => sizeOf e

/-- The root of `C` for the expressions: one rational `a` and the least common denominator `n`. -/
def rootFor (es : List CExpr) : Option (ℚ × ℕ) :=
  match (es.flatMap rootsIn).filter (·.2.den != 1) with
  | [] => none
  | (a, q) :: rs => some (a, (rs.filter (·.1 == a)).foldl (fun n r ↦ Nat.lcm n r.2.den) q.den)

/-- The largest `c` with `cᵏ ≤ b`, by bisection on `[lo, hi)`. -/
def iroot (b k : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, lo, _ => lo
  | fuel + 1, lo, hi =>
    if hi ≤ lo + 1 then lo else
    let m := (lo + hi) / 2
    if m ^ k ≤ b then iroot b k fuel m hi else iroot b k fuel lo m

/-- `c` with `b = cᵏ` for the largest such `k` (unproved; the exponents found with it are checked). -/
def primRoot (b : ℕ) : ℕ :=
  ((List.range (Nat.log2 b + 1)).reverse.filterMap fun k ↦
    if k < 2 then none else
    let c := iroot b k (Nat.log2 b + 2) 0 (b + 1)
    if c ^ k = b then some c else none).headD b

/-- A root of the field of constants, `exp (log b / n)`, with `b = Σ q ∏ θⱼ^kⱼ` written in the roots before it
(`θ₀` the one just before, `kⱼ` the `j`-th exponent; missing exponents are `0`). -/
structure RStep where
  rad : List (ℚ × List ℕ)
  n : ℕ
  deriving DecidableEq, Repr

/-- The root `a^(1/n)` of a rational. -/
def RStep.ofQ (a : ℚ) (n : ℕ) : RStep := ⟨[(a, [])], n⟩

/-- The radicand, when it is written as a rational. -/
def RStep.ratQ? (r : RStep) : Option ℚ :=
  match r.rad with
  | [(a, [])] => some a
  | _ => none

/-- The roots of `C` for the expressions, as rationals with their degrees: `i` as a root of `−1` when a number
has an imaginary part; for the positive radicands, the roots `b^(1/n)` of a coprime base
`b` of them, perfect powers reduced (`√4 = 2`), with `n` the least common denominator of the exponents that
the radicands' roots need (`n = 1` too, so that `rootProd` finds `b`); for
each negative radicand `a`, `a^(1/n)` with `n` the least common denominator of its exponents. -/
def rootsForQ (es : List CExpr) : List (ℚ × ℕ) :=
  let rs := (es.flatMap rootsIn).filter (·.2.den != 1) ++ if es.any hasImag then [(-1, 1 / 2)] else []
  let pos := rs.filter (0 < ·.1)
  let B := (coprimeBase (pos.flatMap fun r ↦ [r.1.num.natAbs, r.1.den])).map primRoot
  let es' := pos.filterMap fun r ↦ (ratExps B r.1).map fun e ↦ e.map fun ej ↦ r.2 * ej
  let base := (List.range B.length).map fun j ↦
    ((B.getD j 0 : ℚ), es'.foldl (fun n e ↦ Nat.lcm n (e.getD j 0).den) 1)
  let neg := rs.filter (·.1 < 0)
  base ++ (neg.map (·.1)).dedup.map fun a ↦ (a, (neg.filter (·.1 == a)).foldl (fun n r ↦ Nat.lcm n r.2.den) 1)

/-- The roots `exp (q log w)` with `w` not a number and `q` not an integer. -/
def nestIn : CExpr → List (CExpr × ℚ)
  | .num _ => []
  | .add a b | .mul a b => nestIn a ++ nestIn b
  | .neg a | .inv a | .log a => nestIn a
  | .exp (.mul (.log (.num _)) (.num _)) => []
  | .exp (.mul (.log w) (.num q)) => if q.2 = 0 ∧ q.1.den ≠ 1 then (w, q.1) :: nestIn w else nestIn w
  | .exp a => nestIn a

/-- The sum of two lists of exponents. -/
def addExps : List ℕ → List ℕ → List ℕ
  | [], e => e
  | e, [] => e
  | a :: e, b :: f => (a + b) :: addExps e f

/-- `w` as `Σ q ∏ θⱼ^kⱼ` in the rational roots `L` (`θⱼ = exp (log aⱼ / nⱼ)`), if it is a sum of products of
rationals and of powers of the roots of `L`. -/
def radOf (L : List (ℚ × ℕ)) : CExpr → Option (List (ℚ × List ℕ))
  | .num a => if a.2 = 0 then some [(a.1, [])] else none
  | .add a b => do return (← radOf L a) ++ (← radOf L b)
  | .neg a => do return (← radOf L a).map fun t ↦ (-t.1, t.2)
  | .mul a b => do
    let x ← radOf L a
    let y ← radOf L b
    return x.flatMap fun s ↦ y.map fun t ↦ (s.1 * t.1, addExps s.2 t.2)
  | .exp (.mul (.log (.num a)) (.num q)) =>
    if a.2 = 0 ∧ q.2 = 0 then
      if q.1.den = 1 ∧ a.1 ≠ 0 then some [(a.1 ^ q.1.num, [])] else
      ((List.range L.length).find? fun j ↦ (L.getD j (0, 0)).1 = a.1 ∧
          (q.1 * (L.getD j (0, 0)).2).den = 1 ∧ 0 ≤ q.1).map fun j ↦
        [(1, List.replicate j 0 ++ [(q.1 * (L.getD j (0, 0)).2).num.toNat])]
    else none
  | _ => none

/-- `w` as `Σ q ∏ θⱼ^kⱼ` in the rational roots `L` (slots `0, …, |L| − 1`) and the roots `irr` above them (slot
`|L| + i` for the `i`-th, given by its radicand in these slots and its degree), if it is a sum of products of rationals
and of powers of these roots. -/
def radOfS (L : List (ℚ × ℕ)) (irr : List (List (ℚ × List ℕ) × ℕ)) : CExpr → Option (List (ℚ × List ℕ))
  | .num a => if a.2 = 0 then some [(a.1, [])] else none
  | .add a b => do return (← radOfS L irr a) ++ (← radOfS L irr b)
  | .neg a => do return (← radOfS L irr a).map fun t ↦ (-t.1, t.2)
  | .mul a b => do
    let x ← radOfS L irr a
    let y ← radOfS L irr b
    return x.flatMap fun s ↦ y.map fun t ↦ (s.1 * t.1, addExps s.2 t.2)
  | .exp (.mul (.log (.num a)) (.num q)) => radOf L (.exp (.mul (.log (.num a)) (.num q)))
  | .exp (.mul (.log w) (.num q)) => do
    if q.2 ≠ 0 ∨ q.1 < 0 then none
    let r ← radOfS L irr w
    let i ← (List.range irr.length).find? fun i ↦ (irr.getD i ([], 1)).1 = r ∧ (q.1 * (irr.getD i ([], 1)).2).den = 1
    return [(1, List.replicate (L.length + i) 0 ++ [(q.1 * (irr.getD i ([], 1)).2).num.toNat])]
  | _ => none

/-- One round: the radicands `w` of `exp (q log w)` that `radOfS` writes in the roots so far and that are not yet
roots, with `n` the least common denominator of their `q`. -/
def nestRound (L : List (ℚ × ℕ)) (ps : List (CExpr × ℚ)) (irr : List (List (ℚ × List ℕ) × ℕ)) :
    List (List (ℚ × List ℕ) × ℕ) :=
  let ns := ps.filterMap fun t ↦ (radOfS L irr t.1).map fun r ↦ (r, t.2)
  let ws := ((ns.map (·.1)).dedup).filter fun w ↦ !(irr.any (·.1 == w))
  irr ++ ws.map fun w ↦ (w, (ns.filter (·.1 == w)).foldl (fun n t ↦ Nat.lcm n t.2.den) 1)

/-- Rounds of `nestRound`, one for each level of nesting at most. -/
def nestRounds (L : List (ℚ × ℕ)) (ps : List (CExpr × ℚ)) : ℕ → List (List (ℚ × List ℕ) × ℕ) → List (List (ℚ × List ℕ) × ℕ)
  | 0, irr => irr
  | k + 1, irr => let irr' := nestRound L ps irr; if irr'.length = irr.length then irr else nestRounds L ps k irr'

/-- **The roots of `C` for the expressions**: those of `rootsForQ`, and above them, for each `exp (q log w)` with `w`
written in the roots below (`radOfS`, nested to any depth), `w^(1/n)`, `n` the least common denominator of its `q`.
The `i`-th of them reads its radicand from the `i` roots just below it, then the rational roots. -/
def rootsFor (es : List CExpr) : List RStep :=
  let L := rootsForQ es
  let p := L.length
  let ps := es.flatMap nestIn
  let irr := nestRounds L ps ps.length []
  let steps := (List.range irr.length).map fun i ↦
    let t := irr.getD i ([], 1)
    (⟨t.1.map (fun m ↦ (m.1, (List.range i).map (fun k ↦ m.2.getD (p + i - 1 - k) 0) ++ (List.range p).map
      (fun j ↦ m.2.getD j 0))), t.2⟩ : RStep)
  steps.reverse ++ L.map fun t ↦ RStep.ofQ t.1 t.2

/-- The tower for the expressions `es`, with the rationals `extra` in the base and `πi` if `pi`. -/
def mkTowerWith (P : RischOps β) (coords : β → List ℚ) (ofCoords : List ℚ → β) (dim : ℕ)
    (roots : List (ℚ × ℕ × β)) (imag : Option β) (xg : List (ℕ × β × CSeq)) (extra : List ℚ) (pi : Bool)
    (es : List CExpr) : Tower β :=
  let T0 : Tower β := ⟨P, ofCoords, dim, roots, imag, xg,
    coprimeBase ((es.flatMap logArgs ++ extra).flatMap fun c ↦ [c.num.natAbs, c.den]),
    (es.flatMap logArgs).any (· < 0) || pi, [], [], []⟩
  -- the exponents in `C`
  let vs := (es.flatMap expArgs).filterMap fun z ↦ do
    let c ← T0.code z
    let b ← down P _ c
    return pad dim (coords b)
  let T1 : Tower β := { T0 with expB := zBasis dim vs, upB := [], logW := [] }
  -- the other exponents
  let us : List (PT β T1.r0) := (es.flatMap expArgs).filterMap fun z ↦ do
    let c ← T1.code z
    match down P _ c with
    | some _ => none
    | none => some c
  -- a basis modulo the exponents below, with the coordinates of each exponent
  let E0 := T1.flatE
  let st := us.foldl (fun (st : List (PT β T1.r0) × List (List ℚ)) u ↦
      match relQ P T1.r0 (E0 ++ st.1) u with
      | some q => (st.1, st.2 ++ [q.drop E0.length])
      | none => (st.1 ++ [u], st.2 ++ [(List.range st.1.length).map (fun _ ↦ 0) ++ [1]])) ([], [])
  let k := st.1.length
  let T2 : Tower β :=
    { T1 with upB := (zBasis k (st.2.map (pad k))).map fun row ↦ combo P T1.r0 row st.1, logW := [] }
  -- the arguments of new logarithms, outside `C`, each kept if it is independent of those before
  let ls : List (PT β T2.r1) := (es.flatMap logArgsGen).filterMap fun z ↦ do
    let c ← T2.code z
    match down P _ c with
    | some _ => none
    | none =>
      -- a monomial in the exponential parameters `exp βₖ` alone is never new (`logMono`)
      match monoExps P _ c with
      | some e =>
        if (List.range e.length).all (fun i ↦ decide (T2.np ≤ i ∧ i < T2.r0) || e.getD i 0 == 0) then none
        else some c
      | none => some c
  let ws := ls.foldl (fun ws c ↦ if logsOk P T2.np T2.r1 (ws ++ [c]) then ws ++ [c] else ws) []
  { T2 with logW := ws }

/-- What the logarithms of monomials need in addition: rationals for the base, and `πi`. -/
def mkExtra (P : RischOps β) (coords : β → List ℚ) (ofCoords : List ℚ → β) (dim : ℕ)
    (roots : List (ℚ × ℕ × β)) (imag : Option β) (xg : List (ℕ × β × CSeq)) (es : List CExpr) : List ℚ × Bool :=
  let T := mkTowerWith P coords ofCoords dim roots imag xg [] false es
  let cs := (es.flatMap logArgsGen).filterMap T.code
  -- the balls of `logDepData` cost: only where `codeLog` gets there
  let dep := cs.filterMap fun c ↦
    if (T.logParam c).isSome || (T.logMonoData c).isSome then none else T.logDepData c
  let parts := cs.filterMap T.logMonoData ++ dep.filterMap fun x ↦ T.logMonoData x.2.2.1
  let extra := parts.flatMap fun p ↦ |p.1| ::
    (List.zip p.2.1 roots).filterMap fun t ↦ if t.1 = 0 then none else some |t.2.1|
  let needPi := parts.any (fun p ↦ p.2.2.2 != 0) || dep.any fun x ↦ x.2.2.2 != 0
  if extra.all (fun x ↦ (ratExps T.logB x).isSome) && (!needPi || T.pi) then ([], false)
  else (extra, T.pi || needPi)

/-- **The tower for the expressions `es`** over `C` with procedures `P`, coordinates `coords` and root
roots `roots`, with what the logarithms of monomials need (`mkExtra`). -/
def mkTowerX (P : RischOps β) (coords : β → List ℚ) (ofCoords : List ℚ → β) (dim : ℕ)
    (roots : List (ℚ × ℕ × β)) (imag : Option β) (xg : List (ℕ × β × CSeq)) (es : List CExpr) : Tower β :=
  let x := mkExtra P coords ofCoords dim roots imag xg es
  mkTowerWith P coords ofCoords dim roots imag xg x.1 x.2 es

/-- The tower for the expressions `es`, over `C` with the roots `roots`. -/
def mkTower (P : RischOps β) (coords : β → List ℚ) (ofCoords : List ℚ → β) (dim : ℕ)
    (roots : List (ℚ × ℕ × β)) (imag : Option β) (es : List CExpr) : Tower β :=
  mkTowerX P coords ofCoords dim roots imag [] es

section
variable (P : RischOps β) (coords : β → List ℚ) (ofCoords : List ℚ → β) (dim : ℕ)
  (roots : List (ℚ × ℕ × β)) (imag : Option β) (es : List CExpr)
@[simp] lemma mkTower_P : (mkTower P coords ofCoords dim roots imag es).P = P := rfl
@[simp] lemma mkTower_ofCoords : (mkTower P coords ofCoords dim roots imag es).ofCoords = ofCoords := rfl
@[simp] lemma mkTower_dim : (mkTower P coords ofCoords dim roots imag es).dim = dim := rfl
@[simp] lemma mkTower_roots : (mkTower P coords ofCoords dim roots imag es).roots = roots := rfl
@[simp] lemma mkTower_imag : (mkTower P coords ofCoords dim roots imag es).imag = imag := rfl
@[simp] lemma mkTower_xg : (mkTower P coords ofCoords dim roots imag es).xg = [] := rfl
@[simp] lemma mkTowerX_roots (xg : List (ℕ × β × CSeq)) : (mkTowerX P coords ofCoords dim roots imag xg es).roots = roots := rfl
@[simp] lemma mkTowerX_imag (xg : List (ℕ × β × CSeq)) : (mkTowerX P coords ofCoords dim roots imag xg es).imag = imag := rfl
@[simp] lemma mkTowerX_xg (xg : List (ℕ × β × CSeq)) : (mkTowerX P coords ofCoords dim roots imag xg es).xg = xg := rfl
end

/-- The tower over `ℚ`. -/
def towerQ (es : List CExpr) : Tower ℚ := mkTower ratOps (fun q ↦ [q]) (fun v ↦ v.getD 0 0) 1 [] none es

end VerifiedRisch.CTower
