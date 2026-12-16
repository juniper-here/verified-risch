import VerifiedRisch.R2InfLoop
import VerifiedRisch.KtCode
import VerifiedRisch.Spec
import VerifiedRisch.ConstRoots

/-!
# The parametric Risch equation on a curve over `K(t)` (milestone 2, step 7): the code

For `t` a primitive (`t′ = η`) or an exponential (`t′ = η t`) over `K`, `f = fa / fq ∈ K(t)` and
`gₘ ∈ L`, `rdeT` looks for all `Z ∈ L` and constants `cₘ` with `Z′ + f Z = Σ cₘ gₘ`
(Bronstein 1990, Props. 3.3–3.7):

* the `gₘ` in the integral basis `w` over a common denominator `H ∈ K[t]` (`toW`, `lcmP`);
* the denominator of `Z`. At a place over a normal `p ∤ fq`, or with `p² ∣ fq`, a pole of `Z`
  is bounded by `H`'s, one order lower, so `D = gcd(H₀, H₀ᵗ) = H₀ / rad(H₀)` covers it (`H₀` is
  `H` without its factor `t^k` at exponential levels), found without factoring. At a simple
  pole `p ∥ fq` the order can also be `r z`, `r` the ramification index and `z` a nonnegative
  rational root of the indicial norm `N(z) = Norm(fa − z fq′ mod p)`; `Bi` bounds them
  (`ratRootBound`), and `F^Bi` covers them (`F` the part of `fq` prime to `t`). At `t`
  (exponential levels) the order is `μ`;
* `Z = Y / Q`, `Q = D F^Bi t^μ`: `H fq Y′ + (H fa − fq (H/D) D′ − Bi H (fq/F) F′ − μ η H fq) Y
  = Σ cₘ fq Q Aₘ` with `Y` integral, solved by `infPrde` for weighted degree `≤ N + deg Q`.

The bounds (`rdeBounds`): let `w(g)` be the weighted degree at infinity of the `gₘ` (`wdegEl`).
* Primitive `t` (Prop. 3.5): either `w(Z) ≤ max(0, w(g) + 1)` or `w(Z) = −c` for
  `a = c η − v′`, `a` the coefficient of `t⁻¹` in `f` at infinity (`coefM1`); `c` from `K`'s
  `prde 0 [a, η]` (`primK`).
* Exponential `t` (Prop. 3.4): at infinity, either `w(Z) ≤ max(0, w(g))` or the leading
  coefficient `c` of `Z` solves `c′ + (s η + f(∞)) c = 0`, `s` the order. Taking norms from
  the residue field down to `K`, `n (−f(∞)) = v′/v + n s η` for some `v ∈ K`, `n ≠ 0`. `K`'s
  log-derivative test (`logDerivRel (−f(∞)) [η]`) finds `s = q/n` (unique: two would make `η` a
  log-derivative over `K̄` and `t` algebraic). So `w(Z) ≤ max(0, w(g), ⌈s⌉ + 1)`; the same at
  `t = 0` with `f(0)` gives `μ ≤ max(v_t(H), ⌈−s₀⌉ + 1)` (`μ = v_t(H)` when `t ∣ fq`); the
  `+ 1` covers ramified places, where the order is `s` plus a fraction.

Returns `Q` and the state of `infPrde` (`Z = (Σ yᵢ wᵢ) / Q`). No proofs yet.
-/

namespace VerifiedRisch.R2

open GPoly Ech

variable {α : Type*} (O : COps α) (n : ℕ) (fs : Row α)

/-- `f = fa / fq` in lowest terms, `fq` monic, and `F`, the part of `fq` prime to `t` at
exponential levels (all of `fq` otherwise). -/
def fracF (exp : Bool) (fr : GPoly α × GPoly α) : GPoly α × GPoly α × GPoly α :=
  let r := normFrac O fr
  (r.1, r.2, if exp then (GPoly.splitX O r.2).2 else r.2)

/-- **The parametric Risch equation on the curve**, for the bounds `N` (at infinity), `μ` (at
`t`, exponential levels) and `Bi` (at the poles of `f`). -/
def rdeT (prdeR : α → List (List α) → List (List α) × List (List α)) (exp : Bool) (η : α)
    (o : Ord α) (e : List ℤ) (fr : GPoly α × GPoly α) (gs : List (El α)) (N : ℤ) (μ Bi : ℕ) :
    GPoly α × ISt α :=
  let w := ktW O exp η
  let EM := derivMat O n fs w o
  let ff := fracF O exp fr
  let fa := ff.1
  let fq := ff.2.1
  let F := ff.2.2
  let qs := gs.map (toW O n o)
  let H := qs.foldl (fun h q ↦ lcmP O h q.1) [O.one]
  let As := qs.map fun q ↦ rSmul O (GPoly.div O H q.1) q.2
  let H0 := if exp then (GPoly.splitX O H).2 else H
  let D := GPoly.gcd O H0 (GPoly.derivX O H0)
  let Q0 := GPoly.mul O D (gpow O F Bi)
  let Q := if exp then GPoly.mul O Q0 (GPoly.monomial O μ O.one) else Q0
  let Hq := GPoly.mul O H fq
  let b := GPoly.sub O (GPoly.mul O H fa) (GPoly.add O
    (GPoly.mul O (GPoly.mul O fq (GPoly.div O H D)) (GPoly.derivT O w D)) (GPoly.add O
    (GPoly.mul O (GPoly.mul O [O.natCast Bi] (GPoly.mul O H (GPoly.div O fq F)))
      (GPoly.derivT O w F))
    (GPoly.mul O Hq [O.mul (O.natCast μ) (ktW1 O exp η)])))
  (Q, infPrde O n prdeR (ktW0 O exp η) (ktW1 O exp η) EM e (GPoly.trim O Hq) (GPoly.trim O b)
    (As.map (rSmul O (GPoly.mul O fq Q))) (N + degZ O Q))

/-- The weighted degree at infinity of `c w⃗ / h`: `max (deg cᵢ − eᵢ) − deg h`, at least `0`. -/
def wdegEl (e : List ℤ) (q : GPoly α × Row α) : ℤ :=
  (List.range n).foldl (fun m i ↦ if degZ O (ent i q.2) < 0 then m
    else max m (degZ O (ent i q.2) - e.getD i 0 - degZ O q.1)) 0

/-- `s = q/n` from a relation `n (−f) = v′/v + q η` found by `K`'s log-derivative test. -/
def expS (P : RischOps α) (f η : α) : Option ℚ :=
  (P.logDerivRel (P.O.neg f) [η]).map fun r ↦ r.2.1.headD 0 / (r.1 : ℚ)

/-- An upper bound on the nonnegative rational roots of `p`, rounded up. -/
def ratRootBound (P : RischOps α) (p : GPoly α) : ℕ :=
  ((P.ratRoots (constPart P.O p.length p)).map fun r ↦ (⌈r⌉).toNat).foldr max 0

/-- The coefficient of `t⁻¹` in `fa / fq` at infinity (`fq` monic). -/
def coefM1 (fa fq : GPoly α) : α :=
  let r := GPoly.trim O (GPoly.divMod O fa fq).2
  if 0 < degZ O fq ∧ degZ O r = degZ O fq - 1 then lcP O r else O.zero

/-- The rational `c` with `a = c η − v′` for some `v ∈ K` (Bronstein 1990, Prop. 3.5: `κ(a)` at a
primitive level `t′ = η`), from `prde 0 [a, η]`; unique, since `η ∉ K′`. The constant solutions
are found over all the constants (`constNull`), as `v` may need irrational ones even when `c` is
rational; `c` is then the rational root of `c₀ X + c₁`, if any. -/
def primK (P : RischOps α) (η a : α) : Option ℚ :=
  let r := P.prde P.O.zero [a, η]
  match (constNull P.O (2 + r.1.length) r.2).find? fun v ↦ !P.O.isZero (v.getD 0 P.O.zero) with
  | some v => (P.ratRoots [v.getD 1 P.O.zero, v.getD 0 P.O.zero]).head?
  | none => none

/-- **The bounds** `N` (weighted degree of `Z` at infinity), `μ` (order of the pole at `t`,
exponential levels) and `Bi` (at the poles of `f`). -/
def rdeBounds (P : RischOps α) (exp : Bool) (η : α) (o : Ord α) (e : List ℤ)
    (fr : GPoly α × GPoly α) (gs : List (El α)) : ℤ × ℕ × ℕ :=
  let O := P.O
  let ff := fracF O exp fr
  let fa := ff.1
  let fq := ff.2.1
  let qs := gs.map (toW O n o)
  let wg := qs.foldl (fun m q ↦ max m (wdegEl O n e q)) 0
  let H := qs.foldl (fun h q ↦ lcmP O h q.1) [O.one]
  let Bi := ratRootBound P (indNorm O ff.2.2 fa (GPoly.derivT O (ktW O exp η) fq))
  if exp then
    let fInf := if degZ O fa = degZ O fq then lcP O fa else O.zero
    let f0 := if (GPoly.splitX O fq).1 = 0 then O.mul (fa.headD O.zero) (O.inv (fq.headD O.one))
      else O.zero
    let sI := (expS P fInf η).getD 0
    let s0 := (expS P f0 η).getD 0
    (max wg (if 0 < sI then ⌈sI⌉ + 1 else 0),
      max (GPoly.splitX O H).1 (if s0 < 0 then (⌈-s0⌉ + 1).toNat else 0), Bi)
  else
    let a := coefM1 O fa fq
    let c := if O.isZero a then 0 else match primK P η a with
      | some r => ⌈-r⌉
      | none => 0
    (max (wg + 1) c, 0, Bi)

/-- **The parametric Risch equation on the curve**, with the bounds of `rdeBounds`. -/
def rdeAuto (P : RischOps α) (prdeR : α → List (List α) → List (List α) × List (List α))
    (exp : Bool) (η : α) (o : Ord α) (e : List ℤ) (fr : GPoly α × GPoly α) (gs : List (El α)) :
    GPoly α × ISt α :=
  let B := rdeBounds n P exp η o e fr gs
  rdeT P.O n fs prdeR exp η o e fr gs B.1 B.2.1 B.2.2

end VerifiedRisch.R2
