import VerifiedRisch.R2InfLoop
import VerifiedRisch.KtCode
import VerifiedRisch.Spec

/-!
# The parametric Risch equation on a curve over `K(t)` (milestone 2, step 7): the code

For `t` a primitive (`t′ = η`) or an exponential (`t′ = η t`) over `K`, `f ∈ K` and `gₘ ∈ L`,
`rdeT` looks for all `Z ∈ L` and constants `cₘ` with `Z′ + f Z = Σ cₘ gₘ`:

* the `gₘ` in the integral basis `w` over a common denominator `H ∈ K[t]` (`toW`, `lcmP`);
* the denominator of `Z`: `f` has no finite pole, so at a place over a normal `p` (every `p` but
  `t` at an exponential level) a pole of order `m` of `Z` gives one of order `m + e` of `Z′ + f Z`
  (`e` the ramification index), so `Z D` is integral for `D = gcd(H₀, H₀ᵗ)` (`H₀` is `H` without
  its factor `t^k`, `H₀ᵗ` its derivative in `t`); this is `H₀ / rad(H₀)`, found without factoring.
  At `t` (exponential levels) the order is the input `μ` for now (Bronstein's Prop. 3.4 (iii),
  a Risch equation at `t = 0`, is still to do);
* `Z = Y / Q`, `Q = D t^μ`: `H Y′ + (H f − (H/D) D′ − μ η H) Y = Σ cₘ Q Aₘ` with `Y` integral,
  solved by `infPrde` for weighted degree `≤ N + deg Q`, `N` a bound on the weighted degree of
  `Z` (`rdeT` takes `N` and `μ`; `rdeAuto` computes them).

The bounds (`rdeBounds`, Bronstein 1990, Props. 3.4 and 3.5, with `f ∈ K`): let `w(g)` be the
weighted degree at infinity of the `gₘ` (`wdegEl`).
* Primitive `t`: the coefficient of `t⁻¹` in `f` at the places over infinity is `0`, so
  `w(Z) ≤ max(0, w(g) + 1)`.
* Exponential `t`: either the order of `Z` is at least `min(0, γ)` at a special place, or the
  leading coefficient `c` of `Z` there solves `c′ + (s η + f) c = 0`, `s` the order. Taking norms
  from the residue field down to `K`, `n (−f) = v′/v + n s η` for some `v ∈ K`, `n ≠ 0`. `K`'s
  log-derivative test (`logDerivRel (−f) [η]`) finds `s = q/n` (unique: two would make `η` a
  log-derivative over `K̄` and `t` algebraic). So `w(Z) ≤ max(0, w(g), ⌈s⌉ + 1)` and
  `μ ≤ max(v_t(H), ⌈−s⌉ + 1)`; the `+ 1` covers ramified places, where the order is `s` plus a
  fraction.

Returns `Q` and the state of `infPrde` (`Z = (Σ yᵢ wᵢ) / Q`). No proofs yet.
-/

namespace VerifiedRisch.R2

open GPoly Ech

variable {α : Type*} (O : COps α) (n : ℕ) (fs : Row α)

/-- **The parametric Risch equation on the curve**, for the bounds `N` (at infinity) and `μ`
(at `t`, exponential levels). -/
def rdeT (prdeR : α → List (List α) → List (List α) × List (List α)) (exp : Bool) (η : α)
    (o : Ord α) (e : List ℤ) (f : α) (gs : List (El α)) (N : ℤ) (μ : ℕ) : GPoly α × ISt α :=
  let w := ktW O exp η
  let EM := derivMat O n fs w o
  let qs := gs.map (toW O n o)
  let H := qs.foldl (fun h q ↦ lcmP O h q.1) [O.one]
  let As := qs.map fun q ↦ rSmul O (GPoly.div O H q.1) q.2
  let H0 := if exp then (GPoly.splitX O H).2 else H
  let D := GPoly.gcd O H0 (GPoly.derivX O H0)
  let Q := if exp then GPoly.mul O D (GPoly.monomial O μ O.one) else D
  let b := GPoly.add O (GPoly.mul O H [f]) (GPoly.neg O (GPoly.add O
    (GPoly.mul O (GPoly.div O H D) (GPoly.derivT O w D))
    (GPoly.mul O H [O.mul (O.natCast μ) (ktW1 O exp η)])))
  (Q, infPrde O n prdeR (ktW0 O exp η) (ktW1 O exp η) EM e (GPoly.trim O H) (GPoly.trim O b)
    (As.map (rSmul O Q)) (N + degZ O Q))

/-- The weighted degree at infinity of `c w⃗ / h`: `max (deg cᵢ − eᵢ) − deg h`, at least `0`. -/
def wdegEl (e : List ℤ) (q : GPoly α × Row α) : ℤ :=
  (List.range n).foldl (fun m i ↦ if degZ O (ent i q.2) < 0 then m
    else max m (degZ O (ent i q.2) - e.getD i 0 - degZ O q.1)) 0

/-- `s = q/n` from a relation `n (−f) = v′/v + q η` found by `K`'s log-derivative test. -/
def expS (P : RischOps α) (f η : α) : Option ℚ :=
  (P.logDerivRel (P.O.neg f) [η]).map fun r ↦ r.2.1.headD 0 / (r.1 : ℚ)

/-- **The bounds** `N` (weighted degree of `Z` at infinity) and `μ` (order of the pole at `t`,
exponential levels). -/
def rdeBounds (P : RischOps α) (exp : Bool) (η : α) (o : Ord α) (e : List ℤ) (f : α)
    (gs : List (El α)) : ℤ × ℕ :=
  let qs := gs.map (toW P.O n o)
  let wg := qs.foldl (fun m q ↦ max m (wdegEl P.O n e q)) 0
  let H := qs.foldl (fun h q ↦ lcmP P.O h q.1) [P.O.one]
  if exp then
    let s := (expS P f η).getD 0
    (max wg (if 0 < s then ⌈s⌉ + 1 else 0),
      max (GPoly.splitX P.O H).1 (if s < 0 then (⌈-s⌉ + 1).toNat else 0))
  else (wg + 1, 0)

/-- **The parametric Risch equation on the curve**, with the bounds of `rdeBounds`. -/
def rdeAuto (P : RischOps α) (prdeR : α → List (List α) → List (List α) × List (List α))
    (exp : Bool) (η : α) (o : Ord α) (e : List ℤ) (f : α) (gs : List (El α)) :
    GPoly α × ISt α :=
  let B := rdeBounds n P exp η o e f gs
  rdeT P.O n fs prdeR exp η o e f gs B.1 B.2

end VerifiedRisch.R2
