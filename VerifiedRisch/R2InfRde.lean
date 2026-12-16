import VerifiedRisch.R2InfLoop
import VerifiedRisch.KtCode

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
  solved by `infPrde` for weighted degree `≤ N` (the bound `N` is the input for now).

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
    (As.map (rSmul O Q)) N)

end VerifiedRisch.R2
