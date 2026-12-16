# Capabilities (running note)

Notes for an eventual write-up of what the algorithm can do. Add to this as results come in.

## What the algorithm does

- Milestone 1: decides elementary integrability for the minimal core, with proofs checked by
  Lean. See MILESTONES.md for what is proved and what is still open.
- A symbolic parameter can be treated as a constant transcendental over the rest of the constant
  field. The answer is then the one for generic values of the parameter. It may be wrong for
  special values, and it says nothing about which values are special.

## Possible future capabilities

- Restricted case splits on parameters where the exceptional values have a decidable
  description, such as "a is a non-negative integer" for exp/log parameters (SCOPE.md, L5).
- Constants such as e, π and log 2, through a zero test that assumes Schanuel's conjecture, or
  a proof of it (SCOPE.md, L6). The assumption would be flagged in the final theorem's
  requirements, and the same goes for algebraic periods.

## Provably impossible

- **General case splitting on parameters.** "For which values of the parameters is ∫ f
  elementary?" has no algorithm in general. ∫ P(a₁, …, a_k) e^(x²) dx is elementary exactly
  when P(a₁, …, a_k) = 0, because ∫ e^(x²) dx is not elementary. So deciding whether some
  integer values of the parameters make it elementary is Hilbert's tenth problem
  (Matiyasevich). For real parameters, adding Σ sin²(π aᵢ) to P gives the same reduction
  (Richardson). Even without that, on a family of curves the good parameter values can be an
  infinite set with no closed description (SCOPE.md, L5).
