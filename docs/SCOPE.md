# Scope

Decided on 14 December 2026.

## Goal for now

The simplest complete, verified Risch algorithm, with no redundant branches.
It decides whether an elementary antiderivative exists and, when it does, produces
one over ℂ (complex logarithms and algebraic constants allowed).

## The minimal core

The coverage chart (docs/coverage/) shows the core as the steps below.

- **0–2:** input, then rewriting into exp, log and algebraic form over ℂ, then the reduced tower. Trig becomes rational functions of exp(iu) and inverse trig becomes logs.
- **3:** dispatch on the top generator. There are two kinds:
  - **M, monomial t (x, log u or exp u):** one procedure. A monomial in Bronstein's sense: t is transcendental over K and t′ is a polynomial in t.
    - M1 is the split, M2 is Hermite reduction over K[t], and M3 is the residue criterion and log part.
    - Then P1 (t = x or log u) does the polynomial part by limited integration, and X1/X2 (t = exp u) do the Laurent part by the RDE and the constant term.
    - The rational case is not separate: it is t = x over the constants.
  - **A, algebraic t (Trager):**
    - A1–A6 are the integral basis, algebraic Hermite reduction, places at infinity, residues to divisors, the torsion test and Riemann–Roch.
    - With K = ℂ(x) this is the purely algebraic case.
    - With K transcendental it is the mixed case, which adds only A7 (the RDE and log-derivative problems on the curve).
- **4:** the RDE solver, exp and primitive cases only.
- **5:** parametric RDE / limited integration, and the parametric log-derivative problem.
- **6:** output.

## Deferred extensions, to add and verify later

L1–L5 do not change whether an integral is elementary. L6 removes an assumption that the core makes about constants.

- **L1:** real forms, i.e. complex log pairs turned into atan (LogToAtan / LogToReal).
- **L2:** tan and atan as generators, i.e. the hypertangent case. This brings the 1 + t² special denominator and the coupled tan cancellation RDE.
- **L3:** special-function answers such as erf, Ei, li, Γ and Jₙ.
- **L4:** definite integrals with parameters, following Raab: parametric integration and creative telescoping on top of step 5.
- **L5:** symbolic parameters that enter non-linearly, such as exp(a·x) and xⁿeˣ, which need a case split on the parameter. Parameters that enter linearly, ∫(f₀ + Σcᵢfᵢ), are already handled by step 5 in the core. Without a case split, a symbolic parameter can already be taken as a constant transcendental over the rest of the constant field, which gives the answer for generic values. On a family of curves the exceptional values need not have a finite description: for y² = x⁴ + x + t, Abel's pseudo-elliptic integrals are elementary exactly when a polynomial Pell equation is solvable, which happens for infinitely many t (Masser–Zannier, Acta Math. 2020; not yet checked against the paper). General case splitting is dropped as undecidable (see CAPABILITIES.md). L5 keeps only restricted splits with a decidable description, such as "a is a non-negative integer" for exp/log parameters.
- **L6:** an unconditional zero test for exp/log constants, by Richardson's algorithm on top of a Lean proof of Schanuel's conjecture. OpenAI published one on 12 December 2026 (openai/math). It was reported to build independently with only the standard axioms, but its definitions and proof have not been reviewed yet. Waiting on that. Until then the core keeps assuming a constant field with a decidable zero test (step 2b). The zero test itself is done with the conjecture as a hypothesis (`VerifiedRisch/ConstExpr.lean`); using such constants in integrands is still open.

When planning work, do not build these into the core. Keep each one a separate layer on top of it.
