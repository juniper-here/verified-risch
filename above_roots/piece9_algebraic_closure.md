# Piece 9: the algebraic closure of `K` in a curve

**Statement:** `closK`, `closK_spec` in `Statements.lean`. **File:** `VerifiedRisch/CurveClosure.lean`. **Branch:** `above-roots-closure`.

`L` is the function field of a curve over `K(t)`. The elements of `L` that are algebraic over `K` form a finite extension `K₂` of `K`. The program returns
a generator `γ` of `K₂` (a code of an element of `L`) and its monic irreducible polynomial `G` over `K`.

## Route

1. **`K₂` as a space of functions without poles.** `x` is integral over `K` exactly when it is integral over `K[t]` and lies in `O_∞` (`oInf K L`):
   this is `solSub K L 1 0`. From left to right both parts are immediate. From right to left: the minimal polynomial of `x` over `K(t)` has coefficients
   in `K[t]` (integrally closed), and coefficients without a pole at infinity, so they are constants. See `intInf` lemmas in `PlaceInf*.lean`
   (`IntInf`, `intInf_of_val`) for elements of `O_∞`, `R2NormBound.lean` and `PlaceInfTop.lean` (`eq_zero_of_val_le`) for facts of the same kind, and
   `isIntegral_of_const` for the shape of the argument.
2. **A basis.** `solSpace O n o es T [O.one] 0` lists elements that span `solSub K L 1 0` (`solSpace_spec`); `(o, es)` comes from `normBasis`, and
   `curve_res` gives its properties (`NBasis`). The list is `tʲ wᵢ` with the `wᵢ` a basis of `L` over `K(t)`, so it is independent over `K`: a basis
   of `K₂`. If it is easier, select an independent sublist with `E.rows` and `linNull`/`constNullIdx` instead of proving independence.
3. **The multiplication table** of `K₂` in this basis: the coordinates over `K` of `b_i b_j`, by linear algebra over `K`: `E.rows (x :: bs)` with
   `linNull` (`LinModel.rows` in `PlaceSolve.lean` says what the rows mean).
4. **A primitive element.** `R2.primElt` on the table gives `(v, m)` with `m` the squarefree characteristic polynomial of `v`, and `K₂ = K[v]`:
   `primElt_isSome`, `charpoly_of_primEltC`, `presEquiv`, as in `algSol_spec` (`PrdeAlg.lean`) and `resFields_spec` (`ResFields.lean`). `K₂` is a field,
   so `m` is irreducible (the same step is in `algSol_spec`). `γ = Σ vᵢ bᵢ` (`E.comb`), `G = m`.

The table and the basis can use the subalgebra `integralClosure K L` (a field) as the algebra `A` of these lemmas.
