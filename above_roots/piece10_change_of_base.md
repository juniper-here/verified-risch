# Piece 10: an extension of `K(t)` as an extension of `K₂(t)`

**Statement:** `upPoly`, `upCode`, `downCode`, `upPoly_spec` in `Statements.lean`. **File:** `VerifiedRisch/ExtBase.lean`. **Branch:**
`above-roots-change-base`.

`L = K(t)[Z]/(F)`, `γ ∈ L` generates the algebraic closure `K₂ = K[y]/(G)` of `K` in `L`. Then `L = K₂(t)[Z]/(F₂)` for one irreducible factor `F₂` of `F`
over `K₂(t)`, and `K₂` is algebraically closed in it.

## Route

1. **The embedding** `ι : K₂(t) → L`, `y ↦ γ`, `t ↦ t`. `K₂ → L` is `AdjoinRoot.lift`; it extends to `K₂(t)` since `t` is transcendental over `K₂`
   (`Realize.lean`: `evalHom` does this extension for `RatFunc`). It commutes with the derivations: on `K₂` because `K₂` is algebraic over `K`
   (`Differential.algEquiv_deriv'`, `algHom_deriv'` for the pattern), on `t` by the hypothesis on `w₂`.
2. **`downCode`**: Horner's scheme three times (in `Z`, in `t`, in `y`), with the operations of `L`, `O₁.algExt Fc` for `O₁ = O.nmonomial w`. `faEval` in
   `FactorAlgCode.lean` is Horner's scheme for a code over one `COps` (`faEval_spec`), `horner`/`extCode` in `LevelMap.lean` the version with a map on
   coefficients. For all `z` (no assumption on `F₂`): the value of `downCode z` is the polynomial `z`, mapped by `ι`, at the root of `F`.
3. **`upPoly`**: the first `q` in `fac (upCode Fc)` with `downCode q = 0` (zero test of `L`). It exists: `F` is zero at its root, and is the product of its
   monic irreducible factors up to a constant (`FacCl.complete` for the minimal polynomial over `K₂(t)` of the root of `F`).
4. **The isomorphism.** `F₂` is monic, irreducible and zero at the root `z` of `F`, so `K₂(t)[Z]/(F₂) → L` is an injective map (`AdjoinRoot.lift`). It is onto
   since its image contains `K(t)` and `z`. `e` is its inverse. The three compatibilities follow from step 2 and `AdjoinRoot` lemmas.
5. **`K₂` is closed.** `x` integral over `K₂` is integral over `K` (`isIntegral_trans`), so `e⁻¹ x = q(γ)`, which is the image of an element of `K₂`.

Keep the derivation out of steps 2–5 where possible: only `e x′ = (e x)′` needs it.
