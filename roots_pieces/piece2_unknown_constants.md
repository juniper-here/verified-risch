# Piece 2: integrands with unknown constants on a curve over an exp/log level

**Statements:** `derivSpan` with `derivSpan_spec`, then `curvePe` with `curvePe_spec`, in `Statements.lean`. The types and specifications are
fixed; the code bodies are yours. **New files:** `VerifiedRisch/R2DerivSpan.lean`, `VerifiedRisch/R2CurvePe.lean`.
**Imports:** `VerifiedRisch.R2Decide`, `VerifiedRisch.ParLevel`.

Question answered: for which constants x does Σ xⱼ gⱼ have an elementary integral? The answer is a spanning list (`SpanSpec`).

**Way, `derivSpan`:** as `derivSolve` (`R2DerivSolve.lean`), which solves Z′ = Σ cₘ gₘ with c₀ = 1. Drop c₀ = 1: take `normBasis`, the call of
`rdeAuto` with f = 0, and return a basis of the parameters allowed by `r.2.rows` (`constNull`, `constNullIdx` in `PrdeTidy.lean`), cut to the
first `gs.length` entries. If `normBasis` gives `none` return `[]`; `normBasis_spec` shows this does not happen.
Sound: the first half of `derivSolve_sound`, with `rdeT_sound`. Complete: `XLevel.rde_complete`, as in `derivSolve_complete`.

**Way, `curvePe`:** follow `decideL` with several integrands at once.
1. vᵢ = uᵢ′/uᵢ (`elLd`), and `elTl` of every gⱼ and vᵢ (`logs_spec`, `elTl_spec`).
2. `derivSpan` on (`elTl gⱼ`, −`elTl vᵢ`): all (x, d) with Σ xⱼ tl(gⱼ) − Σ dᵢ tl(vᵢ) a derivative in L.
3. On these, the rest Σ xⱼ ntr(gⱼ) − Σ dᵢ ntr(vᵢ) lies in K(t): call `peF` on the combinations of `elTr gⱼ`, −`elTr vᵢ` given by the list of
   step 2, and compose with `vcomb` (`spanSpec_comp`, `lin_bval`, `ProjSpec.elem` in `ParProj.lean` show the pattern).
4. Keep the first `gs.length` entries.
The mathematics is done: `exists_primitive` for the direction "elementary, so found" (apply it to Σ xⱼ gⱼ, which is integral away from e),
`holds_of_parts` with `hasElementaryIntegral_of_holds` for the other, `hasElementaryIntegral_rest` for the rest.

**Look at first:** `SpanSpec`, `lin`, `vec`, `bval`, `vcomb` (`ParSpan.lean`), `ParProj.lean`, the proof of `decideL_spec`.
