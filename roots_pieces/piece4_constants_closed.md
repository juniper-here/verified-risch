# Piece 4: one hypothesis on the small curve is enough

**Statement:** `constClosed_map` in `Statements.lean`. **New file:** `VerifiedRisch/R2ConstClosed.lean`. **Imports:** `VerifiedRisch.R2AbsIrrK`.

If K is algebraically closed in K(t)[Y]/(p), then K₁ is algebraically closed in K₁(t)[Y]/(p) for every algebraic extension K₁ of K. With
`irreducible_map_ratFunc` (p stays irreducible over K₁(t)) this gives both hypotheses of `decideCurve_constExt` on the large curve from the
one on the small curve, which `constDim_one` decides.

**Way:** let p₁ be p over K₁(t), irreducible by `irreducible_map_ratFunc`. Let x be integral over K₁ in K₁(t)[Y]/(p₁). Put K₂ = K₁(x), algebraic
over K. By the same theorem p is irreducible over K₂(t). But over the field K₁(t)[Y]/(p₁), which contains K₂(t), p has a root of
degree [K₂ : K₁]⁻¹·deg p over K₂(t); irreducible means that this degree is deg p, so K₂ = K₁. K₂(t) has degree [K₂ : K₁] over K₁(t),
because a minimal polynomial over K₁ stays irreducible over K₁(t).
