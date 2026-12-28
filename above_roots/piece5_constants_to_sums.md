# Piece 5: an answer over larger constants, written over the field

**Statement:** `holds_of_constExt`. **New file:** `VerifiedRisch/HoldsConstExt.lean`. **Imports:** `R2Decide` (`ntr`, `hasElementaryIntegral_ntr`), `HoldsElem`.

E = L(γ) has degree d = deg R, R is separable. Take E′ ⊇ L in which R splits (that is what `Holds` assumes when l is not empty). Its roots γ₁, …, γ_d are distinct and constant.
Each gives an L-embedding σᵢ : E → E′ with σᵢ(γ) = γᵢ, which respects the derivations (`Differential.algHom_deriv`). Add up the d images of the equation and divide by d:

- Σᵢ σᵢ(Z(γ)) is the trace, so the first term is the derivative of `ntr L (aeval γ Z)`;
- Σᵢ c(γᵢ) u(γᵢ)′/u(γᵢ) is the value of the term (R, c, u) in E′ (`LogPoly.value`);
- c(γᵢ) is constant, being σᵢ of a constant.

When l is empty, E′ need not contain any γᵢ: then use f = ntr f = (ntr Z(γ))′ in L (`trace_deriv` in RTB, `ntr` commutes with the derivation) and map to E′.
