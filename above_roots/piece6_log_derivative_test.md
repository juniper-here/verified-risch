# Piece 6: the logarithmic derivative test over K[y]/(F)

**Statements:** `algLdr`, `algLdr_spec`. **New file:** `VerifiedRisch/AlgLdr.lean`. **Imports:** `FinExt`, `LdrBasic`, `R2Decide` (`ntr`, `traceless`), `AlgRat`.

L = K[y]/(F). For v with n f = v′/v + Σ cᵢ wᵢ, `hus` gives vᴺ = a Π uᵢ^mᵢ with a ∈ K. So for rational n, c, m the element
n f − Σ mᵢ uᵢ′/uᵢ − Σ cᵢ wᵢ is (1/N)·a′/a, a rational multiple of a logarithmic derivative of K.

1. Its traceless part vanishes: a linear system over L in the rational unknowns (n, m, c); `algRatNull` gives a basis of the solutions. If every basis vector has n = 0, the answer is `none`.
2. Otherwise change the basis so that one vector has n = 1 and the others n = 0. Let f̃ and W₁, …, W_r be the normalized traces of the corresponding combinations. They lie in K.
   A solution exists exactly when K's `logDerivRel f̃ [W₁, …]` finds one.
3. The W's are in the class `IsEC K`, which `R.logDerivRel_spec` needs through `hEC`: the trace of G′ + Σ cⱼ vⱼ′/vⱼ is Tr(G)′ + Σ cⱼ N(vⱼ)′/N(vⱼ) for cⱼ ∈ K (`trace_deriv`,
   `trace_logDeriv` in RTB; `hconst` puts the constants in K).
4. Put the answer together: multiply by a common denominator so that n and the exponents are integers; v is a power of a times a product of integer powers of the us.

`ntr`, `traceless` and their rules are in `R2Decide.lean` and `R2Cover.lean`. The code of the normalized trace over `algM` is the sum of the diagonal of a multiplication matrix over n;
look first for an existing one (`mulMatK`, `R2ElTr`).
