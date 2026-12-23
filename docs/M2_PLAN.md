# Milestone 2: plan and survey

Started 2026-12-15. Milestone 2 is the mixed case (A7 in DESIGN.md): an algebraic curve over an
exp or log level. First it removes the curve-certificate enumeration from milestone 1, using a
proved Puiseux layer that the mixed case needs anyway.

## Steps

1. Survey of RTB (below).
2. A proved Newton–Puiseux layer over any computable field of characteristic 0 with a complete
   root finder: truncated branches that satisfy the curve to the stated precision, all of them,
   with a precision bound computed from the input.
   **Done (2026-12-15).** No Newton polygon: after `x = a + Tᴺ`, the branches through a root `c`
   of `G(0, Y)` of multiplicity `μ` are the roots of `G(T, c + T·Y)/T^μ`
   (`PuiseuxShift*.lean`, `brE_ok`). `certAt` (`PuiseuxAt.lean`) searches `(N, precision)` and
   stops for every monic separable curve (`stopAt_exists`), either with a certificate that
   passes RTB's `certCheck` or with a polynomial that does not split over the field.
   `certsOf` (`PuiseuxBuild.lean`) does this at the roots of `D · disc` and above infinity;
   **`certsOf_valid`**: when it succeeds, the problem passes RTB's `valid`. Roots with
   multiplicities come from any candidate root list, checked (`rmOf_spec`).
3. Prove that the curve certificate builder succeeds; delete `decideEnumKW`, `brSearch` and the
   fallback in `CurveFirst`.
   Done: the field-extension loop around `certsOf` (`ExtLoop.lean`: each round adjoins, with
   RTB's `extStep`, a root of the polynomial `certsOf` reports). `extRun_valid`: its answer is
   valid branch data. `extRun_halts`: it halts (`ExtHalt.lean`; every reported polynomial has its
   roots in one finite set over the algebraic closure, `err_bound_bc`, and each round adds one
   of them). `brSearch` is deleted; `brBound` runs the loop when the built data fail.
   Remaining: the log and torsion witnesses, then `decideEnumKW` can go. Found 2026-12-15: a
   non-torsion witness (RTB's `TorsWitP`) holds an integral basis certificate (`GlobalCert`,
   `IntBasisCert`), place certificates, two good primes with their reductions and principality
   witnesses modulo each prime. RTB proves only that these exist; its torsion directory is about
   38k lines. Building them with proofs is far larger than the loop above. Proposed order: step 4
   (a proved integral basis, which the mixed case needs anyway) first, then the witnesses on top
   of it; the exhaustive search stays until then.
   Decided 2026-12-16 (after step 4): build no RTB-format witnesses. RTB's `TorsWitP`,
   `GlobalCert` and `PlaceCert` are tied to number fields and to its branch model (Puiseux
   series over the algebraic closure, a specialization `x = a` irreducible modulo `p`, prime
   certificates over `ZMod p`), and the mixed case needs divisors and torsion on a curve whose
   constant field is a tower level (step 6), which those formats can't express. So M1 gets its
   log part from step 6, done generically, and `decideEnumKW` goes when step 6 is done. Building
   RTB's witnesses with proofs would be M1-only work.
4. Integral basis over K[t], normal at infinity.
   Design (2026-12-15). K is a tower level, so the only tools over K are field operations and
   gcd in K[t]: no factoring and no roots in K̄. That rules out a Puiseux-based basis (RTB's
   `autoIntBasis`, and our step 2) at a place `p(t)` whose roots are not in K. Trager's
   algorithm (Round 2) needs only gcd: for the squarefree part `p` of the discriminant,
   take the radical of `O/pO` (the kernel of the trace form mod `p`), then
   its ring of multipliers; when that ring is `O`, `O` is maximal at `p`. Algebraic numbers over K (residues,
   step 6) are decided there.
   Done 2026-12-15 (4a–4d), without splitting `p`: the radical and the multipliers are kernels
   modulo `p` and `p²` computed over K[t] by an echelon form, so no zero divisor is ever met.
   `R2Code.lean` has the code (`step`, `loop`, `intBasisT`); `R2Bound.intBasisT_spec` proves that
   `intBasisT` always returns a good order whose K[t]-span is exactly the integral closure of K[t]
   in L = F(θ) (F the fraction field of K[t], θ a root of a monic polynomial over K[t] whose
   powers span L, L/F separable). The fuel is the length of the discriminant D: along a strict
   inclusion of orders the discriminant is multiplied by a non-unit square (`mu_lt`), so the
   loop stops within deg D steps. `p = D / gcd(D, D′)` is squarefree and D divides a power of it
   (`sqf_spec`); Mathlib's `discr_mul_isIntegral_mem_adjoin` puts D·x into K[t][θ] for every
   integral x, and the Pohst–Zassenhaus criterion (`round2_crit`) gives maximality at p.
   4e. Normal at infinity: the same at `1/t`, then a reduced (Popov) form over K[t] that makes
       the two bases agree up to powers of `t` (Trager's normalization).
       Done 2026-12-16. `infBasis` runs Round 2 at the prime `z = 1/t` on the curve of
       `η = θ / t^m` (`infFs`), in the type synonym `AtInf L` where K[z] acts through `1/t`;
       `infBasis_spec` proves it returns an order maximal at `z`, and `intInf_coord_iff` that
       `Σ c_j v_j` is integral at infinity exactly when no `c_j` has a pole there.
       `normBasis` writes the finite basis in the basis at infinity (`R = N_W adj(P)`), row-reduces
       `[R | N_W]` by unimodular K[t] row operations until the leading matrix is nonsingular
       (`nrmT`, fuel `Σ ℓ_i + 1`, proved enough), and returns the new order and exponents `e_i`.
       `normBasis_spec` proves that it always returns, that its basis spans exactly the integral
       closure of K[t] and is independent, and that `Σ y_i w_i` (`y_i ∈ K(t)`) is integral at
       infinity exactly when every `y_i t^(-e_i)` has no pole at infinity (`normal_iff`,
       Trager's criterion). The order is no longer triangular after the row reduction.
5. Hermite reduction on a curve over K(t) (Bronstein 1990, system (S)).
   Done 2026-12-16 (code, checked by differentiation, no proofs): `derivMat` (`E wᵢ′ = Σ Mᵢⱼ wⱼ`,
   from `θ′ = −F^D(θ)/F_Y(θ)` and the adjugate of the basis matrix), `sqfList` (Yun),
   `hermStep` (the system (S) modulo `V`, solved by the adjugate and an inverse of the
   determinant modulo `V`, so no factoring), `hermite` (fuel `deg D`), `hermCheck`. Examples on
   y² = x³ + 1: `(y/x)′ + 1/(x y)`, `(1/y)′` (poles at the branch places), `(y/x²)′` (two steps).
   To prove: the invertibility of (S) modulo `V` (Bronstein's Proposition 2.2, through the
   valuations of 6e) or a fallback when the determinant is not a unit modulo `V`.
   **Proved 2026-12-23** (branch `hermite-complete`, ~1,500 lines): **`hermite_spec`**
   (`R2HermSpec`): for `f = Σ Aⱼ wⱼ / D`, `w` a basis of the integral closure, every irreducible
   factor of `D` normal (`p ∤ p′`), `hermite` returns parts with
   `f = Σᵢ (Σ Bᵢⱼ wⱼ / Vᵢ^mᵢ)′ + Σ A′ⱼ wⱼ / D′` exactly, `D′ ≠ 0` squarefree with normal factors;
   `hermite_spec_const`: no hypothesis on `D` for `t′ = 1` over constants. Pieces:
   `hermMat_det_coprime` (`R2HermInv`, Prop. 2.2, by the order formula at normal places
   `normal_logDeriv`/`logDeriv_place`, not through `Br.ord`), `derivMat_den_good` (`R2HermDen`:
   the denominator `E` of `derivMat` is squarefree with normal factors, by `place_twist` and
   `place_special`), `hermStep_some`/`hermStep_none` (`R2HermStep`), the gcd chain
   (`R2HermChain`). Code change: `V` is now the (monic) last non-constant term of the chain
   `D, gcd(D, D′), …` instead of Yun's factor (`sqfList` removed); same outputs on the examples.
   Special factors (`t` at an exponential level) must be split off before `hermite` is called:
   that is for 8(a).
6. Residues and torsion over a function field. Plan (2026-12-16), generic over a computable
   field K with the basis of step 4 (Trager's method, no Puiseux expansions):
   6a. Lattices normal at infinity: `normBasis` generalized from the integral closure to any pair
       of lattices (a fractional ideal of the finite order, one of the order at infinity). Its
       proof only uses independence and coordinates of the two lattices.
   6b. Ideal arithmetic in the order: sums, products, quotients, powers (echelon forms over K[t]).
       Done 2026-12-16. A code `(h, C)` stands for the K[t]-module `fracI` spanned by the
       `(1/h) Σ c_k w_k`, `c` a row of `C`. Proved: `idAdd` codes the sum (`fracI_idAdd`), `idMul`
       the product (`fracI_idMul`), `idInv` the inverse `{x : x I ⊆ Ō}` (`mem_fracI_idInv`, by
       the adjugate and a kernel modulo `det C`), and `idLat` writes the ideal as a lattice in
       the powers of θ with a free basis (`ordOf_idLat`, `li_idLat`).
   6c. Riemann–Roch spaces: `L(D)` is spanned over K by the `t^a w'_i` with `0 ≤ a ≤ e_i`, so a
       divisor of degree 0 is principal exactly when some `e_i = 0`, and then `w'_i` generates.
       Done 2026-12-16 for ideals of the integral closure: `rrLat_spec` proves that the elements
       of the ideal with no pole at infinity are exactly the `Σ p_i w'_i` with `deg p_i ≤ e_i`;
       `princGen` returns `w'_i` when some `e_i = 0`, and `rr_eq_zero` proves that the space is
       `0` when every `e_i < 0`. Example: on y² = x³ + 1, `3(P − Q)` is principal and `P − Q`,
       `2(P − Q)` are not (`Examples/Torsion.lean`). That "some `e_i = 0`" means "principal" for a
       divisor of degree 0 still needs the bridge to valuations (6e).
   6d. Residues (Trager's resultant) and the divisor of each residue coordinate as an ideal
       `(D, A − c D′)`, with the analogue at infinity.
       Sub-plan (2026-12-16, from Trager's thesis ch. 5 §§2–4), for `ω = (G/D) dx`, `G` integral
       (coordinates in the basis `w`), `D ∈ K[x]` squarefree, simple poles only:
       - the residue polynomial `R(Z) = res_x(det(Z D′ I − M_G), D)`, with `M_G` the matrix of
         multiplication by `G` in the basis `w` (entries in K[x], from the table): its roots are
         the values of `G/D′` at the places over the roots of `D`; the residue at a place is that
         value times the branch index there (Trager's Theorem 2, p. 57);
       - for a root `r`, the ideal `(G − r D′) Ō + rad(D Ō)` is the product of the places where
         `G/D′ = r`; `rad(D Ō)` comes from Round 2's radical (`R2Rad`). Ramified places are split
         off by branch index with ideal operations (`D Ō + rad^e`, then quotients), so no change
         of model (Trager's `x + m y`, p. 63) is needed;
       - a Q-basis of the residues (linear algebra over Q on coordinates in a basis of the
         splitting field), the divisor of each basis vector as a product and quotient of the
         ideals above (6b), and the smallest principal multiple (6c, 6e);
       - poles at infinity: first the curve case over K(x), where a change of variable
         `x = a + 1/u` with `D(a) ≠ 0` moves infinity to an ordinary point, so every residue
         divisor is finite; the tower case (step 8) needs ideals at infinity.
       A log part found this way is checked by differentiation, so it is sound with no further
       proof. Proving that none exists (the "not elementary" answer) needs the bridge of 6e.
       Done 2026-12-16 (code, no proofs): `resPoly` (values of `det(Z D′ − G)` on `Ō/DŌ` at
       `n d + 1` points by elimination, then interpolation), `resIdeal` (`(G − r D′)ᵏ Ō + D Ō`, see
       6e: no radical and no ramification split), `logPart` (ℚ-basis among the residues, one
       ideal per basis vector, least principal power up to a bound). `hnf` now trims and reduces
       above the pivots (span re-proved), which keeps ideal products small. Examples: `dx/(x y)`
       gives `(1/3) log u`; `(y/(x(x − 2)(x³ + 1))) dx` (residues `±1/2`, `±1/6`) gives
       `(1/18) log u`, in seconds. Still open in 6d: residues outside `K` (an extension field),
       poles at infinity, and the differentiation check, which needs the derivative of the
       basis (`wᵢ′ = Σ (Pᵢⱼ/S) wⱼ`), the first piece of step 5.
       Then (same day): `logCheck` (the differentiation check, `R2Deriv`), and poles at infinity
       by `x = a + 1/u` (`R2Moeb`). `curveInt` puts steps 5 and 6d together for a curve over
       `K(x)` with constant `K`: move infinity to `x = a`, Hermite, log part, test that the
       remainder is zero, map back; `curveCheck` checks the answer on the original curve. On
       y² = x³ + 1 it integrates `3x²/(2y)`, `1/(x y)` and `(y/x)′ + 1/(x y)`, and returns
       `none` for `1/y` and the four-residue integrand. Residues outside `K` still need an
       extension field.
       Then (2026-12-16): residues outside `ℚ` (`R2Ext`). `curveIntQ` takes the residue
       polynomial over `ℚ`, adjoins roots of what is missing (RTB's `NFC.extStep`, roots by
       `Puis.rootsF`) until it splits, and runs `curveInt` over that field. Checked on
       `dx/(x² − 2)`, `dx/(x² + 1)`, `3x² dx/((x³ − 1) y)` (residues `±1/√2`, a log on the curve)
       and `dx/(x³ − 2)` (a field of degree 6). Degree 8 (`dx/(x⁴ − 2)`) runs out of memory in
       Kronecker factoring of a norm; faster factoring (Hensel lifting) is a speed item for later.
       Then (2026-12-16): **`curveCheckS_sound`** (`R2CheckSpec`): when `curveCheckS` accepts,
       `f = g′ + Σ cᵢ uᵢ′/uᵢ` in any differential field holding a root of the curve with
       `t′ = 1`. The arithmetic of elements is proved (`R2ElSpec`, `R2ElDeriv`); inverses and
       `θ′ = −F^D/F_Y` are checked (`invOk`), not proved. So every positive answer of the curve
       integrator is proved correct, whatever happens inside it; what is left to prove is that it
       does not wrongly return `none` (Hermite, the log part, and the torsion bound of 6e).
   6e. Torsion: a bound on the order of a torsion divisor, or a proof that it has none. Over a
       number field, by reduction at two primes (RTB proves the two-primes bound in its branch
       model, `torsion_bound_unram`); over a function field, by specialization first. Open: the
       bridge from ideals to valuations at places, which the negative answers need.
       Bridge, first part done (2026-12-16, `R2Bridge`, `R2Places`): our `Setup` is an RTB
       `CurveData` (`Setup.curve`); every `El` lies in `K(x)(θ)` (`esem_mem`); orders along finite
       branches (`Curves.Br.ord`: multiplicative, ultrametric, `≥ 0` on `K[x]`); integral over
       `K[t]` ⇔ order `≥ 0` on every finite branch (`isIntegral_iff_regAll`); so Round 2 returns
       exactly the elements with no finite pole (`intBasisT_regular`); and for invertible ideals,
       `x ∈ I` ⇔ `x J ⊆ Ō` (`mem_iff_mul_mem`). Left: the principal-divisor criterion, with 6e.
       Survey (2026-12-16). The negative answer has two separate parts.
       - The bridge, through RTB's branches (generic over the constant field `C`, with `K ⊇ C`
         algebraically closed of characteristic 0): `branches_at` (Newton–Puiseux, `x ↦ a + Tᴺ`),
         `integral_of_regular` (no pole on any finite branch ⇒ integral over `C[x]`),
         `algebraic_of_regular` (no pole anywhere ⇒ constant) and `res_liouvilleG` (the residue of
         `v′ + Σ cᵢ uᵢ′/uᵢ` on a branch is `Σ cᵢ ord uᵢ`). Mathlib has Dedekind factorization but no
         derivations on completions and no Puiseux, so that route would rebuild what RTB has.
         For an ideal code `I`, let `n_β(I)` be the least order of a generator on the branch `β`.
         Then `n_β(IJ) = n_β(I) + n_β(J)` and `n_β(I + J) = min` are immediate, and when
         `I · I⁻¹ = Ō` (checked or proved), `n_β(I⁻¹) = −n_β(I)` and
         `fracI I = {x : ord_β x ≥ n_β(I) for every finite β}` (write `1 = Σ aₖ bₖ`; each `x bₖ` has
         no finite pole, so it is in `Ō` by `integral_of_regular`). With `rr_eq_zero`, an `L(D)`
         found to be `0` then excludes any `U` with exactly those orders.
       - Simpler residue ideals than 6d's sub-plan: `J_r = (G − r D′)ᵏ Ō + D Ō` with `k ≥ n`
         (`n = deg_Y F`) has order `min(k·ord_β(G − r D′), ord_β D)`, which is `ord_β D` at the
         branches where `G/D′ = r` and `0` elsewhere. On RTB's branches `x = a + Tᴺ` the residue
         of `(G/D) dx` is `N·(G/D′)(β)` and `ord_β D = N`, so `Π_r J_r^{m λ(r)}` has exactly the
         orders of `U = Π uᵢ^{nᵢ}` (the Liouville logands combined along a ℚ-linear form `λ`): no
         radical and no split by ramification. Computing `(G − r D′)ᵏ` modulo `D` is cheap. The
         one fact to prove is `k·ord_β z ≥ N` for `z` integral with `ord_β z > 0`, i.e. Puiseux
         denominators at most `n` (RTB's `IntBasisAnn` proves a version of this).
       - The torsion bound is the large part: which multiples of the residue divisor to test.
         RTB's `torsion_bound_unram` combines two "prime steps" (reduction modulo `p`), proved
         only for unramified divisors with points in `C`, in its own formats (but see the plan below:
         RTB also has the ramified version, `prime_step_places`). A general bound needs
         the reduction of our ideal codes modulo a prime (number fields), or specialization of the
         constants first (tower levels). Until then the curve case keeps `decideEnumKW` for the
         negative answer, and positive answers come from 6d and are checked by differentiation.
       Absolute irreducibility of the curve is assumed, as in milestone 1 (`AbsIrr`) and in Trager.
       **Torsion plan (2026-12-16, after a source search).** RTB already proves the arithmetic,
       generically over a Henselian DVR `O`: no prime-to-`p` torsion in the kernel of reduction
       for general curves (`kernel_no_torsionG`), the prime step for divisors at ramified places
       (`prime_step_places`), and the two-prime dichotomy (`torsion_iff_test_places`: one
       principality test at `m_p m_q` decides torsion). Over `ℚ` it also proves that good primes,
       base fibres and the multipliers `m_p` exist (`NonTorsFinal`, `NonTorsExist*`,
       `PlacePrimeExist*`, `exists_basepointsR`), in its own formats (`CurveProb ℚ`, `NF M`). So
       nothing here needs Weil's bound or abelian-variety theory: `m_p` is found by testing
       multiples over `F_p` (the class group there is finite, Stichtenoth Prop. 5.1.3), and the
       sources (Trager 1984 ch. 6 §2, Bronstein 1990 Props 1.16–1.17) only cite the injectivity
       theorem that RTB proves. Steps:
       - T1 (2026-12-23: `torsOrd` and `torsOrd_spec_divGE` done, given the multiplier `m_p m_q`
         and the dichotomy as hypotheses; the assembly is N7b in `PROGRESS.md`).
         The statement: for an ideal code `Γ` of degree 0, `torsOrd Γ` returns `some m` with
         `m Γ` principal exactly when some multiple is, `none` otherwise, and halts.
       - T2. Finish the bridge: principality of our ideal codes ⇔ RTB's `princTest` on branches
         (2026-12-23: both directions proved, `Setup.princTest_of_gen` and `princGen_of_divGE`;
         normalization at infinity by a polynomial `q`, `deg q = c`, roots among the `a j`, with
         code orders `Γ − div₀ q`; see `PROGRESS.md`, round 5)
         (orders `n_β`, `rr_eq_zero`, `principal_iff_test`). Only the easy direction of
         Cor. 1.4.12(c) is needed.
         Sub-plan (2026-12-16 evening), avoiding Dedekind-domain theory:
         (a) `princGen` is complete: if the ideal is `u Ō` with `u` of order 0 above infinity, it
         returns a generator (`princGen_complete`, done: else `wᵢ/u` and `t wᵢ/u` have no pole,
         so `t` would be algebraic over `K`);
         (b) an ideal of the form `(Ō : Z)` is cut out by orders: `x ∈ (Ō : Z)` iff
         `ord_β x ≥ −ord_β Z` on every finite branch (`mem_idInv_iff`, done), and orders of a
         product add (`ordIs_mul`, done). So `logPart` will test `(Ō : Z)` with
         `Z = Πᵢ (J_{rᵢ} or (Ō : J_{rᵢ}))^{k|aᵢ|}` (the signs swapped; done, examples unchanged);
         (c) `ord_β J_r` is `ord_β D` at the branches above roots of `D` where `G/D′ = r` and `0`
         elsewhere (the generators `D`, `(G − r D′)ᵏ`, `1`). Round 2's basis need not have
         `w₀ = 1`, so `resIdeal` now takes the coordinates of `1` (`oneW`, `elt_oneW`, done);
         the code spec `fracI_resIdeal` is done, the branch orders are next;
         (d) `ord_β (Ō : J_r) = −ord_β J_r`: an element `Hᵏ/D` with `H = D′^d Q(G/D′)`,
         `Q = resPoly/(Z − r)^m`, using (e) (the witness is done: `exists_inv_witness`,
         `resPoly_ne_zero`; the assembly needs the normal form of a full-rank ideal);
         (e) every value `G/D′` at a branch above a root of `D` is a root of `resPoly` (the
         evaluation at the branch is an eigen-covector of `Z D′ − G` on `Ō/DŌ`); the final
         theorem needs this anyway (the residues found are all the residues; done: `resPoly_root`);
         (f) run the same code with constants in `K̄` (`CField` along the embedding), so a
         torsion witness `u` over `K̄` needs no Galois descent.
       - T3. Constants a number field: reduce our `Setup`, basis and place representatives modulo
         `p`, check them with RTB's `primeCheck`/`PlaceCert.primeCheck` (`hstep_places_of_prime`),
         search `m_p`, then a second prime. Halting needs "all but finitely many primes are good"
         for our data: first decide whether RTB's existence theorems transport to our format, or
         whether to re-prove it (each check is "finitely many fixed elements are `p`-units").
         Checked (2026-12-16): they transport. `ev_primeCheck`, `evG_goodPl` and `prime_side` say
         that RTB's reduced certificates pass at all large primes, for any data in its formats over
         a number field `NF M` (curve coefficients in `NF M` allowed); `exists_torsOKP_of_base`
         gives a non-torsion witness from admissible base fibres (`hbase`). So T3 searches primes
         `2, 3, 5, …` with `redPrimeCert` and halts by `ev_primeCheck`. Still ours: the problem in
         RTB's `CurveProb` format (step 2's `certsOf` already produces it), base fibres with
         coordinates in the field (RTB proves this only for curves over `ℚ`, `NonTorsFinal`, by
         adjoining the fibre coordinates; the field can grow by a degree up to `n^g`), and the
         bridge T2.
         Design (2026-12-16, 20:30). Base fibres over a number field are already proved
         (`CurveNonTors`: `certExistsK_of_inf0`, `exists_valid_nf`; `CurveMob`:
         `certExistsK_of_curve`), so the curve search halts today, by enumerating all
         certificates. T3 replaces the enumeration by computing each certificate; what is left is
         that each computed certificate passes once a search parameter is large:
         T3a. The global certificate `T` from our integral basis (Round 2, normal at infinity),
         converted to RTB's `IntBasisCert`; it passes `ibCheck`/`normCheck` at large precision by
         `basisCheckAt_complete` and `basisCheckInfS_complete`, given `RegAt`/`IndepAt` and
         `PoleBd`/`IndepInf` from our branch orders (the T2 branch bridge); left inverses by
         `linSolve` (complete).
         T3b. The place certificate `Pc` of the residue divisor over a field with
         the roots of unity of the ramification indices; it passes `PlaceCert.check` at large
         precision (`assemble_check`, `rootCheck_of_root`), and its `Γ` is our divisor (T2).
         Done (2026-12-16, `T3Pl*`): RTB only proves that such a certificate exists (through a
         classical choice of the fibres), so we compute it from the special branch certificates
         of the problem (`PlCert.cert`): places by comparing approximations below the largest
         order `D` of `∂_Y G` along the roots, multiplicities `s ρ_π + eL e_π` from the computed
         residues. `PlCert.cert_check` and `PlCert.cert_torsRes`: it passes `PlaceCert.check`
         and `torsResCheckP` when every special certificate has `N (2 D + 3 + mufFin) ≤ prec`
         (guaranteed a priori by `pmin N = N (2 muD R a N + 3 + mufFin)`, `Fits.margin`), the field
         has a primitive `N`-th root of unity, and the computed residues at infinity vanish.
         T3c. The data at a prime `p`: base points modulo `p` from integer abscissas (searched,
         with the choice of the first root in each fibre), the non-speciality and determinant
         certificates by `linSolve`, and `m_p` by `autoPlaceData` (complete: RTB's
         `autoPlaceData_isSome`, independent of the precision by `exists_placeWit_ext`). They pass
         at all large `p`: the reductions of the characteristic-0 base data of `exists_char0Base`
         are among the candidates, and `evG_goodBase`/`evG_goodPl` make them good.
         Done (2026-12-17, `T3GlobalMap` … `T3BaseHalts`): `baseSearch` at one prime tries
         abscissas below `B`, every ordering of every `n` roots of each fibre over `𝔽_p`
         (`n!` per fibre; fixing only the first root needs invariance lemmas for `irrAt`,
         `detCheck`, `nsCheck`, a later speed-up) and the subset precision below `B`, with `lam`
         and `Ls` from `linSolve` (`nsCheck_lamOf`, `detCheck_lsOf`); sound by construction,
         complete for RTB's reduced shape (`baseSearch_complete`). Halting
         (`baseSearch_halts`): the characteristic-0 base data live in a larger field
         `ℚ[γ]/(M) ∋ θ, ordinates` (`exists_char0Base_ext`, from `T`'s own integral basis); `T`
         is carried there (`GlobalCert.mapR`, `globalCheck_mapR`); RTB's reduced certificate passes
         at large `p` at a simple root of `M` (`ev_primeCheck`) and transports back to `K` at the
         induced simple root of `f` (`ev_transport`: the two `p`-adic embeddings agree on `θ` by
         Hensel uniqueness, `redL_embC`). `prime_side_lift'` takes any passing prime certificate.
         Left for T3d: the place data `m_p` along the same transport.
         T3d. The decision: the field loop also adjoins the roots of unity and the branch data
         above the residue support; a search over `N` (primes, abscissas, precisions up to `N`)
         halts by T3a–c; then `torsion_iff_test_places` with `hstep_places_of_prime` at `p`, `q`
         reduces torsion to one test at `m_p m_q c`, which `logPart` runs with `princGen` (T2).
         The curve route then no longer needs `decideEnumKW`.
       - T4. Tower levels (step 8): the constants of the curve are a function field `k` over a
         number field. Specialize the transcendentals of `k` one at a time at integers, over the
         DVR `K[[u]]` (Henselian, residue characteristic 0). Every integer is a unit there, so
         `prime_step_places` with any two primes gives full injectivity: one good specialization
         gives the exact order, then T3. Good values: all but finitely many integers (finitely
         many nonzero polynomials must not vanish). Davenport 1981 (Gauss–Manin) and the
         one-prime variant (Katz 1981) are alternatives we don't need.
7. The Risch equation on a curve over K(t) (Bronstein 1990, pp. 161–170).
   Read 2026-12-16. Bronstein bounds `ν_p(z)` at every place from `ν_p(f)`, `min ν_p(gᵢ)` and
   the ramification index (Props 3.3–3.5; the case `ν_p(f) = −r` needs the residue of `f` at `p`,
   an integer), so `z = Σ hᵢ wᵢ / D` with `wᵢ` an integral basis normal at infinity and
   `deg hᵢ ≤ Bᵢ` (Prop 3.7). Over constants the unknown coefficients of the `hᵢ` are constants
   and the rest is linear algebra; over `K(t)` they are in `k`, and Bronstein reduces to Risch
   equations over `k(algebraic numbers)` through Puiseux expansions at the infinite places
   (pp. 164–170). Milestone 1's `prdeCurve` is the same ansatz with much larger bounds (the
   discriminant and `(D·disc)^{Mr}` in place of the integral basis and per-place bounds), which is
   why it is slow. Both the bounds' proofs and 6e need valuations at places for our ideal codes:
   the bridge to RTB's branches (`branches_at`, `integral_of_regular`, `Curves/Ansatz.lean`).
   Design (2026-12-16, after reading pp. 164–172). The tower case only meets `f ∈ k`: the
   polynomial part over a primitive `t` gives `z′ = Σ cᵢ gᵢ` (`f = 0`) and over `t = exp(η)` gives
   `z′ + l η′ z = g` (`f ∈ k`). Then Bronstein's place-by-place work becomes basis work:
   - Finite places: `f` has no finite pole (except `t = 0` when `t = exp`), so Prop. 3.3 (ii)
     applies everywhere: `ν_p(z) ≥ min(0, γ_p + r)`. So `D = G / rad(G)` for the denominator `G`
     of the `gᵢ` (no factoring: `rad` by gcd), and `Z = zD` is integral. At `t = 0` (exp case)
     the order comes from Prop. 3.4 (iii), an integer `μ` found by a Risch equation in `k`.
   - Infinity: in the basis normal at infinity `w̃ᵢ = tᵉⁱ wᵢ` (step 4e) the elements integral at
     infinity are `Σ cᵢ w̃ᵢ` with `cᵢ` in `k[z]` localized at `z = 1/t`. The derivation keeps
     them integral (exp: `z′ = −η′z`; log: `z′ = −η′z²`), so it induces a derivation `δ` on the
     residue algebra `R̄ = O_∞ / z O_∞`, an `n`-dimensional `k`-algebra (the product of the
     residue rings at the places over infinity). Its matrix in the basis `w̃ᵢ` is the value at
     infinity of `A = M t^(eᵢ−eⱼ)/E + diag(eᵢ t′/t)` (`derivMat`, step 5). Writing `Z` as
     `Σ_l z^l Y_l` (`Y_l` in the `k`-span of the `w̃ᵢ`), the coefficient of `z^l` is a Risch
     equation in `R̄`, triangular in `l`: `δ(Ȳ_l) + (f − lη′) Ȳ_l = …` (exp) and
     `δ(Ȳ_l) = …` (log). Corrected 2026-12-16: `δ` is not zero in the log case, and it is
     not triangular over `k` in general. When `R̄` is a field `k(α)` (one unramified place),
     the equation is a Risch equation (log: an integration) over the algebraic extension
     `k(α)` of `k`, i.e. on a curve over `k`. Example: `θ³ + xθt² + t³ = 0` over
     `k = ℚ(x)`, `t = eˣ`, gives `α³ + xα + 1 = 0`. This is Bronstein's recursion: a Risch
     equation on a curve over `K(t)` needs Risch equations on curves over `K`, and over
     `K = C(x)` that is milestone 1's proved `prdeCurve`. It decouples into scalar equations
     over `k` only in special cases (`R̄` defined over constants, or a radical basis).
   - Ramification at infinity makes `R̄` non-reduced. Instead of Puiseux expansions over `k`,
     substitute `t = sᵉ` (`e` the lcm of the ramification indices): `s` is again an exp
     (`s′/s = η′/e`) or keeps `ν_∞(s′) ≥ 2` (log), the places over infinity become unramified,
     and a solution `Z` over `L(s)` gives one over `L` by the trace, `Tr(Z)/e`, since the trace
     commutes with the derivation and is `L`-linear.
   - `R̄` is a product of fields, found without factoring: work in `k[Y]/(m)` with `m`
     squarefree and split by a gcd whenever a zero divisor appears (dynamic evaluation).
   - Done 2026-12-16 (code, examples, no proofs): `R2InfRes` (`resTable`, `resDeriv`,
     `resOne`: the table, derivation and unit of `R̄`, from `normBasis` and `derivMat`) and
     `R2InfPrim` (`primElt`: `R̄ = K[Z]/(m)` with `m` squarefree, `none` when `R̄` is not
     reduced; `toPowers`). Checked on `y² = x³ + 1` (ramified, `none`), `θ² = t² + 1`
     (`m = Z(Z − 2)`) and `θ² = x t² + 1` over `ℚ(x)` (`m = (Z − 1)² − x`, `δ(Y) = Y/(2x)`).
   - Done 2026-12-16 (code, examples, no proofs): `R2InfLoop.infPrde`, the top-down loop for
     `a Y′ + b Y = Σ cₘ Gₘ` with `Y` integral of weighted degree `≤ N`, shaped like `PolyPrde`
     with coefficients in `R̄` (the coefficient of `t^(j+δ)` read at infinity by a power series of
     `1/E`), calling an oracle for the parametric Risch equation in `R̄`, and turning every
     coefficient of the final residual (in the basis `w`) into a condition. `splitPrde` is the
     oracle when `R̄` splits by constant idempotents (each place over infinity has residue field
     `k`); it calls `k`'s own `prde`. Conditions with constant coefficients eliminate parameters
     after each step (`elimC`); without that the parameters doubled at each call (337 instead of
     2, and a minute instead of a second, on the examples). `Examples/CurveInfLoop.lean`: on
     `θ² = e²ˣ + 1` over `ℚ(x)` it finds `((1 + t²)θ)′ = 3t²θ`, that `Y′ = cθ` forces `c = 0`,
     and `Y′ + Y = (1 + 4t²)θ` with no constant solution.
   - Done 2026-12-16: `R2InfRde.rdeT`, the whole equation `Z′ + f Z = Σ cₘ gₘ` (`f ∈ k`):
     common denominator `H` of the `gₘ`, `Z = Y/Q` with `Q = gcd(H₀, ∂H₀) t^μ`, then `infPrde`.
     Examples: `(θ/(t − 1))′` and `(θ/t)′` (with `μ = 1`) on `θ² = e²ˣ + 1`.
   - Done 2026-12-16: the bounds (`rdeBounds`, `rdeAuto`), from Bronstein's Props. 3.4–3.5
     with `f ∈ k`. Primitive: `w(Z) ≤ max(0, w(g) + 1)` (the `t⁻¹` coefficient of `f` at
     infinity is `0`). Exponential: a cancelling leading coefficient `c` at a special place
     solves `c′ + (sη + f)c = 0` over the residue field; its norm gives
     `n(−f) = v′/v + nsη` over `k`, so `k`'s own `logDerivRel (−f) [η]` finds `s` (unique, else
     `t` would be algebraic). No principal divisors on a curve are needed (correcting the note
     above), and the order at `t` comes from the same `s`. Example: `Z′ + Z = cθ` finds
     `Z = e⁻ˣ = 1/t` and `c = 0`.
   - Done 2026-12-16: `f ∈ K(t)` with poles (`rdeT`, `rdeBounds`): at a simple pole the order of
     `Z` is `r z`, `z` a nonnegative rational root of the indicial norm, bounded by
     `ratRootBound`; at infinity (primitive `t`) the candidate `−c` from `a = v′ + c η`, `a` the
     coefficient of `t⁻¹` in `f` (only `a = 0` or constant handled, which covers the outer levels
     and curves over the constants). Then `constPrde`, the oracle over the constants (linear
     algebra on `R̄`), and `curvePrde`, the oracle for a reduced residue algebra over `k(x)`:
     `R̄ = K[Z]/(m)` by a primitive element (tried first among the residues of `θⁱ/t^d`,
     `resTheta`, whose minimal polynomials are small; the `v_s` gave a cubic with coefficients of
     degree 15 on `θ³ + xθt² + t³`), `δ` the unique extension of `K`'s derivation, solved by
     `rdeAuto` on the curve `m` over `k(x)` and mapped back. Examples: `Examples/CurveInfCurve`
     (`θ² = x t² + 1`, residue field `ℚ(x)(√x)`); on `θ³ + xθt² + t³ = 0` (residue field
     `α³ + xα + 1`) a scratch run found `Z = θ` for `Z′ = c θ′` in about 5 minutes, most of it in
     `normBasis` over `ℚ(x)`.
   - Done 2026-12-16: ramification at infinity (`R2InfRam`), both exp and primitive levels. As in
     Bronstein's Puiseux expansions in `t^(−1/r)`, pass to `s = t^(1/E)`: the curve
     `fs(θ, s^E)` is unramified over `s = ∞`, so its residue algebra `R̄ₛ` is reduced; `R̄`
     embeds in the `E` levels `ε^k R̄ₛ` (`ε = 1/s`), the derivation is triangular on the levels
     with diagonal `δₛ − k s′/s` (`s′/s = η/E` or `≡ 0`), so each level is an equation in `R̄ₛ`
     with `f − k η/E ∈ K` (no twist by units, which is why `s` and not `R̄`'s nilradical), and
     membership in `R̄` is a set of conditions with coefficients in `K`. The derivation on the
     `s`-curve is computed as `m D` with `m = s^(E−1)` at primitive levels, where `s′` is not a
     polynomial. `xOracle` picks `curvePrde` or this. Examples: `Examples/CurveInfRam`
     (`θ² = x t` with `t = eˣ` and `t = log x`; `θ² = log x`, whose `s`-curve is reducible).
   - `E` is now chosen by `xOracle`: the first divisor `> 1` of `lcm(1, …, n)` whose `R̄ₛ` has a
     primitive element (`eCands`). `θ³ = t` over `eˣ` tries `E = 2`, then takes `E = 3` (about
     55 s, mostly `normBasis`).
   - Primitive levels with any `1/t` coefficient `a`: `κ(a)` (the `c` with `a = c η − v′`) from
     `prde 0 [a, η]` (`primK`); example `log_kappa`, where this bound is the one that matters.
   - Deeper levels need no new code: `mkR` is `xOracle` one level down. `CurveInfDeep`:
     `θ² = t₁ t₂² + 1` over `ℚ(x)(eˣ)(log x)`, where the inner curve `Z² = t₁` is itself ramified
     at `t₁ = ∞` (about 45 s per example).
   - Left for step 7: the speed of `normBasis` over `ℚ(x)` (only if it gets in the way). Then
     proofs.
   - Proof plan (2026-12-16), curves over the constants first. There the unknowns are constants,
     so with the bounds the equation is linear algebra: `prdeAns` (`R2RdeAns`, code and
     examples done) takes `Z = Σ pᵢ wᵢ / Q`, `Q = gcd(H, H′) fq^Bi`, `deg pᵢ ≤ N + deg Q + eᵢ`,
     and returns the conditions on the coefficients. It answers in about a second on
     `y² = x³ + 1`, where milestone 1's `prdeCurve` (whose ansatz carries the discriminant and a
     much larger degree bound) takes about 2 minutes per call; once proved it replaces
     `prdeCurve`, which is what makes `∫ log(x) √(x³ + 1)` slow. The proof reuses:
     * milestone 1's local bound along a branch, `rde_branch_gen` (`RdeLocalGen`: `ord z ≥
       min(0, b + 1, −m)` for `z′ + a z = w`, `b` a bound on `w dX/dT`, `m` on the natural
       residues of `a dX/dT`), at finite branches (`X = c + Tᴺ`) and at infinite ones
       (`X = T^(−N)`);
     * integral over `C[x]` ⇔ order `≥ 0` at every finite branch (`isIntegral_iff_regAll`,
       `Setup.esem_isIntegral_iff`), and its analogue at infinity (to prove, from RTB's
       `InfOrd` / `RegularInf` and our `IntInf`);
     * `normBasis_spec` (integral basis, normal at infinity).
     Steps: (1) the orders of `gₘ` from `H` and the weighted degree; (2) the residues of
     `f dX/dT` at branches: at a simple pole `N res_c(f)`, a root of the indicial norm up to the
     factor `N` (bounded by `Bi`); at infinity `−N a`, `a = coefM1` (bounded by `primK`); (3) so
     `Q Z` is integral and of weighted degree `≤ N + deg Q`, hence in the span of `hs`;
     (4) `elRows` is exactly the condition `Σ λₖ colₖ = 0`. The general levels (`rdeAuto`, the
     loop at infinity and its oracles) come after, on the same bounds.
   - Done 2026-12-16 (proofs): `prdeAns_spec` (`R2AnsSpec`), `PRDESpec` for `prdeAns` on a
     curve over the constants, with `a = fr.1 / fr.2`, assuming the integral basis is normal at
     infinity (the conclusions of `normBasis_spec`) and the constants of `L` are `K`. Axioms:
     `propext`, `Classical.choice`, `Quot.sound`. Pieces: `R2AnsFin`/`R2AnsInf`/`R2AnsOrd`
     (orders at the finite and infinite branches), `R2AnsBi` and `R2AnsCode` (the code's bounds
     bound the rational residues), `R2AnsAsm` (`Q Z` integral and of bounded order at infinity),
     `R2AnsSpan`/`R2AnsHs` (hence in the span of the ansatz), `R2AnsCols` (the rows), and
     `R2AnsExists`. Over the constants `κ(a) = a`, so the bound at infinity now uses the complete
     rational-root test (`ansBounds`) in place of `rdeBounds`' `primK`.
     Left: plugging it into milestone 1's tower in place of `prdeCurve` (a bridge from
     `curveField` to this representation).
   - Done 2026-12-16: milestone 1's curve now uses it (`prdeCurveR2`, `CurvePrdeR2`): when `a`
     lies in `ℚ(θ)(x)` and the inverse check passes, `prdeNB`, else `prdeCurve`; proved either
     way. `primK` fixed: it took `κ(a)` from rational null vectors only, and missed it when `v`
     needs irrational constants (`Examples/PrimKappa`, `a = 1/x − √2` over `ℚ(√2)(x)`); it now
     uses `constNull` over all the constants and reads `c` off as a rational root.
     Measured in the interpreter: `∫ log(x)·√(x³ + 1)` ("not elementary") takes about 1 s of
     work with `prdeCurveR2` against about 60 s with `prdeCurve` (`lake env lean` run time 6.5 s
     against 65 s, about 5 s of which is loading).
     Next: the proofs of `rdeBounds` and `rdeAuto` at general levels.
   - Proof plan for general levels (2026-12-16). `infPrde` has the shape of milestone 1's
     `polyPrde` (proved in `PolyPrdeSpec`/`PolyPrdeComplete`), with vectors in the basis `w` in
     place of coefficients and an oracle in the residue algebra `R̄` in place of `K`'s `prde`, so
     its proofs follow those. In order:
     (A) foundations: `thetaD_spec` for any `t′ = w` (now only `w = 1`), then `derivMat_spec`
         (`E wᵢ′ = Σⱼ Mᵢⱼ wⱼ`, from `elDeriv_spec` and `toW_spec`); step 5's proofs need it too;
     (B) soundness of `infPrde`: the value of `resid` is the coordinates of
         `E (a Y′ + b Y − Σ cₘ Gₘ)`, `elimC` keeps the solutions, and the final rows hold every
         coordinate, so parameters meeting the rows give a solution (no bound or oracle needed);
     (C) completeness of `infPrde` given `N` and an oracle meeting `PRDESpec` in `R̄`: the
         top-down invariant (`coefInf` reads the coefficient of `t^(j+δ)` at infinity);
     (D) the oracles: `splitPrde`, `constPrde`, `curvePrde` (recursive), `ramPrde`, `xOracle`
         (the fuel of `primElt` needs a bound making it complete);
     (E) `rdeBounds` (Bronstein Props. 3.3–3.5) and the denominator `Q`, then `rdeAuto_spec`.
     Exponential levels done (2026-12-16): `rdeAuto_complete_exp` (`R2AutoComplete`), with the
     bounds at finite places (`rdeAuto_QZ_integral`) and at infinity (`rdeAuto_intInf_exp`)
     proved. Primitive levels: `rdeAuto_complete_prim` (`R2AutoPrim`), with `primK` proved
     (`primK_eq`) and the bound at infinity proved (`intInf_prim`).
   Over constants none of this is needed: Trager's method (steps 5–6) integrates without a Risch
   equation, and milestone 1's `prdeCurve` (proved) covers exp levels over a curve.
8. Curves over exp and log levels in the tower; the milestone theorem extended.
   Plan (2026-12-16). `Level.ext` (Tower.lean) is generic: it builds `K(t)` from any `Level`,
   using only the `RischField` specifications of the level below. So the wiring needed depends on
   whether anything is built on top of an algebraic level `L = K(t)(θ)` (`K` a level, `t` its
   exp or log generator, `θ` algebraic over `K(t)`).
   (a) **Algebraic tops** (milestone 2): for every level `K`, every `t` that `Level.ext`
       accepts and every `θ` whose minimal polynomial is absolutely irreducible over `K(t)`
       (T2f2), `integrate` on `L` decides elementary integrability, with the same `IntSpec` as
       `Level.decide`. Pieces: Hermite reduction (step 5), the log part (step 6 with the
       torsion test T1–T4), the polynomial part through the Risch equation on `L` (step 7,
       `rdeAuto`, coefficient `f ∈ K(t)`). Several algebraic tops are merged into one by a
       primitive element (DESIGN 2c). Covers `∫ √(eˣ + 1)`, `∫ log x · √(x + log x)`.
       First part done 2026-12-23 (branch `integrate-8a`): **`integrateL`** (`R2IntL`), the
       integrator on `L` with the log part as a hook. It writes `f` in the basis of `normBasis`,
       splits the special part off (`hermiteL`, `R2HermL`: at an exponential level
       `D = tˢ D₀`, `t ∤ D₀`, and `u tˢ + v D₀ = 1` give a normal part over `D₀` and a special part
       over `tˢ`), runs Hermite on the normal part, and then solves `Z′ = (h + s) − Σ cᵢ vᵢ` with
       `derivSolve` (`R2DerivSolve`: `rdeAuto` with `f = 0` and the level's oracle, its conditions
       solved in constants with `c₀ = 1` by `linSolve`). The `vᵢ` are the log derivatives the log
       part is to propose (an argument `vs`, `[]` until it is built). Proved:
       `hermiteL_spec` (no hypothesis on `D`), `rdeT_sound` (`R2RdeTSound`: constant solutions of
       `rdeT`'s conditions are solutions, for any bounds and oracle), `derivSolve_sound`,
       `derivSolve_complete`, `integrateL_sound` (`f = G′ + Σ cᵢ vᵢ`), `integrateL_complete` (over
       an `XLevel`: if `f = Z′ + Σ cᵢ vᵢ` for some `Z ∈ L` and constants `cᵢ`, it answers), and
       `invOk_of_sep` (`R2InvOkSep`: the inverse check passes on a separable curve, so these
       theorems take no `hinv`). With `vs = []` this decides whether `∫ f ∈ L`
       (`Examples/CurveIntL`). Left: the log part on `L` (the residues of `h`, of `s` at `t = 0`
       and above infinity; the torsion test over a tower level, T4), and its contract, Liouville
       on `L`: `f` elementary ⇒ `f = Z′ + Σ cᵢ vᵢ` for the proposed `vᵢ`. That gives the `nonElem`
       answer and `IntSpec` on `L`. Residues outside `K` make the `cᵢ` algebraic over `K`; then
       `derivSolve` has to run over `K(c̄)(t)(θ)` (a base change of the tower), not over `K`.
   (b) **Algebraic levels anywhere** (milestone 3, decided 2026-12-16: not dropped): a
       constructor `Level.alg`, so that `Level.ext` builds on `L`. Only needed when an exp or log
       argument involves `θ` (`∫ exp(√(log x))`); otherwise the exp or log moves below `θ`.
       `Level.ext` over `L` needs these `RischOps` on `L`:
       - `prde` with a general coefficient `f ∈ L` (step 7 meets only `f ∈ K(t)`).
       - `logDerivRel` on `L`, `ldrOk = IsEC L`.
       - `intRoots`, `ratRoots`, `cRoots`, `ratNull`: through coordinates, delegated to `K`.
       New algebraic constants (`θ² = 2t²`) re-base the tower over a larger number field.
   Design check of (b) (2026-12-16, Bronstein 1990 pp. 161–172, Risch 1979, GCL 1992 §12.8):
   no step found that fails.
   - Recursion. At the special places Bronstein reduces the Risch equation to Risch equations
     over `k(a₀, b)`, algebraic over the level `k` below (or to plain algebraic equations when
     `f` has a pole there). Step 7's residue algebra `R̄ = K[Z]/(m)` (dynamic evaluation, no
     factoring, ramification by `s = t^(1/E)`) is this recursion. The class "reduced finite
     algebraic extensions of tower levels" is closed under it: `prde` and `logDerivRel` on
     `K(t)(θ)` call them on `K[Z]/(m)`, one level lower. Halting by induction on the height.
   - `prde`, general `f`. Finite places: the denominator from the fractional ideals of `f` and
     the `gᵢ`; at simple poles of `f` a uniform bound from the integer residues (Trager's
     resultant, `intRoots`). Infinity: `ν_p(f)` can differ between the places over `∞`, so the
     top-down loop splits `R̄` by idempotents (read from `O_∞ / z^N O_∞`) and runs Bronstein's
     three cases (`f` with a pole, order 0, a zero) on each part, splitting again when a
     leading coefficient is a zero divisor. The exp bound `s` comes from `logDerivRel` over `R̄`
     (the trace does not suffice: `η = θ = √t` has trace `0`); the primitive bound `κ(a)`,
     `a ∈ R̄`, from `prde 0 [a, η]` over `R̄` (`intInf_prim`, generalized).
   - `logDerivRel` on `L`. Ordinary places: residues (Trager's resultant, `cRoots`), then
     linear algebra over `ℚ`. Special places: the order of `v` from `logDerivRel` over `R̄`
     (unique, since `exp(η)` is transcendental). Then `v` is found up to a factor in `K` (or in
     the algebraic closure of `K` in `L`) by a principality test, and that factor by `K`'s own
     `logDerivRel`. The search over multiples `n` halts with a torsion bound: T4's
     specialization argument, extended to levels that themselves contain algebraic levels
     (reduce to products of finite fields; no factoring over `ℚ`).
   - Risch 1979's structure theorem makes the monomial test (`TowerCheck`) linear algebra over
     `ℚ` even with algebraic levels (`n y′ = Σ nᵢ yᵢ′`, `z′/z = Σ rᵢ yᵢ′`). Optional:
     `logDerivRel` on `L` is needed anyway for the exp Risch-equation bounds.
   Risk: (a) is wiring once steps 5–7 and T1–T4 are proved. (b): unprovable risk low to
   medium (standard results); time risk high, 7–10 days on top of (a), mostly the split loop at
   infinity and its proofs. First de-risking step: a code prototype of that loop on
   `∫ exp(√(log x))`. Done 2026-12-16 (scratch, not committed): idempotents lifted mod
   `z^N` by Newton, per-component bounds, one shared linear system; on `θ² = t² + 1`,
   `t = eˣ` it found the two components and the solution `Y = θ`.

Root finding in number fields (2026-12-15): `rootsF` (`RootsFast.lean`) first guesses the roots by
p-adic lifting at a prime where the field's polynomial splits (`PadicCands.lean`, untrusted),
keeps the guesses that are roots, and runs RTB's norm method only on what is left; it is proved
sound and complete whatever the guesses are. It replaced RTB's `rootsIn` in our code and in the
certificate builder. Measured in the interpreter: the loop on `y² = x² − x` (field `ℚ(√2, i)`),
which ran out of memory before, takes seconds; `∫ 1/√(x³+1)` and `∫ x²/√(x³+1)` take about 25
seconds together (about 7 minutes each before). `∫ log(x)·√(x³ + 1)` still did not finish in 10
minutes. Profiled 2026-12-16: the exhaustive search is never reached; the time goes to the
curve's Risch-equation solver (`prdeCurve`, the generous linear-system ansatz of milestone 1),
about 2 minutes per call on this curve and called several times (the residue bound is also
recomputed for every basis element). Fixed 2026-12-16: the solver recomputed its ansatz
denominator (about 3 s, mostly the residue bound) for each of the 34 basis elements; computed once,
and with `comDen` now taking a least common multiple instead of a product, `∫ log(x)·√(x³ + 1)`
answers "not elementary" in about a minute. Step 7 is still needed for curves over `K(t)` (towers),
not for speed over constants.

## After the core work (not started)

- CI (GitHub Action), once the core is done: regression and timing tests for the speed-up work
  (e.g. the base search's `n!` orderings per fibre), so that small pull requests can be checked
  automatically; and a check that fails on any new axiom, open-gap hypothesis, `sorry`,
  `partial` or `unsafe` (today's `check.sh` scans, run on every push).

## Open gaps (2026-12-16)

Hypotheses that theorems may assume for now are tagged `OpenGap "name" P`
(`VerifiedRisch/OpenGap.lean`) and recorded in `scripts/open_gaps.txt`; `check.sh` lists every
declaration that uses one and fails on an unrecorded gap.

None open now.

Closed:

- **Abhyankar** (closed 2026-12-23; was a hypothesis by the user's decision of 2026-12-16):
  `t = s^E` with `E = lcm(1, …, n)` makes the residue algebra at infinity reduced, so `xOracle`
  finds `E` (`R2AbhPlug.abhyankar`; plan and pieces in `docs/ABHYANKAR_PLAN.md`).

- **PrimInf** (closed 2026-12-16 the same day; was a hypothesis): at a primitive level
  `t′ = η`, the degree bound at infinity for `Z′ + (fa/fq) Z = G` (Bronstein 1990, Prop. 3.5),
  now `R2BoundInfPrim.intInf_prim`. Proof: global, no completions. At a place `v` over `z = 1/t`
  with `ord(z) = e` and `ord(Z) = −k < −eN`, `u = Zᵉ zᵏ` is a unit and
  `u′/u + e f₀ + (e a + k η) z` has order `> e`. Approximants `U ≈ u`, `E ≈ 1` at `v` (≈ 1, ≈ 0 at
  the other places over `z`, Chinese remainder theorem) give a relation in `K[z]` by traces
  (RTB's `trace_logDeriv`: `Tr(U′/U) = N(U)′/N(U)`; a nilpotent has trace in `(z)`; an idempotent
  has trace `≡ d > 0`). Its coefficients of `z⁰` and `z¹` give `n (e a + k η) = y′` with `n > 0`
  (`deriv_of_rel2`), so `a = (−k/e) η − w′` and the hypothesis gives `k ≤ eN`. It needs no
  `η ≠ y′`. Files: `R2KzDeriv`, `R2RedMod`, `R2PlacesX`, `R2TraceRel`, `R2Rel2`,
  `R2PrimInfExpand`, `R2BoundInfPrim`.
- **Not a tagged gap, but not proved yet**: the completeness theorems (`rdeAuto_complete_of`)
  take the oracle's specification `OSpec` (`hO`) as a hypothesis. Proving it for `xOracle` is
  step (D): `splitPrde`, `constPrde`, `curvePrde` (recursive, by induction on the tower),
  `ramPrde` (the levels of `s = t^(1/E)`), `primElt`'s fuel, and Abhyankar (to be stated in Lean
  when (D) is set up: it needs the semantics of the residue algebra `R̄ₛ`, which do not exist yet).
  RTB's `hasBranchesInf` (Newton–Puiseux at infinity over the algebraic closure of any field of
  characteristic `0`) gives the branches; still to show: the ramification indices divide
  `lcm(1, …, n)`, and the bridge from branches to `R̄ₛ` being reduced.
  Done 2026-12-23 (wiring, `R2XTower`): `OSpec` for the oracle of every level of a tower, with
  no hypothesis left, so `rdeAuto` on a curve over any level is complete
  (`XLevel.rde_complete`). `XLevel` is a `Level` with its oracle (`XLevel.base`, `baseNf`, `ext`,
  `ext?`), the oracle of `K(t)` being `xOracle` with `mkR` the oracle of the level below;
  `orcSpec_step` proves its spec by induction on the tower. The recursion meets reducible curves
  (the inner curve of `curvePrde` is `R̄`, a product of fields), so `xOracle_spec_red`
  (`R2XOracleRed`) states `xOracle_spec` for a reduced `L`: the `s`-curve semantics (`R2SSetup`,
  `R2SFacts`, `R2SFacts2`, `R2SResC`, `ramSem_spec`) and `abhyankar` were generalized from fields
  to reduced algebras (no proof changed), and `curvePrde_spec_of` asks `mkR`'s spec only on
  curves with a `Setup`.
- **Seidenberg** is to be proved now, not assumed: differentiating creates no pole at infinity,
  so the derivation matrix in the basis `w̃` has no pole there (`hM` in `iStep_complete`).

## Survey of RTB (step 1)

- **The automatic pipeline is not proved to succeed.** `puiseuxAt`, `branchCert`,
  `autoCurveProb`, `autoGlobal`, `probeMissing` and `autoCoord` carry no completeness lemmas;
  `AutoPuiseux.lean` says its output is only checked. One piece is proved:
  `autoPlaceData_isSome` (`Torsion/PlaceComplete.lean`), the search for the multiplier `m_p`
  at a prime passing the global checks.
- **Existence is proved, not construction.** `exists_branchCert` (`Torsion/CertExistPt.lean`)
  gets branch certificates from `puiseux_split` (`Curves/Puiseux.lean`), which is Newton–Puiseux
  as an existence theorem in `K⟦T⟧` over an algebraically closed field, by induction with Hensel's
  lemma on a Hasse derivative. `exists_globalCert`, `exists_ibCert` and `exists_basis` give
  integral bases the same way. Our `certExistsK_of_curve` combines these, which is why
  milestone 1 needed a search.
- **Consequence for step 3.** Proving RTB's builders would mean proving properties of code with
  fixed fuel that we can't change. Our own proved Newton–Puiseux (step 2), generic over the
  field, is the better base: the mixed case needs Puiseux expansions over algebraic extensions
  of K(t) anyway (DESIGN.md, A7). The hard part is a computed precision that provably separates
  the branches (a discriminant-valuation bound).
- **RTB's mixed-case coverage.** RTB decides many special mixed cases: Kummer radicals over one
  exp or log level (`kp`, `ke`, `kq`, `kx`, `kr`, `ky`, `kv`, `kz` deciders), non-Kummer curves
  `θⁿ + Σ aᵢ(t) θⁱ = 0` over a log or exp level with restricted shapes at infinity (`NK*`),
  square roots of cubics over an exp level (the Mordell–Weil case, `kxAuto_decides`), and towers
  of exp and log over a curve over the constants (`elM_decides_any`). The general case, a curve
  given by its equation over an exp or log level, is not covered (GAPS.md, G1). Steps 4–7 check
  RTB's generic lemmas at each step before writing our own; `Mixed/NKIntBasis.lean` has an
  unproved Trager integral basis for curves over ℚ.

## Search beyond RTB (2026-12-15)

Asked by the user: is there Lean work to reuse? Checked Mathlib at our pin (v4.34), GitHub code
search, Reservoir-listed libraries and the Lean Zulip archive.

- **Mathlib (our pin):** no Puiseux expansions and no Newton polygons. It has the abstract
  pieces: Henselian rings, Weierstrass preparation, Dedekind domains and integral closure,
  basic function fields, the elliptic-curve group law. All noncomputable; they can help proofs
  but replace no step.
- **TauCeti** (Apache-2.0, Lean v4.37.0-rc2): Newton polygons over Laurent series with the
  slope–root dictionary (slopes are the orders of the Puiseux roots, with counts per face) and
  the Puiseux field algebraically closed. This is the theory behind proving a Newton-polygon
  algorithm complete (step 2). About 17k lines in the two directories; using it means porting
  the needed files to v4.34 (RTB and CompPoly are pinned there) or moving all pins.
- **deancureton/Puiseux** (also in LeanPool; Apache-2.0, v4.33): Puiseux's theorem as an
  existence result. RTB's `puiseux_split` already gives this.
- **Azurite** (Apache-2.0, v4.36): verified computable polynomials, factoring over finite fields
  only. Nothing over ℚ or number fields yet.
- **RingOfIntegersProject** (Lean 4): checks integral bases of number fields from SageMath
  certificates. Number fields only.
- **Not Lean:** a Coq proof of Puiseux's theorem (roglo/puiseuxth) and Isabelle's
  Formal_Puiseux_Series.
- **Not found:** integral bases of function fields, Hermite reduction or the Risch equation on
  curves, torsion on Jacobians of general curves.

Effect: no step can be skipped. Step 2 may reuse TauCeti's Newton-polygon theory for its
completeness proof, if a port is cheaper than proving the algorithm directly by RTB-style Hensel
induction (decided when step 2's proof is designed).
