# Abhyankar: plan and draft

Status (2026-12-23): **done.** `R2AbhPlug.abhyankar` proves `AbhyankarProp` for every curve
with a `Setup` of degree `n = k + 1 ≥ 2`, with `E = lcm(1, …, n)`. `xOracle_spec` now takes
`hab` as a plain hypothesis (no `OpenGap` tag) and `R2SSem.xOracle_spec_s` supplies it, so
`xOracle_spec_s` assumes only `hcurve`. The line in `scripts/open_gaps.txt` is deleted. The rest of
this note is the plan as it was written, kept for the route and the sizes; the "Done" section at
the end says what the code differs from it.

## The exact Lean statement

On `main`, in `VerifiedRisch/R2InfXSpec.lean` (namespace `VerifiedRisch.R2`):

```lean
variable {β : Type*} {K : Type u} [Field K] [Differential K]
  {O : COps (GFrac β)} (M : CField (GFrac β) K O) (n : ℕ)

/-- **The Abhyankar property**: some `E ∈ eCands n` has an `s`-curve whose residue algebra is
reduced. -/
def AbhyankarProp (fs : Row (GFrac β)) (o : Ord (GFrac β)) (e : List ℤ) (exp : Bool)
    (η : GFrac β) : Prop :=
  ∃ E ∈ eCands n, ∃ r, ramData O n fs exp η o e E = some r ∧
    ∃ (A : Type u) (_ : CommRing A) (_ : Algebra K A) (b : Module.Basis (Fin n) K A),
      IsTable M n b (resTableG O n r.fsS r.oS r.eS) ∧ IsReduced A
```

`xOracle_spec` (same file) assumes it, for the curve's degree `n = k + 1` with `k ≥ 1`, as

```lean
    (hab : OpenGap "Abhyankar" (1 ≤ k → AbhyankarProp (K := K) M (k + 1) fs o e exp η))
```

(For `k = 0` it proves the `none` branch directly, see "Where it sits".)

The goal is a theorem that discharges `hab` under `xOracle_spec`'s other hypotheses (a `Setup`
for the curve, `normBasis O (k + 1) fs = some (o, e)`, …), for example

```lean
theorem abhyankar (S : Setup M θ k fs) (hnb : normBasis O (k + 1) fs = some (o, e))
    (hk : 1 ≤ k) … : AbhyankarProp (K := K) M (k + 1) fs o e exp η
```

after which `hab` and the line in `scripts/open_gaps.txt` are deleted. The field-only core, which
needs none of the normal-basis machinery, is `abhyankar_field` below (draft).

## The statement in words

Let `F(t, θ) = 0` be the curve of a level of the tower, monic of degree `n` in `θ`, over `K(t)`
with `K` of characteristic 0. Put `t = s^E` and let `R̄ₛ = O_∞ / (1/s) O_∞` be the residue
algebra at infinity of the `s`-curve `F(s^E, θ) = 0`, where `O_∞` is the ring of functions
integral at infinity.

> **Abhyankar.** Some `E` dividing `lcm(1, …, n)` makes `R̄ₛ` reduced.

In fact `E = lcm(1, …, n)` always works: every ramification index over `t = ∞` is at most `n`,
so it divides `E`, and by Abhyankar's lemma the `s`-curve is then unramified over `s = ∞`. In
characteristic 0 everything is tame. The route below proves the unramified property directly
from Puiseux series, without places or Abhyankar's lemma itself.

## Where it sits

- `R2InfRam.xOracle`, the oracle at infinity, uses `curvePrde` when `R̄` has a primitive element.
  Otherwise it searches `E` in `eCands n` (the divisors `> 1` of `lcm(1, …, n)`) for the first
  `s`-curve whose `R̄ₛ` has one. `R2PrimEltSpec.primEltC_isSome` shows the search succeeds once
  `R̄ₛ` is reduced.
- `R2InfXSpec.xOracle_spec` takes the property as the hypothesis
  `hab : OpenGap "Abhyankar" (AbhyankarProp …)`. Proving it removes that hypothesis and the line
  in `scripts/open_gaps.txt`.
- `AbhyankarProp` is false as stated for `n = 1` (`eCands 1 = []`). This is fixed on `main`
  (B4): `xOracle_spec`'s `none` branch handles `n = 1` directly (`R̄` has a one-element basis, so
  it is reduced by `isReduced_of_basis_one`, so `primEltC_isSome` applies to the `t`-curve's own
  table), and `hab` is required only for `1 ≤ k`, that is `n ≥ 2`.

## Proof route

Take `E = lcm(1, …, n)`. Everything goes through the Puiseux splitting at infinity that
RischTragerBronstein (RTB) already proves (`Curves.split_inf`, `hasBranchesInf`) and the branch
bridge here (`Setup.intInf_of_regInf`, `Setup.ord_nonneg_of_intInf`).

1. **Orbit lemma.** Let `r` be a Laurent series root of `F(T^{-M}, Y)` over an algebraically
   closed field `K'`, with `M = N·E`. For `ζ` a primitive `M`-th root of unity, `T ↦ ζT` fixes the
   coefficients of that polynomial, so it permutes its roots. If `a` is the least `j > 0` with the
   rotation by `ζ^j` fixing `r`, the rotations by `ζ^0, …, ζ^{a-1}` give `a` distinct roots, so
   `a ≤ n`, so `a ∣ E`. Rotation by `ζ^a` fixing `r` means `M ∣ a·k` for every exponent `k` of
   `r`, hence `N ∣ k`.
2. **Unramified.** So along every branch of every component of the `s`-curve (with `1/s ↦ T^N`)
   every element is a series in `T^N`: its order is divisible by `N`.
3. **Reduced, for a field.** In a function field with that property, `R̄ = O_∞/(1/s)` is reduced.
   If `x ∈ O_∞` and `x^m ∈ (1/s)O_∞`, then along each branch `m·ord x ≥ N`, so `ord x > 0`, so
   `ord x ≥ N` (a multiple of `N`). So `x / (1/s)` has order `≥ 0` along every branch, so it is
   integral at infinity, and `x ∈ (1/s)O_∞`.
4. **Reduced, for the `s`-curve.** The `s`-curve's algebra `B` is often reducible over `K(s)`
   (already `θ² = t` with `E = 2` gives `θ² = s²`). It is reduced and a finite product of fields,
   each generated by a root of a monic factor of `F(s^E, Y)`, so `R̄(B) = ∏ R̄(Bᵢ)` is reduced by
   step 3.
5. **Plug in.** With the normal basis known to be correct for a reduced (not necessarily
   irreducible) curve, `resTableG` of the `s`-curve is the table of a basis of `R̄(B)`, which gives
   `AbhyankarProp`.

Steps 1–3 need only fields (part A). Steps 4–5 need the semantics of `normBasis` for a reduced
algebra (part B).

## Parts and sizes

### Part A: field-only lemmas (new files only)

| # | content | lines | risk | status |
|---|---|---|---|---|
| A0 | `lcmUpTo n`; `a ≤ n → a ∣ lcmUpTo n`; `lcmUpTo n ∈ eCands n` for `n ≥ 2` | 40–80 | none | done |
| A1a | `rot ζ : LaurentSeries K' →+* LaurentSeries K'` with coefficients `ζ^k · f_k`; composition; fixes `infSub M p` when `ζ^M = 1` | 100–180 | low | done |
| A1b | the orbit lemma (step 1), `root_support_dvd` and its corollary `spread_root_dvd` | 150–300 | **medium** | done |
| A2 | `expandL N` (`k ↦ N·k`), its order, and `N ∣ k` on the support ⇒ in its range | 60–120 | low | done |
| A3 | `TCurve`: a curve over `K(X)` without the full `Setup`, and copies of the three branch lemmas above for it | 150–300 | low | done |
| A4 | `TCurve.ofRoot`: a field generated over `K(X)` by a root of a monic `G` gives a `TCurve` whose curve divides `G` (minimal polynomial over `K[X]`) | 150–300 | medium | done |
| A5 | `TCurve.unram_of_spread` (step 2) | 120–250 | low–medium | done |
| A6 | `TCurve.rbar_isReduced` (step 3) and `abhyankar_field` | 120–250 | low | done |

Part A total: about 20 lemmas, 900–1,500 lines.

### Part B: plug-in

| # | content | lines | risk | status |
|---|---|---|---|---|
| B1 | the `s`-curve algebra is a finite product of fields, each generated by a root of a monic factor of `F(s^E, Y)` (Chinese remainder for a squarefree polynomial, Gauss's lemma for `K[s]` coefficients) | 200–350 | low–medium | done |
| B2 | integral at infinity in `B` ⇔ in every factor; `R̄(B)` reduced from A6 | 80–150 | low | done |
| B3 | `abhyankar : 2 ≤ n → AbhyankarProp …` from B2 and the correctness of `resTableG` for the `s`-curve | 50–100 | low | done |
| B4 | the `n = 1` case in `xOracle_spec` (above) | 30–80 | low | done |

Part B total: 350–600 lines, once its prerequisite exists: `normBasis_spec` and
`resTableG_isTable` for a reduced finite separable algebra rather than a field, plus a model of
the `s`-curve (`B = AdjoinRoot F(s^E, ·)` over `K(s)`, separable since its discriminant is
`disc(F)(s^E) ≠ 0`).

Both prerequisites are planned here: the reduced-algebra `normBasis_spec` is part of the
reducible-curve work (`hcurve`), and the `s`-curve model is the first step of the `s`-curve
semantics (`hSsem`), which comes after it. So whoever takes Abhyankar can start with part A now,
and part B should find its prerequisites in place.

## Riskiest lemma

A1b, the orbit lemma. The mathematics is elementary, but it needs the rotation ring hom on
`LaurentSeries` (A1a; Mathlib has `PowerSeries.rescale` but no Laurent version) and a careful
root count over `LaurentSeries K'` (`Polynomial.card_roots'`). If it fails, the fallback is to read
the ramification index off RTB's Puiseux construction, which is harder.

A1b is now proved (`root_support_dvd` and `spread_root_dvd` in `R2AbhOrbit.lean`), so this risk
is gone. Of the remaining part A lemmas, A4 is the one marked medium.

The bigger risk to closing the gap is outside Abhyankar itself: part B waits on the
reduced-algebra version of `normBasis_spec`.

## What exists

On `main`:

- The statement `AbhyankarProp` and its use as `hab` in `xOracle_spec` (`R2InfXSpec.lean`);
  `eCands`, `spread`, `ramData`, `xOracle` (`R2InfRam.lean`).
- `primEltC_isSome` (`R2PrimEltSpec.lean`): the primitive element search succeeds on the table of
  a reduced algebra.
- The residue algebra at infinity for a field: `oInf`, `zO`, `RBar` (`R2RbarDef.lean`), `IntInf`
  (`R2Zmap.lean`).
- Branches at infinity and their orders: `IBr`, `emb_pE_inf` (`R2AnsInf.lean`), `Setup.emb_zV`,
  `Setup.ord_nonneg_of_intInf` (`R2AnsOrd.lean`), `Setup.intInf_of_regInf` (`R2InfBridge.lean`).
- From RTB: `CurveData`, `split_inf` / `hasBranchesInf`, `Differential.infSub`.
- Part A, lemmas A0–A2: `lcmUpTo`, `lcmUpTo_pos`, `dvd_lcmUpTo` (`LcmUpTo.lean`, which imports
  only Mathlib), `eCands_eq`, `lcmUpTo_mem_eCands` (`R2AbhLcm.lean`), `rot`, `rot_coeff`,
  `rot_rot`, `rot_infSub` (`R2AbhRot.lean`), `root_support_dvd`, `spread_root_dvd`
  (`R2AbhOrbit.lean`), `expandL`, `order_expandL`, `exists_expandL_of_dvd`,
  `dvd_order_of_mem_range` (`R2AbhExpand.lean`). The certificate builder's search (N5) already
  uses `root_support_dvd` at finite points (`PuiseuxLcm.exists_roots_lcm`).
- B4: the `n = 1` case of `xOracle_spec`, with `isReduced_of_basis_one` (`R2InfXSpec.lean`).

A3–A6 and B1–B3 remain.

## Draft statements

Names and implicit arguments may change to fit the code; what each says should not. Namespace
`VerifiedRisch.R2`. A0–A2 are proved with these statements (the code is the reference for
them); A3 onward are still drafts.

```lean
-- A0
def lcmUpTo (n : ℕ) : ℕ := (List.range n).foldl (fun a i ↦ Nat.lcm a (i + 1)) 1
lemma dvd_lcmUpTo {a n : ℕ} (ha : 0 < a) (h : a ≤ n) : a ∣ lcmUpTo n
lemma lcmUpTo_mem_eCands {n : ℕ} (hn : 2 ≤ n) : lcmUpTo n ∈ eCands n

-- A1a
noncomputable def rot (ζ : K') (hζ : ζ ≠ 0) : LaurentSeries K' →+* LaurentSeries K'
lemma rot_coeff (f : LaurentSeries K') (k : ℤ) : (rot ζ hζ f).coeff k = ζ ^ k * f.coeff k
lemma rot_infSub (M : ℕ) (hM : ζ ^ M = 1) (p : C[X]) :
    rot ζ hζ (Differential.infSub M p) = Differential.infSub M p

-- A1b
theorem root_support_dvd [IsAlgClosed K'] [CharZero K']
    (P : (LaurentSeries K')[X]) (hP : P.Monic) (N : ℕ) (hN : 0 < N)
    (hc : ∀ i, ∀ k ∈ (P.coeff i).support, ((N * lcmUpTo P.natDegree : ℕ) : ℤ) ∣ k)
    (r : LaurentSeries K') (hr : P.eval r = 0) : ∀ k ∈ r.support, (N : ℤ) ∣ k

-- A2
noncomputable def expandL (N : ℕ) (hN : 0 < N) : LaurentSeries K' →+* LaurentSeries K'
lemma exists_expandL_of_dvd (r : LaurentSeries K') (h : ∀ k ∈ r.support, (N : ℤ) ∣ k) :
    ∃ φ, r = expandL N hN φ

-- A3, A4: a curve without a Setup
structure TCurve (K L' : Type*) … where
  S : Curves.CurveData K L'
  hx : S.x = algebraMap K[X] L' X
  top : ∀ z : L', z ∈ K⟮S.x⟯⟮S.y⟯
theorem TCurve.ofRoot (G : K[X][X]) (hG : G.Monic) (y : L')
    (hy : (G.map (algebraMap K[X] L')).eval y = 0)
    (hgen : ∀ z : L', z ∈ K⟮algebraMap K[X] L' X⟯⟮y⟯) :
    ∃ T : TCurve K L', T.S.y = y ∧ T.S.F ∣ G

-- A5
theorem TCurve.unram_of_spread (T : TCurve K L') (G : K[X][X]) (hG : G.Monic)
    (hn : 0 < G.natDegree) (hdvd : T.S.F ∣ G.map (Polynomial.expand K (lcmUpTo G.natDegree)))
    (β : IBr T.S K') (v : K⟮T.S.x⟯⟮T.S.y⟯) : (β.N : ℤ) ∣ (β.emb v).order

-- A6
theorem TCurve.rbar_isReduced (T : TCurve K L')
    (hU : ∀ (β : IBr T.S K') (v : K⟮T.S.x⟯⟮T.S.y⟯), (β.N : ℤ) ∣ (β.emb v).order) :
    IsReduced (RBar K L')
theorem abhyankar_field (G : K[X][X]) (hG : G.Monic) (hn : 0 < G.natDegree) (y : L')
    (hy : ((G.map (Polynomial.expand K (lcmUpTo G.natDegree))).map
      (algebraMap K[X] L')).eval y = 0)
    (hgen : ∀ z : L', z ∈ K⟮algebraMap K[X] L' X⟯⟮y⟯) : IsReduced (RBar K L')

-- B3
theorem abhyankar (hn : 2 ≤ n) … : AbhyankarProp M n fs o e exp η
```

Proof sketches, in the order above:

- A1a: build `rot` as a `HahnSeries` with the same support; `map_mul` from
  `HahnSeries.coeff_mul` and `zpow_add₀`. `rot_infSub`: `infSub M p` is supported on multiples
  of `M`.
- A1b: a primitive `M`-th root of unity `ζ` (`M = N · lcmUpTo n`); every `rot (ζ^j) r` is a root
  of `P`; `a := Nat.find (∃ j, 0 < j ∧ rot (ζ^j) r = r)`; the `a` rotations are distinct, so
  `a ≤ n` and `a ∣ lcmUpTo n`; then `IsPrimitiveRoot.zpow_eq_one_iff_dvd` gives `N ∣ k`.
  `spread_root_dvd` is the case `P = F.map (infSub M)`.
- A5: the branch series is a root of `G(T^{-N·E}, Y)` (`infSub N (expand E p) = infSub (N·E) p`),
  so A1b and A2 put it in the range of `expandL N`; so does the image of `x`; the branch embedding
  is a field hom out of `K⟮x⟯⟮y⟯`, so its whole image lies in that subfield.
- A6: step 3 above, with `emb_z` for the order of `1/s` and `intInf_of_regInf` at the end.
  `abhyankar_field`: `ofRoot` on `G.map (expand …)`, then A5 and A6 with
  `K' = AlgebraicClosure K`.

## Done (2026-12-23): how the code differs from the drafts

- A3–A6 (`R2AbhCurve`, `R2AbhOfRoot`, `R2AbhUnram`, `R2AbhRbar`): `TCurve` is a pair
  `(S : CurveData K L, hx : S.x = t)`; `TCurve.ofRoot` takes `aeval y G = 0` and uses
  `minpoly K[X] y` with `minpoly.isIntegrallyClosed_dvd` (no `RatFunc K`); `unram_of_spread` is
  `TCurve.dvd_order_emb`; A6 takes `htop : ∀ z, z ∈ K⟮x⟯⟮y⟯`; the lemmas that go through
  `ord_nonneg_of_intInf` need `[Differential K] [CharZero K] [CharZero L]`.
- B1 (`R2AbhFac`): no Chinese remainder or Gauss's lemma was needed. The factor fields
  `Fac B 𝔪` of `B = SB K k E p` (from the reducible-curve work) are each generated over `K(s)` by
  the image of `Y` (`SB.fac_mem_adjoin`), a root of the monic `gPoly(s^E, Y)` over `K[s]`
  (`SB.aeval_fac_Y`), so `abhyankar_field` applies to each (`SB.fac_rbar_isReduced`). `ofRoot`'s
  Gauss step (the minimal polynomial over `K[s]` divides `gPoly(s^E, Y)`) covers the factor.
- B2 (`R2AbhFac`): `rbar_isReduced_of_factors`, for any reduced Artinian `K[t]`-algebra whose
  nonzero polynomials are units: an `x` with `x^m ∈ (1/t)O_∞` has `x·t` integral at infinity
  in every factor (by the factor's reduced `R̄`), hence in `B` (`intInf_iff_forall_factor`).
  `SB.rbar_isReduced` combines B1 and B2 for a separable `sPoly`.
- B3 (`R2AbhPlug`): `abhyankar (S : Setup M θ k fs) (hk : 1 ≤ k) o e exp η`, with
  `E = lcmUpTo (k + 1)`, `sPoly_separable` for separability, `sResAlg` for the normal basis of
  the `s`-curve and its table, and `ramData_eq_some` (`ramData` succeeds once that normal basis
  is found). `A = RBar K (SB K k E (rsem M fs))` with `sResAlg`'s basis.
- Wiring: `xOracle_spec`'s `hab` is now an untagged hypothesis; `xOracle_spec_s` drops it.
