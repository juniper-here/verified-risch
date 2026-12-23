import VerifiedRisch.R2DivGE
import RischTragerBronstein.Torsion.Gcd
import RischTragerBronstein.Torsion.CertBasis3
import RischTragerBronstein.Torsion.Conj
import RischTragerBronstein.Torsion.TorsOrdExist1

/-!
# RTB's principality in the `≥` form gives a generator of our ideal (milestone 2, N6 converse)

`R2DivGE` proved: a generator of our ideal code makes RTB's `princTest` hold. This file proves the
converse: if RTB's `DivGE` has a witness `γ` (`div γ ≥ Γ − c ∞ₓ`, `deg Γ = c n`), then `princGen`
finds a generator of the ideal code `I` of the matching divisor.

**The normalization at infinity** (the design choice the converse needed; also in
`docs/M2_PLAN.md`, 6e T2). RTB's divisors have the shape `Γ − c ∞ₓ` with `Γ ≥ 0` on finite places
and `∞ₓ` the pullback of `x = ∞`; our ideal codes describe a divisor `D` on the finite places only,
and `princGen` looks for a generator with order `0` above infinity. The two are matched by one
polynomial `q ∈ K[x]` of degree `c` whose roots are among the system's abscissas `a j`:

  `D = Γ − div₀(q)`, i.e. `n β = Γ β − N_β · mult_{β.a}(q)` along each finite branch,

so that `u = γ / q` has divisor `Γ − c ∞ₓ − div(q) = D` with order `0` above infinity
(`deg q = c`), and `I = u Ō`. RTB's place certificates (`T3Pl*`) use `q = ∏ⱼ (x − a j)^{eL}`
(multiplicities `s ρ_π + eL e_π`), which is the case `mult_{a j}(q) = eL` here.

* `CurveData.transfer_root_fin`, `transfer_root_inf`: a branch given by one root (our `Br`, `IBr`)
  has orders proportional to those of some branch of any split system above the same point
  (RTB's `order_transfer` after lifting the system to `N₀ N'`);
* `ordIs_transfer`: the orders of an ideal along two such branches are proportional too;
* **`princGen_of_divGE`**: RTB's `DivGE` witness ⇒ `princGen` returns a generator;
* `princGen_of_princTest`: the same from RTB's linear-algebra test `princTest` at `(Γ, c)`
  (through `principal_iff_test`).

Exactness of `γ`'s orders comes from RTB's `divGE_exact` (principal divisors have degree `0`), so
no separate degree argument is needed here.
-/

open Polynomial HahnSeries Curves Differential IntermediateField

namespace Curves

section Transfer

variable {C L K : Type*} [Field C] [Field L] [Algebra C L] [Field K] [Algebra C K]

namespace CurveData

variable (S : CurveData C L)

/-- **A root at `N'` against a split system at `N₀`, above a finite point.** -/
lemma transfer_root_fin (b : K) (N0 N' : ℕ) (hN0 : 0 < N0) (hN' : 0 < N')
    (l0 : List (LaurentSeries K))
    (hl0 : S.F.map (branchSub N0 b) = (l0.map fun r ↦ X - Polynomial.C r).prod)
    (r' : LaurentSeries K) (hr' : (S.F.map (branchSub N' b)).eval r' = 0) :
    ∃ r, ∃ hr : r ∈ l0, ∀ u : C⟮S.x⟯⟮S.y⟯,
      (N0 : ℤ) * (S.embG (branchSub N' b) (branchSub_injective N' hN' b) r' hr' u).order =
      N' * (S.embG (branchSub N0 b) (branchSub_injective N0 hN0 b) r (S.root_of_mem hl0 hr)
        u).order := by
  set l' := l0.map (lsub N' hN') with hl'def
  have hl' : S.F.map (branchSub (N0 * N') b) = (l'.map fun r ↦ X - Polynomial.C r).prod := by
    rw [← lsub_comp_branchSub N' hN' N0 b, ← Polynomial.map_map, hl0, Polynomial.map_list_prod,
      List.map_map, hl'def, List.map_map]
    congr 1
    refine List.map_congr_left fun r _ ↦ ?_
    simp
  have hρ' : (S.F.map (branchSub (N0 * N') b)).eval (lsub N0 hN0 r') = 0 := by
    rw [mul_comm, ← lsub_comp_branchSub N0 hN0 N' b, ← Polynomial.map_map, eval_map,
      eval₂_at_apply, hr', map_zero]
  have hmem : lsub N0 hN0 r' ∈ l' := by
    have h := hρ'
    rw [hl', eval_list_prod, List.prod_eq_zero_iff, List.map_map] at h
    obtain ⟨s, hs, hs0⟩ := List.mem_map.mp h
    simp only [Function.comp_apply, eval_sub, eval_X, eval_C, sub_eq_zero] at hs0
    rwa [hs0]
  obtain ⟨r, hr, h⟩ := S.order_transfer b N0 (N0 * N') hN0 (Nat.mul_pos hN0 hN') l0 l' hl0 hl'
    _ hmem
  refine ⟨r, hr, fun u ↦ ?_⟩
  have e := S.embG_lsub_fin N0 hN0 N' hN' b r' hr' hρ' u
  have h1 := h u
  have e' : S.embG (branchSub (N0 * N') b) (branchSub_injective _ (Nat.mul_pos hN0 hN') b)
      (lsub N0 hN0 r') (S.root_of_mem hl' hmem) u =
      lsub N0 hN0 (S.embG (branchSub N' b) (branchSub_injective N' hN' b) r' hr' u) := e
  rw [e', order_lsub'] at h1
  have hN0z : (N0 : ℤ) ≠ 0 := by exact_mod_cast hN0.ne'
  refine mul_left_cancel₀ hN0z ?_
  push_cast at h1
  rw [h1]; ring

/-- **A root at `N'` against a split system at `N₀`, above infinity.** -/
lemma transfer_root_inf (N0 N' : ℕ) (hN0 : 0 < N0) (hN' : 0 < N')
    (l0 : List (LaurentSeries K))
    (hl0 : S.F.map (infSub N0) = (l0.map fun r ↦ X - Polynomial.C r).prod)
    (r' : LaurentSeries K) (hr' : (S.F.map (infSub N')).eval r' = 0) :
    ∃ r, ∃ hr : r ∈ l0, ∀ u : C⟮S.x⟯⟮S.y⟯,
      (N0 : ℤ) * (S.embG (infSub N') (infSub_injective N' hN') r' hr' u).order =
      N' * (S.embG (infSub N0) (infSub_injective N0 hN0) r (S.root_of_mem hl0 hr) u).order := by
  set l' := l0.map (lsub N' hN') with hl'def
  have hl' : S.F.map (infSub (C := C) (K := K) (N0 * N')) =
      (l'.map fun r ↦ X - Polynomial.C r).prod := by
    rw [← lsub_comp_infSub N' hN' N0, ← Polynomial.map_map, hl0, Polynomial.map_list_prod,
      List.map_map, hl'def, List.map_map]
    congr 1
    refine List.map_congr_left fun r _ ↦ ?_
    simp
  have hρ' : (S.F.map (infSub (C := C) (K := K) (N0 * N'))).eval (lsub N0 hN0 r') = 0 := by
    rw [mul_comm, ← lsub_comp_infSub N0 hN0 N', ← Polynomial.map_map, eval_map,
      eval₂_at_apply, hr', map_zero]
  have hmem : lsub N0 hN0 r' ∈ l' := by
    have h := hρ'
    rw [hl', eval_list_prod, List.prod_eq_zero_iff, List.map_map] at h
    obtain ⟨s, hs, hs0⟩ := List.mem_map.mp h
    simp only [Function.comp_apply, eval_sub, eval_X, eval_C, sub_eq_zero] at hs0
    rwa [hs0]
  obtain ⟨r, hr, h⟩ := S.order_transfer_inf N0 (N0 * N') hN0 (Nat.mul_pos hN0 hN') l0 l' hl0 hl'
    _ hmem
  refine ⟨r, hr, fun u ↦ ?_⟩
  have e := S.embG_lsub_inf N0 hN0 N' hN' r' hr' hρ' u
  have h1 := h u
  have e' : S.embG (infSub (N0 * N')) (infSub_injective _ (Nat.mul_pos hN0 hN'))
      (lsub N0 hN0 r') (S.root_of_mem hl' hmem) u =
      lsub N0 hN0 (S.embG (infSub N') (infSub_injective N' hN') r' hr' u) := e
  rw [e', order_lsub'] at h1
  have hN0z : (N0 : ℤ) ≠ 0 := by exact_mod_cast hN0.ne'
  refine mul_left_cancel₀ hN0z ?_
  push_cast at h1
  rw [h1]; ring

end CurveData

end Transfer

end Curves

namespace VerifiedRisch.R2

set_option linter.unusedSectionVars false

open GPoly Ech Round2

variable {α K : Type*} [Field K] [CharZero K] [Differential K] {O : COps α} {M : CField α K O}
variable {L : Type*} [Field L] [CharZero L] [Algebra K[X] L] [FaithfulSMul K[X] L]
  [NoZeroSMulDivisors K[X] L] [Algebra K L] [IsScalarTower K K[X] L] {θ : L} {k : ℕ}
  {fs : Row α}

section Ord

variable (S : Setup M θ k fs) {K' : Type*} [Field K'] [Algebra K K']

/-- **Orders of an ideal along proportional branches are proportional.** -/
lemma ordIs_transfer {β β' : Br (S.curve fs) K'} {I : Submodule K[X] L} {c c' : ℤ} {A B : ℤ}
    (hA : 0 < A) (hB : 0 < B)
    (h : ∀ v : K⟮(S.curve fs).x⟯⟮(S.curve fs).y⟯, A * β.ord v = B * β'.ord v)
    (hc : OrdIs S β I c) (hc' : OrdIs S β' I c') : A * c = B * c' := by
  obtain ⟨y, hy, hy0, hyc⟩ := hc.2
  obtain ⟨y', hy', hy0', hyc'⟩ := hc'.2
  have h1 := hc'.1 y hy hy0
  have h2 := hc.1 y' hy' hy0'
  have e1 := h y
  have e2 := h y'
  rw [hyc] at e1
  rw [hyc'] at e2
  have i1 : B * c' ≤ A * c := by rw [e1]; exact mul_le_mul_of_nonneg_left h1 hB.le
  have i2 : A * c ≤ B * c' := by rw [← e2]; exact mul_le_mul_of_nonneg_left h2 hA.le
  exact le_antisymm i2 i1

/-- **Orders given by an ideal are consistent under transfer**: if `Z` has order `s β` along
every branch, then `n = −s` (the orders of `(Ō : Z)`) satisfies the transfer condition of
`princGen_of_divGE`. -/
lemma cons_of_ordIs (Z : Submodule K[X] L) (s : Br (S.curve fs) K' → ℤ)
    (hs : ∀ β, OrdIs S β Z (s β)) (β β' : Br (S.curve fs) K') (A B : ℤ) (hA : 0 < A)
    (hB : 0 < B) (h : ∀ v, A * β.ord v = B * β'.ord v) : A * -s β = B * -s β' := by
  have := ordIs_transfer S hA hB h (hs β) (hs β')
  linarith

end Ord

/-- The order of a quotient in `K((T))`. -/
lemma order_mul_inv {K' : Type*} [Field K'] (a b : LaurentSeries K') (ha : a ≠ 0) (hb : b ≠ 0) :
    (a * b⁻¹).order = a.order - b.order := by
  have h := order_mul (mul_ne_zero ha (inv_ne_zero hb)) hb
  rw [mul_assoc, inv_mul_cancel₀ hb, mul_one] at h
  omega

local notation "QK" => AlgebraicClosure K

variable (F : Type*) [Field F] [Algebra K[X] F] [IsFractionRing K[X] F] [Algebra F L]
  [IsScalarTower K[X] F L] [Algebra.IsSeparable F L]
variable (S : Setup M θ k fs)
  (hsp : ⊤ ≤ Submodule.span F (Set.range fun i : Fin (k + 1) ↦ θ ^ (i : ℕ)))
  {oW : Ord α} (G : Good M k oW) (Ob : Subalgebra K[X] L) (hO : ∀ x, x ∈ Ob ↔ x ∈ ordOf M θ k oW)

include hsp hO in
/-- **RTB's principality gives a generator of our ideal** (N6, the converse of
`Setup.princTest_of_gen`). Let `I` be the ideal code of the finite divisor `n` (cut out by the
orders `n β`; `n` consistent under reparametrisation of branches, e.g. `n = −ord Z` for an ideal
`Z` with known orders, `cons_of_ordIs`), and let `n = Γ − div₀(q)` along the branches, with `q ∈ K[x]`
of degree `c` with its roots among the abscissas `a j` and `n = 0` away from them. If some
`γ ≠ 0` has `div γ ≥ Γ − c ∞ₓ` (RTB's `DivGE`, with `deg Γ = c n`), then `princGen` returns a
generator of `I` (namely `γ / q` generates it, with order `0` above infinity). -/
theorem princGen_of_divGE {oI : Ord α} (hI : infBasis O (k + 1) fs = some oI) {I : Idl α}
    (hIr : RowsOK M (k + 1) I) (hl : I.2.length = k + 1) (hd : toPoly M I.1 ≠ 0)
    (hq : (matOf M (k + 1) I.2).det ≠ 0)
    (hreg : ∀ v : K⟮(S.curve fs).x⟯⟮(S.curve fs).y⟯, (v : L) ∈ Ob ↔ RegAll QK v)
    (n : Br (S.curve fs) QK → ℤ)
    (hn : ∀ x : K⟮(S.curve fs).x⟯⟮(S.curve fs).y⟯,
      (x : L) ∈ fracI M S G Ob hO I ↔ ∀ β, x ≠ 0 → n β ≤ β.ord x)
    (hcons : ∀ (β β' : Br (S.curve fs) QK) (A B : ℤ), 0 < A → 0 < B →
      (∀ v, A * β.ord v = B * β'.ord v) → A * n β = B * n β')
    {J : Type*} [Fintype J] (a : J → K) (ha : Function.Injective a) (N : J → ℕ)
    (hN : ∀ j, 0 < N j) (lf : J → List (LaurentSeries QK))
    (hlf : ∀ j, (S.curve fs).F.map (branchSub (N j) (algebraMap K QK (a j))) =
      ((lf j).map fun r ↦ X - Polynomial.C r).prod)
    (Γ : J → LaurentSeries QK → ℕ) (dΓ : J → ℕ) (hdΓ : ∀ j, ((lf j).map (Γ j)).sum = N j * dΓ j)
    (q : K[X]) (hq0 : q ≠ 0) (hsumΓ : ∑ j, dΓ j = q.natDegree * (S.curve fs).F.natDegree)
    (hqr : ∀ z : QK, (q.map (algebraMap K QK)).IsRoot z →
      z ∈ Set.range fun j ↦ algebraMap K QK (a j))
    (hsys : ∀ j r (hr : r ∈ lf j),
      n (Br.ofSystem (S.curve fs) (a j) (N j) (hN j) (lf j) (hlf j) r hr) =
        (Γ j r : ℤ) - N j * (q.map (algebraMap K QK)).rootMultiplicity (algebraMap K QK (a j)))
    (hoff : ∀ β : Br (S.curve fs) QK, β.a ∉ Set.range (fun j ↦ algebraMap K QK (a j)) → n β = 0)
    (γ : K⟮(S.curve fs).x⟯⟮(S.curve fs).y⟯) (hγ0 : γ ≠ 0)
    (hγ : (S.curve fs).DivGE a N hN lf hlf Γ q.natDegree γ) :
    ∃ g, princGen O (k + 1) fs oW oI I = some (some g) := by
  classical
  have hBr : (S.curve fs).HasBranches QK := (S.curve fs).hasBranches
  have hBI : (S.curve fs).HasBranchesInf QK := (S.curve fs).hasBranchesInf
  obtain ⟨hex1, hex2, hex3⟩ :=
    (S.curve fs).divGE_exact hBr hBI a ha N hN lf hlf Γ q.natDegree dΓ hdΓ hsumΓ γ hγ0 hγ
  -- the polynomial `q(x)` and its expansions
  set qq : K⟮(S.curve fs).x⟯⟮(S.curve fs).y⟯ := ⟨aeval (S.curve fs).x q, (S.curve fs).aeval_mem q⟩ with hqqdef
  have hqq : ∀ (g : K[X] →+* LaurentSeries QK) (hg : Function.Injective g) (Y : LaurentSeries QK)
      (hY : ((S.curve fs).F.map g).eval Y = 0), (S.curve fs).embG g hg Y hY qq = g q :=
    fun g hg Y hY ↦ (S.curve fs).embG_polyX g hg Y hY q _
  have hqq0 : qq ≠ 0 := by
    intro h0
    apply (S.curve fs).htr
    exact ⟨q, hq0, congrArg Subtype.val h0⟩
  set u : K⟮(S.curve fs).x⟯⟮(S.curve fs).y⟯ := γ * qq⁻¹ with hudef
  have hu0 : u ≠ 0 := mul_ne_zero hγ0 (inv_ne_zero hqq0)
  -- orders of `u` along an embedding
  have hemb : ∀ (φ : K⟮(S.curve fs).x⟯⟮(S.curve fs).y⟯ →+* LaurentSeries QK), Function.Injective φ →
      (φ u).order = (φ γ).order - (φ qq).order := fun φ hφ ↦ by
    rw [hudef, map_mul, map_inv₀]
    exact order_mul_inv _ _ ((map_ne_zero_iff _ hφ).2 hγ0) ((map_ne_zero_iff _ hφ).2 hqq0)
  -- **finite branches**: the order of `u` is `n`
  have hord : ∀ β : Br (S.curve fs) QK, β.ord u = n β := by
    intro β
    obtain ⟨b, Nb, hNb, rb, hrb⟩ := β
    have hNb' : 0 < Nb := Nat.pos_of_ne_zero hNb
    show (Br.emb ⟨b, Nb, hNb, rb, hrb⟩ u).order = _
    rw [hemb _ (RingHom.injective _)]
    simp only [Br.emb]
    by_cases hA : ∃ j, algebraMap K QK (a j) = b
    · obtain ⟨j, rfl⟩ := hA
      obtain ⟨r0, hr0, htr⟩ := (S.curve fs).transfer_root_fin (algebraMap K QK (a j)) (N j) Nb (hN j) hNb' (lf j) (hlf j)
        rb hrb
      set β0 := Br.ofSystem (S.curve fs) (a j) (N j) (hN j) (lf j) (hlf j) r0 hr0
      have hcons := hcons ⟨algebraMap K QK (a j), Nb, hNb, rb, hrb⟩ β0 (N j) Nb
        (by exact_mod_cast hN j) (by exact_mod_cast hNb') (fun v ↦ htr v)
      have e1 := htr γ
      have e2 := htr qq
      rw [← hex1 j r0 hr0] at e1
      have hqr0 : ((S.curve fs).embG (branchSub (N j) (algebraMap K QK (a j)))
          (branchSub_injective (N j) (hN j) _) r0 ((S.curve fs).root_of_mem (hlf j) hr0) qq).order =
          ((N j * (q.map (algebraMap K QK)).rootMultiplicity (algebraMap K QK (a j)) : ℕ) : ℤ) := by
        rw [hqq, order_branchSub _ (hN j) _ _ hq0]
      rw [hqr0] at e2
      have hn0 := hsys j r0 hr0
      have hNj : ((N j : ℕ) : ℤ) ≠ 0 := by exact_mod_cast (hN j).ne'
      refine mul_left_cancel₀ hNj ?_
      rw [mul_sub, e1, e2, hcons, hn0]
      push_cast; ring
    · have hb : b ∉ Set.range fun j ↦ algebraMap K QK (a j) := fun ⟨j, hj⟩ ↦ hA ⟨j, hj⟩
      obtain ⟨N0, hN0, l0, -, hl0⟩ := hBr b
      have hl0' : (S.curve fs).F.map (branchSub N0 b) =
          ((l0.map (ofPowerSeries ℤ QK)).map fun r ↦ X - Polynomial.C r).prod := by
        rw [hl0, List.map_map]; rfl
      obtain ⟨r0, hr0, htr⟩ := (S.curve fs).transfer_root_fin b N0 Nb (Nat.pos_of_ne_zero hN0) hNb'
        _ hl0' rb hrb
      have e1 := htr γ
      rw [hex2 b hb N0 hN0 _ hl0' r0 hr0, mul_zero] at e1
      have hN0z : (N0 : ℤ) ≠ 0 := by exact_mod_cast hN0
      have hγb := (mul_eq_zero.mp e1).resolve_left hN0z
      have hqb : ((S.curve fs).embG (branchSub Nb b) (branchSub_injective Nb hNb' b) rb hrb qq).order = 0 := by
        rw [hqq, order_branchSub _ hNb' _ _ hq0, rootMultiplicity_eq_zero, mul_zero, Nat.cast_zero]
        exact fun hz ↦ hb (hqr b hz)
      have hγb' : ((S.curve fs).embG (branchSub Nb b) (branchSub_injective Nb hNb' b) rb hrb γ).order = 0 :=
        hγb
      rw [hγb', hqb, hoff ⟨b, Nb, hNb, rb, hrb⟩ hb]; ring
  -- **above infinity**: order `0`
  have hinf : ∀ β : IBr (S.curve fs) QK, (β.emb u).order = 0 := by
    intro β
    obtain ⟨Nb, hNb, rb, hrb⟩ := β
    have hNb' : 0 < Nb := Nat.pos_of_ne_zero hNb
    obtain ⟨N0, hN0, l0, -, hl0⟩ := hBI
    obtain ⟨r0, hr0, htr⟩ := (S.curve fs).transfer_root_inf N0 Nb (Nat.pos_of_ne_zero hN0) hNb' l0 hl0 rb hrb
    have e1 := htr u
    have hr0u : ((S.curve fs).embG (infSub N0) (infSub_injective N0 (Nat.pos_of_ne_zero hN0)) r0
        ((S.curve fs).root_of_mem hl0 hr0) u).order = 0 := by
      rw [hemb _ (RingHom.injective _), ← hex3 N0 hN0 l0 hl0 r0 hr0, hqq,
        order_infSub _ (Nat.pos_of_ne_zero hN0) _ hq0]
      push_cast; ring
    rw [hr0u, mul_zero] at e1
    have hN0z : (N0 : ℤ) ≠ 0 := by exact_mod_cast hN0
    exact (mul_eq_zero.mp e1).resolve_left hN0z
  -- `I = u Ō`
  have hObF : ∀ y, y ∈ Ob → y ∈ K⟮(S.curve fs).x⟯⟮(S.curve fs).y⟯ := fun y hy ↦
    S.ordOf_le_ffSub oW ((hO y).1 hy)
  have hgen : ∀ x, x ∈ fracI M S G Ob hO I ↔ x * (u : L)⁻¹ ∈ Ob := by
    intro x
    by_cases hxF : x ∈ K⟮(S.curve fs).x⟯⟮(S.curve fs).y⟯
    · set xx : K⟮(S.curve fs).x⟯⟮(S.curve fs).y⟯ := ⟨x, hxF⟩
      have hx : x = (xx : L) := rfl
      have hco : x * (u : L)⁻¹ = ((xx * u⁻¹ : K⟮(S.curve fs).x⟯⟮(S.curve fs).y⟯) : L) := by
        rw [hx, IntermediateField.coe_mul, IntermediateField.coe_inv]
        rfl
      rw [hx, hn, hco, hreg]
      by_cases hx0 : xx = 0
      · rw [hx0, zero_mul]
        exact ⟨fun _ β ↦ by rw [Br.ord, map_zero, order_zero], fun _ β h ↦ absurd rfl h⟩
      constructor
      · intro h β
        rw [β.ord_mul hx0 (inv_ne_zero hu0), β.ord_inv hu0, hord β]
        have := h β hx0; omega
      · intro h β _
        have := h β
        rw [β.ord_mul hx0 (inv_ne_zero hu0), β.ord_inv hu0, hord β] at this
        omega
    · constructor
      · intro h; exact absurd (fracI_le_ffSub S G Ob hO I h) hxF
      · intro h
        exfalso; apply hxF
        have h1 := hObF _ h
        have : x = x * (u : L)⁻¹ * (u : L) := by
          rw [mul_assoc, inv_mul_cancel₀ (fun h0 ↦ hu0 (Subtype.ext h0)), mul_one]
        rw [this]
        exact mul_mem h1 u.2
  exact princGen_complete F S hsp G Ob hO hI hIr hl hd hq u hu0 hgen hinf

include hsp hO in
/-- **RTB's `princTest` ⇒ `princGen` finds a generator**: `princGen_of_divGE` read through RTB's
`principal_iff_test`, for branch systems with roots `rC j k` over `K` and an integral basis `B`. -/
theorem princGen_of_princTest {oI : Ord α} (hI : infBasis O (k + 1) fs = some oI) {I : Idl α}
    (hIr : RowsOK M (k + 1) I) (hl : I.2.length = k + 1) (hd : toPoly M I.1 ≠ 0)
    (hq : (matOf M (k + 1) I.2).det ≠ 0)
    (hreg : ∀ v : K⟮(S.curve fs).x⟯⟮(S.curve fs).y⟯, (v : L) ∈ Ob ↔ RegAll QK v)
    (n : Br (S.curve fs) QK → ℤ)
    (hn : ∀ x : K⟮(S.curve fs).x⟯⟮(S.curve fs).y⟯,
      (x : L) ∈ fracI M S G Ob hO I ↔ ∀ β, x ≠ 0 → n β ≤ β.ord x)
    (hcons : ∀ (β β' : Br (S.curve fs) QK) (A B : ℤ), 0 < A → 0 < B →
      (∀ v, A * β.ord v = B * β'.ord v) → A * n β = B * n β')
    {B : Fin (S.curve fs).F.natDegree → K[X][X]} {D : K[X]}
    {δ : Fin (S.curve fs).F.natDegree → ℕ} (hB : (S.curve fs).IsIntBasis QK B D δ)
    {J : Type*} [Fintype J] (a : J → K) (ha : Function.Injective a) (N : J → ℕ)
    (hN : ∀ j, 0 < N j) (rC : J → Fin (S.curve fs).F.natDegree → LaurentSeries K)
    (hsC : ∀ j, (S.curve fs).F.map (branchSub (C := K) (K := K) (N j) (a j)) =
      ∏ k, (X - Polynomial.C (rC j k)))
    (ΓC : J → Fin (S.curve fs).F.natDegree → ℕ) (ΓK : J → LaurentSeries QK → ℕ)
    (hΓK : ∀ j k, ΓK j (lmap (algebraMap K QK) (rC j k)) = ΓC j k) (dΓ : J → ℕ)
    (hdΓ : ∀ j, ((List.ofFn fun k ↦ lmap (algebraMap K QK) (rC j k)).map (ΓK j)).sum =
      N j * dΓ j)
    (q : K[X]) (hq0 : q ≠ 0) (hsumΓ : ∑ j, dΓ j = q.natDegree * (S.curve fs).F.natDegree)
    (hqr : ∀ z : QK, (q.map (algebraMap K QK)).IsRoot z →
      z ∈ Set.range fun j ↦ algebraMap K QK (a j))
    (hsys : ∀ j r (hr : r ∈ List.ofFn fun k ↦ lmap (algebraMap K QK) (rC j k)),
      n (Br.ofSystem (S.curve fs) (a j) (N j) (hN j) _
        ((S.curve fs).split_lmap (N j) (a j) (rC j) (hsC j)) r hr) =
        (ΓK j r : ℤ) - N j * (q.map (algebraMap K QK)).rootMultiplicity (algebraMap K QK (a j)))
    (hoff : ∀ β : Br (S.curve fs) QK, β.a ∉ Set.range (fun j ↦ algebraMap K QK (a j)) → n β = 0)
    (htest : princTest δ q.natDegree (Q := J × Fin (S.curve fs).F.natDegree)
      (fun q ↦ N q.1) (fun q ↦ a q.1)
      (fun q i ↦ basisSer B D (N q.1) (a q.1) (rC q.1 q.2) i) (fun q ↦ ΓC q.1 q.2)) :
    ∃ g, princGen O (k + 1) fs oW oI I = some (some g) := by
  obtain ⟨γ, hγ0, hγ⟩ :=
    ((S.curve fs).principal_iff_test hB a N hN rC hsC ΓC ΓK hΓK q.natDegree).2 htest
  exact princGen_of_divGE F S hsp G Ob hO hI hIr hl hd hq hreg n hn hcons a ha N hN _
    (fun j ↦ (S.curve fs).split_lmap (N j) (a j) (rC j) (hsC j)) ΓK dΓ hdΓ q hq0 hsumΓ hqr hsys
    hoff γ hγ0 hγ

end VerifiedRisch.R2
