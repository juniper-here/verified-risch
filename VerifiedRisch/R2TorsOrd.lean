import VerifiedRisch.R2DivGEConv
import VerifiedRisch.R2IdealRank
import VerifiedRisch.R2ResInvOrd

/-!
# The torsion order of a divisor (milestone 2, step 6e, T1; N7)

`torsOrd Z mm` tests the ideals `(Ō : Zᵐ)` for the divisors `m` of `mm`, smallest first, with
`princGen`, and returns the first `m` that has a generator. Here `Z` codes the inverse of the
residue divisor (as in `logPart`'s `firstPrinc`, whose bound `B` it replaces) and `mm` is a
multiplier for which RTB's two-prime dichotomy holds: some multiple of the divisor is principal iff
the `mm`-th one is (`torsion_iff_places_map` gives `mm = m_p m_q`).

* `ordIs_idPow`, `codeOK_idPow`, `codeOK_idInv`: the orders and the code facts of `(Ō : Zᵐ)`,
  from those of `Z` (this is the part of step (d) of the T2 plan the torsion test needs: the
  tested ideals are cut out by orders, `mem_idInv_iff`, with consistent orders, `cons_of_ordIs`);
* **`princGen_pow_of_divGE`**: if `m (Γ − c ∞ₓ)` has a principal witness (RTB's `DivGE`) and `Z`
  has orders `div₀(q) − Γ`, then `princGen` finds a generator of `(Ō : Zᵐ)` (from
  `princGen_of_divGE` with `q^m`);
* `torsOrd_some`, `torsOrd_none`: what the search returns, read off the code;
* **`torsOrd_spec`**: for any property `P m` of the multiples (here: `m (Γ − c ∞ₓ)` is principal)
  that `princGen` detects (`hcomp`), is closed under `gcd` (RTB's `principal_gcd`) and satisfies
  the dichotomy at `mm` (`hdich`): `some m` means `m` is at most every `m'` with `P m'`, and the
  first `m ∣ mm` where `princGen` succeeds; `none` means no positive multiple has `P`.
* **`torsOrd_spec_divGE`**: the same with `P` instantiated to RTB's principality.

Not here (left for the assembly, N7b in `PROGRESS.md`): computing `mm = m_p m_q` from the
certificates (field loop, global and place certificates, base search at two primes,
`autoPlaceData`), and matching the place certificate's divisor with the orders of `Z`.
-/

open Polynomial HahnSeries Curves Differential IntermediateField

namespace VerifiedRisch.R2

set_option linter.unusedSectionVars false

open GPoly Ech Round2

/-! ### The search -/

section Code

variable {α : Type*} (O : COps α) (n : ℕ)

/-- **The torsion order**: the least `m ∣ mm` such that `princGen` finds a generator of
`(Ō : Zᵐ)`, with the generator. -/
def torsOrd (fs : Row α) (oW oI : Ord α) (T : List (List (Row α))) (Z : Idl α) (mm : ℕ) :
    Option (ℕ × GPoly α × Row α) :=
  (List.range mm).findSome? fun i ↦
    if mm % (i + 1) = 0 then
      match princGen O n fs oW oI (idInv O n T (idPow O n T Z (i + 1))) with
      | some (some g) => some (i + 1, g)
      | _ => none
    else none

/-- One step of the search. -/
def torsStep (fs : Row α) (oW oI : Ord α) (T : List (List (Row α))) (Z : Idl α) (mm i : ℕ) :
    Option (ℕ × GPoly α × Row α) :=
  if mm % (i + 1) = 0 then
    match princGen O n fs oW oI (idInv O n T (idPow O n T Z (i + 1))) with
    | some (some g) => some (i + 1, g)
    | _ => none
  else none

lemma torsOrd_eq (fs : Row α) (oW oI : Ord α) (T : List (List (Row α))) (Z : Idl α) (mm : ℕ) :
    torsOrd O n fs oW oI T Z mm = (List.range mm).findSome? (torsStep O n fs oW oI T Z mm) := rfl

lemma torsStep_eq_some {fs : Row α} {oW oI : Ord α} {T : List (List (Row α))} {Z : Idl α}
    {mm i m : ℕ} {g : GPoly α × Row α} (h : torsStep O n fs oW oI T Z mm i = some (m, g)) :
    m = i + 1 ∧ mm % (i + 1) = 0 ∧
      princGen O n fs oW oI (idInv O n T (idPow O n T Z (i + 1))) = some (some g) := by
  unfold torsStep at h
  split_ifs at h with hd
  split at h
  · rename_i g' hg
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    exact ⟨rfl, hd, hg⟩
  · cases h

lemma torsStep_eq_none {fs : Row α} {oW oI : Ord α} {T : List (List (Row α))} {Z : Idl α}
    {mm i : ℕ} (h : torsStep O n fs oW oI T Z mm i = none) (hd : mm % (i + 1) = 0)
    (g : GPoly α × Row α) :
    princGen O n fs oW oI (idInv O n T (idPow O n T Z (i + 1))) ≠ some (some g) := by
  intro hg
  unfold torsStep at h
  simp only [hd, ↓reduceIte, hg] at h
  cases h

/-- **What `some` means, in the code.** -/
theorem torsOrd_some {fs : Row α} {oW oI : Ord α} {T : List (List (Row α))} {Z : Idl α}
    {mm m : ℕ} {g : GPoly α × Row α} (h : torsOrd O n fs oW oI T Z mm = some (m, g)) :
    0 < m ∧ m ∣ mm ∧ princGen O n fs oW oI (idInv O n T (idPow O n T Z m)) = some (some g) ∧
      ∀ m', 0 < m' → m' < m → m' ∣ mm → ∀ g',
        princGen O n fs oW oI (idInv O n T (idPow O n T Z m')) ≠ some (some g') := by
  rw [torsOrd_eq, List.findSome?_eq_some_iff] at h
  obtain ⟨l1, i, l2, hl, hi, hbefore⟩ := h
  obtain ⟨rfl, hd, hg⟩ := torsStep_eq_some O n hi
  have hrange : List.range mm = l1 ++ i :: l2 := hl
  have hl1 : l1 = List.range i := by
    have h1 := congrArg (List.take l1.length) hrange
    rw [List.take_left' rfl] at h1
    have hlen : l1.length = i := by
      have hget := congrArg (fun l ↦ l[l1.length]?) hrange
      simp only [List.getElem?_append_right le_rfl, Nat.sub_self, List.getElem?_cons_zero] at hget
      have hlt : l1.length < mm := by
        have := congrArg List.length hrange
        simp only [List.length_range, List.length_append, List.length_cons] at this
        omega
      rw [List.getElem?_range hlt] at hget
      exact (Option.some.inj hget)
    rw [← h1, hlen, List.take_range, min_eq_left]
    have := congrArg List.length hrange
    simp only [List.length_range, List.length_append, List.length_cons] at this
    omega
  refine ⟨Nat.succ_pos i, Nat.dvd_of_mod_eq_zero hd, hg, fun m' hm' hlt hdvd g' ↦ ?_⟩
  obtain ⟨j, rfl⟩ : ∃ j, m' = j + 1 := ⟨m' - 1, by omega⟩
  have hj : j ∈ l1 := by rw [hl1, List.mem_range]; omega
  exact torsStep_eq_none O n (hbefore j hj) (Nat.mod_eq_zero_of_dvd hdvd) g'

/-- **What `none` means, in the code**: at `mm` itself `princGen` finds no generator. -/
theorem torsOrd_none {fs : Row α} {oW oI : Ord α} {T : List (List (Row α))} {Z : Idl α}
    {mm : ℕ} (hmm : 0 < mm) (h : torsOrd O n fs oW oI T Z mm = none) (g : GPoly α × Row α) :
    princGen O n fs oW oI (idInv O n T (idPow O n T Z mm)) ≠ some (some g) := by
  rw [torsOrd_eq, List.findSome?_eq_none_iff] at h
  obtain ⟨i, rfl⟩ : ∃ i, mm = i + 1 := ⟨mm - 1, by omega⟩
  exact torsStep_eq_none O n (h i (List.mem_range.2 (Nat.lt_succ_self i))) (Nat.mod_self _) g

/-- **The specification, for any property of the multiples** that `princGen` detects (`hcomp`),
that is closed under `gcd` (`hgcd`) and for which `mm` decides (`hdich`): `some m` gives the least
positive `m'` with `P m'` among all positive integers (it divides `mm`, and `princGen` succeeds
there); `none` means that no positive multiple has `P`. -/
theorem torsOrd_spec {fs : Row α} {oW oI : Ord α} {T : List (List (Row α))} {Z : Idl α}
    {mm : ℕ} (hmm : 0 < mm) (P : ℕ → Prop)
    (hcomp : ∀ m, 0 < m → P m → ∃ g,
      princGen O n fs oW oI (idInv O n T (idPow O n T Z m)) = some (some g))
    (hgcd : ∀ a b, P a → P b → P (Nat.gcd a b))
    (hdich : (∃ m, 0 < m ∧ P m) → P mm) :
    (∀ m g, torsOrd O n fs oW oI T Z mm = some (m, g) →
      0 < m ∧ m ∣ mm ∧ princGen O n fs oW oI (idInv O n T (idPow O n T Z m)) = some (some g) ∧
        ∀ m', 0 < m' → P m' → m ≤ m') ∧
    (torsOrd O n fs oW oI T Z mm = none → ∀ m, 0 < m → ¬ P m) := by
  refine ⟨fun m g h ↦ ?_, fun h m hm hP ↦ ?_⟩
  · obtain ⟨hm, hdvd, hg, hmin⟩ := torsOrd_some O n h
    refine ⟨hm, hdvd, hg, fun m' hm' hP' ↦ ?_⟩
    have hPmm := hdich ⟨m', hm', hP'⟩
    have hPd := hgcd _ _ hP' hPmm
    have hd0 : 0 < Nat.gcd m' mm := Nat.gcd_pos_of_pos_left _ hm'
    obtain ⟨g', hg'⟩ := hcomp _ hd0 hPd
    by_contra hlt
    push Not at hlt
    have hle : Nat.gcd m' mm ≤ m' := Nat.le_of_dvd hm' (Nat.gcd_dvd_left _ _)
    exact hmin _ hd0 (by omega) (Nat.gcd_dvd_right _ _) g' hg'
  · obtain ⟨g, hg⟩ := hcomp mm hmm (hdich ⟨m, hm, hP⟩)
    exact torsOrd_none O n hmm h g hg

end Code

/-! ### Orders and code facts of `(Ō : Zᵐ)` -/

variable {α K : Type*} [Field K] [CharZero K] [Differential K] {O : COps α} {M : CField α K O}
variable {L : Type*} [Field L] [CharZero L] [Algebra K[X] L] [FaithfulSMul K[X] L]
  [NoZeroSMulDivisors K[X] L] [Algebra K L] [IsScalarTower K K[X] L] {θ : L} {k : ℕ}
  {fs : Row α}

section Facts

variable (S : Setup M θ k fs) {oW : Ord α} (G : Good M k oW) (Ob : Subalgebra K[X] L)
  (hO : ∀ x, x ∈ Ob ↔ x ∈ ordOf M θ k oW)
variable {K' : Type*} [Field K'] [Algebra K K']

include hO in
/-- `Ō` has order `0` along every finite branch. -/
lemma ordIs_Ob (hreg : ∀ v : K⟮(S.curve fs).x⟯⟮(S.curve fs).y⟯, (v : L) ∈ Ob ↔ RegAll K' v)
    (β : Br (S.curve fs) K') : OrdIs S β (Subalgebra.toSubmodule Ob) 0 :=
  ⟨fun y hy _ ↦ (hreg y).1 hy β, ⟨1, by simp [Ob.one_mem], one_ne_zero, β.ord_one⟩⟩

include hO in
/-- **Orders of a power.** -/
theorem ordIs_idPow (hreg : ∀ v : K⟮(S.curve fs).x⟯⟮(S.curve fs).y⟯, (v : L) ∈ Ob ↔ RegAll K' v)
    (Z : Idl α) (f : Br (S.curve fs) K' → ℤ)
    (hZ : ∀ β, OrdIs S β (fracI M S G Ob hO Z) (f β)) (m : ℕ) (β : Br (S.curve fs) K') :
    OrdIs S β (fracI M S G Ob hO (idPow O (k + 1) (table O (k + 1) fs oW) Z m)) (m * f β) := by
  induction m with
  | zero =>
    rw [Nat.cast_zero, zero_mul]
    change OrdIs S β (fracI M S G Ob hO (idOne O (k + 1))) 0
    rw [fracI_idOne S G Ob hO]
    exact ordIs_Ob S Ob hO hreg β
  | succ m ih =>
    change OrdIs S β (fracI M S G Ob hO (idMul O (k + 1) (table O (k + 1) fs oW)
      (idPow O (k + 1) (table O (k + 1) fs oW) Z m) Z)) _
    rw [fracI_idMul M S G Ob hO]
    have := ordIs_mul S β (fracI_le_ffSub S G Ob hO _) (fracI_le_ffSub S G Ob hO _) ih (hZ β)
    rw [show ((m + 1 : ℕ) : ℤ) * f β = m * f β + f β by push_cast; ring]
    exact this

include hO in
/-- A code contains `h Ō`-multiples of its elements: `h z ∈ Ō` for `z` in the ideal coded by
`(h, rows)`. -/
lemma den_mul_mem (I : Idl α) {z : L} (hz : z ∈ fracI M S G Ob hO I) (hd : toPoly M I.1 ≠ 0) :
    algebraMap K[X] L (toPoly M I.1) * z ∈ Ob := by
  obtain ⟨c, -, rfl⟩ := Submodule.mem_map.1 hz
  rw [fsem_apply, ← mul_assoc, mul_inv_cancel₀ ((map_ne_zero_iff _
    (FaithfulSMul.algebraMap_injective K[X] L)).2 hd), one_mul]
  exact (elt S G Ob hO c).2

include hO in
/-- `d Ō ⊆ I` and `e Ō ⊆ J` give `d e Ō ⊆ I J`. -/
lemma mulOb_le_mul {I J : Submodule K[X] L} {d e : K[X]}
    (hI : mulOb Ob (algebraMap K[X] L d) ≤ I) (hJ : mulOb Ob (algebraMap K[X] L e) ≤ J) :
    mulOb Ob (algebraMap K[X] L (d * e)) ≤ I * J := by
  intro z hz
  obtain ⟨y, hy, rfl⟩ := (mem_mulOb Ob).1 hz
  have h1 : algebraMap K[X] L d ∈ I := hI ((mem_mulOb Ob).2 ⟨1, Ob.one_mem, (mul_one _).symm⟩)
  have h2 : algebraMap K[X] L e * y ∈ J := hJ ((mem_mulOb Ob).2 ⟨y, hy, rfl⟩)
  have := Submodule.mul_mem_mul h1 h2
  rwa [map_mul, mul_assoc] at *

include hO in
/-- **The powers contain `d^m Ō`.** -/
lemma mulOb_le_idPow (Z : Idl α) {d : K[X]}
    (hZ : mulOb Ob (algebraMap K[X] L d) ≤ fracI M S G Ob hO Z) (m : ℕ) :
    mulOb Ob (algebraMap K[X] L (d ^ m)) ≤
      fracI M S G Ob hO (idPow O (k + 1) (table O (k + 1) fs oW) Z m) := by
  induction m with
  | zero =>
    change _ ≤ fracI M S G Ob hO (idOne O (k + 1))
    rw [fracI_idOne S G Ob hO, pow_zero, map_one]
    intro z hz
    obtain ⟨y, hy, rfl⟩ := (mem_mulOb Ob).1 hz
    rwa [one_mul]
  | succ m ih =>
    change _ ≤ fracI M S G Ob hO (idMul O (k + 1) (table O (k + 1) fs oW)
      (idPow O (k + 1) (table O (k + 1) fs oW) Z m) Z)
    rw [fracI_idMul M S G Ob hO, pow_succ]
    exact mulOb_le_mul Ob hO ih hZ

/-- The denominators of the powers do not vanish. -/
lemma idPow_den_ne (Z : Idl α) (hd : toPoly M Z.1 ≠ 0) (m : ℕ) :
    toPoly M (idPow O (k + 1) (table O (k + 1) fs oW) Z m).1 ≠ 0 := by
  induction m with
  | zero => simp [idPow, idOne, toPoly, M.sem_one]
  | succ m ih =>
    change toPoly M (GPoly.mul O (idPow O (k + 1) (table O (k + 1) fs oW) Z m).1 Z.1) ≠ 0
    rw [toPoly_mul]
    exact mul_ne_zero ih hd

include S G hO in
/-- **The code facts of a product** (`mem_idInv_iff`'s hypotheses), when it contains `d Ō` for a
polynomial `d ≠ 0`. -/
theorem codeOK_idMul (I J : Idl α) (hd : toPoly M I.1 ≠ 0) (hd' : toPoly M J.1 ≠ 0) {d : K[X]}
    (hd0 : d ≠ 0)
    (hle : mulOb Ob (algebraMap K[X] L d) ≤
      fracI M S G Ob hO (idMul O (k + 1) (table O (k + 1) fs oW) I J)) :
    RowsOK M (k + 1) (idMul O (k + 1) (table O (k + 1) fs oW) I J) ∧
      (idMul O (k + 1) (table O (k + 1) fs oW) I J).2.length = k + 1 ∧
      toPoly M (idMul O (k + 1) (table O (k + 1) fs oW) I J).1 ≠ 0 ∧
      toPoly M (detL O (k + 1) (idMul O (k + 1) (table O (k + 1) fs oW) I J).2) ≠ 0 := by
  have hrows : ∀ r ∈ I.2.flatMap (fun a ↦ J.2.map fun b ↦
      mulC O (k + 1) (table O (k + 1) fs oW) a b), rsem M r ∈ supp (k + 1) := by
    intro r hr
    simp only [List.mem_flatMap, List.mem_map] at hr
    obtain ⟨a, -, b, -, rfl⟩ := hr
    intro j hj
    rw [mulC, rsem_mkRow]
    simp [show ¬ j < k + 1 by omega]
  have hden : toPoly M (GPoly.mul O I.1 J.1) ≠ 0 := by
    rw [toPoly_mul]; exact mul_ne_zero hd hd'
  have hok := codeOK_of_mulOb_le S G Ob hO (GPoly.mul O I.1 J.1) _ hrows hden hd0 hle
  exact ⟨hok.1, hok.2.1, hden, hok.2.2⟩

include S G hO in
/-- **The code facts of a positive power** (`mem_idInv_iff`'s hypotheses). -/
theorem codeOK_idPow (Z : Idl α) (hd : toPoly M Z.1 ≠ 0) {d : K[X]} (hd0 : d ≠ 0)
    (hZ : mulOb Ob (algebraMap K[X] L d) ≤ fracI M S G Ob hO Z) (m : ℕ) :
    RowsOK M (k + 1) (idPow O (k + 1) (table O (k + 1) fs oW) Z (m + 1)) ∧
      (idPow O (k + 1) (table O (k + 1) fs oW) Z (m + 1)).2.length = k + 1 ∧
      toPoly M (idPow O (k + 1) (table O (k + 1) fs oW) Z (m + 1)).1 ≠ 0 ∧
      toPoly M (detL O (k + 1) (idPow O (k + 1) (table O (k + 1) fs oW) Z (m + 1)).2) ≠ 0 :=
  codeOK_idMul S G Ob hO _ Z (idPow_den_ne Z hd m) hd (pow_ne_zero (m + 1) hd0)
    (mulOb_le_idPow S G Ob hO Z hZ (m + 1))

include S G hO in
/-- `(Ō : J)` contains `h Ō`, for the denominator `h` of the code of `J`. -/
lemma mulOb_le_idInv {J : Idl α} (hJ : RowsOK M (k + 1) J) (hl : J.2.length = k + 1)
    (hd : toPoly M J.1 ≠ 0) (hq : toPoly M (detL O (k + 1) J.2) ≠ 0) :
    mulOb Ob (algebraMap K[X] L (toPoly M J.1)) ≤
      fracI M S G Ob hO (idInv O (k + 1) (table O (k + 1) fs oW) J) := by
  intro x hx
  obtain ⟨y, hy, rfl⟩ := (mem_mulOb Ob).1 hx
  refine (mem_fracI_idInv S G Ob hO hJ hl hd hq _).2 fun z hz ↦ ?_
  have := den_mul_mem S G Ob hO J hz hd
  rw [show algebraMap K[X] L (toPoly M J.1) * y * z = y * (algebraMap K[X] L (toPoly M J.1) * z)
    by ring]
  exact Ob.mul_mem hy this

include S G hO in
/-- **The code facts of `(Ō : J)`**, from those of `J`. -/
theorem codeOK_idInv {J : Idl α} (hJ : RowsOK M (k + 1) J) (hl : J.2.length = k + 1)
    (hd : toPoly M J.1 ≠ 0) (hq : toPoly M (detL O (k + 1) J.2) ≠ 0) :
    RowsOK M (k + 1) (idInv O (k + 1) (table O (k + 1) fs oW) J) ∧
      (idInv O (k + 1) (table O (k + 1) fs oW) J).2.length = k + 1 ∧
      toPoly M (idInv O (k + 1) (table O (k + 1) fs oW) J).1 ≠ 0 ∧
      (matOf M (k + 1) (idInv O (k + 1) (table O (k + 1) fs oW) J).2).det ≠ 0 := by
  set q := detL O (k + 1) J.2
  set Kr := kerMod O ((k + 1) * J.2.length) (k + 1)
    (invMs (O := O) (k := k) (fs := fs) (o := oW) J.2) fun _ ↦ q
  have hK : ∀ r ∈ Kr, rsem M r ∈ supp (k + 1) := fun r hr ↦
    ((mem_kerMod M _ _ _ _ _).1 (rsem_mem_spanR M hr)).1
  have hrows := rowsOK_rSmul M hK J.1
  have he : idInv O (k + 1) (table O (k + 1) fs oW) J = (q, hnf O (k + 1) (Kr.map (rSmul O J.1))) :=
    rfl
  have hle : mulOb Ob (algebraMap K[X] L (toPoly M J.1)) ≤
      fracI M S G Ob hO (q, hnf O (k + 1) (Kr.map (rSmul O J.1))) := by
    rw [← he]; exact mulOb_le_idInv S G Ob hO hJ hl hd hq
  have hok := codeOK_of_mulOb_le S G Ob hO q _ hrows hq hd hle
  rw [he]
  refine ⟨hok.1, hok.2.1, hq, ?_⟩
  rw [← toPoly_detL]
  exact hok.2.2

include hO in
/-- **Orders of an integer power** `Iᵐ` (`(Ō : I)^{|m|}` when `m < 0`): `m f`, given the orders
`f` of `I` and `−f` of `(Ō : I)` (e.g. `ordIs_resIdeal`, `ordIs_idInv_resIdeal`). -/
theorem ordIs_idZPow (hreg : ∀ v : K⟮(S.curve fs).x⟯⟮(S.curve fs).y⟯, (v : L) ∈ Ob ↔ RegAll K' v)
    (I : Idl α) (f : Br (S.curve fs) K' → ℤ) (hI : ∀ β, OrdIs S β (fracI M S G Ob hO I) (f β))
    (hI' : ∀ β, OrdIs S β (fracI M S G Ob hO (idInv O (k + 1) (table O (k + 1) fs oW) I))
      (-f β)) (m : ℤ) (β : Br (S.curve fs) K') :
    OrdIs S β (fracI M S G Ob hO (idZPow O (k + 1) (table O (k + 1) fs oW) I m)) (m * f β) := by
  unfold idZPow
  split_ifs with hm
  · have := ordIs_idPow S G Ob hO hreg I f hI m.toNat β
    rwa [Int.toNat_of_nonneg hm] at this
  · have := ordIs_idPow S G Ob hO hreg _ _ hI' m.natAbs β
    rwa [show ((m.natAbs : ℕ) : ℤ) * -f β = m * f β by
      rw [Int.ofNat_natAbs_of_nonpos (by omega)]; ring] at this

include hO in
/-- **Orders of a product of integer powers** `Πᵢ Iᵢ^{mᵢ}` (`idProdZ`): `Σᵢ mᵢ fᵢ`. -/
theorem ordIs_idProdZ (hreg : ∀ v : K⟮(S.curve fs).x⟯⟮(S.curve fs).y⟯, (v : L) ∈ Ob ↔ RegAll K' v)
    (Is : List (Idl α)) (ms : List ℤ) (β : Br (S.curve fs) K') (f : Idl α → ℤ)
    (hI : ∀ I ∈ Is, ∀ m : ℤ, OrdIs S β
      (fracI M S G Ob hO (idZPow O (k + 1) (table O (k + 1) fs oW) I m)) (m * f I)) :
    OrdIs S β (fracI M S G Ob hO (idProdZ O (k + 1) (table O (k + 1) fs oW) Is ms))
      (((Is.zip ms).map fun p ↦ p.2 * f p.1).sum) := by
  have key : ∀ (l : List (Idl α × ℤ)) (acc : Idl α) (a : ℤ), (∀ p ∈ l, p.1 ∈ Is) →
      OrdIs S β (fracI M S G Ob hO acc) a →
      OrdIs S β (fracI M S G Ob hO (l.foldl (fun acc p ↦ idMul O (k + 1)
        (table O (k + 1) fs oW) acc (idZPow O (k + 1) (table O (k + 1) fs oW) p.1 p.2)) acc))
        (a + (l.map fun p ↦ p.2 * f p.1).sum) := by
    intro l
    induction l with
    | nil => intro acc a _ h; simpa using h
    | cons p l ih =>
      intro acc a hl h
      rw [List.foldl_cons, List.map_cons, List.sum_cons, ← add_assoc]
      refine ih _ _ (fun q hq ↦ hl q (List.mem_cons_of_mem _ hq)) ?_
      rw [fracI_idMul M S G Ob hO]
      exact ordIs_mul S β (fracI_le_ffSub S G Ob hO _) (fracI_le_ffSub S G Ob hO _) h
        (hI p.1 (hl p List.mem_cons_self) p.2)
  have h0 : OrdIs S β (fracI M S G Ob hO (idOne O (k + 1))) 0 := by
    rw [fracI_idOne S G Ob hO]; exact ordIs_Ob S Ob hO hreg β
  have := key (Is.zip ms) (idOne O (k + 1)) 0 (fun p hp ↦ (List.of_mem_zip hp).1) h0
  rwa [zero_add] at this

end Facts

/-! ### `princGen` succeeds on `(Ō : Zᵐ)` when RTB's principality holds -/

lemma rootMultiplicity_pow' {R : Type*} [CommRing R] [IsDomain R] (p : R[X]) (hp : p ≠ 0) (a : R)
    (m : ℕ) : (p ^ m).rootMultiplicity a = m * p.rootMultiplicity a := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ hp) hp), ih]
    ring

local notation "QK" => AlgebraicClosure K

variable (F : Type*) [Field F] [Algebra K[X] F] [IsFractionRing K[X] F] [Algebra F L]
  [IsScalarTower K[X] F L] [Algebra.IsSeparable F L]
variable (S : Setup M θ k fs)
  (hsp : ⊤ ≤ Submodule.span F (Set.range fun i : Fin (k + 1) ↦ θ ^ (i : ℕ)))
  {oW : Ord α} (G : Good M k oW) (Ob : Subalgebra K[X] L) (hO : ∀ x, x ∈ Ob ↔ x ∈ ordOf M θ k oW)

/-- The data of a divisor `Γ − c ∞ₓ` along branch systems, and an ideal code `Z` for the inverse
of its finite part: `Z` has orders `f = div₀(q) − Γ` (`deg q = c`, roots among the `a j`). -/
structure DivData (S : Setup M θ k fs) (G : Good M k oW) (Ob : Subalgebra K[X] L)
    (hO : ∀ x, x ∈ Ob ↔ x ∈ ordOf M θ k oW) (Z : Idl α) where
  J : Type
  [fin : Fintype J]
  a : J → K
  ha : Function.Injective a
  N : J → ℕ
  hN : ∀ j, 0 < N j
  lf : J → List (LaurentSeries QK)
  hlf : ∀ j, (S.curve fs).F.map (branchSub (N j) (algebraMap K QK (a j))) =
    ((lf j).map fun r ↦ X - Polynomial.C r).prod
  Γ : J → LaurentSeries QK → ℕ
  dΓ : J → ℕ
  hdΓ : ∀ j, ((lf j).map (Γ j)).sum = N j * dΓ j
  q : K[X]
  hq0 : q ≠ 0
  hsumΓ : ∑ j, dΓ j = q.natDegree * (S.curve fs).F.natDegree
  hqr : ∀ z : QK, (q.map (algebraMap K QK)).IsRoot z →
    z ∈ Set.range fun j ↦ algebraMap K QK (a j)
  f : Br (S.curve fs) QK → ℤ
  hZ : ∀ β, OrdIs S β (fracI M S G Ob hO Z) (f β)
  hsys : ∀ j r (hr : r ∈ lf j),
    f (Br.ofSystem (S.curve fs) (a j) (N j) (hN j) (lf j) (hlf j) r hr) =
      N j * (q.map (algebraMap K QK)).rootMultiplicity (algebraMap K QK (a j)) - (Γ j r : ℤ)
  hoff : ∀ β : Br (S.curve fs) QK, β.a ∉ Set.range (fun j ↦ algebraMap K QK (a j)) → f β = 0

attribute [instance] DivData.fin

/-- **`m (Γ − c ∞ₓ)` is principal** (RTB's `DivGE` with a nonzero witness). -/
def DivData.Princ {Z : Idl α} (D : DivData S G Ob hO Z) (m : ℕ) : Prop :=
  ∃ γ : K⟮(S.curve fs).x⟯⟮(S.curve fs).y⟯, γ ≠ 0 ∧
    (S.curve fs).DivGE D.a D.N D.hN D.lf D.hlf (fun j r ↦ m * D.Γ j r) (m * D.q.natDegree) γ

include hsp hO in
/-- **RTB's principality of `m (Γ − c ∞ₓ)` ⇒ `princGen` finds a generator of `(Ō : Zᵐ)`.** -/
theorem princGen_pow_of_divGE {oI : Ord α} (hI : infBasis O (k + 1) fs = some oI) {Z : Idl α}
    (hZd : toPoly M Z.1 ≠ 0) {d : K[X]} (hd0 : d ≠ 0)
    (hZle : mulOb Ob (algebraMap K[X] L d) ≤ fracI M S G Ob hO Z)
    (hreg : ∀ v : K⟮(S.curve fs).x⟯⟮(S.curve fs).y⟯, (v : L) ∈ Ob ↔ RegAll QK v)
    (D : DivData S G Ob hO Z) (m : ℕ) (hm : 0 < m) (hP : D.Princ S G Ob hO m) :
    ∃ g, princGen O (k + 1) fs oW oI
      (idInv O (k + 1) (table O (k + 1) fs oW) (idPow O (k + 1) (table O (k + 1) fs oW) Z m)) =
        some (some g) := by
  classical
  obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  set Jm := idPow O (k + 1) (table O (k + 1) fs oW) Z (m + 1) with hJm
  obtain ⟨hJr, hJl, hJd, hJq⟩ := codeOK_idPow S G Ob hO Z hZd hd0 hZle m
  obtain ⟨hIr, hIl, hId, hIq⟩ := codeOK_idInv S G Ob hO hJr hJl hJd hJq
  have hordJ := ordIs_idPow S G Ob hO hreg Z D.f D.hZ (m + 1)
  have hmem := mem_idInv_iff S G Ob hO hreg hJr hJl hJd hJq _ hordJ
  obtain ⟨γ, hγ0, hγ⟩ := hP
  have hq0 : D.q ^ (m + 1) ≠ 0 := pow_ne_zero _ D.hq0
  have hdeg : (D.q ^ (m + 1)).natDegree = (m + 1) * D.q.natDegree := natDegree_pow _ _
  rw [← hdeg] at hγ
  refine princGen_of_divGE F S hsp G Ob hO hI hIr hIl hId hIq hreg
    (fun β ↦ -(((m + 1 : ℕ) : ℤ) * D.f β)) hmem
    (cons_of_ordIs S _ _ hordJ) D.a D.ha D.N D.hN D.lf D.hlf (fun j r ↦ (m + 1) * D.Γ j r)
    (fun j ↦ (m + 1) * D.dΓ j) (fun j ↦ ?_) (D.q ^ (m + 1)) hq0 ?_ ?_ ?_ ?_ γ hγ0 ?_
  · rw [show D.N j * ((m + 1) * D.dΓ j) = (m + 1) * (D.N j * D.dΓ j) by ring, ← D.hdΓ j,
      List.sum_map_mul_left]
  · rw [hdeg, ← Finset.mul_sum, D.hsumΓ]; ring
  · intro z hz
    refine D.hqr z ?_
    rw [Polynomial.map_pow, IsRoot, eval_pow, pow_eq_zero_iff (Nat.succ_ne_zero m)] at hz
    exact hz
  · intro j r hr
    rw [D.hsys j r hr, Polynomial.map_pow, rootMultiplicity_pow' _
      ((Polynomial.map_ne_zero_iff (algebraMap K QK).injective).2 D.hq0)]
    push_cast; ring
  · intro β hβ
    rw [D.hoff β hβ, mul_zero, neg_zero]
  · exact hγ

include hsp hO in
/-- **The torsion order, specified** (N7): the search over the divisors of a multiplier `mm` for
which RTB's dichotomy holds (`hdich`, from `torsion_iff_places_map` with `mm = m_p m_q`). `some m`:
`m ∣ mm`, `princGen` finds a generator of `(Ō : Zᵐ)`, and every positive multiple `m'` of the
divisor that is principal has `m ≤ m'`. `none`: no positive multiple is principal. -/
theorem torsOrd_spec_divGE {oI : Ord α} (hI : infBasis O (k + 1) fs = some oI) {Z : Idl α}
    (hZd : toPoly M Z.1 ≠ 0) {d : K[X]} (hd0 : d ≠ 0)
    (hZle : mulOb Ob (algebraMap K[X] L d) ≤ fracI M S G Ob hO Z)
    (hreg : ∀ v : K⟮(S.curve fs).x⟯⟮(S.curve fs).y⟯, (v : L) ∈ Ob ↔ RegAll QK v)
    (D : DivData S G Ob hO Z) {mm : ℕ} (hmm : 0 < mm)
    (hdich : (∃ m, 0 < m ∧ D.Princ S G Ob hO m) → D.Princ S G Ob hO mm) :
    (∀ m g, torsOrd O (k + 1) fs oW oI (table O (k + 1) fs oW) Z mm = some (m, g) →
      0 < m ∧ m ∣ mm ∧
        princGen O (k + 1) fs oW oI (idInv O (k + 1) (table O (k + 1) fs oW)
          (idPow O (k + 1) (table O (k + 1) fs oW) Z m)) = some (some g) ∧
        ∀ m', 0 < m' → D.Princ S G Ob hO m' → m ≤ m') ∧
    (torsOrd O (k + 1) fs oW oI (table O (k + 1) fs oW) Z mm = none →
      ∀ m, 0 < m → ¬ D.Princ S G Ob hO m) := by
  refine torsOrd_spec O (k + 1) hmm (D.Princ S G Ob hO)
    (fun m hm hP ↦ princGen_pow_of_divGE F S hsp G Ob hO hI hZd hd0 hZle hreg D m hm hP)
    (fun a b ha hb ↦ ?_) hdich
  obtain ⟨γa, hγa0, hγa⟩ := ha
  obtain ⟨γb, hγb0, hγb⟩ := hb
  obtain ⟨γ, hγ0, hγ⟩ := (S.curve fs).principal_gcd (K := QK) (S.curve fs).hasBranches
    (S.curve fs).hasBranchesInf D.a D.ha D.N D.hN D.lf D.hlf D.Γ D.q.natDegree D.dΓ D.hdΓ
    D.hsumΓ a b γa γb hγa0 hγb0 (by simpa [mul_assoc] using hγa) (by simpa [mul_assoc] using hγb)
  exact ⟨γ, hγ0, by simpa [mul_assoc] using hγ⟩

end VerifiedRisch.R2
