import VerifiedRisch.R2Decide
import VerifiedRisch.R2CoverUnits

/-!
# Covering logarithms from the relations between the places over `e` and infinity

`decideL_spec` needs elements `us` of the curve `L` that cover the units away from `e`
(`Covers`, `LogCover`). This file produces that contract from the orders of functions at the
places over `e` and over infinity.

**Places as orders.** The places are given by their orders `ord s : L → ℤ` (`s : ι`), and all
that is used of them is `PlaceOrds`: the orders are additive on products of nonzero elements, and
a unit away from `e` with order `≥ 0` at every `s` is algebraic over `K` (it has no pole anywhere:
`Setup.isIntegral_of_reg`). A *relation* is the order vector of a unit away from `e` (`IsRel`), that
is, a principal divisor supported on the places over `e` and infinity.

**Any genus** (`logCover_of_rel`): if each `usᵢ` is a unit away from `e` whose order vector is
`relᵢ` (a relation certified by its function, e.g. the generator that the principality test
`princGen` returns), and some multiple of every relation is an integer combination of the `relᵢ`
(the vectors span the relations modulo torsion, `RelSpan`), then the `us` cover. This is the
statement a relation finder supplies: certified relations, and the claim that they span.

**Genus `0`**: with places `s : Fin p` and a base place `s₀`, functions `gᵢ` with divisor
`sᵢ − s₀` cover. On a curve of genus `0` every divisor of degree `0` is principal, so these `gᵢ`
exist as soon as the places have degree `1`, and `princGen` finds them (`princGen_complete`). That
the relations are then all degree-`0` vectors needs no product formula: a unit whose order vector
is supported on one place has no pole, or no zero, anywhere, so it is a constant and its order is
`0` (`relSpan_of_wHyperplane`, with the weights of the places).

**Constant extensions.** `LogCover` asks for the covering property over every finite extension `E`
of `L` by constants. The units of `E` are reduced to those of `L` by the norm
(`logCover_of_units`); what is needed is that a conjugate `σ u` of a unit `u` of `E` differs from
`u` by an element algebraic over `K` (`ExtSplit`), for instance because it has the same orders as
`u`. This holds when every place over `e` and infinity stays one place in
`E`, that is, when its residue field is the field of constants `K` (`extSplit_of_res`, in
`R2CoverExt`). When a place has a
larger residue field (or when, in genus `0`, the curve has no rational point), `LogCover` cannot
hold with `us` in `L`: the conjugates of a unit of `E` with a zero at one place over it are not
covered. The caller must then first extend the constants `K` by the residue fields of these places
(a new level with the larger constants), after which every place over `e` and infinity has degree
`1`.

`covers_of_rel` gives `Covers` for codes.
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false

namespace VerifiedRisch.R2

/-- A field with codes: what the covering logarithms use of a level (its model `M`, no procedures). -/
structure CodeField where
  α : Type
  K : Type
  [field : Field K]
  [diff : Differential K]
  [char : CharZero K]
  O : COps α
  M : CField α K O

attribute [instance] CodeField.field CodeField.diff CodeField.char

/-- The codes of a level. -/
abbrev _root_.VerifiedRisch.Level.code (T : CodeField) : CodeField := { α := T.α, K := T.K, O := T.O, M := T.M }

/-- The codes of a model. -/
abbrev codeOf {α K : Type} [Field K] [Differential K] [CharZero K] {O : COps α} (M : CField α K O) : CodeField :=
  { α := α, K := K, O := O, M := M }

/-! ### Units away from `e` form a group -/

section Units

variable {R A : Type*} [CommRing R] [Field A] (φ : R →+* A) (e : R)

lemma awayUnit_one : AwayUnit φ e 1 :=
  ⟨one_ne_zero, by simpa using awayInt_base φ e 1, by simpa using awayInt_base φ e 1⟩

variable {φ e}

lemma AwayUnit.mul {x y : A} (hx : AwayUnit φ e x) (hy : AwayUnit φ e y) :
    AwayUnit φ e (x * y) :=
  ⟨mul_ne_zero hx.1 hy.1, awayInt_mul φ e hx.2.1 hy.2.1,
    by rw [mul_inv]; exact awayInt_mul φ e hx.2.2 hy.2.2⟩

lemma AwayUnit.inv {x : A} (hx : AwayUnit φ e x) : AwayUnit φ e x⁻¹ :=
  ⟨inv_ne_zero hx.1, hx.2.2, by rw [inv_inv]; exact hx.2.1⟩

lemma AwayUnit.pow {x : A} (hx : AwayUnit φ e x) (n : ℕ) : AwayUnit φ e (x ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact awayUnit_one φ e
  | succ n ih => rw [pow_succ]; exact ih.mul hx

lemma AwayUnit.zpow {x : A} (hx : AwayUnit φ e x) (n : ℤ) : AwayUnit φ e (x ^ n) := by
  rcases n with n | n
  · rw [Int.ofNat_eq_natCast, zpow_natCast]; exact hx.pow n
  · rw [zpow_negSucc]; exact (hx.pow _).inv

lemma awayUnit_prod_zpow {ι : Type*} (s : Finset ι) (x : ι → A) (m : ι → ℤ)
    (h : ∀ i ∈ s, AwayUnit φ e (x i)) : AwayUnit φ e (∏ i ∈ s, x i ^ m i) :=
  Finset.prod_induction _ (AwayUnit φ e) (fun _ _ ↦ AwayUnit.mul) (awayUnit_one φ e)
    fun i hi ↦ (h i hi).zpow _

lemma AwayUnit.map {B : Type*} [Field B] (g : A →+* B) {x : A} (hx : AwayUnit φ e x) :
    AwayUnit (g.comp φ) e (g x) :=
  ⟨(_root_.map_ne_zero g).2 hx.1, awayInt_map φ g e hx.2.1,
    by rw [← map_inv₀]; exact awayInt_map φ g e hx.2.2⟩

end Units

/-! ### Places as orders -/

section Orders

variable {K E ι : Type*} [Field K] [Field E]

/-- **Orders at the places over `e` and infinity.** `ord s` is additive on products of nonzero
elements, and a unit away from `e` with order `≥ 0` at every place has no pole anywhere, so it is
algebraic over `K`. -/
def PlaceOrds (φ : K[X] →+* E) (e : K[X]) (ord : ι → E → ℤ) : Prop :=
  (∀ s x y, x ≠ 0 → y ≠ 0 → ord s (x * y) = ord s x + ord s y) ∧
    ∀ u, AwayUnit φ e u → (∀ s, 0 ≤ ord s u) → (φ.comp C).IsIntegralElem u

/-- `v` is a relation: the order vector of a unit away from `e`. -/
def IsRel (φ : K[X] →+* E) (e : K[X]) (ord : ι → E → ℤ) (v : ι → ℤ) : Prop :=
  ∃ u, AwayUnit φ e u ∧ ∀ s, ord s u = v s

/-- **The vectors `rel 0, …, rel (r − 1)` span the relations modulo torsion.** -/
def RelSpan (φ : K[X] →+* E) (e : K[X]) (ord : ι → E → ℤ) (r : ℕ) (rel : ℕ → ι → ℤ) : Prop :=
  ∀ v, IsRel φ e ord v → ∃ n : ℕ, n ≠ 0 ∧ ∃ m : ℕ → ℤ,
    ∀ s, (n : ℤ) * v s = ∑ i ∈ Finset.range r, m i * rel i s

variable {φ : K[X] →+* E} {e : K[X]} {ord : ι → E → ℤ}

lemma PlaceOrds.ord_one (hP : PlaceOrds φ e ord) (s : ι) : ord s 1 = 0 := by
  have := hP.1 s 1 1 one_ne_zero one_ne_zero
  rw [mul_one] at this; omega

lemma PlaceOrds.ord_inv (hP : PlaceOrds φ e ord) (s : ι) {x : E} (hx : x ≠ 0) :
    ord s x⁻¹ = -ord s x := by
  have := hP.1 s x x⁻¹ hx (inv_ne_zero hx)
  rw [mul_inv_cancel₀ hx, hP.ord_one] at this; omega

lemma PlaceOrds.ord_pow (hP : PlaceOrds φ e ord) (s : ι) {x : E} (hx : x ≠ 0) (n : ℕ) :
    ord s (x ^ n) = n * ord s x := by
  induction n with
  | zero => rw [pow_zero, hP.ord_one]; simp
  | succ n ih => rw [pow_succ, hP.1 s _ _ (pow_ne_zero _ hx) hx, ih]; push_cast; ring

lemma PlaceOrds.ord_zpow (hP : PlaceOrds φ e ord) (s : ι) {x : E} (hx : x ≠ 0) (n : ℤ) :
    ord s (x ^ n) = n * ord s x := by
  rcases n with n | n
  · rw [Int.ofNat_eq_natCast, zpow_natCast, hP.ord_pow s hx]
  · rw [zpow_negSucc, hP.ord_inv s (pow_ne_zero _ hx), hP.ord_pow s hx, Int.negSucc_eq]
    push_cast; ring

lemma PlaceOrds.ord_div (hP : PlaceOrds φ e ord) (s : ι) {x y : E} (hx : x ≠ 0) (hy : y ≠ 0) :
    ord s (x / y) = ord s x - ord s y := by
  rw [div_eq_mul_inv, hP.1 s _ _ hx (inv_ne_zero hy), hP.ord_inv s hy]; ring

lemma PlaceOrds.ord_prod_zpow (hP : PlaceOrds φ e ord) (s : ι) {ι' : Type*} (t : Finset ι')
    (x : ι' → E) (m : ι' → ℤ) (hx : ∀ i ∈ t, x i ≠ 0) :
    ord s (∏ i ∈ t, x i ^ m i) = ∑ i ∈ t, m i * ord s (x i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [hP.ord_one]
  | insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha,
      hP.1 s _ _ (zpow_ne_zero _ (hx a (Finset.mem_insert_self a t)))
        (Finset.prod_ne_zero_iff.2 fun i hi ↦ zpow_ne_zero _ (hx i (Finset.mem_insert_of_mem hi))),
      hP.ord_zpow s (hx a (Finset.mem_insert_self a t)),
      ih fun i hi ↦ hx i (Finset.mem_insert_of_mem hi)]

/-- A unit with order `0` at every place is algebraic over `K`. -/
lemma PlaceOrds.isIntegral_of_ord_eq_zero (hP : PlaceOrds φ e ord) {u : E}
    (hu : AwayUnit φ e u) (h0 : ∀ s, ord s u = 0) : (φ.comp C).IsIntegralElem u :=
  hP.2 u hu fun s ↦ (h0 s).symm.le

end Orders

/-! ### Relations give the units of `L` -/

section Gen

variable {K L ι : Type*} [Field K] [Field L] {φ : K[X] →+* L} {e : K[X]} {ord : ι → L → ℤ}

/-- **Every unit of `L` away from `e` is, up to a power and a constant, a product of the `us`**,
when their order vectors span the relations modulo torsion. -/
theorem units_gen_of_span (hP : PlaceOrds φ e ord)
    (hcl : ∀ x : L, (φ.comp C).IsIntegralElem x → ∃ c : K, x = φ (C c))
    {r : ℕ} {us : ℕ → L} (hus : ∀ i < r, AwayUnit φ e (us i))
    (hspan : RelSpan φ e ord r fun i s ↦ ord s (us i)) (u : L) (hu : AwayUnit φ e u) :
    ∃ n : ℕ, n ≠ 0 ∧ ∃ a : K, a ≠ 0 ∧ ∃ m : ℕ → ℤ,
      u ^ n = φ (C a) * ∏ i ∈ Finset.range r, us i ^ m i := by
  obtain ⟨n, hn, m, hm⟩ := hspan _ ⟨u, hu, fun _ ↦ rfl⟩
  have hus' : ∀ i ∈ Finset.range r, AwayUnit φ e (us i) := fun i hi ↦
    hus i (Finset.mem_range.1 hi)
  set P := ∏ i ∈ Finset.range r, us i ^ m i with hPdef
  have hPu : AwayUnit φ e P := awayUnit_prod_zpow _ _ _ hus'
  have hw : AwayUnit φ e (u ^ n * P⁻¹) := (hu.pow n).mul hPu.inv
  have hord : ∀ s, ord s (u ^ n * P⁻¹) = 0 := fun s ↦ by
    rw [hP.1 s _ _ (pow_ne_zero _ hu.1) (inv_ne_zero hPu.1), hP.ord_pow s hu.1,
      hP.ord_inv s hPu.1, hPdef, hP.ord_prod_zpow s _ _ _ fun i hi ↦ (hus' i hi).1, hm s]
    ring
  obtain ⟨a, ha⟩ := hcl _ (hP.isIntegral_of_ord_eq_zero hw hord)
  refine ⟨n, hn, a, fun h0 ↦ hw.1 (by rw [ha, h0, C_0, map_zero]), m, ?_⟩
  rw [← ha, mul_assoc, inv_mul_cancel₀ hPu.1, mul_one]

end Gen

/-! ### The covering property -/

section Cover

variable {K L ι : Type} [Field K] [Field L] [Differential L] [CharZero L] [Algebra K[X] L]

/-- The condition on constant extensions that is used: in every finite Galois extension `E` of `L`
by constants, a conjugate of a unit away from `e` differs from it by an element algebraic over `K`.
It follows from "every place over `e` and infinity has residue field `K`" (`extSplit_of_res`, in
`R2CoverExt`), and from residue fields that add no constants (`R2CoverExtCl`). -/
def ExtSplit (K : Type) [Field K] (L : Type) [Field L] [Differential L] [Algebra K[X] L]
    (e : K[X]) : Prop :=
  ∀ (E : Type) [Field E] [Differential E] [Algebra L E] [DifferentialAlgebra L E]
    [FiniteDimensional L E] [IsGalois L E], adjoin L {c : E | c′ = 0} = ⊤ →
    ∀ u : E, AwayUnit ((algebraMap L E).comp (algebraMap K[X] L)) e u → ∀ σ : E ≃ₐ[L] E,
      ((algebraMap L E).comp ((algebraMap K[X] L).comp C)).IsIntegralElem (σ u / u)

/-- **Relations give the covering logarithms (any genus).** -/
theorem logCover_of_span (e : K[X]) {ord : ι → L → ℤ}
    (hP : PlaceOrds (algebraMap K[X] L) e ord)
    (hcl : ∀ x : L, ((algebraMap K[X] L).comp C).IsIntegralElem x →
      ∃ c : K, x = algebraMap K[X] L (C c))
    (hext : ExtSplit K L e) {r : ℕ} {us : ℕ → L}
    (hus : ∀ i < r, AwayUnit (algebraMap K[X] L) e (us i))
    (hspan : RelSpan (algebraMap K[X] L) e ord r fun i s ↦ ord s (us i)) :
    LogCover K e r us := by
  exact logCover_of_units e r us hus (units_gen_of_span hP hcl hus hspan) hext

/-- **Certified relations that span give the covering logarithms (any genus).** `rel i` is a
relation with certificate `us i` (a unit away from `e` with that order vector), and the `rel i`
span the relations modulo torsion. -/
theorem logCover_of_rel (e : K[X]) {ord : ι → L → ℤ}
    (hP : PlaceOrds (algebraMap K[X] L) e ord)
    (hcl : ∀ x : L, ((algebraMap K[X] L).comp C).IsIntegralElem x →
      ∃ c : K, x = algebraMap K[X] L (C c))
    (hext : ExtSplit K L e) {r : ℕ} {us : ℕ → L} {rel : ℕ → ι → ℤ}
    (hus : ∀ i < r, AwayUnit (algebraMap K[X] L) e (us i))
    (hcert : ∀ i < r, ∀ s, ord s (us i) = rel i s)
    (hspan : RelSpan (algebraMap K[X] L) e ord r rel) :
    LogCover K e r us := by
  refine logCover_of_span e hP hcl hext hus fun v hv ↦ ?_
  obtain ⟨n, hn, m, hm⟩ := hspan v hv
  refine ⟨n, hn, m, fun s ↦ ?_⟩
  rw [hm s]
  exact Finset.sum_congr rfl fun i hi ↦ by
    show _ = m i * ord s (us i)
    rw [hcert i (Finset.mem_range.1 hi)]

end Cover

/-! ### Codes -/

section Codes

variable (T : CodeField) {L : Type} [Field L] [Differential L] [CharZero L] [Algebra T.K[X] L]
  [FaithfulSMul T.K[X] L] [Algebra T.K L] [IsScalarTower T.K T.K[X] L]
  [Algebra (RatFunc T.K) L] [IsScalarTower T.K[X] (RatFunc T.K) L]
  [FiniteDimensional (RatFunc T.K) L] {θ : L} {k : ℕ} {ι : Type}

local notation "tp" => GPoly.toPoly T.M

/-- `decideL_spec`'s form of "the constants of `L` are those of `K`" gives the form used here. -/
lemma hcl_comp (hcl : ∀ x : L, IsIntegral T.K x → ∃ c : T.K, x = algebraMap T.K[X] L (C c))
    (x : L) (hx : ((algebraMap T.K[X] L).comp C).IsIntegralElem x) :
    ∃ c : T.K, x = algebraMap T.K[X] L (C c) := by
  refine hcl x ?_
  have : algebraMap T.K L = (algebraMap T.K[X] L).comp C := by
    ext c; exact IsScalarTower.algebraMap_apply T.K T.K[X] L c
  change (algebraMap T.K L).IsIntegralElem x
  rwa [this]

/-- **`Covers` from certified relations that span (any genus).** `us` are codes of units away from
`e` with order vectors `rel`, and the `rel` span the relations between the places over `e` and
infinity modulo torsion. -/
theorem covers_of_rel (e : GPoly T.α) {ord : ι → L → ℤ}
    (hP : PlaceOrds (algebraMap T.K[X] L) (tp e) ord)
    (hcl : ∀ x : L, IsIntegral T.K x → ∃ c : T.K, x = algebraMap T.K[X] L (C c))
    (hext : ExtSplit T.K L (tp e)) (us : List (El T.α)) (hok : ∀ u ∈ us, ElOk T.M k u)
    (hus : ∀ i < us.length, AwayUnit (algebraMap T.K[X] L) (tp e)
      (esem T.M θ k (us.getD i ([], []))))
    {rel : ℕ → ι → ℤ} (hcert : ∀ i < us.length, ∀ s, ord s (esem T.M θ k (us.getD i ([], []))) = rel i s)
    (hspan : RelSpan (algebraMap T.K[X] L) (tp e) ord us.length rel) :
    Covers T.M θ k e us :=
  ⟨hok, logCover_of_rel _ hP (hcl_comp T hcl) hext hus hcert hspan⟩

end Codes

end VerifiedRisch.R2
