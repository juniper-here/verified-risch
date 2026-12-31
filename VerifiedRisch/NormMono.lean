import RischTragerBronstein.Computable.CFrac
import VerifiedRisch.NormFrac

/-!
# The tower step with fractions in lowest terms

`COps.nmonomial O w` is RTB's `COps.monomial O w` (fractions of coded polynomials, `t′ = w`) with
the results of `add`, `mul`, `inv` and `deriv` put in lowest terms with a monic denominator (`normFrac`).
Without it the numerators and denominators grow at every operation. The common factors are taken
out before the products are formed (`addLow`, `mulLow`, `derivLow`): for fractions in
lowest terms a product can only cancel crosswise, and a sum only by a factor of both denominators.
So `(p / s) (s / q)` needs no gcd of `p s` and `s q`.

`CField.nmonomial M w`: it models the same field `(K(t), t′ = W)` with the same semantics
(`GFrac.sem M`), because `normFrac` does not change the value (`normFrac_spec`).
-/

open Polynomial Differential

namespace VerifiedRisch

/-! ### Sum, product, inverse and derivative of fractions in lowest terms -/

variable {α : Type*} (O : COps α)

/-- Is the polynomial the code of `1`, without a further coefficient? -/
def isOne : GPoly α → Bool
  | [c] => O.isZero (O.add c (O.neg O.one))
  | _ => false

/-- `a b`, with the factors common to `a.1, b.2` and to `b.1, a.2` taken out first. -/
def mulLow (a b : GFrac α) : GFrac α :=
  match isOne O a.2, isOne O b.2 with
  | true, true => (GPoly.trim O (GPoly.mul O a.1 b.1), [O.one])
  | true, false => let p := normFrac O (a.1, b.2); (GPoly.trim O (GPoly.mul O p.1 b.1), p.2)
  | false, true => let q := normFrac O (b.1, a.2); (GPoly.trim O (GPoly.mul O a.1 q.1), q.2)
  | false, false =>
    let p := normFrac O (a.1, b.2)
    let q := normFrac O (b.1, a.2)
    (GPoly.trim O (GPoly.mul O p.1 q.1), GPoly.mul O p.2 q.2)

/-- `a + b`, over the least common denominator. With `a.2 / b.2 = u / v` in lowest terms,
`a.2 = g u` and `b.2 = g v`, the sum is `(a.1 v + b.1 u) / (g u v)`, and only `g` can cancel. -/
def addLow (a b : GFrac α) : GFrac α :=
  if GPoly.isZero O a.1 || GPoly.isZero O a.2 then b
  else if GPoly.isZero O b.1 || GPoly.isZero O b.2 then a
  else match isOne O a.2, isOne O b.2 with
  | true, true => (GPoly.trim O (GPoly.add O a.1 b.1), [O.one])
  | true, false => (GPoly.trim O (GPoly.add O (GPoly.mul O a.1 b.2) b.1), b.2)
  | false, true => (GPoly.trim O (GPoly.add O a.1 (GPoly.mul O b.1 a.2)), a.2)
  | false, false =>
    let r := normFrac O (a.2, b.2)
    let q := normFrac O (GPoly.add O (GPoly.mul O a.1 r.2) (GPoly.mul O b.1 r.1),
      (GPoly.divMod O a.2 r.1).1)
    (q.1, GPoly.mul O q.2 (GPoly.mul O r.1 r.2))

/-- `a⁻¹`, with a monic denominator. -/
def invLow (a : GFrac α) : GFrac α :=
  if GPoly.isZero O a.1 then ([], [O.one]) else monicDen O a.2 a.1

/-- `a′`, with the logarithmic derivative of the denominator in lowest terms. -/
def derivLow (w : GPoly α) (a : GFrac α) : GFrac α :=
  let r := normFrac O (GPoly.derivT O w a.2, a.2)
  normFrac O (GPoly.sub O (GPoly.mul O (GPoly.derivT O w a.1) r.2) (GPoly.mul O a.1 r.1),
    GPoly.mul O a.2 r.2)

variable {K : Type*} [Field K] [Differential K] {O} (M : CField α K O)

local notation "tp" => GPoly.toPoly M
local notation "φ" => algebraMap K[X] (RatFunc K)

lemma sem_normFrac (q : GFrac α) : GFrac.sem M (normFrac O q) = GFrac.sem M q :=
  (normFrac_spec M q).1

lemma toPoly_isOne : ∀ {p : GPoly α}, isOne O p = true → tp p = 1
  | [c], h => by
    rw [isOne, M.isZero_iff, M.sem_add, M.sem_neg, M.sem_one, ← sub_eq_add_neg, sub_eq_zero] at h
    simp [h]

lemma sem_mulLow (a b : GFrac α) : GFrac.sem M (mulLow O a b) = GFrac.sem M a * GFrac.sem M b := by
  have h1 := sem_normFrac M (a.1, b.2)
  have h2 := sem_normFrac M (b.1, a.2)
  unfold mulLow
  split <;> simp only [GFrac.sem, GPoly.toPoly_trim, GPoly.toPoly_mul, map_mul, mul_div_mul_comm] at *
  · rename_i ha hb
    simp [toPoly_isOne M ha, toPoly_isOne M hb, M.sem_one]
  · rename_i ha hb
    rw [mul_div_right_comm, h1, toPoly_isOne M ha, map_one, div_one]
    ring
  · rename_i ha hb
    rw [mul_div_assoc, h2, toPoly_isOne M hb, map_one, div_one]
    ring
  · rw [h1, h2]
    ring

lemma sem_invLow (a : GFrac α) : GFrac.sem M (invLow O a) = (GFrac.sem M a)⁻¹ := by
  unfold invLow
  split_ifs with h
  · simp [GFrac.sem, (GPoly.isZero_iff M _).1 h]
  · have h0 : tp a.1 ≠ 0 := fun h0 ↦ h ((GPoly.isZero_iff M _).2 h0)
    have hl : M.sem (GPoly.lead O (GPoly.trim O a.1)) ≠ 0 := by
      rw [← GPoly.leadingCoeff_toPoly M h0]; exact leadingCoeff_ne_zero.mpr h0
    simp only [GFrac.sem, monicDen, toPoly_divC, map_mul, inv_div]
    exact mul_div_mul_left _ _ (RatFunc.algebraMap_ne_zero (C_ne_zero.2 (inv_ne_zero hl)))

lemma sem_addLow (a b : GFrac α) : GFrac.sem M (addLow O a b) = GFrac.sem M a + GFrac.sem M b := by
  have hz : ∀ c : GFrac α, (GPoly.isZero O c.1 || GPoly.isZero O c.2) = true →
      GFrac.sem M c = 0 := fun c h ↦ by
    rcases Bool.or_eq_true _ _ ▸ h with h | h
    · simp [GFrac.sem, (GPoly.isZero_iff M _).1 h]
    · simp [GFrac.sem, (GPoly.isZero_iff M _).1 h]
  have hnz : ∀ c : GPoly α, ¬GPoly.isZero O c = true → φ (tp c) ≠ 0 := fun c h ↦
    RatFunc.algebraMap_ne_zero fun h0 ↦ h ((GPoly.isZero_iff M _).2 h0)
  unfold addLow
  split_ifs with ha hb
  · rw [hz a ha, zero_add]
  · rw [hz b hb, add_zero]
  simp only [Bool.or_eq_true, not_or] at ha hb
  have h2 := hnz _ ha.2
  have h2' := hnz _ hb.2
  split
  · rename_i h h'
    simp [GFrac.sem, toPoly_isOne M h, toPoly_isOne M h', M.sem_one]
  · rename_i h h'
    simp only [GFrac.sem, toPoly_isOne M h, GPoly.toPoly_trim, GPoly.toPoly_add, GPoly.toPoly_mul,
      map_add, map_mul, map_one, div_one]
    field_simp
  · rename_i h h'
    simp only [GFrac.sem, toPoly_isOne M h', GPoly.toPoly_trim, GPoly.toPoly_add, GPoly.toPoly_mul,
      map_add, map_mul, map_one, div_one]
    field_simp
  obtain ⟨hr, hm, hc⟩ := normFrac_spec M (a.2, b.2)
  dsimp only at hr ⊢
  set r := normFrac O (a.2, b.2)
  have hv : φ (tp r.2) ≠ 0 := RatFunc.algebraMap_ne_zero hm.ne_zero
  have hu : φ (tp r.1) ≠ 0 := fun h0 ↦ by
    rw [h0, zero_div, eq_comm, div_eq_zero_iff] at hr
    exact hr.elim h2 h2'
  have hx : φ (tp r.1) * φ (tp b.2) = φ (tp a.2) * φ (tp r.2) := (div_eq_div_iff hv h2').1 hr
  have hg : tp a.2 = tp (GPoly.divMod O a.2 r.1).1 * tp r.1 :=
    GPoly.div_mul_of_dvd M a.2 r.1 (fun h0 ↦ hu (by rw [h0, map_zero]))
      (hc.dvd_of_dvd_mul_right ⟨tp b.2, IsFractionRing.injective K[X] (RatFunc K) (by
        rw [map_mul, map_mul, hx])⟩)
  have hg' := congrArg φ hg
  rw [map_mul] at hg'
  set g := (GPoly.divMod O a.2 r.1).1
  have hg0 : φ (tp g) ≠ 0 := fun h0 ↦ h2 (by rw [hg', h0, zero_mul])
  have hq := sem_normFrac M (GPoly.add O (GPoly.mul O a.1 r.2) (GPoly.mul O b.1 r.1), g)
  set q := normFrac O (GPoly.add O (GPoly.mul O a.1 r.2) (GPoly.mul O b.1 r.1), g)
  simp only [GFrac.sem, GPoly.toPoly_mul, GPoly.toPoly_add, map_mul, map_add] at hq ⊢
  have hb2 : φ (tp b.2) = φ (tp g) * φ (tp r.2) := by
    refine mul_left_cancel₀ hu ?_
    rw [hx, hg']; ring
  rw [← div_div, hq, hb2, hg']
  field_simp

lemma sem_derivLow (w : GPoly α) (a : GFrac α) :
    letI := ratFuncOfDeriv (tp w)
    GFrac.sem M (derivLow O w a) = (GFrac.sem M a)′ := by
  let _ : Differential (RatFunc K) := ratFuncOfDeriv (tp w)
  have h := (CField.monomial M w).sem_deriv a
  change GFrac.sem M _ = _ at h
  change GFrac.sem M (derivLow O w a) = (GFrac.sem M a)′
  rw [show (GFrac.sem M a)′ = _ from h.symm]
  obtain ⟨hr, hm, -⟩ := normFrac_spec M (GPoly.derivT O w a.2, a.2)
  have hq := sem_normFrac M (GPoly.sub O (GPoly.mul O (GPoly.derivT O w a.1)
    (normFrac O (GPoly.derivT O w a.2, a.2)).2)
    (GPoly.mul O a.1 (normFrac O (GPoly.derivT O w a.2, a.2)).1),
    GPoly.mul O a.2 (normFrac O (GPoly.derivT O w a.2, a.2)).2)
  refine hq.trans ?_
  simp only [GFrac.sem, COps.monomial, GPoly.toPoly_mul, GPoly.toPoly_sub, map_mul, map_sub] at hr ⊢
  have hv := RatFunc.algebraMap_ne_zero hm.ne_zero
  by_cases h2 : φ (tp a.2) = 0
  · simp [h2]
  rw [div_eq_div_iff hv h2] at hr
  rw [div_eq_div_iff (mul_ne_zero h2 hv) (mul_ne_zero h2 h2)]
  linear_combination -(φ (tp a.1) * φ (tp a.2)) * hr

end VerifiedRisch

namespace COps

variable {α : Type*} (O : COps α)

/-- **The tower step in lowest terms**, operations. -/
def nmonomial (w : GPoly α) : COps (GFrac α) :=
  { O.monomial w with
    add := VerifiedRisch.addLow O
    mul := VerifiedRisch.mulLow O
    inv := VerifiedRisch.invLow O
    deriv := VerifiedRisch.derivLow O w }

end COps

namespace CField

variable {α K : Type*} [Field K] [Differential K] {O : COps α} (M : CField α K O)

/-- **The tower step in lowest terms**, model: the same field and semantics as
`CField.monomial M w`. -/
noncomputable def nmonomial (w : GPoly α) :
    @CField (GFrac α) (RatFunc K) _ (ratFuncOfDeriv (GPoly.toPoly M w)) (O.nmonomial w) :=
  letI : Differential (RatFunc K) := ratFuncOfDeriv (GPoly.toPoly M w)
  let N := CField.monomial M w
  { sem := GFrac.sem M
    sem_zero := N.sem_zero
    sem_one := N.sem_one
    sem_add := VerifiedRisch.sem_addLow M
    sem_neg := N.sem_neg
    sem_mul := VerifiedRisch.sem_mulLow M
    sem_inv := VerifiedRisch.sem_invLow M
    sem_deriv := VerifiedRisch.sem_derivLow M w
    sem_natCast := N.sem_natCast
    isZero_iff := N.isZero_iff }

end CField
