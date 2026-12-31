import RischTragerBronstein.Computable.GBezout
import RischTragerBronstein.Computable.GEuclidDegree
import Mathlib.RingTheory.PrincipalIdealDomain

/-!
# A fraction of polynomial codes in lowest terms, with a monic denominator

`normFrac O (p, d)` divides by the executable gcd and by the leading coefficient of what is left
of `d`. `normFrac_spec`: the value is unchanged (`a/0 = 0` included), the new denominator is monic
and prime to the new numerator.
-/

open Polynomial

namespace VerifiedRisch

variable {α : Type*} (O : COps α)

/-! ### Euclid's algorithm without the cofactors

The coefficients are in decreasing order here, the first one belongs to the highest power. Divisors are monic, and `b` stands for `one :: b`. The first coefficient of
a difference is `0` by construction and is not worked out, and the remainders are only tested for `0`. So codes that delay their work have little to do if there is no
common factor (`FlatLazy`). -/

/-- `a - c b`, with `b` below the first coefficients of `a`. -/
def subPre (c : α) : GPoly α → GPoly α → GPoly α
  | a :: as, b :: bs => O.add a (O.neg (O.mul c b)) :: subPre c as bs
  | as, _ => as

/-- The remainder of `a` by `one :: b`. -/
def remR (b : GPoly α) : ℕ → GPoly α → GPoly α
  | f + 1, c :: a => if a.length < b.length then c :: a else if O.isZero c then remR b f a else remR b f (subPre O c a b)
  | _, a => a

/-- Without leading zeros. -/
def dropZ : GPoly α → GPoly α
  | [] => []
  | c :: a => if O.isZero c then dropZ a else c :: a

/-- A gcd of `a` and `one :: b`, monic. -/
def gcdR : ℕ → GPoly α → GPoly α → GPoly α
  | 0, _, b => O.one :: b
  | f + 1, a, b => match dropZ O (remR O b (a.length + 1) a) with
    | [] => O.one :: b
    | c :: r => let i := O.inv c; gcdR f (O.one :: b) (r.map (O.mul i))

/-- A gcd of `p` and `d ≠ 0`, monic. -/
def gcdM (p d : GPoly α) : GPoly α := match dropZ O d.reverse with
  | [] => p
  | c :: b => let i := O.inv c; (gcdR O (p.length + d.length + 2) (dropZ O p.reverse) (b.map (O.mul i))).reverse

/-- `p / c`, which is `p` itself for `c = 1`. -/
def divC (c : α) (p : GPoly α) : GPoly α := if O.isZero (O.add c (O.neg O.one)) then p else GPoly.smul O (O.inv c) p

/-- The fraction `a/d` scaled to a monic denominator. -/
def monicDen (a d : GPoly α) : GPoly α × GPoly α :=
  let c := GPoly.lead O (GPoly.trim O d)
  (divC O c a, divC O c d)

/-- Division by a common factor `g`, with a monic denominator. -/
def byGcd (q : GPoly α × GPoly α) (g : GPoly α) : GPoly α × GPoly α :=
  monicDen O (GPoly.divMod O q.1 g).1 (GPoly.divMod O q.2 g).1

/-- The number of zero coefficients at the low end. -/
def lowZeros : GPoly α → ℕ
  | [] => 0
  | a :: p => if O.isZero a then lowZeros p + 1 else 0

/-- Lowest terms with a monic denominator. A constant denominator only scales; a constant numerator
only makes the denominator monic; a monomial denominator `c xᵏ` only takes out the common power of `x`;
anything else is divided by a gcd. -/
def normFrac (q : GPoly α × GPoly α) : GPoly α × GPoly α :=
  if GPoly.isZero O q.1 || GPoly.isZero O q.2 then ([], [O.one]) else
  let p := GPoly.trim O q.1
  let d := GPoly.trim O q.2
  if d.length = 1 then (divC O (GPoly.lead O d) p, [O.one])
  else if p.length = 1 then (divC O (GPoly.lead O d) p, divC O (GPoly.lead O d) d)
  else if d.dropLast.all O.isZero then
    let m := min (lowZeros O p) (d.length - 1)
    (divC O (GPoly.lead O d) (p.drop m), GPoly.monomial O (d.length - 1 - m) O.one)
  else
    -- Euclid without cofactors, checked to divide both; else the extended Euclid
    let g := gcdM O q.1 q.2
    if g.length ≤ 1 then monicDen O p d else
    let r1 := GPoly.divMod O q.1 g
    let r2 := GPoly.divMod O q.2 g
    if GPoly.isZero O r1.2 && GPoly.isZero O r2.2 then monicDen O r1.1 r2.1
    else byGcd O q (GPoly.egcd O q.1 q.2).1

variable {O} {K : Type*} [Field K] [Differential K] (M : CField α K O)

local notation "tp" => GPoly.toPoly M
local notation "φ" => algebraMap K[X] (RatFunc K)

@[simp] lemma toPoly_divC (c : α) (p : GPoly α) : tp (divC O c p) = C (M.sem c)⁻¹ * tp p := by
  unfold divC
  split_ifs with h
  · rw [M.isZero_iff, M.sem_add, M.sem_neg, M.sem_one, ← sub_eq_add_neg, sub_eq_zero] at h
    rw [h, inv_one, C_1, one_mul]
  · rw [GPoly.toPoly_smul, M.sem_inv]

/-- The polynomial with the coefficients `a`, in decreasing order. -/
noncomputable def rp : GPoly α → K[X]
  | [] => 0
  | c :: a => C (M.sem c) * X ^ a.length + rp a

lemma toPoly_reverse : ∀ a : GPoly α, tp a.reverse = rp M a
  | [] => rfl
  | c :: a => by rw [List.reverse_cons, GPoly.toPoly_append, toPoly_reverse a, List.length_reverse, rp, GPoly.toPoly_cons, GPoly.toPoly_nil]; ring

lemma rp_reverse (a : GPoly α) : rp M a.reverse = tp a := by rw [← toPoly_reverse, List.reverse_reverse]

lemma rp_smul (i : α) : ∀ a : GPoly α, rp M (a.map (O.mul i)) = C (M.sem i) * rp M a
  | [] => by simp [rp]
  | c :: a => by rw [List.map_cons, rp, rp, rp_smul i a, M.sem_mul, List.length_map, C_mul]; ring

lemma rp_dropZ : ∀ a : GPoly α, rp M (dropZ O a) = rp M a
  | [] => rfl
  | c :: a => by
    unfold dropZ
    split_ifs with h
    · rw [rp_dropZ a, rp, (M.isZero_iff c).1 h, C_0, zero_mul, zero_add]
    · rfl

omit [Field K] [Differential K] in
lemma dropZ_head : ∀ {a : GPoly α} {c : α} {r : GPoly α}, dropZ O a = c :: r → O.isZero c = false
  | [], _, _, h => by cases h
  | c' :: a, c, r, h => by
    unfold dropZ at h
    split_ifs at h with h1
    · exact dropZ_head h
    · cases h; simpa using h1

omit [Field K] [Differential K] in
lemma length_subPre (c : α) : ∀ a b : GPoly α, (subPre O c a b).length = a.length
  | [], [] | [], _ :: _ | _ :: _, [] => by simp [subPre]
  | _ :: a, _ :: b => by simp [subPre, length_subPre c a b]

lemma rp_subPre (c : α) : ∀ a b : GPoly α, b.length ≤ a.length → rp M (subPre O c a b) = rp M a - C (M.sem c) * X ^ (a.length - b.length) * rp M b
  | [], [], _ | _ :: _, [], _ => by simp [subPre, rp]
  | [], _ :: _, h => by simp at h
  | a :: as, b :: bs, h => by
    have h : bs.length ≤ as.length := by simpa using h
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le h
    rw [subPre, rp, rp, rp, rp_subPre c as bs h, length_subPre, M.sem_add, M.sem_neg, M.sem_mul, C_add, C_neg, C_mul, List.length_cons, List.length_cons,
      Nat.add_sub_add_right, hk, Nat.add_sub_cancel_left]
    ring

lemma dvd_remR {z : K[X]} {b : GPoly α} (hb : z ∣ rp M (O.one :: b)) : ∀ (f : ℕ) (a : GPoly α), z ∣ rp M a → z ∣ rp M (remR O b f a)
  | 0, _, h => h
  | _ + 1, [], h => h
  | f + 1, c :: a, h => by
    unfold remR
    split_ifs with h1 h2
    · exact h
    · refine dvd_remR hb f a ?_
      rwa [rp, (M.isZero_iff c).1 h2, C_0, zero_mul, zero_add] at h
    · refine dvd_remR hb f _ ?_
      have h3 := not_lt.1 h1
      obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le h3
      have e : rp M (subPre O c a b) = rp M (c :: a) - C (M.sem c) * X ^ (a.length - b.length) * rp M (O.one :: b) := by
        rw [rp_subPre M c a b h3, rp, rp, M.sem_one, C_1, hk, Nat.add_sub_cancel_left]; ring
      rw [e]
      exact dvd_sub h (Dvd.dvd.mul_left hb _)

lemma rp_monic {c : α} {r : GPoly α} (h : O.isZero c = false) : rp M (O.one :: r.map (O.mul (O.inv c))) = C (M.sem c)⁻¹ * rp M (c :: r) := by
  have h0 : M.sem c ≠ 0 := fun h' ↦ by rw [(M.isZero_iff c).2 h'] at h; cases h
  rw [rp, rp, rp_smul, M.sem_one, M.sem_inv, List.length_map, mul_add, ← mul_assoc, ← C_mul, inv_mul_cancel₀ h0]

lemma dvd_gcdR {z : K[X]} : ∀ (f : ℕ) (a b : GPoly α), z ∣ rp M a → z ∣ rp M (O.one :: b) → z ∣ rp M (gcdR O f a b)
  | 0, _, _, _, hb => hb
  | f + 1, a, b, ha, hb => by
    unfold gcdR
    split
    · exact hb
    · next c r hr =>
      refine dvd_gcdR f _ _ hb ?_
      rw [rp_monic M (dropZ_head hr), ← hr, rp_dropZ]
      exact Dvd.dvd.mul_left (dvd_remR M hb _ _ ha) _

omit [Field K] [Differential K] in
lemma gcdR_cons : ∀ (f : ℕ) (a b : GPoly α), ∃ r, gcdR O f a b = O.one :: r
  | 0, _, b => ⟨b, rfl⟩
  | f + 1, a, b => by
    unfold gcdR
    split
    · exact ⟨b, rfl⟩
    · exact gcdR_cons f _ _

lemma dvd_gcdM (p d : GPoly α) {z : K[X]} (hp : z ∣ tp p) (hd : z ∣ tp d) : z ∣ tp (gcdM O p d) := by
  unfold gcdM
  split
  · exact hp
  · next c b h =>
    rw [toPoly_reverse]
    refine dvd_gcdR M _ _ _ (by rwa [rp_dropZ, rp_reverse]) ?_
    rw [rp_monic M (dropZ_head h), ← h, rp_dropZ, rp_reverse]
    exact Dvd.dvd.mul_left hd _

/-- A gcd with at most one coefficient shows that there is no common factor. -/
lemma isCoprime_of_gcdM {p d : GPoly α} (hd : tp d ≠ 0) (h : (gcdM O p d).length ≤ 1) : IsCoprime (tp p) (tp d) := by
  refine isCoprime_of_dvd _ _ (fun h ↦ hd h.2) fun z hz _ h1 h2 ↦ hz (isUnit_of_dvd_one ?_)
  have h3 := dvd_gcdM M p d h1 h2
  unfold gcdM at h h3
  split at h
  · next h4 =>
    refine absurd ?_ hd
    rw [← rp_reverse, ← rp_dropZ, h4, rp]
  · next c b h4 =>
    rw [h4] at h3
    dsimp only at h3 h
    obtain ⟨r, hr⟩ := gcdR_cons (O := O) (p.length + d.length + 2) (dropZ O p.reverse) (b.map (O.mul (O.inv c)))
    rw [hr] at h h3
    obtain rfl : r = [] := by simpa using h
    simpa [M.sem_one] using h3

/-- `monicDen` keeps the value. -/
lemma monicDen_spec {p d : GPoly α} (hd : tp d ≠ 0) (h : IsCoprime (tp p) (tp d)) :
    φ (tp (monicDen O p d).1) / φ (tp (monicDen O p d).2) = φ (tp p) / φ (tp d) ∧
      (tp (monicDen O p d).2).Monic ∧ IsCoprime (tp (monicDen O p d).1) (tp (monicDen O p d).2) := by
  have inj : Function.Injective φ := IsFractionRing.injective K[X] (RatFunc K)
  have hlc := GPoly.leadingCoeff_toPoly M hd
  have hl0 : M.sem (GPoly.lead O (GPoly.trim O d)) ≠ 0 := by rw [← hlc]; exact leadingCoeff_ne_zero.mpr hd
  unfold monicDen
  simp only [toPoly_divC]
  refine ⟨?_, ?_, ?_⟩
  · have hC : φ (C (M.sem (GPoly.lead O (GPoly.trim O d)))⁻¹) ≠ 0 := (map_ne_zero_iff _ inj).mpr (C_ne_zero.mpr (inv_ne_zero hl0))
    rw [map_mul, map_mul, mul_div_mul_left _ _ hC]
  · rw [← hlc]; exact monic_C_mul_of_mul_leadingCoeff_eq_one (inv_mul_cancel₀ (leadingCoeff_ne_zero.mpr hd))
  · rwa [isCoprime_mul_unit_left (isUnit_C.mpr (Ne.isUnit (inv_ne_zero hl0)))]

lemma gcdM_spec (p q : GPoly α) (h : (GPoly.isZero O (GPoly.divMod O p (gcdM O p q)).2 && GPoly.isZero O (GPoly.divMod O q (gcdM O p q)).2) = true) :
    tp (gcdM O p q) ∣ tp p ∧ tp (gcdM O p q) ∣ tp q ∧ ∀ z : K[X], z ∣ tp p → z ∣ tp q → z ∣ tp (gcdM O p q) := by
  simp only [Bool.and_eq_true] at h
  have h1 := GPoly.divMod_spec M p (gcdM O p q)
  have h2 := GPoly.divMod_spec M q (gcdM O p q)
  rw [(GPoly.isZero_iff M _).1 h.1, add_zero] at h1
  rw [(GPoly.isZero_iff M _).1 h.2, add_zero] at h2
  exact ⟨⟨_, by rw [h1, mul_comm]⟩, ⟨_, by rw [h2, mul_comm]⟩, fun z hp hq ↦ dvd_gcdM M p q hp hq⟩

lemma toPoly_drop_lowZeros : ∀ (p : GPoly α) (m : ℕ), m ≤ lowZeros O p →
    tp p = X ^ m * tp (p.drop m)
  | _, 0, _ => by simp
  | [], m + 1, h => by simp [lowZeros] at h
  | a :: p, m + 1, h => by
    unfold lowZeros at h
    split_ifs at h with ha
    · have e : M.sem a = 0 := (M.isZero_iff a).1 ha
      rw [GPoly.toPoly_cons]
      rw [e, C_0, zero_add, toPoly_drop_lowZeros p m (by omega), List.drop_succ_cons]; ring
    · omega

lemma lowZeros_head : ∀ p : GPoly α,
    p.drop (lowZeros O p) = [] ∨ ∃ a r, p.drop (lowZeros O p) = a :: r ∧ O.isZero a = false
  | [] => Or.inl rfl
  | a :: p => by
    unfold lowZeros
    split_ifs with ha
    · simpa [List.drop_succ_cons] using lowZeros_head p
    · exact Or.inr ⟨a, p, rfl, by simpa using ha⟩

lemma toPoly_mono : ∀ d : GPoly α, d ≠ [] → d.dropLast.all O.isZero = true →
    tp d = C (M.sem (GPoly.lead O d)) * X ^ (d.length - 1)
  | [], h, _ => absurd rfl h
  | [a], _, _ => by simp [GPoly.lead]
  | a :: b :: d, _, h => by
    simp only [List.dropLast_cons₂, List.all_cons, Bool.and_eq_true] at h
    have e : M.sem a = 0 := (M.isZero_iff a).1 h.1
    have ih := toPoly_mono (b :: d) (by simp) (by simpa using h.2)
    have hl : GPoly.lead O (a :: b :: d) = GPoly.lead O (b :: d) := by
      simp [GPoly.lead, List.getLastD_eq_getLast?, List.getLast?_cons_cons]
    rw [GPoly.toPoly_cons, e, C_0, zero_add, ih, hl]
    simp only [List.length_cons, Nat.add_sub_cancel, pow_succ]
    ring

lemma byGcd_spec (q : GPoly α × GPoly α) (g : GPoly α) (hp : tp q.1 ≠ 0) (hd : tp q.2 ≠ 0)
    (hG : tp g ∣ tp q.1 ∧ tp g ∣ tp q.2 ∧ ∀ z : K[X], z ∣ tp q.1 → z ∣ tp q.2 → z ∣ tp g) :
    φ (tp (byGcd O q g).1) / φ (tp (byGcd O q g).2) = φ (tp q.1) / φ (tp q.2) ∧
      (tp (byGcd O q g).2).Monic ∧ IsCoprime (tp (byGcd O q g).1) (tp (byGcd O q g).2) := by
  have inj : Function.Injective φ := IsFractionRing.injective K[X] (RatFunc K)
  obtain ⟨hgp, hgd, hgz⟩ := hG
  unfold byGcd monicDen
  dsimp only
  have hg : tp g ≠ 0 := fun h ↦ hp (zero_dvd_iff.mp (h ▸ hgp))
  have ea := GPoly.div_mul_of_dvd M q.1 g hg hgp
  have ed := GPoly.div_mul_of_dvd M q.2 g hg hgd
  set a := (GPoly.divMod O q.1 g).1
  set d := (GPoly.divMod O q.2 g).1
  have hd0 : tp d ≠ 0 := by rintro h; rw [h, zero_mul] at ed; exact hd ed
  have hlc := GPoly.leadingCoeff_toPoly M hd0
  simp only [toPoly_divC, ← hlc]
  set c := (tp d).leadingCoeff⁻¹ with hc
  have hc0 : c ≠ 0 := inv_ne_zero (leadingCoeff_ne_zero.mpr hd0)
  refine ⟨?_, ?_, ?_⟩
  · have hC : φ (C c) ≠ 0 := (map_ne_zero_iff _ inj).mpr (C_ne_zero.mpr hc0)
    have hg' : φ (tp g) ≠ 0 := (map_ne_zero_iff _ inj).mpr hg
    have hd' : φ (tp d) ≠ 0 := (map_ne_zero_iff _ inj).mpr hd0
    rw [ea, ed]
    simp only [map_mul]
    rw [div_eq_div_iff (mul_ne_zero hC hd') (mul_ne_zero hd' hg')]
    ring
  · rw [hc]; exact monic_C_mul_of_mul_leadingCoeff_eq_one (inv_mul_cancel₀
      (leadingCoeff_ne_zero.mpr hd0))
  · have hcu : IsUnit (C c) := isUnit_C.mpr (Ne.isUnit hc0)
    rw [isCoprime_mul_unit_left hcu]
    refine isCoprime_of_dvd _ _ (fun h ↦ hd0 h.2) fun z hz _ hza hzd ↦ hz ?_
    have h1 : z * tp g ∣ tp q.1 := by rw [ea]; exact mul_dvd_mul_right hza _
    have h2 : z * tp g ∣ tp q.2 := by rw [ed]; exact mul_dvd_mul_right hzd _
    have h3 : z * tp g ∣ 1 * tp g := by rw [one_mul]; exact hgz _ h1 h2
    exact isUnit_of_dvd_one ((mul_dvd_mul_iff_right hg).mp h3)


/-- **`normFrac` is correct.** -/
theorem normFrac_spec (q : GPoly α × GPoly α) :
    φ (tp (normFrac O q).1) / φ (tp (normFrac O q).2) = φ (tp q.1) / φ (tp q.2) ∧
      (tp (normFrac O q).2).Monic ∧ IsCoprime (tp (normFrac O q).1) (tp (normFrac O q).2) := by
  have inj : Function.Injective φ := IsFractionRing.injective K[X] (RatFunc K)
  unfold normFrac
  by_cases h0 : (GPoly.isZero O q.1 || GPoly.isZero O q.2) = true
  · rw [if_pos h0]
    simp only [GPoly.toPoly_nil, GPoly.toPoly_cons, M.sem_one, map_one, mul_zero, add_zero,
      map_zero, zero_div]
    refine ⟨?_, monic_one, isCoprime_zero_left.mpr isUnit_one⟩
    rcases Bool.or_eq_true _ _ ▸ h0 with h | h
    · rw [(GPoly.isZero_iff M _).mp h, map_zero, zero_div]
    · rw [(GPoly.isZero_iff M _).mp h, map_zero, div_zero]
  rw [if_neg h0]
  simp only [Bool.or_eq_true, not_or] at h0
  have hp : tp q.1 ≠ 0 := fun h ↦ h0.1 ((GPoly.isZero_iff M _).mpr h)
  have hd : tp q.2 ≠ 0 := fun h ↦ h0.2 ((GPoly.isZero_iff M _).mpr h)
  have hdne : GPoly.trim O q.2 ≠ [] := fun h ↦ hd ((GPoly.trim_eq_nil_iff M q.2).1 h)
  have hlc := GPoly.leadingCoeff_toPoly M hd
  have hl0 : M.sem (GPoly.lead O (GPoly.trim O q.2)) ≠ 0 := by
    rw [← hlc]; exact leadingCoeff_ne_zero.mpr hd
  dsimp only
  split_ifs with h1 h2 h3
  · -- a constant denominator
    obtain ⟨c, hc⟩ := List.length_eq_one_iff.1 h1
    have e : tp q.2 = C (M.sem c) := by
      rw [← GPoly.toPoly_trim (O := O) M q.2, hc]; simp
    have hc' : GPoly.lead O (GPoly.trim O q.2) = c := by rw [hc]; rfl
    rw [hc'] at hl0 ⊢
    simp only [toPoly_divC, GPoly.toPoly_trim, GPoly.toPoly_cons, GPoly.toPoly_nil, M.sem_one,
      mul_zero, add_zero, map_one, div_one]
    refine ⟨?_, monic_one, isCoprime_one_right⟩
    have h1 : φ (C (M.sem c)⁻¹) * φ (C (M.sem c)) = 1 := by
      rw [← map_mul, ← C_mul, inv_mul_cancel₀ hl0, C_1, map_one]
    rw [e, map_mul, div_eq_mul_inv, mul_comm, eq_inv_of_mul_eq_one_left h1]
  · -- a constant numerator
    obtain ⟨a, ha⟩ := List.length_eq_one_iff.1 h2
    have ea : tp q.1 = C (M.sem a) := by rw [← GPoly.toPoly_trim (O := O) M q.1, ha]; simp
    have ha0 : M.sem a ≠ 0 := fun h ↦ hp (by rw [ea, h, map_zero])
    simp only [toPoly_divC, GPoly.toPoly_trim]
    refine ⟨?_, ?_, ?_⟩
    · have hC : φ (C (M.sem (GPoly.lead O (GPoly.trim O q.2)))⁻¹) ≠ 0 :=
        (map_ne_zero_iff _ inj).mpr (C_ne_zero.mpr (inv_ne_zero hl0))
      rw [map_mul, map_mul, mul_div_mul_left _ _ hC]
    · rw [← hlc]; exact monic_C_mul_of_mul_leadingCoeff_eq_one (inv_mul_cancel₀
        (leadingCoeff_ne_zero.mpr hd))
    · rw [ea, ← C_mul]
      have hu := mul_ne_zero (inv_ne_zero hl0) ha0
      exact ⟨C ((M.sem (GPoly.lead O (GPoly.trim O q.2)))⁻¹ * M.sem a)⁻¹, 0, by
        rw [zero_mul, add_zero, ← C_mul, inv_mul_cancel₀ hu, C_1]⟩
  · -- a monomial denominator
    set p := GPoly.trim O q.1
    set d := GPoly.trim O q.2
    generalize hm : min (lowZeros O p) (d.length - 1) = m
    have hmle : m ≤ lowZeros O p := hm ▸ min_le_left _ _
    obtain ⟨n, hn⟩ : ∃ n, d.length - 1 = m + n := ⟨d.length - 1 - m, by omega⟩
    have hn' : d.length - 1 - m = n := by omega
    rw [hn']
    have ed : tp q.2 = C (M.sem (GPoly.lead O d)) * X ^ (m + n) := by
      rw [← hn, ← GPoly.toPoly_trim (O := O) M q.2]; exact toPoly_mono M d hdne h3
    have ep : tp q.1 = X ^ m * tp (p.drop m) := by
      rw [← GPoly.toPoly_trim (O := O) M q.1]; exact toPoly_drop_lowZeros M p m hmle
    simp only [toPoly_divC, GPoly.toPoly_monomial, M.sem_one, C_1, one_mul]
    refine ⟨?_, monic_X_pow _, ?_⟩
    · have hC : φ (C (M.sem (GPoly.lead O d))) ≠ 0 := (map_ne_zero_iff _ inj).mpr (C_ne_zero.mpr hl0)
      have hX' : φ (X : K[X]) ≠ 0 := (map_ne_zero_iff _ inj).mpr X_ne_zero
      have hCi : φ (C (M.sem (GPoly.lead O d))⁻¹) * φ (C (M.sem (GPoly.lead O d))) = 1 := by
        rw [← map_mul, ← C_mul, inv_mul_cancel₀ hl0, C_1, map_one]
      rw [ep, ed, pow_add]
      simp only [map_mul, map_pow]
      rw [eq_inv_of_mul_eq_one_left hCi]
      field_simp
    · rw [isCoprime_mul_unit_left_left (isUnit_C.mpr (Ne.isUnit (inv_ne_zero hl0)))]
      by_cases hn0 : n = 0
      · rw [hn0, pow_zero]; exact isCoprime_one_right
      · have hm' : m = lowZeros O p := by omega
        refine IsCoprime.pow_right ((irreducible_X.coprime_iff_not_dvd).2 ?_).symm
        rw [X_dvd_iff, hm']
        rcases lowZeros_head p with h0 | ⟨a, r, har, ha⟩
        · exfalso; apply hp
          rw [ep, hm', h0]; simp
        · rw [har, GPoly.toPoly_cons, coeff_add, coeff_C_zero, coeff_X_mul_zero, add_zero]
          intro h0
          rw [(M.isZero_iff a).2 h0] at ha
          simp at ha
  -- the general case
  · rename_i h4
    have h := monicDen_spec M (p := GPoly.trim O q.1) (d := GPoly.trim O q.2) (by rwa [GPoly.toPoly_trim])
      (by simpa only [GPoly.toPoly_trim] using isCoprime_of_gcdM M hd h4)
    simpa only [GPoly.toPoly_trim] using h
  · rename_i h4
    exact byGcd_spec M q _ hp hd (gcdM_spec M q.1 q.2 h4)
  · exact byGcd_spec M q _ hp hd ⟨(GPoly.egcd_dvd M q.1 q.2).1, (GPoly.egcd_dvd M q.1 q.2).2,
      fun z hp hq ↦ GPoly.dvd_egcd M q.1 q.2 hp hq⟩

end VerifiedRisch
