import VerifiedRisch.ExtLoop
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.FieldTheory.Minpoly.Field

/-!
# Primitive roots of unity: the defining polynomial

`cycFac n` is the irreducible factor over `ℚ` of `Xⁿ − 1` that divides no `X^d − 1` with `d ∣ n`,
`d < n`. Its roots in a field of characteristic `0` are exactly the primitive `n`-th roots of
unity (`cycFac_spec`), and it exists (`cycFac_isSome`).
-/

open Polynomial

namespace Puis

open CPoly Sup

/-- `Xⁿ − 1` for `n ≥ 1`. -/
def xpm (n : ℕ) : CPoly ℚ := (-1 : ℚ) :: (List.replicate (n - 1) 0 ++ [1])

lemma toPoly_replicate_one' : ∀ k : ℕ, toPoly (List.replicate k (0 : ℚ) ++ [1]) = X ^ k
  | 0 => by simp
  | k + 1 => by
    rw [List.replicate_succ, List.cons_append, toPoly_cons, toPoly_replicate_one' k]
    simp [pow_succ, mul_comm]

lemma toPoly_xpm {n : ℕ} (hn : 0 < n) : toPoly (xpm n) = X ^ n - 1 := by
  rw [xpm, toPoly_cons, toPoly_replicate_one']
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp only [Nat.add_sub_cancel, pow_succ]
  simp only [map_neg, map_one]
  ring

/-- The test that `Q` divides no `X^d − 1` with `d ∣ n` and `d < n`. -/
def cycTest (n : ℕ) (Q : CPoly ℚ) : Bool :=
  (List.range n).all fun d ↦ d == 0 || n % d != 0 || !(isZero (divMod (xpm d) Q).2)

/-- The irreducible factor of `Xⁿ − 1` whose roots are the primitive `n`-th roots of unity. -/
def cycFac (n : ℕ) : Option (CPoly ℚ) :=
  (Kron.factorQ (n + 1) (xpm n)).find? (cycTest n)

lemma natDegree_xpm_pow {n : ℕ} : ((X : ℚ[X]) ^ n - 1).natDegree = n :=
  natDegree_X_pow_sub_C (n := n) (r := (1 : ℚ)) |>.trans rfl

/-- The factor found is irreducible, divides `Xⁿ − 1`, and divides no `X^d − 1` for `d ∣ n`,
`d < n`. -/
lemma cycFac_spec {n : ℕ} (hn : 0 < n) {Q : CPoly ℚ} (h : cycFac n = some Q) :
    Kron.irredQ Q = true ∧ toPoly Q ∣ X ^ n - 1 ∧
      ∀ d, d ∣ n → d < n → 0 < d → ¬ toPoly Q ∣ X ^ d - 1 := by
  have hmem := List.mem_of_find?_eq_some h
  have htest : cycTest n Q = true := List.find?_some h
  have hpos : 0 < (toPoly (xpm n)).natDegree := by
    rw [toPoly_xpm hn, natDegree_xpm_pow]; exact hn
  obtain ⟨hirr, k, hk0, hk⟩ := Kron.factorQ_spec (n + 1) (xpm n) hpos
    (by rw [toPoly_xpm hn, natDegree_xpm_pow]; omega)
  have hQirr := hirr Q hmem
  have hQ := Kron.irredQ_sound Q hQirr
  refine ⟨hQirr, ?_, fun d hd hdn hd0 hdiv ↦ ?_⟩
  · rw [← toPoly_xpm hn, hk]
    exact Dvd.dvd.mul_left (List.dvd_prod (List.mem_map_of_mem hmem)) _
  · have h1 := divMod_spec (xpm d) Q
    rw [toPoly_xpm hd0] at h1
    have hr : toPoly (divMod (xpm d) Q).2 = 0 := by
      have hdr : toPoly Q ∣ toPoly (divMod (xpm d) Q).2 := by
        have := (dvd_add_right (dvd_mul_left (toPoly Q) (toPoly (divMod (xpm d) Q).1))).mp
          (by rw [← h1]; exact hdiv)
        exact this
      exact eq_zero_of_dvd_of_degree_lt hdr (divMod_degree_lt _ _ hQ.ne_zero)
    have hz := (isZero_iff _).mpr hr
    simp only [cycTest, List.all_eq_true, List.mem_range, Bool.or_eq_true, beq_iff_eq,
      bne_iff_ne, ne_eq, Bool.not_eq_true'] at htest
    rcases htest d hdn with (h0 | h0) | h0
    · omega
    · exact h0 (Nat.mod_eq_zero_of_dvd hd)
    · simp [hz] at h0

/-- **The roots of `cycFac n` are the primitive `n`-th roots of unity.** -/
lemma isPrimitiveRoot_of_cycFac {n : ℕ} (hn : 0 < n) {Q : CPoly ℚ} (h : cycFac n = some Q)
    {K : Type*} [Field K] [CharZero K] (ζ : K) (hζ : aeval ζ (toPoly Q) = 0) :
    IsPrimitiveRoot ζ n := by
  obtain ⟨hQi, hdvd, hnd⟩ := cycFac_spec hn h
  have hQ := Kron.irredQ_sound Q hQi
  have hζn : ζ ^ n = 1 := by
    obtain ⟨g, hg⟩ := hdvd
    have : aeval ζ ((X : ℚ[X]) ^ n - 1) = 0 := by rw [hg, map_mul, hζ, zero_mul]
    simpa [sub_eq_zero] using this
  have hfin : IsOfFinOrder ζ := isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, hζn⟩
  have hd : orderOf ζ ∣ n := orderOf_dvd_of_pow_eq_one hζn
  have hd0 : 0 < orderOf ζ := hfin.orderOf_pos
  have hdn : orderOf ζ = n := by
    by_contra hne
    have hlt : orderOf ζ < n := lt_of_le_of_ne (Nat.le_of_dvd hn hd) hne
    apply hnd _ hd hlt hd0
    have hm := minpoly.eq_of_irreducible hQ hζ
    have hmd : minpoly ℚ ζ ∣ X ^ orderOf ζ - 1 := minpoly.dvd ℚ ζ (by
      simp [pow_orderOf_eq_one])
    exact (Dvd.intro _ rfl : toPoly Q ∣ toPoly Q * C (toPoly Q).leadingCoeff⁻¹).trans
      (hm ▸ hmd)
  rw [← hdn]
  exact IsPrimitiveRoot.orderOf ζ

/-- **The factor exists.** -/
lemma cycFac_isSome {n : ℕ} (hn : 0 < n) : (cycFac n).isSome = true := by
  have hpos : 0 < (toPoly (xpm n)).natDegree := by
    rw [toPoly_xpm hn, natDegree_xpm_pow]; exact hn
  obtain ⟨hirr, k, hk0, hk⟩ := Kron.factorQ_spec (n + 1) (xpm n) hpos
    (by rw [toPoly_xpm hn, natDegree_xpm_pow]; omega)
  have hΦ : Irreducible (cyclotomic n ℚ) := cyclotomic.irreducible_rat hn
  have hΦd : cyclotomic n ℚ ∣ X ^ n - 1 := by
    rw [← prod_cyclotomic_eq_X_pow_sub_one hn]
    exact Finset.dvd_prod_of_mem _ (Nat.mem_divisors_self n hn.ne')
  obtain ⟨Q, hQm, hΦQ⟩ : ∃ Q ∈ Kron.factorQ (n + 1) (xpm n), cyclotomic n ℚ ∣ toPoly Q := by
    have : cyclotomic n ℚ ∣ C k * ((Kron.factorQ (n + 1) (xpm n)).map toPoly).prod := by
      rw [← hk, toPoly_xpm hn]; exact hΦd
    rcases hΦ.prime.dvd_or_dvd this with h1 | h1
    · exact absurd (isUnit_of_dvd_unit h1 (isUnit_C.mpr (IsUnit.mk0 _ hk0)))
        hΦ.not_isUnit
    · obtain ⟨q, hq, hdq⟩ := hΦ.prime.exists_mem_multiset_map_dvd (s := (Kron.factorQ (n + 1)
        (xpm n) : Multiset _)) (f := toPoly) (by simpa using h1)
      exact ⟨q, hq, hdq⟩
  have hQi := Kron.irredQ_sound Q (hirr Q hQm)
  rw [cycFac, List.find?_isSome]
  refine ⟨Q, hQm, ?_⟩
  simp only [cycTest, List.all_eq_true, List.mem_range, Bool.or_eq_true, beq_iff_eq, bne_iff_ne,
    ne_eq, Bool.not_eq_true']
  intro d hdn
  by_cases hd0 : d = 0
  · exact Or.inl (Or.inl hd0)
  by_cases hdv : n % d = 0
  swap
  · exact Or.inl (Or.inr hdv)
  right
  by_contra hz
  have hz' : isZero (divMod (xpm d) Q).2 = true := by simpa using hz
  have hr := (isZero_iff _).mp hz'
  have h1 := divMod_spec (xpm d) Q
  rw [toPoly_xpm (Nat.pos_of_ne_zero hd0), hr, add_zero] at h1
  have hQd : toPoly Q ∣ X ^ d - 1 := ⟨_, by rw [h1, mul_comm]⟩
  have hdd : cyclotomic n ℚ ∣ X ^ d - 1 := hΦQ.trans hQd
  obtain ⟨ζ, hev⟩ := IsAlgClosed.exists_aeval_eq_zero (AlgebraicClosure ℚ) (cyclotomic n ℚ)
    (degree_cyclotomic_pos n ℚ hn).ne'
  have hζ : IsPrimitiveRoot ζ n := by
    rw [← eval_map_algebraMap, ← IsRoot.def] at hev
    have : NeZero (n : AlgebraicClosure ℚ) := ⟨by exact_mod_cast hn.ne'⟩
    exact (isRoot_cyclotomic_iff).mp (by rwa [map_cyclotomic] at hev)
  obtain ⟨g, hg⟩ := hdd
  have : aeval ζ ((X : ℚ[X]) ^ d - 1) = 0 := by rw [hg, map_mul, hev, zero_mul]
  have hpd : ζ ^ d = 1 := by simpa [sub_eq_zero] using this
  have := hζ.pow_eq_one_iff_dvd d |>.mp hpd
  exact absurd (Nat.le_of_dvd (Nat.pos_of_ne_zero hd0) this) (by omega)

end Puis
