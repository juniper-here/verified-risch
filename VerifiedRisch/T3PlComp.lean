import VerifiedRisch.T3PlFib

/-!
# T3b (2): the places of a fibre, computed

From a branch certificate `c` at `a` (approximations `ys` of the `n` roots modulo `T^prec`) and a
primitive `N`-th root of unity `ζ`, everything about the places above `a` is computed by comparing
approximations below `tp = D + 1`, where `D` (`dmax`) bounds the orders of `∂_Y G` along the roots:

* `cj i l k`: the rotation `T ↦ ζⁱ T` takes the root `l` to the root `k`;
* `per k`, `rep k`, `cexp k`: the period of `k` (the ramification index of its place), the least
  root of its orbit (the place's representative), and an exponent `i` with `ζⁱ` taking `rep k`
  to `k`;
* `reps`: the representatives in increasing order.

`Fits Φ c`: the split fibre `Φ` has `c`'s ramification and is approximated by `c`. Then the
computed data is that of `Φ` (`cj_iff`, `per_eq`, `rep_eq`, `cexp_spec`, `reps_eq`): two roots
differ below `tp` (`sep_le_dAt`), so agreement below `tp` is equality.
-/

open Polynomial HahnSeries

namespace Curves

open CPoly Sup LaurentSeries Differential

section Search

/-- The first `i < B` with `p i`, or `B`. -/
def firstB (p : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | B + 1 => if firstB p B < B then firstB p B else if p B then B else B + 1

variable (p : ℕ → Bool)

lemma firstB_le : ∀ B, firstB p B ≤ B
  | 0 => le_rfl
  | B + 1 => by
    have := firstB_le B
    simp only [firstB]; split_ifs <;> omega

lemma firstB_min : ∀ B, ∀ j < firstB p B, p j = false
  | 0 => fun j hj ↦ by simp [firstB] at hj
  | B + 1 => fun j hj ↦ by
    have hle := firstB_le p B
    simp only [firstB] at hj
    split_ifs at hj with h1 h2
    · exact firstB_min B j hj
    · exact firstB_min B j (by omega)
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hj with h | rfl
      · exact firstB_min B j (by omega)
      · simpa using h2

lemma firstB_spec : ∀ B, firstB p B < B → p (firstB p B) = true
  | 0 => fun h ↦ by simp [firstB] at h
  | B + 1 => fun h ↦ by
    have hle := firstB_le p B
    simp only [firstB] at h ⊢
    split_ifs at h ⊢ with h1 h2
    · exact firstB_spec B h1
    · exact h2
    · omega

lemma firstB_lt {B : ℕ} (h : ∃ i < B, p i = true) : firstB p B < B := by
  obtain ⟨i, _, hp⟩ := h
  by_contra hB
  have := firstB_min p B i (by have := firstB_le p B; omega)
  rw [hp] at this; exact Bool.noConfusion this

lemma firstB_le_of {B i : ℕ} (hp : p i = true) : firstB p B ≤ i := by
  by_contra h
  have := firstB_min p B i (by omega)
  rw [hp] at this; exact Bool.noConfusion this

end Search

lemma mem_le_foldr_max : ∀ (L : List ℕ), ∀ x ∈ L, x ≤ L.foldr max 0
  | [], _, h => by simp at h
  | y :: L, x, h => by
    rw [List.foldr_cons]
    rcases List.mem_cons.mp h with rfl | h
    · exact le_max_left _ _
    · exact (mem_le_foldr_max L x h).trans (le_max_right _ _)

lemma foldr_max_lt {p : ℕ} (hp : 0 < p) : ∀ (L : List ℕ), (∀ x ∈ L, x < p) → L.foldr max 0 < p
  | [], _ => by simpa using hp
  | y :: L, h => by
    rw [List.foldr_cons]
    exact max_lt (h y (by simp)) (foldr_max_lt hp L fun x hx ↦ h x (by simp [hx]))

variable {F : Type*} [Field F] [DecidableEq F]

/-- `ρ(ω T)` agrees with `ρ'` below `T^t`. -/
def rotAgree (ω : F) (t : ℕ) (ρ ρ' : CPoly F) : Bool :=
  (List.range t).all fun j ↦ decide (ω ^ j * ρ.getD j 0 = ρ'.getD j 0)

namespace PlComp

variable (Fc : BPoly F) (n : ℕ) (a : F) (c : BranchCert F) (ζ : F)

/-- The largest order of `∂_Y G` along the approximate roots. -/
def dmax : ℕ := ((List.range n).map fun k ↦ dAt Fc a c.N c.prec (c.ys.getD k [])).foldr max 0

/-- `T ↦ ζⁱ T` takes the root `l` to the root `k`. -/
def cj (i l k : ℕ) : Bool :=
  rotAgree (ζ ^ i) (dmax Fc n a c + 1) (c.ys.getD l []) (c.ys.getD k [])

/-- The period of the root `k`. -/
def per (k : ℕ) : ℕ := firstB (fun p ↦ cj Fc n a c ζ (p + 1) k k) c.N + 1

/-- The least root in the orbit of `k`. -/
def rep (k : ℕ) : ℕ := firstB (fun l ↦ (List.range c.N).any fun i ↦ cj Fc n a c ζ i l k) n

/-- An exponent taking `rep k` to `k`. -/
def cexp (k : ℕ) : ℕ := firstB (fun i ↦ cj Fc n a c ζ i (rep Fc n a c ζ k) k) c.N

/-- The representatives of the places, increasing. -/
def reps : List ℕ := (List.range n).filter fun k ↦ decide (rep Fc n a c ζ k = k)

end PlComp

namespace SplitFibre

variable {Fc : BPoly F} {n : ℕ}

/-- The split fibre `Φ` has the ramification of `c` and is approximated by it. -/
structure Fits (Φ : SplitFibre (C := F) (K := F) (Gid Fc) n) (c : BranchCert F) : Prop where
  N : Φ.N = c.N
  dvd : ∀ k : Fin n, (PowerSeries.X : PowerSeries F) ^ c.prec ∣
    Φ.y k - thetaT (RingHom.id F) (toPoly (c.ys.getD k []))
  rc : ∀ k : Fin n, rootCheck Fc Φ.a Φ.N c.prec (c.ys.getD k []) = true

section Iter

variable {Φ : SplitFibre (C := F) (K := F) (Gid Fc) n} {ζ : F} (hζ : IsPrimitiveRoot ζ Φ.N)
include hζ

omit [DecidableEq F] in
lemma coeff_iter (i : ℕ) (l : Fin n) (j : ℕ) :
    PowerSeries.coeff j (Φ.y ((Φ.conjPerm hζ)^[i] l)) =
      (ζ ^ i) ^ j * PowerSeries.coeff j (Φ.y l) := by
  have h := congrArg (fun z ↦ z.coeff (j : ℤ)) (Φ.conjPerm_iterate hζ i l)
  simpa only [rot_coeff, coeff_ofPS, Nat.cast_nonneg, ↓reduceIte, Int.toNat_natCast,
    zpow_natCast] using h

omit [DecidableEq F] in
lemma iter_eq_of_coeff {i : ℕ} {l k : Fin n} {D : ℕ}
    (hD : ∀ m : Fin n, ∀ m' : Fin n, m ≠ m' → ∃ j ≤ D,
      PowerSeries.coeff j (Φ.y m) ≠ PowerSeries.coeff j (Φ.y m'))
    (h : ∀ j ≤ D, PowerSeries.coeff j (Φ.y ((Φ.conjPerm hζ)^[i] l)) =
      PowerSeries.coeff j (Φ.y k)) : (Φ.conjPerm hζ)^[i] l = k := by
  by_contra hne
  obtain ⟨j, hj, hne'⟩ := hD _ _ hne
  exact hne' (h j hj)

end Iter

section Fit

variable {Φ : SplitFibre (C := F) (K := F) (Gid Fc) n} {c : BranchCert F} (hF : Φ.Fits c)
include hF

lemma Fits.coeff (k : Fin n) {j : ℕ} (hj : j < c.prec) :
    PowerSeries.coeff j (Φ.y k) = (c.ys.getD k []).getD j 0 :=
  coeff_eq_of_dvd (hF.dvd k) hj

lemma Fits.dAt_le (k : Fin n) :
    dAt Fc Φ.a Φ.N c.prec (c.ys.getD k []) ≤ PlComp.dmax Fc n Φ.a c := by
  rw [hF.N]
  exact mem_le_foldr_max _ _ (List.mem_map.mpr ⟨k, List.mem_range.mpr k.2, rfl⟩)

lemma Fits.dmax_lt (hn : 0 < n) : PlComp.dmax Fc n Φ.a c < c.prec := by
  have h0 := dAt_lt (hF.rc ⟨0, hn⟩)
  refine foldr_max_lt (by omega) _ fun x hx ↦ ?_
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hx
  have := dAt_lt (hF.rc ⟨k, List.mem_range.mp hk⟩)
  rwa [hF.N] at this

lemma Fits.sep (m m' : Fin n) (hmm : m ≠ m') : ∃ j ≤ PlComp.dmax Fc n Φ.a c,
    PowerSeries.coeff j (Φ.y m) ≠ PowerSeries.coeff j (Φ.y m') := by
  obtain ⟨j, hj, h⟩ := sep_le_dAt hmm (hF.dvd m) (hF.rc m)
  exact ⟨j, hj.trans (hF.dAt_le m), h⟩

variable {ζ : F} (hζ : IsPrimitiveRoot ζ Φ.N)
include hζ

/-- **The computed conjugation is `T ↦ ζⁱ T` on the roots.** -/
lemma Fits.cj_iff (i : ℕ) (l k : Fin n) :
    PlComp.cj Fc n Φ.a c ζ i l k = true ↔ (Φ.conjPerm hζ)^[i] l = k := by
  have hn : 0 < n := Fin.pos l
  have hlt := hF.dmax_lt hn
  simp only [PlComp.cj, rotAgree, List.all_eq_true, List.mem_range, decide_eq_true_eq]
  constructor
  · intro h
    refine iter_eq_of_coeff hζ hF.sep fun j hj ↦ ?_
    rw [coeff_iter hζ, hF.coeff l (by omega), hF.coeff k (by omega)]
    exact h j (by omega)
  · rintro rfl j hj
    rw [← hF.coeff l (by omega), ← hF.coeff _ (by omega), coeff_iter hζ]

end Fit

end SplitFibre

end Curves
