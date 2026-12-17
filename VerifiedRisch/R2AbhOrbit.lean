import VerifiedRisch.R2AbhRot
import VerifiedRisch.R2AbhLcm
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-!
# Abhyankar, part A1b: the roots of a polynomial over `K'((T))` supported on multiples of `N E`

If the coefficients of the monic `P` over `K'((T))` of degree `n` are supported on multiples of
`N · lcm(1, …, n)`, then every root of `P` is supported on multiples of `N`
(`root_support_dvd`). Proof: rotating `T ↦ ζ T` for `ζ` a primitive `N E`-th root of unity
permutes the roots; the orbit of a root `r` has `a ≤ n` elements, so `a ∣ E`, and
`rot (ζ^a) r = r` forces `N E ∣ a k` for every exponent `k` of `r`.
-/

open Polynomial HahnSeries

namespace VerifiedRisch.R2

variable {K' : Type*} [Field K']

section Orbit

variable {ζ : K'} (hζ : ζ ≠ 0)

/-- `T ↦ ζʲ T`. -/
noncomputable def rho (hζ : ζ ≠ 0) (j : ℕ) : LaurentSeries K' →+* LaurentSeries K' :=
  rot (ζ ^ j) (pow_ne_zero j hζ)

lemma rho_add (j i : ℕ) (f : LaurentSeries K') : rho hζ j (rho hζ i f) = rho hζ (j + i) f := by
  simp only [rho, rot_rot]
  exact rot_congr (pow_add ζ j i).symm _ _ f

lemma rho_period (M : ℕ) (hM : ζ ^ M = 1) (f : LaurentSeries K') : rho hζ M f = f := by
  ext k
  simp only [rho, rot_coeff, hM, one_zpow, one_mul]

lemma rho_map (M : ℕ) (hM : ζ ^ M = 1) (P : (LaurentSeries K')[X])
    (hc : ∀ i, ∀ k ∈ (P.coeff i).support, (M : ℤ) ∣ k) (j : ℕ) : P.map (rho hζ j) = P := by
  refine Polynomial.ext fun i ↦ ?_
  rw [Polynomial.coeff_map]
  refine rot_eq_of_dvd M ?_ _ (hc i)
  rw [← pow_mul, mul_comm, pow_mul, hM, one_pow]

end Orbit

theorem root_support_dvd [IsAlgClosed K'] [CharZero K'] (P : (LaurentSeries K')[X])
    (hP : P.Monic) (N : ℕ) (hN : 0 < N)
    (hc : ∀ i, ∀ k ∈ (P.coeff i).support, ((N * lcmUpTo P.natDegree : ℕ) : ℤ) ∣ k)
    (r : LaurentSeries K') (hr : P.eval r = 0) : ∀ k ∈ r.support, (N : ℤ) ∣ k := by
  classical
  set E := lcmUpTo P.natDegree with hE
  have hEpos : 0 < E := lcmUpTo_pos _
  set M := N * E with hMdef
  have hM : 0 < M := Nat.mul_pos hN hEpos
  have : NeZero M := ⟨hM.ne'⟩
  have : NeZero (M : K') := ⟨by exact_mod_cast hM.ne'⟩
  obtain ⟨ζ, hprim⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot K' M
  have hζ : ζ ≠ 0 := hprim.ne_zero hM.ne'
  have hζM : ζ ^ M = 1 := hprim.pow_eq_one
  have hroot : ∀ j, P.eval (rho hζ j r) = 0 := by
    intro j
    have h1 : (P.map (rho hζ j)).eval (rho hζ j r) = rho hζ j (P.eval r) :=
      Polynomial.eval_map_apply (rho hζ j) r
    rwa [rho_map hζ M hζM P hc j, hr, map_zero] at h1
  have hex : ∃ j, 0 < j ∧ rho hζ j r = r := ⟨M, hM, rho_period hζ M hζM r⟩
  set a := Nat.find hex with ha
  have ha0 : 0 < a := (Nat.find_spec hex).1
  have haM : a ≤ M := Nat.find_min' hex ⟨hM, rho_period hζ M hζM r⟩
  have hfix : rho hζ a r = r := (Nat.find_spec hex).2
  -- the orbit has `a` elements
  have hlt_ne : ∀ i j, i < j → j < a → rho hζ i r ≠ rho hζ j r := by
    intro i j hlt hj hij
    have h1 : rho hζ i (rho hζ (j - i) r) = rho hζ i r := by
      rw [rho_add, Nat.add_sub_cancel' hlt.le]; exact hij.symm
    have h2 : rho hζ (j - i) r = r := (rho hζ i).injective h1
    exact Nat.find_min hex (m := j - i) (by omega) ⟨by omega, h2⟩
  have hinj : Set.InjOn (fun j ↦ rho hζ j r) (Finset.range a : Set ℕ) := by
    intro i hi j hj hij
    simp only [Finset.coe_range, Set.mem_Iio] at hi hj
    rcases lt_trichotomy i j with h | h | h
    · exact absurd hij (hlt_ne i j h hj)
    · exact h
    · exact absurd hij.symm (hlt_ne j i h hi)
  have hsub : (Finset.range a).image (fun j ↦ rho hζ j r) ⊆ P.roots.toFinset := by
    intro x hx
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hx
    rw [Multiset.mem_toFinset, mem_roots hP.ne_zero]
    exact hroot j
  have hcard : a ≤ P.natDegree := by
    calc a = ((Finset.range a).image (fun j ↦ rho hζ j r)).card := by
            rw [Finset.card_image_of_injOn hinj, Finset.card_range]
      _ ≤ P.roots.toFinset.card := Finset.card_le_card hsub
      _ ≤ P.roots.card := Multiset.toFinset_card_le _
      _ ≤ P.natDegree := Polynomial.card_roots' P
  obtain ⟨b, hb⟩ := dvd_lcmUpTo ha0 hcard
  have hb' : E = a * b := hb
  intro k hk
  have hk0 : r.coeff k ≠ 0 := (HahnSeries.mem_support _ _).1 hk
  have hco : ζ ^ ((a : ℤ) * k) = 1 := by
    have h := congrArg (fun f : LaurentSeries K' ↦ f.coeff k) hfix
    simp only [rho, rot_coeff] at h
    have h' : (ζ ^ a) ^ k * r.coeff k = 1 * r.coeff k := by rw [one_mul]; exact h
    have := mul_right_cancel₀ hk0 h'
    rwa [← zpow_natCast, ← zpow_mul] at this
  have hd := (hprim.zpow_eq_one_iff_dvd _).1 hco
  have hMab : (M : ℤ) = a * (N * b) := by
    rw [hMdef, hb']; push_cast; ring
  rw [hMab] at hd
  have := (mul_dvd_mul_iff_left (by exact_mod_cast ha0.ne' : (a : ℤ) ≠ 0)).1 hd
  exact (Dvd.intro _ rfl).trans this

/-- A series fixed by `T ↦ ζ T`, `ζ` a primitive `M`-th root of unity, is supported on multiples
of `M`. -/
lemma support_dvd_of_rot_fixed {ζ : K'} (hζ : ζ ≠ 0) {M : ℕ} (hprim : IsPrimitiveRoot ζ M)
    (f : LaurentSeries K') (hf : rot ζ hζ f = f) : ∀ k ∈ f.support, (M : ℤ) ∣ k := by
  intro k hk
  have hk0 : f.coeff k ≠ 0 := (HahnSeries.mem_support _ _).1 hk
  have h := congrArg (fun g : LaurentSeries K' ↦ g.coeff k) hf
  simp only [rot_coeff] at h
  have h' : ζ ^ k * f.coeff k = 1 * f.coeff k := by rw [one_mul]; exact h
  exact (hprim.zpow_eq_one_iff_dvd k).1 (mul_right_cancel₀ hk0 h')

/-- `infSub M p` is supported on multiples of `M`. -/
lemma infSub_support_dvd {C : Type*} [Field C] [Algebra C K'] [IsAlgClosed K'] [CharZero K']
    {M : ℕ} (hM : 0 < M) (p : C[X]) :
    ∀ k ∈ (Differential.infSub (C := C) (K := K') M p).support, (M : ℤ) ∣ k := by
  have : NeZero M := ⟨hM.ne'⟩
  have : NeZero (M : K') := ⟨by exact_mod_cast hM.ne'⟩
  obtain ⟨ζ, hprim⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot K' M
  exact support_dvd_of_rot_fixed (hprim.ne_zero hM.ne') hprim _
    (rot_infSub M hprim.pow_eq_one p)

/-- **Roots of the spread curve.** If `F(T^{-N E}, r) = 0` (`E = lcm(1, …, deg F)`, `F` monic over
`C[x]`, `x ↦ T^{-N E}`), then `r` is supported on multiples of `N`. -/
theorem spread_root_dvd {C : Type*} [Field C] [Algebra C K'] [IsAlgClosed K'] [CharZero K']
    (F : C[X][X]) (hF : F.Monic) (N : ℕ) (hN : 0 < N) (r : LaurentSeries K')
    (hr : (F.map (Differential.infSub (C := C) (K := K') (N * lcmUpTo F.natDegree))).eval r = 0) :
    ∀ k ∈ r.support, (N : ℤ) ∣ k := by
  have hM : 0 < N * lcmUpTo F.natDegree := Nat.mul_pos hN (lcmUpTo_pos _)
  have hP := hF.map (Differential.infSub (C := C) (K := K') (N * lcmUpTo F.natDegree))
  have hdeg := hF.natDegree_map (Differential.infSub (C := C) (K := K') (N * lcmUpTo F.natDegree))
  refine root_support_dvd _ hP N hN ?_ r hr
  intro i
  rw [hdeg, Polynomial.coeff_map]
  exact infSub_support_dvd hM _
