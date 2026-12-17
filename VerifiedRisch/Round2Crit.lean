import Mathlib.RingTheory.Polynomial.Eisenstein.Basic
import Mathlib.RingTheory.Finiteness.Ideal
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic

/-!
# The Round 2 criterion (milestone 2, step 4d)

Let `O` be a Noetherian ring of integral elements of a field `L` over `A`, and `p ∈ A`. Write
`I` for the radical of `p O`. **`round2_crit`**: if every `z ∈ L` with `p z ∈ O` and `z I ⊆ I`
already lies in `O`, then `O` is `p`-maximal: an integral `x` with `p x ∈ O` lies in `O`.

This is the test that ends Trager's integral basis algorithm (Pohst–Zassenhaus, Round 2). The
proof: take `x ∉ O` with `p x ∈ O`. Some power `Iᵏ` lies in `p O`, so `x Iᵏ ⊆ O`; for the least
such `j`, some `z = x i₀` with `i₀ ∈ Iʲ⁻¹` is not in `O` while `z I ⊆ O`. Each `u = z i` with
`i ∈ I` is a root of the monic polynomial of `z` scaled by `i`, whose lower coefficients lie in
`I`, so `uᵈ ∈ I` and `u ∈ I`. Then `z` passes the test but is not in `O`.
-/

open Polynomial

namespace VerifiedRisch.Round2

variable {A L : Type*} [CommRing A] [CommRing L] [Algebra A L]

/-- The radical of `p O` in `O`. -/
def rad (O : Subalgebra A L) (p : A) : Ideal O := (Ideal.span {algebraMap A O p}).radical

/-- An element `u` of `O` of the form `z i`, with `z` integral and `i ∈ I`, lies in the radical
`I` (whatever `I` is, as long as it is a radical ideal). -/
lemma mem_rad_of_mul (O : Subalgebra A L) (p : A) {z : L} (hz : IsIntegral A z) (i u : O)
    (hi : i ∈ rad O p) (hu : (u : L) = z * i) : u ∈ rad O p := by
  obtain ⟨f, hf, hfz⟩ := hz
  set f' := f.map (algebraMap A O)
  have hf' : f'.Monic := hf.map _
  have h1 : aeval z f' = 0 := by
    rw [aeval_map_algebraMap]; exact hfz
  set g := scaleRoots f' i
  have h2 : aeval (algebraMap O L i * z) g = 0 := scaleRoots_aeval_eq_zero h1
  have h3 : IsRoot g u := by
    have hu' : algebraMap O L u = algebraMap O L i * z := by
      change (u : L) = (i : L) * z; rw [hu, mul_comm]
    have : (algebraMap O L) (eval u g) = 0 := by
      rw [← aeval_algebraMap_apply_eq_algebraMap_eval, hu']; exact h2
    exact (FaithfulSMul.algebraMap_injective O L) (by rw [this, map_zero])
  have hg : g.Monic := (monic_scaleRoots_iff i).2 hf'
  have h4 := (scaleRoots.isWeaklyEisensteinAt f' hi).pow_natDegree_le_of_root_of_monic_mem h3 hg
    g.natDegree le_rfl
  rw [rad, ← Ideal.radical_idem]
  exact ⟨_, h4⟩

/-- **The Round 2 criterion.** -/
theorem round2_crit (O : Subalgebra A L) [IsNoetherianRing O] (hO : ∀ x ∈ O, IsIntegral A x)
    (p : A)
    (H : ∀ z : L, algebraMap A L p * z ∈ O →
      (∀ i ∈ rad O p, ∃ u ∈ rad O p, (u : L) = z * i) → z ∈ O)
    (x : L) (hx : IsIntegral A x) (hpx : algebraMap A L p * x ∈ O) : x ∈ O := by
  classical
  by_contra hxO
  set I := rad O p
  set p' := algebraMap A O p
  obtain ⟨k, hk⟩ := Ideal.exists_radical_pow_le_of_fg (Ideal.span {p'})
    (IsNoetherian.noetherian _)
  have hPk : ∃ j, ∀ i ∈ I ^ j, x * (i : L) ∈ O := by
    refine ⟨k, fun i hi ↦ ?_⟩
    obtain ⟨o, ho⟩ := Ideal.mem_span_singleton'.1 (hk hi)
    rw [← ho, Subalgebra.coe_mul, show ((p' : O) : L) = algebraMap A L p from rfl,
      show x * ((o : L) * algebraMap A L p) = algebraMap A L p * x * o by ring]
    exact O.mul_mem hpx o.2
  set j := Nat.find hPk
  have hj : ∀ i ∈ I ^ j, x * (i : L) ∈ O := Nat.find_spec hPk
  have hj0 : j ≠ 0 := by
    intro h0
    apply hxO
    have := hj 1 (by rw [h0, pow_zero, Ideal.one_eq_top]; trivial)
    simpa using this
  obtain ⟨j', hj'⟩ := Nat.exists_eq_succ_of_ne_zero hj0
  have hmin : ¬ ∀ i ∈ I ^ j', x * (i : L) ∈ O := Nat.find_min hPk (by omega)
  push Not at hmin
  obtain ⟨i₀, hi₀, hzO⟩ := hmin
  set z := x * (i₀ : L)
  apply hzO
  apply H z
  · rw [show algebraMap A L p * z = algebraMap A L p * x * i₀ by ring]
    exact O.mul_mem hpx i₀.2
  · intro i hi
    have hzi : z * i ∈ O := by
      rw [show z * i = x * ((i₀ * i : O) : L) by simp [z, mul_assoc]]
      apply hj
      rw [hj', pow_succ]
      exact Ideal.mul_mem_mul hi₀ hi
    refine ⟨⟨z * i, hzi⟩, ?_, rfl⟩
    exact mem_rad_of_mul O p (hx.mul (hO _ i₀.2)) i ⟨z * i, hzi⟩ hi rfl

end VerifiedRisch.Round2
