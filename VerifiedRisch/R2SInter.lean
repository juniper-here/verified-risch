import VerifiedRisch.R2SLevD
import VerifiedRisch.R2SInfMap
import VerifiedRisch.R2SIota

/-!
# The intertwining of the derivations on levels (milestone S5)

`inter_core`: if `ι : L → B` is differential, `(wⱼ)′ ≡ Σ dᵢⱼ wᵢ` modulo `ε O_∞`, then the levels of
`ι wₘ` satisfy the level derivation `lev` with the combination `Σ dₘᵢ ι wᵢ`.
-/

open Polynomial Differential

set_option linter.unusedSectionVars false

namespace VerifiedRisch.R2

variable {K : Type*} [Field K] [Differential K] {n : ℕ} {F : Type*} [Field F] [Algebra K[X] F]
  [FaithfulSMul K[X] F] {L : Type*} [CommRing L] [Algebra K[X] L] [FaithfulSMul K[X] L]
  [NzUnit K L] [Algebra F L] [IsScalarTower K[X] F L] [Algebra K L] [IsScalarTower K K[X] L]
  [Differential L]
  {B : Type*} [CommRing B] [Algebra K[X] B] [FaithfulSMul K[X] B] [NzUnit K B]
  [Algebra (RatFunc K) B] [IsScalarTower K[X] (RatFunc K) B] [Algebra K B]
  [IsScalarTower K K[X] B] [Differential B] (Ns : ND K (RatFunc K) B n)

/-- The levels are `K`-linear, and kill `εᴱ O_∞`. -/
lemma lvl_lin (E : ℕ) (V : Fin n → K) (z : Fin n → B) {z' : B} (hz' : z' ∈ oInf K B) (k : ℕ)
    (hk : k < E) (l : Fin n) :
    lvl Ns (∑ i, algebraMap K[X] B (C (V i)) * z i + zMap K B (X ^ E) * z') k l =
      ∑ i, V i * lvl Ns (z i) k l := by
  rw [lvl, ND.crd_add, crd_sum Ns, zMap_B_eq, ND.crd_mul, map_add, HahnSeries.coeff_add,
    map_sum, HahnSeries.coeff_sum]
  simp only [expF_const_mul]
  rw [coeff_zMap_pow_mul (crd_mem_infRing Ns hz' l) E k hk, add_zero]
  rfl

variable {Ns} {E : ℕ} (N : ND K F L n)

/-- **The core of `RamFacts.inter`**, in levels. -/
theorem inter_core {w : K} (h : DerivData (B := B) E w) (hE : 0 < E) {ι : L →+* B}
    (hι : ∀ p : K[X], ι (algebraMap K[X] L p) = algebraMap K[X] B (p.comp (X ^ E)))
    (hu : IsUnit (tE K L)) (hιD : ∀ x : L, (ι x)′ = ι x′) (m : Fin n) (d : Fin n → K)
    (hy : ∃ y ∈ oInf K L, (N.wt m)′ = ∑ i, algebraMap K[X] L (C (d i)) * N.wt i +
      zMap K L X * y) (l : Fin n) (k₀ : ℕ) (hk : k₀ < E) :
    ∑ i, d i * lvl Ns (ι (N.wt i)) k₀ l = (lvl Ns (ι (N.wt m)) k₀ l)′ -
      k₀ * w * lvl Ns (ι (N.wt m)) k₀ l + ∑ a ∈ Finset.range (k₀ + 1), ∑ j,
        lvl Ns (ι (N.wt m)) a j * lvl Ns (Ns.wt j)′ (k₀ - a) l := by
  have hxo : ι (N.wt m) ∈ oInf K B := intInf_ram hE hι hu (N.wt_mem m)
  rw [← lvl_deriv_spec (Ns := Ns) h hxo k₀ hk l, hιD]
  obtain ⟨y, hyo, hy⟩ := hy
  have hιy : ι y ∈ oInf K B := intInf_ram hE hι hu hyo
  rw [hy, map_add, map_sum, map_mul, zMap_ram E ι hι hu, X_comp]
  have : ∀ i, ι (algebraMap K[X] L (C (d i)) * N.wt i) =
      algebraMap K[X] B (C (d i)) * ι (N.wt i) := fun i ↦ by
    rw [map_mul, hι, C_comp]
  simp only [this]
  exact (lvl_lin Ns E d (fun i ↦ ι (N.wt i)) hιy k₀ hk l).symm

end VerifiedRisch.R2
