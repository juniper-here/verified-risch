import VerifiedRisch.R2SLv

/-!
# The derivative of the levels (milestone S5)

`lvl_deriv`: for a derivation `D` of `B` preserving `O_∞`, with `D ε = −w ε + ε^(E+1) a`
(`ε = 1/s`, `w ∈ K`), the levels of `x′` are the level derivation `lev` of those of `x`.
-/

open Polynomial Differential

set_option linter.unusedSectionVars false

namespace VerifiedRisch.R2

variable {K : Type*} [Field K] [Differential K] {n : ℕ}
  {B : Type*} [CommRing B] [Algebra K[X] B] [FaithfulSMul K[X] B] [NzUnit K B]
  [Algebra (RatFunc K) B] [IsScalarTower K[X] (RatFunc K) B] [Algebra K B]
  [IsScalarTower K K[X] B] [Differential B] (Ns : ND K (RatFunc K) B n)

/-- `u ∈ εᴱ O_∞`. -/
def Tl (E : ℕ) (u : B) : Prop := ∃ z ∈ oInf K B, u = zMap K B (X ^ E) * z

variable {Ns} {E : ℕ}

lemma Tl.zero : Tl (K := K) E (0 : B) := ⟨0, zero_mem _, by simp⟩

lemma Tl.add {u v : B} (hu : Tl (K := K) E u) (hv : Tl (K := K) E v) : Tl (K := K) E (u + v) := by
  obtain ⟨a, ha, rfl⟩ := hu
  obtain ⟨b, hb, rfl⟩ := hv
  exact ⟨a + b, add_mem ha hb, by ring⟩

lemma Tl.neg {u : B} (hu : Tl (K := K) E u) : Tl (K := K) E (-u) := by
  obtain ⟨a, ha, rfl⟩ := hu
  exact ⟨-a, neg_mem ha, by ring⟩

lemma Tl.sub {u v : B} (hu : Tl (K := K) E u) (hv : Tl (K := K) E v) : Tl (K := K) E (u - v) := by
  rw [sub_eq_add_neg]; exact hu.add hv.neg

lemma Tl.sum {ι : Type*} (s : Finset ι) {f : ι → B} (h : ∀ i ∈ s, Tl (K := K) E (f i)) :
    Tl (K := K) E (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Tl.zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).add (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

lemma Tl.mul {u v : B} (hu : Tl (K := K) E u) (hv : v ∈ oInf K B) : Tl (K := K) E (u * v) := by
  obtain ⟨a, ha, rfl⟩ := hu
  exact ⟨a * v, mul_mem ha hv, by ring⟩

lemma tl_pow_mul {j : ℕ} (hj : E ≤ j) {v : B} (hv : v ∈ oInf K B) :
    Tl (K := K) E (zMap K B (X ^ j) * v) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hj
  refine ⟨zMap K B (X ^ d) * v, mul_mem ?_ hv, by rw [pow_add, map_mul]; ring⟩
  rw [map_pow]
  exact pow_mem (intInf_of_mem_infRing (zMap_mem_infRing X)) _

variable (B E) in
/-- The hypotheses on the derivation `D` of the `s`-curve, `ε = 1/s`, `w = s′/s` up to `εᴱ`. -/
structure DerivData (w : K) : Prop where
  hK : ∀ y : K, (algebraMap K[X] B (C y))′ = algebraMap K[X] B (C y′)
  hε : ∃ a ∈ oInf K B, (zMap K B X)′ =
    -(algebraMap K[X] B (C w) * zMap K B X) + zMap K B (X ^ (E + 1)) * a
  hD : ∀ x ∈ oInf K B, x′ ∈ oInf K B

lemma zMap_pow_B (m : ℕ) : zMap K B (X ^ m) = (zMap K B X) ^ m := map_pow _ _ _

lemma eps_mem : zMap K B X ∈ oInf K B := intInf_of_mem_infRing (zMap_mem_infRing X)

lemma const_mem (y : K) : algebraMap K[X] B (C y) ∈ oInf K B := by
  have : algebraMap K[X] B (C y) = algebraMap K B y := by
    rw [IsScalarTower.algebraMap_apply K K[X] B y]; rfl
  rw [this]; exact Subalgebra.algebraMap_mem _ _

lemma deriv_eps_pow {w : K} (h : DerivData (B := B) E w) :
    ∃ a ∈ oInf K B, ∀ k : ℕ, ((zMap K B X) ^ k)′ =
      -((k : B) * algebraMap K[X] B (C w) * (zMap K B X) ^ k) +
        (zMap K B X) ^ k * (zMap K B X) ^ E * ((k : B) * a) := by
  obtain ⟨a, ha, hε⟩ := h.hε
  refine ⟨a, ha, fun k ↦ ?_⟩
  rcases k with _ | j
  · simp
  · rw [Derivation.leibniz_pow, hε, zMap_pow_B]
    simp only [nsmul_eq_mul, smul_eq_mul, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
    ring

lemma deriv_tail {w : K} (h : DerivData (B := B) E w) {z : B} (hz : z ∈ oInf K B) :
    Tl (K := K) E ((zMap K B (X ^ E) * z)′) := by
  obtain ⟨a, ha, hpow⟩ := deriv_eps_pow h
  have hz' := h.hD z hz
  refine ⟨-((E : B) * algebraMap K[X] B (C w) * z) +
    zMap K B (X ^ E) * ((E : B) * a * z) + z′, ?_, ?_⟩
  · refine add_mem (add_mem (neg_mem (mul_mem (mul_mem (natCast_mem (oInf K B) E)
      (const_mem w)) hz)) (mul_mem ?_ (mul_mem (mul_mem (natCast_mem (oInf K B) E) ha) hz)))
      hz'
    rw [zMap_pow_B]; exact pow_mem eps_mem _
  · rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, zMap_pow_B, hpow]
    ring

lemma deriv_atom {w : K} (h : DerivData (B := B) E w) (y : K) (k : ℕ) (j : Fin n) :
    ∃ u, Tl (K := K) E u ∧
      (algebraMap K[X] B (C y) * zMap K B (X ^ k) * Ns.wt j)′ =
        algebraMap K[X] B (C (y′ - k * w * y)) * zMap K B (X ^ k) * Ns.wt j +
          algebraMap K[X] B (C y) * zMap K B (X ^ k) * (Ns.wt j)′ + u := by
  obtain ⟨a, ha, hpow⟩ := deriv_eps_pow h
  set ε := zMap K B X with hεdef
  refine ⟨zMap K B (X ^ E) * (algebraMap K[X] B (C y) * ε ^ k * ((k : B) * a) * Ns.wt j),
    ⟨_, mul_mem (mul_mem (mul_mem (const_mem y) (pow_mem eps_mem _))
      (mul_mem (natCast_mem (oInf K B) k) ha)) (Ns.wt_mem j), rfl⟩, ?_⟩
  rw [zMap_pow_B, Derivation.leibniz, Derivation.leibniz, hpow k, h.hK]
  simp only [smul_eq_mul, map_sub, map_mul, map_natCast]
  rw [zMap_pow_B]
  ring

/-- Truncated Cauchy product modulo `εᴱ`. -/
lemma conv_tl (P : ℕ → ℕ → B) (hP : ∀ a b, P a b ∈ oInf K B) :
    ∃ u, Tl (K := K) E u ∧ ∑ a ∈ Finset.range E, ∑ b ∈ Finset.range E,
        P a b * zMap K B (X ^ (a + b)) =
      ∑ k ∈ Finset.range E, (∑ a ∈ Finset.range (k + 1), P a (k - a)) * zMap K B (X ^ k) + u := by
  refine ⟨∑ a ∈ Finset.range E, ∑ b ∈ Finset.Ico (E - a) E, P a b * zMap K B (X ^ (a + b)),
    Tl.sum _ fun a ha ↦ Tl.sum _ fun b hb ↦ ?_, ?_⟩
  · rw [mul_comm]
    exact tl_pow_mul (by have := Finset.mem_Ico.1 hb; have := Finset.mem_range.1 ha; omega) (hP a b)
  · have h1 : ∀ a ∈ Finset.range E, ∑ b ∈ Finset.range E, P a b * zMap K B (X ^ (a + b)) =
        ∑ b ∈ Finset.range (E - a), P a b * zMap K B (X ^ (a + b)) +
          ∑ b ∈ Finset.Ico (E - a) E, P a b * zMap K B (X ^ (a + b)) := fun a ha ↦ by
      rw [Finset.sum_range_add_sum_Ico _ (Nat.sub_le E a)]
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib,
      ← Finset.sum_range_diag_flip E (fun a b ↦ P a b * zMap K B (X ^ (a + b)))]
    congr 1
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    rw [Nat.add_sub_cancel' (by have := Finset.mem_range.1 ha; omega)]

/-- The cross term of the Leibniz rule, modulo `εᴱ`. -/
lemma cross_deriv {w : K} (h : DerivData (B := B) E w) (Xc : ℕ → Fin n → K) :
    ∃ t, Tl (K := K) E t ∧ ∑ l, ∑ k ∈ Finset.range E,
        algebraMap K[X] B (C (Xc k l)) * zMap K B (X ^ k) * (Ns.wt l)′ =
      ∑ j, ∑ k ∈ Finset.range E, algebraMap K[X] B (C (∑ a ∈ Finset.range (k + 1),
        ∑ l, Xc a l * lvl Ns (Ns.wt l)′ (k - a) j)) * zMap K B (X ^ k) * Ns.wt j + t := by
  choose zl hzl hwl using fun l : Fin n ↦ lvl_decomp Ns (h.hD _ (Ns.wt_mem l)) E
  set cc : Fin n → ℕ → Fin n → K := fun l m j ↦ lvl Ns (Ns.wt l)′ m j with hcc
  set P : Fin n → ℕ → ℕ → B := fun j a b ↦
    ∑ l, algebraMap K[X] B (C (Xc a l * cc l b j)) * Ns.wt j with hP
  have hPm : ∀ j a b, P j a b ∈ oInf K B := fun j a b ↦
    sum_mem fun l _ ↦ mul_mem (const_mem _) (Ns.wt_mem j)
  choose uj huj hconv using fun j ↦ conv_tl (K := K) (E := E) (P j) (hPm j)
  have h2 : ∀ l, ∀ k, algebraMap K[X] B (C (Xc k l)) * zMap K B (X ^ k) * (Ns.wt l)′ =
      ∑ j, ∑ m ∈ Finset.range E, algebraMap K[X] B (C (Xc k l * cc l m j)) * Ns.wt j *
        zMap K B (X ^ (k + m)) +
        zMap K B (X ^ E) * (algebraMap K[X] B (C (Xc k l)) * zMap K B (X ^ k) * zl l) := by
    intro l k
    rw [hwl l, mul_add, Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      simp only [hcc, zMap_pow_B, pow_add, map_mul]
      ring
    · ring
  have hQ : ∑ l, ∑ k ∈ Finset.range E, ∑ j, ∑ m ∈ Finset.range E,
      algebraMap K[X] B (C (Xc k l * cc l m j)) * Ns.wt j * zMap K B (X ^ (k + m)) =
      ∑ j, ∑ a ∈ Finset.range E, ∑ b ∈ Finset.range E, P j a b * zMap K B (X ^ (a + b)) := by
    simp only [hP, Finset.sum_mul]
    calc _ = ∑ l, ∑ j, ∑ k ∈ Finset.range E, ∑ m ∈ Finset.range E, _ :=
          Finset.sum_congr rfl fun l _ ↦ Finset.sum_comm
      _ = ∑ j, ∑ l, ∑ k ∈ Finset.range E, ∑ m ∈ Finset.range E, _ := Finset.sum_comm
      _ = ∑ j, ∑ k ∈ Finset.range E, ∑ l, ∑ m ∈ Finset.range E, _ :=
          Finset.sum_congr rfl fun j _ ↦ Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦
          Finset.sum_comm
  refine ⟨∑ j, uj j + ∑ l, ∑ k ∈ Finset.range E, zMap K B (X ^ E) *
      (algebraMap K[X] B (C (Xc k l)) * zMap K B (X ^ k) * zl l),
    (Tl.sum _ fun j _ ↦ huj j).add (Tl.sum _ fun l _ ↦ Tl.sum _ fun k _ ↦
      ⟨_, mul_mem (mul_mem (const_mem _) (by rw [zMap_pow_B]; exact pow_mem eps_mem _))
        (hzl l), rfl⟩), ?_⟩
  simp only [h2, Finset.sum_add_distrib]
  rw [hQ]
  have h3 : ∀ j, ∑ a ∈ Finset.range E, ∑ b ∈ Finset.range E, P j a b * zMap K B (X ^ (a + b)) =
      ∑ k ∈ Finset.range E, algebraMap K[X] B (C (∑ a ∈ Finset.range (k + 1),
        ∑ l, Xc a l * cc l (k - a) j)) * zMap K B (X ^ k) * Ns.wt j + uj j := fun j ↦ by
    rw [hconv j]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [hP, map_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
  simp only [h3, Finset.sum_add_distrib]
  ring

/-- **The levels of `x′`**: the level derivation of the levels of `x`. -/
theorem lvl_deriv {w : K} (h : DerivData (B := B) E w) {x : B} (hx : x ∈ oInf K B) :
    ∃ t, Tl (K := K) E t ∧ x′ = ∑ j, ∑ k ∈ Finset.range E,
      algebraMap K[X] B (C ((lvl Ns x k j)′ - k * w * lvl Ns x k j +
        ∑ a ∈ Finset.range (k + 1), ∑ l, lvl Ns x a l * lvl Ns (Ns.wt l)′ (k - a) j)) *
        zMap K B (X ^ k) * Ns.wt j + t := by
  obtain ⟨z, hz, hxd⟩ := lvl_decomp Ns hx E
  choose u hu hat using fun (l : Fin n) (k : ℕ) ↦ deriv_atom (Ns := Ns) h (lvl Ns x k l) k l
  obtain ⟨t2, ht2, hcr⟩ := cross_deriv (Ns := Ns) h (fun k l ↦ lvl Ns x k l)
  have hx' : x′ = ∑ l, ∑ k ∈ Finset.range E,
      (algebraMap K[X] B (C (lvl Ns x k l)) * zMap K B (X ^ k) * Ns.wt l)′ +
        (zMap K B (X ^ E) * z)′ := by
    conv_lhs => rw [hxd]
    rw [map_add, map_sum]
    simp only [map_sum]
  refine ⟨∑ l, ∑ k ∈ Finset.range E, u l k + (zMap K B (X ^ E) * z)′ + t2,
    ((Tl.sum _ fun l _ ↦ Tl.sum _ fun k _ ↦ hu l k).add (deriv_tail h hz)).add ht2, ?_⟩
  rw [hx']
  simp only [hat, Finset.sum_add_distrib]
  rw [hcr]
  simp only [map_add, add_mul, Finset.sum_add_distrib]
  ring

/-- **`lvl_deriv`** in coordinates. -/
theorem lvl_deriv_spec {w : K} (h : DerivData (B := B) E w) {x : B} (hx : x ∈ oInf K B)
    (k : ℕ) (hk : k < E) (l : Fin n) :
    lvl Ns x′ k l = (lvl Ns x k l)′ - k * w * lvl Ns x k l +
      ∑ a ∈ Finset.range (k + 1), ∑ j, lvl Ns x a j * lvl Ns (Ns.wt j)′ (k - a) l := by
  obtain ⟨t, ⟨z, hz, rfl⟩, ht⟩ := lvl_deriv (Ns := Ns) h hx
  exact lvl_of_decomp Ns hz E (fun k j ↦ (lvl Ns x k j)′ - k * w * lvl Ns x k j +
    ∑ a ∈ Finset.range (k + 1), ∑ l, lvl Ns x a l * lvl Ns (Ns.wt l)′ (k - a) j) ht k hk l

end VerifiedRisch.R2
