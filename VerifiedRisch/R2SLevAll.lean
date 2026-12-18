import VerifiedRisch.R2SLevS

/-!
# All levels of `derivLevels` (milestone S4b)

`derivLevelsK_spec`: the entry `(j, l, m)` of `derivLevels` is the coefficient of `Tᵐ` in the
expansion at infinity of the `l`-th coordinate of `(w̃ⱼ)′`.
-/

open Polynomial Differential

set_option linter.unusedSectionVars false

namespace VerifiedRisch.R2

open GPoly Ech

variable {α K : Type*} [Field K] [Differential K] {O : COps α} {M : CField α K O}
variable {F : Type*} [Field F] [Algebra K[X] F] [FaithfulSMul K[X] F]
  {L : Type*} [CommRing L] [Algebra K[X] L] [FaithfulSMul K[X] L] [NzUnit K L]
  [Algebra F L] [IsScalarTower K[X] F L] [Algebra K L] [IsScalarTower K K[X] L]
  {θ : L} {k : ℕ} [Differential L]

local notation "tp" => GPoly.toPoly M

/-- **The entries of `derivLevels`**. -/
theorem derivLevelsK_spec {o : Ord α} (es : List ℤ) (E : ℕ)
    (hl : o.2.length = k + 1) (hs : ∀ r ∈ o.2, rsem M r ∈ supp (k + 1)) (hd : tp o.1 ≠ 0)
    (hdet : (matOf M (k + 1) o.2).det ≠ 0)
    (N : ND K F L (k + 1)) (hb : ∀ i : Fin (k + 1), N.b i = wv M θ k o i)
    (he : ∀ i : Fin (k + 1), N.e i = es.getD i 0)
    (expF' : F →+* LaurentSeries K) (hexp : ∀ p : K[X], expF' (algebraMap K[X] F p) = polyInf p)
    (fs : Row α) (hfs : rsem M fs ∈ supp (k + 1))
    (hθ : θ ^ (k + 1) = -∑ j ∈ Finset.range (k + 1), algebraMap K[X] L (rsem M fs j) * θ ^ j)
    (m : GPoly α) (hm : tp m ≠ 0) (dP : GPoly α → GPoly α)
    (hdP : ∀ c : GPoly α, algebraMap K[X] L (tp (dP c)) = algebraMap K[X] L (tp m) *
      (algebraMap K[X] L (tp c))′)
    (thp : El α) (ht : ElOk M k thp) (hθ' : esem M θ k thp = algebraMap K[X] L (tp m) * θ′)
    (j l : Fin (k + 1)) (m₀ : ℕ) (hm₀ : m₀ < E) :
    M.sem ((((derivLevels O (k + 1) fs o es E m dP thp).getD j []).getD l []).getD m₀ O.zero) =
      (expF' (N.crd (N.wt j)′ l)).coeff (m₀ : ℤ) := by
  obtain ⟨hw1, hw2⟩ := esem_wTilde (M := M) (O := O) (θ := θ) es hs hd N hb he hl j
  obtain ⟨d1, d2⟩ := elDerivM_spec M θ k (algebraMap K[X] L (tp m)) dP hdP fs hfs hθ thp _ ht
    hθ' hw1
  rw [hw2] at d2
  set d := elDerivM O (k + 1) fs dP thp (wTilde O o es j) with hd'
  have hmU : IsUnit (algebraMap K[X] L (tp m)) := NzUnit.isUnit_algebraMap hm
  have hok : ElOk M k (GPoly.mul O d.1 m, d.2) :=
    ⟨by rw [toPoly_mul]; exact mul_ne_zero d1.1 hm, d1.2⟩
  have hes : esem M θ k (GPoly.mul O d.1 m, d.2) = (N.wt j)′ := by
    rw [esem_mul_den, d2, mul_comm, ← mul_assoc, Ring.inverse_mul_cancel _ hmU, one_mul]
  have hlev := levelsK_spec (M := M) (O := O) (θ := θ) es E hl hs hd hdet N hb he expF' hexp _ hok
    l m₀ hm₀
  have hent : ((((derivLevels O (k + 1) fs o es E m dP thp).getD j []).getD l []).getD m₀
      O.zero) = (levels O (k + 1) o es E (GPoly.mul O d.1 m, d.2)).getD (m₀ * (k + 1) + l)
        O.zero := by
    simp only [derivLevels]
    rw [getD_map_range _ _ _ j.2, getD_map_range _ _ _ l.2, getD_map_range _ _ _ hm₀]
  rw [hent, hlev, hes]

end VerifiedRisch.R2
