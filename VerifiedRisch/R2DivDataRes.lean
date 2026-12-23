import VerifiedRisch.R2TorsOrd

/-!
# The divisor data of a product of residue ideals (N7b, part 2b)

`logPart`'s tested ideal is a product `Z = Πᵢ J_{rᵢ}^{mᵢ}` (`idProdZ`) of residue ideals and their
inverses. If each `Jᵢ` has orders `cᵢ` and `(Ō : Jᵢ)` has orders `−cᵢ` (`ordIs_resIdeal`,
`ordIs_idInv_resIdeal`), then `Z` has orders `Σᵢ mᵢ cᵢ` (`ordIs_idProdZ`), and
**`divDataOfProd`** packages `Z` with a divisor `Γ − c ∞ₓ` along branch systems, given that
`Σᵢ mᵢ cᵢ = div₀(q) − Γ` on the system branches and `0` away from them: the `DivData` that
`torsOrd_spec_divGE` takes.
-/

open Polynomial HahnSeries Curves Differential IntermediateField

namespace VerifiedRisch.R2

set_option linter.unusedSectionVars false

open GPoly Ech Round2

variable {α K : Type*} [Field K] [CharZero K] [Differential K] {O : COps α} {M : CField α K O}
variable {L : Type*} [Field L] [CharZero L] [Algebra K[X] L] [FaithfulSMul K[X] L]
  [NoZeroSMulDivisors K[X] L] [Algebra K L] [IsScalarTower K K[X] L] {θ : L} {k : ℕ}
  {fs : Row α}

local notation "QK" => AlgebraicClosure K

variable (S : Setup M θ k fs) {oW : Ord α} (G : Good M k oW) (Ob : Subalgebra K[X] L)
  (hO : ∀ x, x ∈ Ob ↔ x ∈ ordOf M θ k oW)

/-- The orders of `Πᵢ Iᵢ^{mᵢ}` from the orders `cI I` of the `Iᵢ`. -/
noncomputable def prodOrd (Is : List (Idl α)) (ms : List ℤ) (cI : Idl α → Br (S.curve fs) QK → ℤ)
    (β : Br (S.curve fs) QK) : ℤ :=
  ((Is.zip ms).map fun p ↦ p.2 * cI p.1 β).sum

include hO in
/-- **`DivData` for a product of ideals with known orders.** -/
noncomputable def divDataOfProd
    (hreg : ∀ v : K⟮(S.curve fs).x⟯⟮(S.curve fs).y⟯, (v : L) ∈ Ob ↔ RegAll QK v)
    (Is : List (Idl α)) (ms : List ℤ) (cI : Idl α → Br (S.curve fs) QK → ℤ)
    (hI : ∀ I ∈ Is, ∀ β, OrdIs S β (fracI M S G Ob hO I) (cI I β))
    (hI' : ∀ I ∈ Is, ∀ β, OrdIs S β (fracI M S G Ob hO
      (idInv O (k + 1) (table O (k + 1) fs oW) I)) (-cI I β))
    {J : Type} [Fintype J] (a : J → K) (ha : Function.Injective a) (N : J → ℕ)
    (hN : ∀ j, 0 < N j) (lf : J → List (LaurentSeries QK))
    (hlf : ∀ j, (S.curve fs).F.map (branchSub (N j) (algebraMap K QK (a j))) =
      ((lf j).map fun r ↦ X - Polynomial.C r).prod)
    (Γ : J → LaurentSeries QK → ℕ) (dΓ : J → ℕ) (hdΓ : ∀ j, ((lf j).map (Γ j)).sum = N j * dΓ j)
    (q : K[X]) (hq0 : q ≠ 0) (hsumΓ : ∑ j, dΓ j = q.natDegree * (S.curve fs).F.natDegree)
    (hqr : ∀ z : QK, (q.map (algebraMap K QK)).IsRoot z →
      z ∈ Set.range fun j ↦ algebraMap K QK (a j))
    (hsys : ∀ j r (hr : r ∈ lf j),
      prodOrd S Is ms cI (Br.ofSystem (S.curve fs) (a j) (N j) (hN j) (lf j) (hlf j) r hr) =
        N j * (q.map (algebraMap K QK)).rootMultiplicity (algebraMap K QK (a j)) - (Γ j r : ℤ))
    (hoff : ∀ β : Br (S.curve fs) QK, β.a ∉ Set.range (fun j ↦ algebraMap K QK (a j)) →
      prodOrd S Is ms cI β = 0) :
    DivData S G Ob hO (idProdZ O (k + 1) (table O (k + 1) fs oW) Is ms) where
  J := J
  a := a
  ha := ha
  N := N
  hN := hN
  lf := lf
  hlf := hlf
  Γ := Γ
  dΓ := dΓ
  hdΓ := hdΓ
  q := q
  hq0 := hq0
  hsumΓ := hsumΓ
  hqr := hqr
  f := prodOrd S Is ms cI
  hZ := fun β ↦ ordIs_idProdZ S G Ob hO hreg Is ms β (fun I ↦ cI I β) (fun I hIm m ↦
    ordIs_idZPow S G Ob hO hreg I (cI I) (hI I hIm) (hI' I hIm) m β)
  hsys := hsys
  hoff := hoff

/-- `prodOrd` of the ideals of a list of residues, with exponents given residue by residue. -/
lemma prodOrd_map {β' : Type*} (rs : List β') (Jf : β' → Idl α) (m : β' → ℤ)
    (cI : Idl α → Br (S.curve fs) QK → ℤ) (β : Br (S.curve fs) QK) :
    prodOrd S (rs.map Jf) (rs.map m) cI β = (rs.map fun r ↦ m r * cI (Jf r) β).sum := by
  unfold prodOrd
  induction rs with
  | nil => simp
  | cons r rs ih => simp [ih]

/-- **The orders of `Πᵢ J_{rᵢ}^{mᵢ}` at a branch where one residue `g` is met** (the order `N` of
`J_g` there, `0` for the others, `ord_resIdeal_val`): `m_g N` if `g` is among the distinct
residues, `0` otherwise. -/
theorem prodOrd_single {β' : Type*} [DecidableEq β'] (rs : List β') (hnd : rs.Nodup)
    (Jf : β' → Idl α) (m : β' → ℤ) (cI : Idl α → Br (S.curve fs) QK → ℤ)
    (β : Br (S.curve fs) QK) (g : β') (N : ℤ)
    (hc : ∀ r ∈ rs, cI (Jf r) β = if r = g then N else 0) :
    prodOrd S (rs.map Jf) (rs.map m) cI β = if g ∈ rs then m g * N else 0 := by
  rw [prodOrd_map]
  induction rs with
  | nil => simp
  | cons r rs ih =>
    rw [List.nodup_cons] at hnd
    rw [List.map_cons, List.sum_cons, ih hnd.2 fun r' hr' ↦ hc r' (List.mem_cons_of_mem _ hr'),
      hc r List.mem_cons_self]
    by_cases hrg : r = g
    · subst hrg; simp [hnd.1]
    · simp only [hrg, if_false, mul_zero, zero_add, List.mem_cons]
      by_cases hg : g ∈ rs <;> simp [hg, Ne.symm hrg]

end VerifiedRisch.R2
