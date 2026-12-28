import Mathlib.FieldTheory.Minpoly.IsConjRoot
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.Normal.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.Separable
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.FieldTheory.Perfect
import Mathlib.FieldTheory.IntermediateField.Algebraic
import Mathlib.Algebra.CharP.Algebra

/-!
# Trager's lemmas over a general characteristic-zero field

Let `L / K` be a finite extension of a field of characteristic zero and `E` an algebraically
closed `K`-algebra. For a squarefree `Q` over `L` and an element `y` separating the embeddings,
some shift `s ≤ (d n)²` makes the conjugates of `Q(z − s y)` pairwise coprime and separable
(`exists_good_shift`). When the conjugates of `Qs` are pairwise coprime and separable, two coprime
nonconstant factors of `Qs` cannot both divide an irreducible polynomial over `K`
(`not_coprime_pair`).
-/

open Polynomial

namespace VerifiedRisch

variable {K L E : Type*} [Field K] [CharZero K] [Field L] [Algebra K L] [FiniteDimensional K L]
  [Field E] [IsAlgClosed E] [Algebra K E] [Fintype (L →ₐ[K] E)]

/-- The product of the conjugates of `P` over all `K`-embeddings of `L` into `E`. -/
noncomputable def conjProd (K E : Type*) [Field K] [Field L] [Algebra K L] [Field E] [Algebra K E]
    [Fintype (L →ₐ[K] E)] (P : L[X]) : E[X] :=
  ∏ φ : L →ₐ[K] E, P.map (φ : L →+* E)

omit [IsAlgClosed E] in
lemma separable_comp_sub' {F : Type*} [Field F] {p : F[X]} (hp : p.Separable) (a : F) :
    (p.comp (X - C a)).Separable := by
  have h := IsCoprime.map hp (compRingHom (X - C a))
  rw [Separable, derivative_comp, derivative_sub, derivative_X, derivative_C, sub_zero, one_mul]
  exact h

/-- Some shift `s ≤ (d n)²` makes the conjugates of `Q(z − s y)` pairwise coprime and separable.
`y` separates the embeddings. -/
theorem exists_good_shift (y : L) (hy : ∀ φ ψ : L →ₐ[K] E, φ y = ψ y → φ = ψ) (Q : L[X])
    (hQ : Squarefree Q) :
    ∃ s < (Module.finrank K L * Q.natDegree) ^ 2 + 1,
      (conjProd K E (Q.comp (X - C ((s : L) * y)))).Separable := by
  classical
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap K L).injective
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap K E).injective
  set r : (L →ₐ[K] E) → E := fun φ ↦ φ y with hr
  set Qφ : (L →ₐ[K] E) → E[X] := fun φ ↦ Q.map (φ : L →+* E) with hQφ
  have hsep : ∀ φ, (Qφ φ).Separable := fun φ ↦
    ((PerfectField.separable_iff_squarefree).2 hQ).map
  let pairs : Finset (E × E) :=
    Finset.univ.biUnion fun φ ↦ ((Qφ φ).roots.toFinset).image fun ρ ↦ (r φ, ρ)
  let bad : Finset E := (pairs ×ˢ pairs).image fun x ↦ (x.2.2 - x.1.2) / (x.1.1 - x.2.1)
  have hcard : Fintype.card (L →ₐ[K] E) ≤ Module.finrank K L := by
    rw [← Nat.card_eq_fintype_card]; exact card_algHom_le_finrank K L E
  have hpairs : pairs.card ≤ Module.finrank K L * Q.natDegree := by
    refine Finset.card_biUnion_le.trans ?_
    refine (Finset.sum_le_sum fun φ _ ↦ Finset.card_image_le.trans
      ((Multiset.toFinset_card_le _).trans ((card_roots' _).trans natDegree_map_le))).trans ?_
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
    exact Nat.mul_le_mul_right _ hcard
  have hbad : bad.card < ((Finset.range ((Module.finrank K L * Q.natDegree) ^ 2 + 1)).image
      (Nat.cast : ℕ → E)).card := by
    rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
    refine Nat.lt_succ_of_le (Finset.card_image_le.trans ?_)
    rw [Finset.card_product, sq]
    exact Nat.mul_le_mul hpairs hpairs
  obtain ⟨x, hx, hxb⟩ := Finset.exists_mem_notMem_of_card_lt_card hbad
  obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hx
  refine ⟨s, Finset.mem_range.1 hs, ?_⟩
  have hmap : ∀ φ : L →ₐ[K] E, (Q.comp (X - C ((s : L) * y))).map (φ : L →+* E) =
      (Qφ φ).comp (X - C ((s : E) * r φ)) := by
    intro φ
    rw [Polynomial.map_comp, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
    simp [hQφ, hr]
  rw [conjProd]
  simp_rw [hmap]
  refine separable_prod (fun φ ψ hφψ ↦ ?_) (fun φ ↦ separable_comp_sub' (hsep φ) _)
  rw [Function.onFun, Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed (k := E) E]
  intro z
  by_contra hz
  push Not at hz
  simp only [aeval_def, Algebra.algebraMap_self, eval₂_id, eval_comp, eval_sub, eval_X,
    eval_C] at hz
  apply hxb
  have hrne : r φ - r ψ ≠ 0 := sub_ne_zero.2 (fun he ↦ hφψ (hy φ ψ he))
  refine Finset.mem_image.2 ⟨((r φ, z - s * r φ), (r ψ, z - s * r ψ)), ?_, ?_⟩
  · refine Finset.mem_product.2 ⟨?_, ?_⟩ <;>
      refine Finset.mem_biUnion.2 ⟨_, Finset.mem_univ _, Finset.mem_image.2 ⟨_, ?_, rfl⟩⟩ <;>
      rw [Multiset.mem_toFinset, mem_roots (hsep _).ne_zero]
    · exact hz.1
    · exact hz.2
  · dsimp only
    field_simp
    ring

omit [FiniteDimensional K L] in
lemma eval_map_algHom_comp {A B : Type*} [Field A] [Field B] [Algebra K A] [Algebra K B]
    (F : A →ₐ[K] B) (ψ : L →ₐ[K] A) (p : L[X]) (ξ : A) :
    (p.map ((F.comp ψ : L →ₐ[K] B) : L →+* B)).eval (F ξ) = F ((p.map (ψ : L →+* A)).eval ξ) := by
  rw [eval_map, eval_map]
  exact (hom_eval₂ p (ψ : L →+* A) (F : A →+* B) ξ).symm

omit [FiniteDimensional K L] in
/-- Two different conjugates are coprime when their product is separable. -/
lemma coprime_conj {Qs : L[X]} (hsep : (conjProd K E Qs).Separable)
    {φ ψ : L →ₐ[K] E} (h : φ ≠ ψ) :
    IsCoprime (Qs.map (φ : L →+* E)) (Qs.map (ψ : L →+* E)) := by
  classical
  rw [conjProd, ← Finset.mul_prod_erase _ _ (Finset.mem_univ φ),
    ← Finset.mul_prod_erase _ _ (Finset.mem_erase.2 ⟨h.symm, Finset.mem_univ ψ⟩), ← mul_assoc]
    at hsep
  exact (hsep.of_mul_left).isCoprime

/-- Trager's lemma: two coprime nonconstant factors of `Qs` cannot both divide an irreducible
polynomial `g` over `K`, when the conjugates of `Qs` are pairwise coprime and separable. -/
theorem not_coprime_pair (Qs : L[X]) (hsep : (conjProd K E Qs).Separable) {g : K[X]}
    (hg : Irreducible g) {u v : L[X]} (huv : IsCoprime u v) (hu : 0 < u.natDegree)
    (hv : 0 < v.natDegree) (h1 : u * v ∣ Qs) (h2 : u * v ∣ g.map (algebraMap K L)) : False := by
  classical
  obtain ⟨φ₀⟩ : Nonempty (L →ₐ[K] E) := ⟨IsAlgClosed.lift⟩
  have hu0 : u ≠ 0 := fun h ↦ by simp [h] at hu
  have hv0 : v ≠ 0 := fun h ↦ by simp [h] at hv
  -- the algebraic closure of `K` in `E`
  set M := algebraicClosure K E with hM
  have hmem : ∀ x : E, IsAlgebraic K x → x ∈ M := fun x hx ↦ mem_algebraicClosure_iff.2 hx
  let φ₀M : L →ₐ[K] M := φ₀.codRestrict M.toSubalgebra
    (fun l ↦ hmem _ ((Algebra.IsAlgebraic.isAlgebraic l).algHom φ₀))
  have hinj : Function.Injective (M.val : M →ₐ[K] E) := Subtype.val_injective
  have hcomp : M.val.comp φ₀M = φ₀ := AlgHom.ext fun _ ↦ rfl
  -- roots
  have hroot : ∀ {w : L[X]}, 0 < w.natDegree → ∃ ρ : E, (w.map (φ₀ : L →+* E)).eval ρ = 0 := by
    intro w hw
    obtain ⟨ρ, hρ⟩ := IsAlgClosed.exists_root (w.map (φ₀ : L →+* E)) (by
      rw [degree_map]; exact (natDegree_pos_iff_degree_pos.1 hw).ne')
    exact ⟨ρ, hρ⟩
  obtain ⟨ρ, hρ⟩ := hroot hu
  obtain ⟨ρ', hρ'⟩ := hroot hv
  have hGE : (g.map (algebraMap K L)).map (φ₀ : L →+* E) = g.map (algebraMap K E) := by
    rw [Polynomial.map_map, φ₀.comp_algebraMap]
  have hdvdg : ∀ {w : L[X]}, w ∣ u * v → ∀ ξ : E, (w.map (φ₀ : L →+* E)).eval ξ = 0 →
      aeval ξ g = 0 := by
    intro w hw ξ hξ
    have hdv := Polynomial.map_dvd (φ₀ : L →+* E) (hw.trans h2)
    rw [hGE] at hdv
    have h3 := dvd_iff_isRoot.1 ((dvd_iff_isRoot.2 hξ).trans hdv)
    rw [aeval_def, eval₂_eq_eval_map]; exact h3
  have hρg : aeval ρ g = 0 := hdvdg (dvd_mul_right u v) ρ hρ
  have hρ'g : aeval ρ' g = 0 := hdvdg (dvd_mul_left v u) ρ' hρ'
  have hρalg : IsAlgebraic K ρ := ⟨g, hg.ne_zero, hρg⟩
  have hρ'alg : IsAlgebraic K ρ' := ⟨g, hg.ne_zero, hρ'g⟩
  let ρM : M := ⟨ρ, hmem _ hρalg⟩
  let ρ'M : M := ⟨ρ', hmem _ hρ'alg⟩
  have hρMg : aeval ρM g = 0 := hinj (by
    rw [map_zero, ← aeval_algHom_apply M.val ρM g]; exact hρg)
  have hρ'Mg : aeval ρ'M g = 0 := hinj (by
    rw [map_zero, ← aeval_algHom_apply M.val ρ'M g]; exact hρ'g)
  have hint : IsIntegral K ρM := (Algebra.IsAlgebraic.isAlgebraic ρM).isIntegral
  have hconj : IsConjRoot K ρM ρ'M := by
    refine isConjRoot_of_aeval_eq_zero hint ?_
    obtain ⟨k, hk⟩ := (minpoly.irreducible hint).dvd_symm hg (minpoly.dvd K ρM hρMg)
    rw [hk, map_mul, hρ'Mg, zero_mul]
  obtain ⟨τ, hτ⟩ := hconj.symm.exists_algEquiv
  let φ₁M : L →ₐ[K] M := (τ : M →ₐ[K] M).comp φ₀M
  let φ₁ : L →ₐ[K] E := M.val.comp φ₁M
  have hcomp₁ : M.val.comp φ₁M = φ₁ := rfl
  -- `ρ'` as a root of the conjugates under `φ₁`
  have hρM : ∀ {w : L[X]}, (w.map (φ₀ : L →+* E)).eval ρ = 0 →
      (w.map (φ₀M : L →+* M)).eval ρM = 0 := by
    intro w hw
    apply hinj
    rw [map_zero, ← hw, ← hcomp, ← eval_map_algHom_comp M.val φ₀M w ρM]
    rfl
  have hφ₁ : ∀ {w : L[X]}, (w.map (φ₀ : L →+* E)).eval ρ = 0 →
      (w.map (φ₁ : L →+* E)).eval ρ' = 0 := by
    intro w hw
    have h0 := hρM hw
    have : (w.map (φ₁ : L →+* E)).eval (M.val ρ'M) = M.val ((w.map (φ₁M : L →+* M)).eval ρ'M) :=
      eval_map_algHom_comp M.val φ₁M w ρ'M
    rw [show ρ' = M.val ρ'M from rfl, this, ← hτ]
    have h2' : (w.map (φ₁M : L →+* M)).eval (τ ρM) = τ ((w.map (φ₀M : L →+* M)).eval ρM) :=
      eval_map_algHom_comp (τ : M →ₐ[K] M) φ₀M w ρM
    rw [h2', h0, map_zero, map_zero]
  by_cases hφ : φ₁ = φ₀
  · have hu₁ : (u.map (φ₀ : L →+* E)).eval ρ' = 0 := by
      have := hφ₁ hρ
      rwa [hφ] at this
    have hcop := huv.map (mapRingHom (φ₀ : L →+* E))
    rw [Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed (k := E) E] at hcop
    rcases hcop ρ' with h0 | h0 <;>
      simp only [aeval_def, Algebra.algebraMap_self, eval₂_id, coe_mapRingHom] at h0
    · exact h0 hu₁
    · exact h0 hρ'
  · have hcop := coprime_conj hsep hφ
    rw [Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed (k := E) E] at hcop
    have hQ0 : (Qs.map (φ₀ : L →+* E)).eval ρ = 0 := by
      have : u.map (φ₀ : L →+* E) ∣ Qs.map (φ₀ : L →+* E) :=
        Polynomial.map_dvd (φ₀ : L →+* E) ((dvd_mul_right u v).trans h1)
      exact dvd_iff_isRoot.1 ((dvd_iff_isRoot.2 hρ).trans this)
    have hQ0' : (Qs.map (φ₀ : L →+* E)).eval ρ' = 0 := by
      have : v.map (φ₀ : L →+* E) ∣ Qs.map (φ₀ : L →+* E) :=
        Polynomial.map_dvd (φ₀ : L →+* E) ((dvd_mul_left v u).trans h1)
      exact dvd_iff_isRoot.1 ((dvd_iff_isRoot.2 hρ').trans this)
    have hQ1 := hφ₁ hQ0
    rcases hcop ρ' with h0 | h0 <;>
      simp only [aeval_def, Algebra.algebraMap_self, eval₂_id] at h0
    · exact h0 hQ1
    · exact h0 hQ0'

end VerifiedRisch
