import RischTragerBronstein.Computable.NFK
import RischTragerBronstein.Computable.ResultantC
import RischTragerBronstein.Computable.Kronecker
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.Minpoly.IsConjRoot

/-!
# A number field and its embeddings

`NFK.NF f` (RTB) is the computable number field `ℚ[y]/(f)`, `f` irreducible over `ℚ`. This file
relates it to its embeddings into `E = AlgebraicClosure ℚ`:

* `sig φ`: the embedding of `NF f` given by an algebra map `φ : ℚ[y]/(f) → E`;
* `prod_emb`: a product over the embeddings is a product over the roots of `f` in `E`;
* `normVal f x`, computed with RTB's resultant, is the product of the images of `x` under all
  embeddings (`normVal_eq`): the norm of `x`.
-/

open Polynomial CPoly

namespace VerifiedRisch.Nf

variable (f : CPoly ℚ) [hf : Fact (Irreducible (toPoly f))]

/-- The algebraic closure of `ℚ`, where the embeddings land. -/
abbrev E := AlgebraicClosure ℚ

/-- `ℚ[y]/(f)` as Mathlib's `AdjoinRoot`. -/
abbrev A := AdjoinRoot (toPoly f)

/-- The embedding of `NF f` given by `φ`. -/
noncomputable def sig (φ : A f →ₐ[ℚ] E) : NFK.NF f →+* E :=
  φ.toRingHom.comp (NFK.toARHom f)

lemma f_ne_zero : toPoly f ≠ 0 := hf.out.ne_zero

lemma sig_apply (φ : A f →ₐ[ℚ] E) (x : NFK.NF f) :
    sig f φ x = aeval (φ (AdjoinRoot.root (toPoly f))) (toPoly x.1) := by
  rw [aeval_algHom_apply]
  exact congrArg φ (AdjoinRoot.aeval_eq _).symm

lemma sig_ratCast (φ : A f →ₐ[ℚ] E) (q : ℚ) : sig f φ (q : NFK.NF f) = (q : E) :=
  map_ratCast _ _

lemma sig_injective (φ : A f →ₐ[ℚ] E) : Function.Injective (sig f φ) :=
  (sig f φ).injective

/-- The roots of `f` in `E`. -/
noncomputable abbrev rootsE : Multiset E := (toPoly f).aroots E

lemma rootsE_nodup : (rootsE f).Nodup := by
  refine nodup_roots ?_
  exact (Irreducible.separable hf.out).map

omit hf in
lemma card_rootsE : Multiset.card (rootsE f) = (toPoly f).natDegree := by
  rw [rootsE, aroots, ← natDegree_map (algebraMap ℚ E)]
  exact (IsAlgClosed.splits _).natDegree_eq_card_roots.symm

lemma equiv_apply (φ : A f →ₐ[ℚ] E) :
    ((AdjoinRoot.equiv E ℚ (toPoly f) (f_ne_zero f)) φ : E) =
      φ (AdjoinRoot.root (toPoly f)) := by
  rfl

/-- A product over the embeddings is a product over the roots of `f`. -/
lemma prod_emb (F : E → E) :
    ∏ φ : A f →ₐ[ℚ] E, F (φ (AdjoinRoot.root (toPoly f))) = ((rootsE f).map F).prod := by
  classical
  let e := AdjoinRoot.equiv E ℚ (toPoly f) (f_ne_zero f)
  have hval : (rootsE f).toFinset.val = rootsE f := Multiset.dedup_eq_self.mpr (rootsE_nodup f)
  rw [← hval, ← Finset.prod_eq_multiset_prod]
  refine Finset.prod_bij (fun φ _ ↦ φ (AdjoinRoot.root (toPoly f))) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro φ _
    rw [Multiset.mem_toFinset, ← equiv_apply]
    exact (e φ).2
  · intro φ _ ψ _ h
    apply e.injective
    exact Subtype.ext (by rw [equiv_apply, equiv_apply]; exact h)
  · intro x hx
    obtain ⟨φ, hφ⟩ := e.surjective ⟨x, Multiset.mem_toFinset.1 hx⟩
    refine ⟨φ, Finset.mem_univ _, ?_⟩
    exact (equiv_apply f φ).symm.trans (congrArg Subtype.val hφ)

lemma card_emb : Fintype.card (A f →ₐ[ℚ] E) = (toPoly f).natDegree := by
  classical
  have h := prod_emb f (fun _ ↦ (2 : E))
  simp only [Finset.prod_const, Finset.card_univ, Multiset.map_const', Multiset.prod_replicate,
    card_rootsE] at h
  exact Nat.pow_right_injective le_rfl (by exact_mod_cast h)

/-- The norm of `x`, from RTB's resultant: `Res(f, x) / lc(f)^deg x`. -/
def normVal (x : NFK.NF f) : ℚ := resC f x.1 / (lcT f) ^ (degT x.1)

/-- **The norm is the product over the embeddings.** -/
theorem normVal_eq (x : NFK.NF f) : (normVal f x : E) = ∏ φ : A f →ₐ[ℚ] E, sig f φ x := by
  have hlc : (toPoly f).leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 (f_ne_zero f)
  simp_rw [sig_apply]
  rw [prod_emb f (fun θ ↦ aeval θ (toPoly x.1))]
  have hres := resultant_eq_prod_eval ((toPoly f).map (algebraMap ℚ E))
    ((toPoly x.1).map (algebraMap ℚ E)) (toPoly x.1).natDegree (natDegree_map_le)
    (IsAlgClosed.splits _)
  rw [natDegree_map, resultant_map_map, leadingCoeff_map] at hres
  rw [eq_ratCast, eq_ratCast] at hres
  simp only [eval_map_algebraMap] at hres
  rw [normVal, resC_eq, lcT_eq, degT_eq, Rat.cast_div, Rat.cast_pow, hres,
    mul_div_cancel_left₀ _ (pow_ne_zero _ (by exact_mod_cast hlc))]
