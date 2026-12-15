import RischTragerBronstein.Algebraic.NFAdjoin
import RischTragerBronstein.Algebraic.NFRoots

/-!
# Embeddings of RTB's number fields

Curves over a number field `K = ℚ[θ]/(f)` are handled by RTB's certificate checker over a larger
field `ℚ[γ]/(M)`. A certificate names a root `r` of `f` there, and `θ ↦ r` gives the embedding
`embC f M hr : K →+* ℚ[γ]/(M)`, computably (evaluation at `r`). Ring maps out of `K` are fixed
by the image of `θ` (`ringHom_ext_gen`).
-/

open Polynomial CPoly NFC

namespace CurveNF

variable (f : CPoly ℚ) [Fact (Irreducible (toPoly f))]

lemma eq_aeval_gen (c : NF f) : c = aeval (gen f) (toPoly c.1) := by
  apply toAR_injective f
  have h1 : toAR f (aeval (gen f) (toPoly c.1)) =
      aeval (toARHom f (gen f)) (toPoly c.1) :=
    (Polynomial.aeval_algHom_apply (toARHom f).toRatAlgHom (gen f) (toPoly c.1)).symm
  have h2 : toARHom f (gen f) = AdjoinRoot.root (toPoly f) := by
    show toAR f (mk f [0, 1]) = _
    rw [toAR_mk]; simp [CPoly.toPoly]
  have h3 : mk f c.1 = c := Subtype.ext c.2
  rw [h1, h2]
  exact ((AdjoinRoot.aeval_eq (toPoly c.1)).trans (by rw [← toAR_mk, h3])).symm

/-- A ring map out of `K` is evaluation at the image of `θ`. -/
lemma ringHom_apply_gen {R : Type*} [DivisionRing R] [CharZero R] (g : NF f →+* R) (c : NF f) :
    g c = aeval (g (gen f)) (toPoly c.1) := by
  conv_lhs => rw [eq_aeval_gen f c]
  exact (Polynomial.aeval_algHom_apply g.toRatAlgHom (gen f) (toPoly c.1)).symm

lemma ringHom_ext_gen {R : Type*} [DivisionRing R] [CharZero R] (g h : NF f →+* R)
    (hgh : g (gen f) = h (gen f)) : g = h :=
  RingHom.ext fun c ↦ by rw [ringHom_apply_gen f g, ringHom_apply_gen f h, hgh]

variable (M : CPoly ℚ) [Fact (Irreducible (toPoly M))]

/-- **The embedding `θ ↦ r`**, computably. -/
def embC {r : NF M} (hr : aeval r (toPoly f) = 0) : NF f →+* NF M where
  toFun c := EllQuad.evalQK c.1 r
  map_one' := (emb_apply f M hr 1).symm.trans (map_one _)
  map_mul' a b := (emb_apply f M hr (a * b)).symm.trans
    ((map_mul _ a b).trans (by rw [emb_apply, emb_apply]; rfl))
  map_zero' := (emb_apply f M hr 0).symm.trans (map_zero _)
  map_add' a b := (emb_apply f M hr (a + b)).symm.trans
    ((map_add _ a b).trans (by rw [emb_apply, emb_apply]; rfl))

lemma embC_gen {r : NF M} (hr : aeval r (toPoly f) = 0) : embC f M hr (gen f) = r := by
  show EllQuad.evalQK (gen f).1 r = r
  rw [EllQuad.evalQK_eq]
  have e : (gen f).1 = norm f [0, 1] := rfl
  obtain ⟨q, hq⟩ := norm_dvd f [0, 1]
  have hX : toPoly [(0 : ℚ), 1] = X := by simp [CPoly.toPoly]
  have h2 := congrArg (aeval r) hq
  rw [map_sub, map_mul, hr, zero_mul, hX, aeval_X, sub_eq_zero] at h2
  rw [e, h2]

/-- An embedding followed by a map out of `ℚ[γ]/(M)` is fixed by where `θ` lands. -/
lemma comp_embC {R : Type*} [DivisionRing R] [CharZero R] (ψ : NF M →+* R) (ι : NF f →+* R)
    {r : NF M} (hr : aeval r (toPoly f) = 0) (h : ψ r = ι (gen f)) : ψ.comp (embC f M hr) = ι :=
  ringHom_ext_gen f _ _ (by rw [RingHom.comp_apply, embC_gen, h])

end CurveNF
