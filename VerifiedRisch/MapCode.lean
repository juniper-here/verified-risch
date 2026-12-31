import RischTragerBronstein.Computable.CField

/-!
# Polynomials under a map on coefficient codes
-/

open Polynomial

namespace VerifiedRisch

variable {α β : Type*} {A : COps α} {B : COps β} {K L E : Type*} [Field K] [Differential K] [Field L] [Differential L] [CommRing E]
  (M : CField α K A) (N : CField β L B) {f : α → β}

/-- A map on codes, read in a common ring. -/
lemma toPoly_map_ring (h : L →+* E) (j : K →+* E) (hf : ∀ a, h (N.sem (f a)) = j (M.sem a)) (p : GPoly α) :
    (GPoly.toPoly N (p.map f)).map h = (GPoly.toPoly M p).map j := by
  induction p with
  | nil => simp
  | cons a p ih => simp [GPoly.toPoly_cons, ih, hf]

/-- A map on codes that denotes a ring homomorphism. -/
lemma toPoly_map_hom (σ : K →+* L) (hf : ∀ a, N.sem (f a) = σ (M.sem a)) (p : GPoly α) :
    GPoly.toPoly N (p.map f) = (GPoly.toPoly M p).map σ := by
  simpa using toPoly_map_ring M N (RingHom.id L) σ hf p

end VerifiedRisch
