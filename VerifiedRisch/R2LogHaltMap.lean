import VerifiedRisch.T3GlobalMap
import VerifiedRisch.T3Canon

/-!
# Canonical lists and checks along a field embedding (N7b, step 5)

* `ofB_map`, `dcOf_map`: the canonical lists commute with an injective `ψ`;
* `ofB_mul_CC`: scaling a bivariate polynomial by a constant scales its lists;
* `certCheck_mapR`, `shapeCheck_mapR`: RTB's certificate and shape checks survive an embedding
  (the forward direction of `ibCheck_mapR`).
-/

open Polynomial

namespace Curves

open CPoly Sup CurveData

section Lists

variable {A B : Type*} [Field A] [Field B] (ψ : A →+* B)

lemma dcOf_map (hψ : Function.Injective ψ) (D : A[X]) :
    dcOf (D.map ψ) = (dcOf D).map ψ := by
  simp only [dcOf, natDegree_map_eq_of_injective hψ, List.map_map, Function.comp_def]
  exact List.map_congr_left fun i _ ↦ Polynomial.coeff_map ψ i

lemma ofB_map (hψ : Function.Injective ψ) (W : A[X][X]) :
    ofB (W.map (mapRingHom ψ)) = (ofB W).map (·.map ψ) := by
  have hinj : Function.Injective (mapRingHom ψ) := Polynomial.map_injective _ hψ
  simp only [ofB, natDegree_map_eq_of_injective hinj, List.map_map, Function.comp_def,
    Polynomial.coeff_map, coe_mapRingHom, natDegree_map_eq_of_injective hψ]
  refine List.map_congr_left fun i _ ↦ ?_
  simp [Polynomial.coeff_map]

lemma ofB_mul_CC (W : A[X][X]) {c : A} (hc : c ≠ 0) :
    ofB (W * Polynomial.C (Polynomial.C c)) = (ofB W).map fun p ↦ p.map (· * c) := by
  have hc' : (Polynomial.C c : A[X]) ≠ 0 := by simpa using hc
  simp only [ofB, natDegree_mul_C hc', List.map_map, Function.comp_def, coeff_mul_C]
  refine List.map_congr_left fun i _ ↦ ?_
  rw [natDegree_mul_C hc]
  simp [Polynomial.coeff_mul_C]

end Lists

section Checks

variable {F F' : Type*} [Field F] [DecidableEq F] [Field F'] [DecidableEq F'] (ι : F →+* F')

lemma certCheck_mapR {Fc : BPoly F} {n : ℕ} {a : F} {c : BranchCert F}
    (h : certCheck Fc n a c = true) :
    certCheck (Fc.map (·.map ι)) n (ι a) (c.mapR ι) = true := by
  have hs : sepCheck c.ys c.prec = true := by
    simp only [certCheck, Bool.and_eq_true] at h; exact h.2
  have := certCheck_pext (S := ⊤) (g := ι.comp (⊤ : Subring F).subtype)
    (fun _ _ _ _ ↦ Subring.mem_top _) (Subring.mem_top _) (fun _ _ _ _ ↦ Subring.mem_top _)
    (fun y _ ↦ ordUnit_top ι _) (sepUnit_top ι hs) h
  rwa [pext_top_fun] at this

lemma shapeCheck_mapR {Fc : BPoly F} {n k : ℕ} (h : shapeCheck Fc n k = true) :
    shapeCheck (Fc.map (·.map ι)) n k = true := by
  have := shapeCheck_pext (S := ⊤) (g := ι.comp (⊤ : Subring F).subtype)
    (fun _ _ _ _ ↦ Subring.mem_top _) h
  rwa [pext_top_fun] at this

end Checks

end Curves
