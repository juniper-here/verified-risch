import VerifiedRisch.FactorAlgCode
import VerifiedRisch.TragerLemmas
import VerifiedRisch.R2LinAlgSpec

/-!
# Factors over `K[y]/(F)`: the norm

`faNorm` is the norm `K[y]/(F) → K` (`faNorm_spec`), and `faNormPoly` is the norm of `Q(Z − s y)`: over an algebraically
closed `E` it is the product of the conjugates (`faNormPoly_map`).
-/

open Polynomial

namespace VerifiedRisch

variable {α : Type*} {O : COps α} {K : Type*} [Field K] [Differential K] [CharZero K] (M : CField α K O)
  (Fc : GPoly α) [Fact (Irreducible (GPoly.toPoly M Fc))] [Fact (GPoly.toPoly M Fc).Monic]

local notation "tp" => GPoly.toPoly M

omit [CharZero K] [Fact (Irreducible (tp Fc))] in
lemma faDeg : (GPoly.trim O Fc).length - 1 = (tp Fc).natDegree := by
  have hF0 : tp Fc ≠ 0 := (Fact.out : (tp Fc).Monic).ne_zero
  have hne : GPoly.trim O Fc ≠ [] := fun h ↦ hF0 ((GPoly.trim_eq_nil_iff M Fc).1 h)
  rw [GPoly.length_trim M hne]
  omega

/-- The coordinates of the reduction of `P` modulo `F` are those of `P %ₘ F`. -/
lemma sem_algRed_coeff (P : GPoly α) (l : ℕ) :
    M.sem ((GPoly.algRed O Fc P).getD l O.zero) = ((tp P) %ₘ (tp Fc)).coeff l := by
  have hF0 : tp Fc ≠ 0 := (Fact.out : (tp Fc).Monic).ne_zero
  have h1 := GPoly.divMod_spec M P Fc
  have h2 := GPoly.divMod_degree_lt M P Fc hF0
  have : (tp (GPoly.algRed O Fc P)) = (tp P) %ₘ (tp Fc) := by
    refine ((div_modByMonic_unique (tp (GPoly.divMod O P Fc).1) _ (Fact.out : (tp Fc).Monic)
      ⟨?_, ?_⟩).2).symm
    · rw [add_comm, mul_comm]; exact h1.symm
    · exact h2
  rw [← this, GPoly.coeff_toPoly M]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases (GPoly.algRed O Fc P)[l]? <;> simp [M.sem_zero]

omit [CharZero K] [Fact (Irreducible (tp Fc))] [Fact (tp Fc).Monic] in
lemma faRows_getD (n : ℕ) (a : GPoly α) (i l : ℕ) (hi : i < n) (hl : l < n) :
    ((faRows O Fc n a).getD i []).getD l O.zero =
      (GPoly.algRed O Fc (GPoly.mul O (GPoly.monomial O i O.one) a)).getD l O.zero := by
  simp [faRows, faCoords, List.getD_eq_getElem?_getD, hi, hl]

lemma faNorm_spec (a : GPoly α) :
    M.sem (faNorm O Fc ((GPoly.trim O Fc).length - 1) a) = Algebra.norm K ((algM M Fc).sem a) := by
  have hmon : (tp Fc).Monic := Fact.out
  rw [faDeg M Fc]
  set n := (tp Fc).natDegree with hn
  let b : Module.Basis (Fin n) K (AdjoinRoot (tp Fc)) := AdjoinRoot.powerBasisAux' hmon
  have hmat : R2.matK M n (faRows O Fc n a) =
      (Algebra.leftMulMatrix b ((algM M Fc).sem a)).transpose := by
    ext i l
    rw [Matrix.transpose_apply, Algebra.leftMulMatrix_eq_repr_mul]
    show M.sem (((faRows O Fc n a).getD i []).getD l O.zero) = _
    have e1 : M.sem (((faRows O Fc n a).getD i []).getD l O.zero) =
        ((X ^ (i : ℕ) * tp a) %ₘ tp Fc).coeff l := by
      refine (congrArg M.sem (faRows_getD Fc n a i l i.2 l.2)).trans
        ((sem_algRed_coeff M Fc _ l).trans ?_)
      simp [GPoly.toPoly_mul, mul_comm, M.sem_one]
    rw [e1]
    have e2 : b i = AdjoinRoot.mk (tp Fc) (X ^ (i : ℕ)) := by
      have := (AdjoinRoot.powerBasis' hmon).basis_eq_pow i
      rw [map_pow, ← AdjoinRoot.root]
      exact this
    have h3 : b.repr (AdjoinRoot.mk (tp Fc) (X ^ (i : ℕ) * tp a)) l =
        ((X ^ (i : ℕ) * tp a) %ₘ tp Fc).coeff l :=
      (AdjoinRoot.powerBasisAux'_repr_apply_to_fun hmon _ l).trans
        (by rw [AdjoinRoot.modByMonicHom_mk])
    rw [e2]
    have h4 : (algM M Fc).sem a = AdjoinRoot.mk (tp Fc) (tp a) := rfl
    rw [h4, ← map_mul, mul_comm (tp a)]
    exact h3.symm
  rw [faNorm, R2.sem_detK M n _ (by simp [faRows]), hmat, Matrix.det_transpose,
    ← Algebra.norm_eq_matrix_det b]

omit [CharZero K] [Fact (Irreducible (tp Fc))] in
/-- `K[y]/(F)` is finite over `K`. -/
instance faFinite : Module.Finite K (AL M Fc) :=
  Module.Finite.of_basis (AdjoinRoot.powerBasis' (Fact.out : (tp Fc).Monic)).basis

section Spec

variable {β : Type*} {A : COps β} {L : Type*} [Field L] [Differential L] (N : CField β L A)

lemma faEval_spec (p : GPoly β) (x : β) :
    N.sem (faEval A p x) = (GPoly.toPoly N p).eval (N.sem x) := by
  induction p with
  | nil => simp [faEval, N.sem_zero]
  | cons a p ih =>
    simp only [faEval, List.foldr_cons] at ih ⊢
    rw [N.sem_add, N.sem_mul, ih, GPoly.toPoly_cons]
    simp

lemma faShift_spec (c : β) (P : GPoly β) :
    GPoly.toPoly N (faShift A c P) = (GPoly.toPoly N P).comp (X - C (N.sem c)) := by
  induction P with
  | nil => simp [faShift]
  | cons a P ih =>
    simp only [faShift, List.foldr_cons] at ih ⊢
    rw [GPoly.toPoly_add, GPoly.toPoly_mul, ih]
    simp only [GPoly.toPoly_cons, GPoly.toPoly_nil, N.sem_neg, N.sem_one, mul_zero, add_zero,
      add_comp, C_comp, mul_comp, X_comp, C_1, C_neg]
    ring

end Spec

section NormPoly

variable {E : Type*} [Field E] [IsAlgClosed E] [Algebra K E] [Fintype (AL M Fc →ₐ[K] E)]

lemma sem_faY : (algM M Fc).sem (faY O) = AdjoinRoot.root (tp Fc) := by
  have : tp (faY O) = X := by
    simp [faY, GPoly.toPoly_cons, M.sem_zero, M.sem_one]
  show AdjoinRoot.mk (tp Fc) (tp (faY O)) = _
  rw [this]
  exact AdjoinRoot.mk_X

/-- **The norm polynomial is the product of the conjugates.** -/
lemma faNormPoly_map (Q : GPoly (GPoly α)) (s : ℕ) :
    (tp (faNormPoly O Fc ((GPoly.trim O Fc).length - 1) Q s)).map (algebraMap K E) =
      conjProd K E ((GPoly.toPoly (algM M Fc) Q).comp
        (X - C ((s : AL M Fc) * AdjoinRoot.root (tp Fc)))) := by
  classical
  have hF0 : tp Fc ≠ 0 := (Fact.out : (tp Fc).Monic).ne_zero
  have hE : CharZero E := charZero_of_injective_algebraMap (algebraMap K E).injective
  have hfin : Module.finrank K (AL M Fc) = (tp Fc).natDegree := by
    rw [(AdjoinRoot.powerBasis hF0).finrank, AdjoinRoot.powerBasis_dim]
  have hcard : Fintype.card (AL M Fc →ₐ[K] E) ≤ (tp Fc).natDegree :=
    (by rw [← Nat.card_eq_fintype_card]; exact (card_algHom_le_finrank K (AL M Fc) E).trans hfin.le)
  rw [faDeg M Fc]
  set n := (tp Fc).natDegree with hn
  set Qp : (AL M Fc)[X] := GPoly.toPoly (algM M Fc) Q with hQp
  set P := Qp.comp (X - C ((s : AL M Fc) * AdjoinRoot.root (tp Fc))) with hP
  set D := n * (Q.length - 1) with hD
  have hdQ : Qp.natDegree ≤ Q.length - 1 := by
    have := GPoly.degree_toPoly_lt (algM M Fc) Q
    by_cases h0 : Qp = 0
    · rw [h0]; simp
    · have := (natDegree_lt_iff_degree_lt h0).2 this
      omega
  set vs : List α := (List.range (D + 1)).map (fun i : ℕ ↦ faNorm O Fc n
    (faEval (O.algExt Fc) Q ((O.algExt Fc).add ((O.algExt Fc).natCast i)
      ((O.algExt Fc).neg ((O.algExt Fc).mul ((O.algExt Fc).natCast s) (faY O)))))) with hvs
  have hlen : vs.length = D + 1 := by simp [hvs]
  have hN : faNormPoly O Fc n Q s = R2.interp O vs := rfl
  have hl : (tp (faNormPoly O Fc n Q s)).degree < (D + 1 : ℕ) := by
    rw [hN]
    have := R2.degree_interp_lt M vs
    rwa [hlen] at this
  have hr : (conjProd K E P).natDegree ≤ D := by
    refine (natDegree_prod_le _ _).trans ?_
    refine (Finset.sum_le_sum fun φ _ ↦ natDegree_map_le).trans ?_
    have hP' : P.natDegree = Qp.natDegree := by
      rw [hP, natDegree_comp, natDegree_X_sub_C, mul_one]
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, hP', hD]
    exact Nat.mul_le_mul hcard hdQ
  refine eq_of_degree_sub_lt_of_eval_finset_eq ((Finset.range (D + 1)).image (Nat.cast : ℕ → E))
    ?_ ?_
  · rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
    refine (degree_sub_le _ _).trans_lt (max_lt ?_ ?_)
    · exact (degree_map_le).trans_lt hl
    · exact (degree_le_of_natDegree_le hr).trans_lt (by exact_mod_cast Nat.lt_succ_self D)
  · intro x hx
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hx
    rw [Finset.mem_range] at hk
    rw [eval_natCast_map, hN, R2.eval_interp M vs k (by rw [hlen]; exact hk)]
    have hget : vs.getD k O.zero = faNorm O Fc n
        (faEval (O.algExt Fc) Q ((O.algExt Fc).add ((O.algExt Fc).natCast k)
          ((O.algExt Fc).neg ((O.algExt Fc).mul ((O.algExt Fc).natCast s) (faY O))))) := by
      rw [hvs, List.getD_eq_getElem _ _ (by simp [hk]), List.getElem_map, List.getElem_range]
    have hspec := fun a ↦ faNorm_spec M Fc a
    rw [faDeg M Fc] at hspec
    have hnorm : ∀ v : AL M Fc, algebraMap K E (Algebra.norm K v) = ∏ σ : AL M Fc →ₐ[K] E, σ v :=
      fun v ↦ by convert Algebra.norm_eq_prod_embeddings K E v
    rw [hget, hspec, faEval_spec (algM M Fc), hnorm, conjProd, eval_prod]
    refine Finset.prod_congr rfl fun φ _ ↦ ?_
    have hx : (algM M Fc).sem ((O.algExt Fc).add ((O.algExt Fc).natCast k)
        ((O.algExt Fc).neg ((O.algExt Fc).mul ((O.algExt Fc).natCast s) (faY O)))) =
        (k : AL M Fc) - (s : AL M Fc) * AdjoinRoot.root (tp Fc) := by
      rw [(algM M Fc).sem_add, (algM M Fc).sem_natCast, (algM M Fc).sem_neg, (algM M Fc).sem_mul,
        (algM M Fc).sem_natCast, sem_faY M Fc]
      ring
    rw [hx, hP, eval_map, eval₂_eq_eval_map, Polynomial.map_comp, eval_comp]
    simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, eval_sub, eval_X, eval_C]
    rw [Polynomial.eval_map]
    have hk : ((k : E) - (φ : AL M Fc →+* E) ((s : AL M Fc) * AdjoinRoot.root (tp Fc))) =
        (φ : AL M Fc →+* E) ((k : AL M Fc) - (s : AL M Fc) * AdjoinRoot.root (tp Fc)) := by
      simp
    rw [hk, Polynomial.eval₂_at_apply]
    rfl

end NormPoly

end VerifiedRisch
