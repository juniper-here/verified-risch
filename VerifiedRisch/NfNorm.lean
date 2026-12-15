import VerifiedRisch.NfEmb

/-!
# The norm of a polynomial over a number field

For `P` with coefficients in `NF f`, `normPoly f P ∈ ℚ[z]` interpolates the norms of the values
`P(0), P(1), …, P(D)`, `D = deg f · deg P`. `normPoly_map`: in `E[z]` it is the product of the
images of `P` under all embeddings, `∏_φ φ(P)`. This is the norm Trager's method factors.

Also the shift `shiftP c P = P(z − c)` (`toPoly_shiftP`) and the generator `theta f`.
-/

open Polynomial CPoly

namespace VerifiedRisch.Nf

variable (f : CPoly ℚ) [hf : Fact (Irreducible (toPoly f))]

/-- The generator `y mod f`. -/
def theta : NFK.NF f := NFK.mk f [0, 1]

lemma sig_mk (φ : A f →ₐ[ℚ] E) (l : CPoly ℚ) :
    sig f φ (NFK.mk f l) = aeval (φ (AdjoinRoot.root (toPoly f))) (toPoly l) := by
  show φ (NFK.toAR f (NFK.mk f l)) = _
  rw [NFK.toAR_mk, aeval_algHom_apply]
  exact congrArg φ (AdjoinRoot.aeval_eq _).symm

lemma sig_theta (φ : A f →ₐ[ℚ] E) : sig f φ (theta f) = φ (AdjoinRoot.root (toPoly f)) := by
  rw [theta, sig_mk]; simp

variable {f}

/-- `P(z − c)`. -/
def shiftP (c : NFK.NF f) (P : CPoly (NFK.NF f)) : CPoly (NFK.NF f) :=
  P.foldr (fun a acc ↦ add [a] (mul acc [-c, 1])) []

omit hf in
lemma toPoly_shiftP {K : Type*} [Field K] [DecidableEq K] (c : K) (P : CPoly K) :
    toPoly (P.foldr (fun a acc ↦ add [a] (mul acc [-c, 1])) []) = (toPoly P).comp (X - C c) := by
  induction P with
  | nil => simp
  | cons a P ih =>
    simp only [List.foldr_cons, toPoly_add, toPoly_mul, ih, toPoly_cons, toPoly_nil, mul_zero,
      add_zero, add_comp, C_comp, mul_comp, X_comp, C_1, C_neg]
    ring

variable (f)

/-- The norm of `P(a)`. -/
def nval (P : CPoly (NFK.NF f)) (a : ℚ) : ℚ := normVal f (Kron.evalC P ((a : ℚ) : NFK.NF f))

/-- The interpolated norm of `P`. -/
def normPoly (P : CPoly (NFK.NF f)) : CPoly ℚ :=
  let pts := (List.range (degT f * degT P + 1)).map (fun i : ℕ ↦ (i : ℚ))
  Kron.lagr pts (pts.map (nval f P))

/-- **The norm polynomial is the product of the conjugates.** -/
theorem normPoly_map (P : CPoly (NFK.NF f)) :
    (toPoly (normPoly f P)).map (algebraMap ℚ E) = ∏ φ : A f →ₐ[ℚ] E, (toPoly P).map (sig f φ) := by
  classical
  set D := degT f * degT P with hD
  set pts := (List.range (D + 1)).map (fun i : ℕ ↦ (i : ℚ)) with hpts
  have hlen : pts.length = D + 1 := by simp [pts]
  have hnd : pts.Nodup := (List.nodup_range).map Nat.cast_injective
  have hl : (toPoly (normPoly f P)).natDegree ≤ D := by
    have := Kron.natDegree_lagr pts (pts.map (nval f P))
    rw [hlen] at this
    exact this
  have hr : (∏ φ : A f →ₐ[ℚ] E, (toPoly P).map (sig f φ)).natDegree ≤ D := by
    refine (natDegree_prod_le _ _).trans ?_
    refine (Finset.sum_le_sum fun φ _ ↦ natDegree_map_le).trans ?_
    rw [Finset.sum_const, Finset.card_univ, card_emb, smul_eq_mul, hD, degT_eq, degT_eq]
  refine eq_of_degree_sub_lt_of_eval_finset_eq ((Finset.range (D + 1)).image (Nat.cast : ℕ → E))
    ?_ ?_
  · rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
    refine (degree_sub_le _ _).trans_lt ?_
    refine max_lt ?_ ?_
    · exact (degree_le_of_natDegree_le (natDegree_map_le.trans hl)).trans_lt
        (by exact_mod_cast Nat.lt_succ_self D)
    · exact (degree_le_of_natDegree_le hr).trans_lt (by exact_mod_cast Nat.lt_succ_self D)
  · intro x hx
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hx
    rw [Finset.mem_range] at hk
    rw [eval_natCast_map, eval_prod]
    have hk' : k < pts.length := by rw [hlen]; exact hk
    have hget : pts[k]? = some (k : ℚ) := by simp [pts, hk]
    have hpk : pts.getD k 0 = (k : ℚ) := by rw [List.getD_eq_getElem?_getD, hget]; rfl
    have hev := Kron.eval_lagr pts (pts.map (nval f P)) hnd k hk'
    rw [hpk] at hev
    have hv : (pts.map (nval f P)).getD k 0 = nval f P k := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, hget]; rfl
    simp only [normPoly] at hev ⊢
    rw [← hpts, hev, hv, eq_ratCast, nval, normVal_eq]
    refine Finset.prod_congr rfl fun φ _ ↦ ?_
    rw [Kron.evalC_eq, Rat.cast_natCast]
    exact (eval_natCast_map _ _ _).symm

end VerifiedRisch.Nf
