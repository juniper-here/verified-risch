import VerifiedRisch.PlaceInfSolve
import VerifiedRisch.AlgLin
import VerifiedRisch.R2ResAlg
import VerifiedRisch.R2RedInf

/-!
# A curve over `K(t)` seen from infinity

`CurveOk`: the codes of `L` as a space over `K` and as elements `Σ cⱼ(t) θʲ / d(t)`. `curve_res`: the residue algebra at infinity.
`PlacesOk`: a list of the residue fields, one for each place over infinity. `infN`: for a solution of `y′ + a y = g` with `t^(-B) g` regular at infinity,
`t^(-infN) y` is (`infN_spec`).
-/

open Polynomial Differential IsDedekindDomain WithZero

set_option linter.unusedSectionVars false

namespace VerifiedRisch.R2

open GPoly Ech

section Code

variable {α β : Type*}

/-- **The bound at infinity**, over all places; `us` are the elements of the residue algebra that are `1` at one place and `0` at the others. -/
def infN (P : RischOps α) (exp : Bool) (η : α) (n : ℕ) (fs : Row α) (E : LinOps α β) (T : ElCode α β) (R : ResCode α β) (us : List (List α)) (a : β)
    (B : ℕ) : ℕ :=
  (us.map fun u ↦ infB P exp η n fs T E.Q R (E.comb P.O u R.wt) a).foldr max (B + if exp then 0 else 1)

end Code

section Curve

variable {α β K : Type*} [Field K] [Differential K] [CharZero K] {O : COps α} (M : CField α K O) {L : Type*} [Field L] [Differential L]
  [Algebra K[X] L] [FaithfulSMul K[X] L] [NzUnit K L] [Algebra K L] [IsScalarTower K K[X] L] [Algebra (RatFunc K) L] [IsScalarTower K[X] (RatFunc K) L]

/-- **A curve over `K(t)` with codes**: `E` for `L` as a space over `K`, `T` for its elements as `Σ cⱼ(t) θʲ / d(t)`. -/
structure CurveOk (E : LinOps α β) (N : CField β L E.Q) (T : ElCode α β) (θ : L) (k : ℕ) (fs : Row α) : Prop where
  lin : LinModel M E N
  el : ElModel M N θ k T
  setup : Setup M θ k fs
  span : ⊤ ≤ Submodule.span (RatFunc K) (Set.range fun i : Fin (k + 1) ↦ θ ^ (i : ℕ))

variable {M} {E : LinOps α β} {N : CField β L E.Q} {T : ElCode α β} {θ : L} {k : ℕ} {fs : Row α} (hc : CurveOk M E N T θ k fs)

include hc in
lemma CurveOk.finite : FiniteDimensional (RatFunc K) L :=
  Module.finite_def.2 ((Submodule.fg_def).2 ⟨_, Set.finite_range _, top_le_iff.1 hc.span⟩)

include hc in
/-- **The residue algebra at infinity**, with the basis that `normBasis` computes. -/
theorem curve_res : ∃ o es, normBasis O (k + 1) fs = some (o, es) ∧ ∃ B : ND K (RatFunc K) L (k + 1),
    NBasis M θ k o es B ∧ ResModel M (infRes O (k + 1) o es T) N B.rbarBasis ∧ IsTable M (k + 1) B.rbarBasis (resTableG O (k + 1) fs o es) ∧
      ∀ l : Fin (k + 1), M.sem ((resOne O (k + 1) o es).getD l O.zero) = B.rbarBasis.repr 1 l := by
  have := hc.finite
  obtain ⟨o, es, hN, hd, -, ⟨hl, hs⟩, hO, hli, hnorm⟩ := normBasis_spec (RatFunc K) hc.setup hc.span
  have hdet := det_ne_zero_of_li M hl hs hd hli
  obtain ⟨B, hb, he⟩ := exists_ND (RatFunc K) hc.span hli hnorm
  exact ⟨o, es, hN, B, ⟨hl, hs, hd, hdet, hO, hb, he⟩, infRes_model hc.el hl hs hd hdet B hb he,
    resTableG_isTable hc.setup es hl hs hd hdet B hb he, resOne_spec es hl hs hd hdet B hb he⟩

variable (M) in
/-- **The places over infinity**: `(m, z, u)` codes the residue field `K[Y]/(m)`, the images `z` of the basis in it, and an element `u` that is `1` there
and `0` in the other residue fields. -/
structure PlacesOk {n : ℕ} (b : Module.Basis (Fin n) K (RBar K L)) (ps : List (GPoly α × List (GPoly α) × List α)) : Prop where
  model : ∀ p ∈ ps, ∃ (_ : Fact (Irreducible (GPoly.toPoly M p.1))) (_ : Fact (GPoly.toPoly M p.1).Monic) (ρ : RBar K L →ₐ[K] AL M p.1),
    ResFieldModel (F := algLin O p.1) M b (algM M p.1) ρ p.2.1 p.2.2
  all : ∀ I : Ideal (RBar K L), I.IsMaximal → ∃ p ∈ ps, ∃ (_ : Fact (Irreducible (GPoly.toPoly M p.1))) (_ : Fact (GPoly.toPoly M p.1).Monic)
    (ρ : RBar K L →ₐ[K] AL M p.1), ResFieldModel (F := algLin O p.1) M b (algM M p.1) ρ p.2.1 p.2.2 ∧ RingHom.ker ρ = I

/-- `PlacesOk` from the residue fields of the algebra. -/
lemma placesOk_of {n : ℕ} (b : Module.Basis (Fin n) K (RBar K L)) (ps : List (GPoly α × List (GPoly α) × List α)) (hlen : ∀ p ∈ ps, p.2.1.length = n)
    (h : ∃ ρ : ∀ j : Fin ps.length, RBar K L →ₐ[K] AdjoinRoot (GPoly.toPoly M (ps.get j).1),
      (∀ j, (GPoly.toPoly M (ps.get j).1).Monic ∧ Irreducible (GPoly.toPoly M (ps.get j).1) ∧ Function.Surjective (ρ j) ∧
        (∀ i : Fin n, ρ j (b i) = AdjoinRoot.mk _ (GPoly.toPoly M ((ps.get j).2.1.getD i []))) ∧
        ∀ j', ρ j' (eltB M n b (ps.get j).2.2) = if j' = j then 1 else 0) ∧
      ∀ I : Ideal (RBar K L), I.IsMaximal → ∃ j, RingHom.ker (ρ j) = I) : PlacesOk M b ps := by
  obtain ⟨ρ, h1, h2⟩ := h
  have key : ∀ j, ∃ (_ : Fact (Irreducible (GPoly.toPoly M (ps.get j).1))) (_ : Fact (GPoly.toPoly M (ps.get j).1).Monic),
      ResFieldModel (F := algLin O (ps.get j).1) M b (algM M (ps.get j).1) (ρ j) (ps.get j).2.1 (ps.get j).2.2 := fun j ↦ by
    obtain ⟨hm, hi, hsurj, hz, hu⟩ := h1 j
    have i1 : Fact (Irreducible (GPoly.toPoly M (ps.get j).1)) := ⟨hi⟩
    have i2 : Fact (GPoly.toPoly M (ps.get j).1).Monic := ⟨hm⟩
    refine ⟨i1, i2, hsurj, hlen _ (List.get_mem _ _), fun i ↦ (hz i).symm, ?_, fun I hI hne ↦ ?_⟩
    · exact (hu j).trans (by simp)
    · obtain ⟨j', rfl⟩ := h2 I hI
      refine (RingHom.mem_ker).2 ((hu j').trans (ite_eq_right ?_))
      rintro rfl; exact hne rfl
  refine ⟨fun p hp ↦ ?_, fun I hI ↦ ?_⟩
  · obtain ⟨j, rfl⟩ := List.get_of_mem hp
    obtain ⟨h3, h4, h5⟩ := key j
    exact ⟨h3, h4, ρ j, h5⟩
  · obtain ⟨j, hj⟩ := h2 I hI
    obtain ⟨h3, h4, h5⟩ := key j
    exact ⟨_, List.get_mem ps j, h3, h4, ρ j, h5, hj⟩

end Curve

section Bound

variable {α β K : Type*} [Field K] [Differential K] [CharZero K] {P : RischOps α} (R : RischField K P) {L : Type*} [Field L] [Differential L]
  [Algebra K[X] L] [FaithfulSMul K[X] L] [NzUnit K L] [Algebra K L] [IsScalarTower K K[X] L] [Algebra (RatFunc K) L] [IsScalarTower K[X] (RatFunc K) L]
  {E : LinOps α β} {N : CField β L E.Q} {T : ElCode α β} {θ : L} {k : ℕ} {fs : Row α} (hc : CurveOk R.M E N T θ k fs)
  {C' : ResCode α β} {bR : Module.Basis (Fin (k + 1)) K (RBar K L)} (hC : ResModel R.M C' N bR) {ps : List (GPoly α × List (GPoly α) × List α)}
  (hps : PlacesOk R.M bR ps) {exp : Bool} {η : α}
  (hD : ∀ p : K[X], (algebraMap K[X] L p)′ = algebraMap K[X] L (implicitDeriv (GPoly.toPoly R.M (ktW P.O exp η)) p))
  (hW : NoNewConst (GPoly.toPoly R.M (ktW P.O exp η))) (hη : R.ldrOk (R.M.sem η))

include hc hC hps hD hW hη in
/-- **The bound at infinity.** -/
theorem infN_spec (a : β) (y : L) (B : ℕ) (h : (zO K L : L) ^ B * (y′ + N.sem a * y) ∈ oInf K L) :
    (zO K L : L) ^ infN P exp η (k + 1) fs E T C' (ps.map fun p ↦ p.2.2) a B * y ∈ oInf K L := by
  have := hc.finite
  obtain ⟨i1, i2, i3⟩ := atInf_inst (K := K) (RatFunc K) (E := L)
  set n := infN P exp η (k + 1) fs E T C' (ps.map fun p ↦ p.2.2) a B with hn
  refine intInf_of_val fun v hvz ↦ ?_
  have hv := (hvz X).2 dvd_rfl
  obtain ⟨I, hI, hIv⟩ := exists_rbar_maximal v hv
  obtain ⟨p, hp, h1, h2, ρ, hk, hker⟩ := hps.all I hI
  have hvρ : v = placeOfRes (rhoO ρ) (rhoO_z ρ) := HeightOneSpectrum.ext (Ideal.ext fun x ↦ by
    rw [mem_placeOfRes, rhoO_apply, ← biO_mem_idealOfPlace hv, mem_idealOfPlace, ← hIv, ← hker]; rfl)
  have hb := inf_bound R hC hc.lin hk hc.setup hc.span hc.el hD hW hη a y
  set x := v.valuation (AtInf L) (algebraMap K[X] (AtInf L) X) with hx
  have hb : v.valuation (AtInf L) (toInf y) ≤ max (v.valuation (AtInf L) (toInf (y′ + N.sem a * y)) * (x ^ (if exp then 0 else 1))⁻¹)
      (x ^ infB P exp η (k + 1) fs T E.Q C' (E.comb P.O p.2.2 C'.wt) a)⁻¹ := by rw [hx, hvρ]; exact hb
  have hx0 : x ≠ 0 := by rw [hx, Ne, map_eq_zero]; exact algI_X_ne_zero
  have hx1 : x ≤ 1 := (val_X_lt_one v hvz).le
  have hg := val_le_one_of_intInf h v hvz
  rw [show toInf ((zO K L : L) ^ B * (y′ + N.sem a * y)) = algebraMap K[X] (AtInf L) X ^ B * toInf (y′ + N.sem a * y) from rfl,
    Valuation.map_mul, map_pow] at hg
  have hmono : ∀ i, i ≤ n → x ^ n * (x ^ i)⁻¹ ≤ 1 := fun i hi ↦ by
    rw [← div_eq_mul_inv, div_le_one₀ (pow_pos (zero_lt_iff.2 hx0) i)]
    exact pow_le_pow_right_of_le_one' hx1 hi
  have hge : ∀ (ls : List ℕ) (m : ℕ), m ≤ ls.foldr max m ∧ ∀ l ∈ ls, l ≤ ls.foldr max m := fun ls m ↦ by
    induction ls with
    | nil => simp
    | cons a ls ih =>
      refine ⟨ih.1.trans (le_max_right _ _), fun l hl ↦ ?_⟩
      rcases List.mem_cons.1 hl with rfl | hl
      · exact le_max_left _ _
      · exact (ih.2 l hl).trans (le_max_right _ _)
  change v.valuation (AtInf L) (algebraMap K[X] (AtInf L) X ^ n * toInf y) ≤ 1
  rw [Valuation.map_mul, map_pow]
  refine (mul_le_mul_right hb _).trans ?_
  rw [mul_max]
  refine max_le ?_ (hmono _ ((hge _ _).2 _ (List.mem_map.2 ⟨_, List.mem_map.2 ⟨p, hp, rfl⟩, rfl⟩)))
  set k0 := if exp = true then 0 else 1 with hk0
  have h3 : B + k0 ≤ n := (hge _ _).1
  calc x ^ n * (v.valuation (AtInf L) (toInf (y′ + N.sem a * y)) * (x ^ k0)⁻¹)
      = (x ^ n * (x ^ (B + k0))⁻¹) * (x ^ B * v.valuation (AtInf L) (toInf (y′ + N.sem a * y))) := by
        rw [pow_add]; field_simp
    _ ≤ 1 := mul_le_one' (hmono _ h3) hg

end Bound

end VerifiedRisch.R2
