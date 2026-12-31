import VerifiedRisch.R2ConstCover
import VerifiedRisch.R2CoverW
import VerifiedRisch.R2ElTr
import VerifiedRisch.R2IntL
import VerifiedRisch.LevelMap

/-!
# The curve over a constant extension `K(γ)`

`L` is a curve over `K(t)` in which `K` is algebraically closed, and `H` a monic irreducible
polynomial over `K` with constant coefficients. Then `H` stays irreducible over `L`
(`irreducible_map_of_intClosed`), and `LG = L[y]/(H) = L(γ)` is the same curve over `K' = K[y]/(H) = K(γ)`:

* `kgMap`, `polyMap`: `K' → LG` and `K'[t] → LG` (`t` to the image of `t`), injective
  (`polyMap_injective`, from the decomposition `p = Σ ρˡ pₗ` of a polynomial over `K'`,
  `eq_sum_comp`); the algebras `K'`, `K'[t]`, `K'(t)` over which `LG` is a curve;
* `setup_lg`, `span_lg`: the generator `θ` of `L` generates `LG` over `K'(t)`, with the same
  equation;
* `cl_lg`: `K'` is algebraically closed in `LG`; `const_lg`: the constants of `LG` lie in `K'`;
* `logCover_lg`: logarithms that cover the units of `LG` away from `e` over `K'[t]` cover them over
  `K[t]`.
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false

namespace VerifiedRisch.R2

open GPoly Ech

/-! ### Irreducibility over `L` -/

/-- **A monic irreducible polynomial over `K` stays irreducible over `L` when its monic factors over `L`
have coefficients in `K`.** -/
lemma irreducible_map_of_lifts {K L : Type*} [Field K] [Field L] [Algebra K L] {p : K[X]} (hm : p.Monic)
    (hi : Irreducible p) (hl : ∀ f : L[X], f.Monic → f ∣ p.map (algebraMap K L) → f ∈ lifts (algebraMap K L)) :
    Irreducible (p.map (algebraMap K L)) := by
  classical
  refine (hm.map _).irreducible_iff_natDegree.2 ⟨fun h ↦ ?_, fun f g hf hg hfg ↦ ?_⟩
  · have := congrArg natDegree h
    rw [natDegree_map, natDegree_one] at this
    exact hi.natDegree_pos.ne' this
  have hdvd : f ∣ p.map (algebraMap K L) := ⟨g, hfg.symm⟩
  obtain ⟨f₀, rfl, hd, hf₀⟩ := lifts_and_natDegree_eq_and_monic (hl f hf hdvd) hf
  have h0 : f₀ ∣ p := (map_dvd_map _ (algebraMap K L).injective hf₀).1 hdvd
  obtain ⟨c, hc⟩ := h0
  rcases hi.isUnit_or_isUnit hc with h | h
  · left; rw [natDegree_map]; exact natDegree_eq_zero_of_isUnit h
  · right
    have h1 : f₀.natDegree = p.natDegree := by
      rw [hc, natDegree_mul hf₀.ne_zero (fun h0 ↦ by simp [h0] at h), natDegree_eq_zero_of_isUnit h,
        add_zero]
    have h2 := congrArg natDegree hfg
    rw [(hf₀.map _).natDegree_mul hg, natDegree_map, natDegree_map, h1] at h2
    omega

/-! ### `L(γ)` -/

section Field

variable {α K : Type} [Field K] [Differential K] [CharZero K] {O : COps α} (M : CField α K O)
  (H : GPoly α) [Fact (Irreducible (GPoly.toPoly M H))] [Fact (GPoly.toPoly M H).Monic]
  (L : Type) [Field L] [Differential L] [CharZero L] [Algebra K L] [DifferentialAlgebra K L]
  [Fact (Irreducible ((GPoly.toPoly M H).map (algebraMap K L)))]

local notation "tp" => GPoly.toPoly M

instance fact_monic_map : Fact ((tp H).map (algebraMap K L)).Monic := ⟨(Fact.out : (tp H).Monic).map _⟩

/-- **`L(γ) = L[y]/(H)`.** -/
abbrev LG : Type := AdjoinRoot ((tp H).map (algebraMap K L))

instance : CharZero (LG M H L) := charZero_of_injective_algebraMap (algebraMap L (LG M H L)).injective
instance : FiniteDimensional L (LG M H L) :=
  (AdjoinRoot.powerBasis (Fact.out : ((tp H).map (algebraMap K L)).Monic).ne_zero).finite

/-- `γ`, the root of `H` in `L(γ)`. -/
noncomputable def gm : LG M H L := AdjoinRoot.root ((tp H).map (algebraMap K L))

lemma aeval_gm : aeval (gm M H L) ((tp H).map (algebraMap K L)) = 0 := by
  rw [gm, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]

lemma adjoin_gm : L⟮gm M H L⟯ = ⊤ := IntermediateField.adjoin_root_eq_top _

lemma isIntegral_gm : IsIntegral L (gm M H L) := ⟨_, Fact.out, aeval_gm M H L⟩

lemma aeval_gm_K : aeval (gm M H L) (tp H) = 0 := by
  rw [← aeval_map_algebraMap L, aeval_gm]

variable [Algebra K[X] L] [IsScalarTower K K[X] L] [FaithfulSMul K[X] L]

variable {M H L} in
lemma deriv_gm (hHc : ∀ n, ((tp H).coeff n)′ = 0) : (gm M H L)′ = 0 :=
  deriv_root_zero (Fact.out : Irreducible ((tp H).map (algebraMap K L)))
    (fun n ↦ by rw [coeff_map, deriv_algebraMap, hHc, map_zero]) (aeval_gm M H L)

/-- **`K' = K(γ)` in `L(γ)`.** -/
noncomputable def kgMap : AL M H →ₐ[K] LG M H L :=
  AdjoinRoot.liftAlgHom (tp H) (Algebra.ofId K (LG M H L)) (gm M H L) (aeval_gm_K M H L)

lemma kgMap_mk (q : K[X]) : kgMap M H L (AdjoinRoot.mk _ q) = aeval (gm M H L) q := rfl

lemma kgMap_root : kgMap M H L (AdjoinRoot.root _) = gm M H L := AdjoinRoot.liftAlgHom_root ..

/-- The image of `t` in `L(γ)`. -/
noncomputable def tg : LG M H L := algebraMap L (LG M H L) (algebraMap K[X] L X)

/-- **`K'[t]` in `L(γ)`.** -/
noncomputable def polyMap : (AL M H)[X] →+* LG M H L := eval₂RingHom (kgMap M H L : AL M H →+* LG M H L) (tg M H L)

/-- `K[t] → L → L(γ)`. -/
noncomputable abbrev ιL : K[X] →+* LG M H L := (algebraMap L (LG M H L)).comp (algebraMap K[X] L)

lemma ιL_C (c : K) : ιL M H L (C c) = algebraMap K (LG M H L) c := by
  rw [IsScalarTower.algebraMap_apply K L (LG M H L), RingHom.comp_apply, ← algebraMap_eq,
    ← IsScalarTower.algebraMap_apply K K[X] L]

lemma polyMap_map (q : K[X]) : polyMap M H L (q.map (algebraMap K (AL M H))) = ιL M H L q := by
  have : (eval₂RingHom (algebraMap K (LG M H L)) (tg M H L)) = ιL M H L :=
    Polynomial.ringHom_ext (fun c ↦ by simp [ιL_C]) (by simp [tg])
  rw [polyMap, coe_eval₂RingHom, eval₂_map, ← this, coe_eval₂RingHom]
  congr 1
  exact (kgMap M H L).comp_algebraMap

lemma polyMap_C (a : AL M H) : polyMap M H L (C a) = kgMap M H L a := eval₂_C _ _

/-- The degree `d` of `H`. -/
noncomputable abbrev dH : ℕ := (tp H).natDegree

/-- **Coefficients in the basis `1, γ, …, γ^{d-1}`.** -/
lemma eq_zero_of_sum_gm {c : ℕ → L}
    (h : ∑ l ∈ Finset.range (dH M H), algebraMap L (LG M H L) (c l) * gm M H L ^ l = 0) :
    ∀ l < dH M H, c l = 0 := by
  classical
  set q : L[X] := ∑ l ∈ Finset.range (dH M H), C (c l) * X ^ l with hq
  have hcoeff : ∀ m, q.coeff m = if m < dH M H then c m else 0 := fun m ↦ by
    simp only [hq, finsetSum_coeff, coeff_C_mul_X_pow]
    rw [Finset.sum_ite_eq]; simp
  have haeval : aeval (gm M H L) q = 0 := by
    rw [hq, map_sum]; simpa [Algebra.smul_def] using h
  have hmin : minpoly L (gm M H L) = (tp H).map (algebraMap K L) :=
    (minpoly.eq_of_irreducible_of_monic Fact.out (aeval_gm M H L) Fact.out).symm
  have hq0 : q = 0 := by
    by_contra hne
    have h1 := natDegree_le_of_dvd (minpoly.dvd L _ haeval) hne
    rw [hmin, natDegree_map] at h1
    have h2 : q.natDegree < dH M H := by
      rw [natDegree_lt_iff_degree_lt hne, degree_lt_iff_coeff_zero]
      intro m hm
      rw [hcoeff, if_neg (by exact_mod_cast not_lt.2 hm)]
    exact absurd (h1.trans_lt h2) (lt_irrefl _)
  intro l hl
  have := hcoeff l
  rw [hq0, coeff_zero, if_pos hl] at this
  exact this.symm

/-- The `l`-th component of a polynomial over `K'`: `p = Σ ρˡ pₗ`. -/
noncomputable def comp (p : (AL M H)[X]) (l : ℕ) : K[X] :=
  ∑ n ∈ p.support, monomial n ((AdjoinRoot.modByMonicHom (Fact.out : (tp H).Monic) (p.coeff n)).coeff l)

lemma coeff_comp (p : (AL M H)[X]) (l n : ℕ) :
    (comp M H p l).coeff n = (AdjoinRoot.modByMonicHom (Fact.out : (tp H).Monic) (p.coeff n)).coeff l := by
  classical
  simp only [comp, finsetSum_coeff, coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.1 h, map_zero, coeff_zero]

lemma natDegree_mod_lt (a : AL M H) :
    (AdjoinRoot.modByMonicHom (Fact.out : (tp H).Monic) a).natDegree < dH M H := by
  obtain ⟨q, rfl⟩ := AdjoinRoot.mk_surjective a
  rw [AdjoinRoot.modByMonicHom_mk]
  by_cases h0 : q %ₘ tp H = 0
  · rw [h0, natDegree_zero]; exact (Fact.out : Irreducible (tp H)).natDegree_pos
  · exact natDegree_modByMonic_lt _ Fact.out (Irreducible.ne_one Fact.out)

/-- **The decomposition of a polynomial over `K'`.** -/
lemma eq_sum_comp (p : (AL M H)[X]) :
    p = ∑ l ∈ Finset.range (dH M H), C (AdjoinRoot.root (tp H) ^ l) * (comp M H p l).map (algebraMap K (AL M H)) := by
  ext n
  simp only [finsetSum_coeff, coeff_C_mul, coeff_map, coeff_comp]
  conv_lhs => rw [← AdjoinRoot.mk_leftInverse (Fact.out : (tp H).Monic) (p.coeff n)]
  rw [← AdjoinRoot.aeval_eq, aeval_eq_sum_range' (natDegree_mod_lt M H _)]
  exact Finset.sum_congr rfl fun l _ ↦ by rw [Algebra.smul_def, mul_comm]

lemma polyMap_eq_sum (p : (AL M H)[X]) :
    polyMap M H L p = ∑ l ∈ Finset.range (dH M H), algebraMap L (LG M H L) (algebraMap K[X] L (comp M H p l)) * gm M H L ^ l := by
  conv_lhs => rw [eq_sum_comp M H p]
  rw [map_sum]
  exact Finset.sum_congr rfl fun l _ ↦ by
    rw [map_mul, polyMap_C, polyMap_map, map_pow, kgMap_root, mul_comm]; rfl

lemma comp_eq_zero {p : (AL M H)[X]} (h : ∀ l < dH M H, comp M H p l = 0) : p = 0 := by
  rw [eq_sum_comp M H p]
  exact Finset.sum_eq_zero fun l hl ↦ by rw [h l (Finset.mem_range.1 hl), Polynomial.map_zero, mul_zero]

lemma polyMap_injective : Function.Injective (polyMap M H L) := by
  rw [injective_iff_map_eq_zero]
  intro p hp
  rw [polyMap_eq_sum] at hp
  refine comp_eq_zero M H fun l hl ↦ ?_
  have := eq_zero_of_sum_gm M H L hp l hl
  exact (FaithfulSMul.algebraMap_injective K[X] L) (by rw [this, map_zero])

/-! ### `L(γ)` as a curve over `K'(t)` -/

noncomputable instance algKG : Algebra (AL M H) (LG M H L) := (kgMap M H L : AL M H →+* LG M H L).toAlgebra
noncomputable instance algKGX : Algebra (AL M H)[X] (LG M H L) := (polyMap M H L).toAlgebra
instance : IsScalarTower (AL M H) (AL M H)[X] (LG M H L) :=
  IsScalarTower.of_algebraMap_eq fun a ↦ (polyMap_C M H L a).symm
instance : FaithfulSMul (AL M H)[X] (LG M H L) :=
  (faithfulSMul_iff_algebraMap_injective _ _).2 (polyMap_injective M H L)
instance : NoZeroSMulDivisors (AL M H)[X] (LG M H L) :=
  have : NzUnit (AL M H) (LG M H L) := nzUnit_field
  NzUnit.noZeroSMulDivisors (K := AL M H)

/-- `K'(t)` in `L(γ)`. -/
noncomputable def ratMap : RatFunc (AL M H) →+* LG M H L :=
  RatFunc.liftRingHom (polyMap M H L) (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _ (polyMap_injective M H L))

noncomputable instance algKGF : Algebra (RatFunc (AL M H)) (LG M H L) := (ratMap M H L).toAlgebra
instance : IsScalarTower (AL M H)[X] (RatFunc (AL M H)) (LG M H L) :=
  IsScalarTower.of_algebraMap_eq fun p ↦ by
    show polyMap M H L p = ratMap M H L (algebraMap _ _ p)
    rw [ratMap, ← div_one (algebraMap _ (RatFunc (AL M H)) p), ← map_one (algebraMap (AL M H)[X] (RatFunc (AL M H))),
      RatFunc.liftRingHom_apply_div, map_one, div_one]

instance diffAlgKLG : DifferentialAlgebra K (LG M H L) := ⟨fun c ↦ by
  rw [IsScalarTower.algebraMap_apply K L (LG M H L), deriv_algebraMap, deriv_algebraMap, ← IsScalarTower.algebraMap_apply]⟩

variable {M H L} in
/-- `K' → L(γ)` commutes with the derivations. -/
lemma diffAlg_kg (hHc : ∀ n, ((tp H).coeff n)′ = 0) : DifferentialAlgebra (AL M H) (LG M H L) := ⟨fun a ↦ by
  have hρ : (AdjoinRoot.root (tp H))′ = 0 := deriv_root_zero Fact.out hHc
    (by rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self])
  obtain ⟨q, rfl⟩ := AdjoinRoot.mk_surjective a
  change Differential.deriv (kgMap M H L (AdjoinRoot.mk _ q)) = kgMap M H L ((AdjoinRoot.mk _ q)′)
  rw [kgMap_mk, Differential.deriv_aeval_eq, deriv_gm hHc, mul_zero, add_zero, ← AdjoinRoot.aeval_eq,
    Differential.deriv_aeval_eq, hρ, mul_zero, add_zero, AdjoinRoot.aeval_eq, kgMap_mk]⟩

/-- `θ` in `L(γ)`. -/
noncomputable abbrev thG (θ : L) : LG M H L := algebraMap L (LG M H L) θ

/-- Constants of `K` as constants of `K'`. -/
def liftK (p : GPoly α) : GPoly (GPoly α) := p.map fun a ↦ [a]

lemma toPoly_liftK (p : GPoly α) : GPoly.toPoly (algM M H) (liftK p) = (tp p).map (algebraMap K (AL M H)) :=
  toPoly_map_hom M (algM M H) (algebraMap K (AL M H)) (fun a ↦ by
    rw [algM_sem, toPoly_cons, GPoly.toPoly_nil, mul_zero, add_zero, AdjoinRoot.mk_C]; rfl) p

lemma rsem_liftK (fs : Row α) (j : ℕ) : rsem (algM M H) (fs.map liftK) j = (rsem M fs j).map (algebraMap K (AL M H)) := by
  rw [rsem, rsem, ent, ent, ← toPoly_liftK]
  congr 1
  by_cases hj : j < fs.length
  · rw [List.getD_eq_getElem _ _ (by simpa using hj), List.getElem_map, List.getD_eq_getElem _ _ hj]
  · rw [List.getD_eq_default _ _ (by simpa using hj), List.getD_eq_default _ _ (not_lt.1 hj)]; rfl

lemma algebraMap_liftK (p : K[X]) : algebraMap (AL M H)[X] (LG M H L) (p.map (algebraMap K (AL M H))) =
    algebraMap L (LG M H L) (algebraMap K[X] L p) := polyMap_map M H L p

variable {M H L} in
/-- **The generator `θ` in `L(γ)`**, with the same equation over `K'[t]`. -/
theorem setup_lg {θ : L} {k : ℕ} {fs : Row α} (S : Setup M θ k fs) : Setup (algM M H) (thG M H L θ) k (fs.map liftK) where
  hfs j hj := by rw [rsem_liftK, S.hfs j hj, Polynomial.map_zero]
  hθ := by
    have := congrArg (algebraMap L (LG M H L)) S.hθ
    rw [map_pow, map_neg, map_sum] at this
    rw [this]
    congr 1
    exact Finset.sum_congr rfl fun j _ ↦ by rw [rsem_liftK, algebraMap_liftK, map_mul, map_pow]
  hli := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hc' : ∀ j : Fin (k + 1), c j • thG M H L θ ^ (j : ℕ) = ∑ l ∈ Finset.range (dH M H),
        algebraMap L (LG M H L) (algebraMap K[X] L (comp M H (c j) l) * θ ^ (j : ℕ)) * gm M H L ^ l := fun j ↦ by
      rw [Algebra.smul_def, show algebraMap (AL M H)[X] (LG M H L) (c j) = polyMap M H L (c j) from rfl, polyMap_eq_sum,
        Finset.sum_mul]
      exact Finset.sum_congr rfl fun l _ ↦ by rw [map_mul, map_pow]; ring
    simp only [hc'] at hc
    rw [Finset.sum_comm] at hc
    simp only [← Finset.sum_mul, ← map_sum] at hc
    have h1 := eq_zero_of_sum_gm M H L hc
    intro j
    refine comp_eq_zero M H fun l hl ↦ ?_
    have h2 := Fintype.linearIndependent_iff.1 S.hli (fun j ↦ comp M H (c j) l)
      (by simpa [Algebra.smul_def] using h1 l hl)
    exact h2 j

variable {M H L} in
/-- **A spanning family of `L` over `K(t)` spans `L(γ)` over `K'(t)`.** -/
theorem span_lg_of [Algebra (RatFunc K) L] [IsScalarTower K[X] (RatFunc K) L] {ι : Type*} {v : ι → L}
    (hsp : ⊤ ≤ Submodule.span (RatFunc K) (Set.range v)) :
    ⊤ ≤ Submodule.span (RatFunc (AL M H)) (Set.range fun i ↦ algebraMap L (LG M H L) (v i)) := by
  set V := Submodule.span (RatFunc (AL M H)) (Set.range fun i ↦ algebraMap L (LG M H L) (v i))
  -- the image of `K(t)` lies in that of `K'(t)`
  have hrat : ∀ r : RatFunc K, ∃ r' : RatFunc (AL M H), algebraMap L (LG M H L) (algebraMap (RatFunc K) L r) =
      algebraMap (RatFunc (AL M H)) (LG M H L) r' := fun r ↦ by
    refine ⟨algebraMap _ _ (r.num.map (algebraMap K (AL M H))) / algebraMap _ _ (r.denom.map (algebraMap K (AL M H))), ?_⟩
    conv_lhs => rw [← RatFunc.num_div_denom r]
    rw [map_div₀, ← IsScalarTower.algebraMap_apply K[X] (RatFunc K) L, ← IsScalarTower.algebraMap_apply K[X] (RatFunc K) L,
      map_div₀, map_div₀, ← IsScalarTower.algebraMap_apply (AL M H)[X] (RatFunc (AL M H)) (LG M H L),
      ← IsScalarTower.algebraMap_apply (AL M H)[X] (RatFunc (AL M H)) (LG M H L), algebraMap_liftK, algebraMap_liftK]
  have hL : ∀ x : L, algebraMap L (LG M H L) x ∈ V := fun x ↦ by
    have hx : x ∈ Submodule.span (RatFunc K) (Set.range v) := hsp Submodule.mem_top
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨i, rfl⟩ := hy
      exact Submodule.subset_span ⟨i, rfl⟩
    | zero => rw [map_zero]; exact V.zero_mem
    | add y z _ _ hy hz => rw [map_add]; exact V.add_mem hy hz
    | smul c y _ hy =>
      obtain ⟨r', hr'⟩ := hrat c
      rw [Algebra.smul_def, map_mul, hr', ← Algebra.smul_def]
      exact V.smul_mem _ hy
  have hg : ∀ l : ℕ, gm M H L ^ l = algebraMap (RatFunc (AL M H)) (LG M H L) (algebraMap _ _ (C (AdjoinRoot.root (tp H) ^ l))) :=
    fun l ↦ by rw [← IsScalarTower.algebraMap_apply]; show _ = polyMap M H L _; rw [polyMap_C, map_pow, kgMap_root]
  intro x _
  obtain ⟨q, rfl⟩ := AdjoinRoot.mk_surjective x
  rw [← AdjoinRoot.aeval_eq, aeval_eq_sum_range]
  refine Submodule.sum_mem _ fun l _ ↦ ?_
  rw [Algebra.smul_def, mul_comm, show AdjoinRoot.root ((tp H).map (algebraMap K L)) = gm M H L from rfl, hg l,
    ← Algebra.smul_def]
  exact Submodule.smul_mem _ _ (hL _)

variable {M H L} in
/-- **`θ` spans `L(γ)` over `K'(t)`.** -/
theorem span_lg [Algebra (RatFunc K) L] [IsScalarTower K[X] (RatFunc K) L] {θ : L} {k : ℕ}
    (hsp : ⊤ ≤ Submodule.span (RatFunc K) (Set.range fun i : Fin (k + 1) ↦ θ ^ (i : ℕ))) :
    ⊤ ≤ Submodule.span (RatFunc (AL M H)) (Set.range fun i : Fin (k + 1) ↦ thG M H L θ ^ (i : ℕ)) := by
  simpa [thG] using span_lg_of (M := M) (H := H) hsp

/-- `L(γ)` is finite over `K'(t)`. -/
instance [Algebra (RatFunc K) L] [IsScalarTower K[X] (RatFunc K) L] [FiniteDimensional (RatFunc K) L] :
    FiniteDimensional (RatFunc (AL M H)) (LG M H L) := by
  let b := Module.finBasis (RatFunc K) L
  have h := span_lg_of (M := M) (H := H) (v := b) (by rw [b.span_eq])
  refine Module.finite_def.2 ⟨Finset.univ.image fun i ↦ algebraMap L (LG M H L) (b i), eq_top_iff.2 ?_⟩
  simpa [Finset.coe_image, Set.image_univ] using h

section Insts

variable [Algebra (RatFunc K) L] [IsScalarTower K[X] (RatFunc K) L] [FiniteDimensional (RatFunc K) L]

instance : Algebra.IsSeparable (RatFunc (AL M H)) (LG M H L) := Algebra.IsSeparable.of_integral _ _

instance : IsDedekindDomain (integralClosure (AL M H)[X] (LG M H L)) :=
  (intClosure_insts (K := AL M H) (L := LG M H L) (RatFunc (AL M H))).1

instance : IsFractionRing (integralClosure (AL M H)[X] (LG M H L)) (LG M H L) :=
  (intClosure_insts (K := AL M H) (L := LG M H L) (RatFunc (AL M H))).2.2

instance : IsDedekindDomain (integralClosure (AL M H)[X] (AtInf (LG M H L))) :=
  (atInf_inst (K := AL M H) (RatFunc (AL M H)) (E := LG M H L)).1

instance : IsFractionRing (integralClosure (AL M H)[X] (AtInf (LG M H L))) (AtInf (LG M H L)) :=
  (atInf_inst (K := AL M H) (RatFunc (AL M H)) (E := LG M H L)).2.1

instance : Module.Finite (AL M H)[X] (integralClosure (AL M H)[X] (AtInf (LG M H L))) :=
  (atInf_inst (K := AL M H) (RatFunc (AL M H)) (E := LG M H L)).2.2

end Insts

/-! ### Constants and algebraic elements of `L(γ)` -/

instance : IsScalarTower K (AL M H) (LG M H L) := IsScalarTower.of_algebraMap_eq fun c ↦ ((kgMap M H L).commutes c).symm

variable {M H L} in
/-- **`K'` is algebraically closed in `L(γ)`** when `K` is in `L`: a primitive element `δ` of `K(x, γ)`
has a minimal polynomial that stays irreducible over `L`, so `[K(x, γ) : K] ≤ [L(γ) : L] = [K(γ) : K]`. -/
theorem cl_lg (hcl : ∀ x : L, IsIntegral K x → x ∈ Set.range (algebraMap K L)) (x : LG M H L) (hx : IsIntegral (AL M H) x) :
    ∃ c : AL M H, x = algebraMap (AL M H)[X] (LG M H L) (C c) := by
  have : FiniteDimensional K (AL M H) := (AdjoinRoot.powerBasis (Fact.out : (tp H).Monic).ne_zero).finite
  have hxK : IsIntegral K x := isIntegral_trans x hx
  have hγK : IsIntegral K (gm M H L) := ⟨_, Fact.out, aeval_gm_K M H L⟩
  set F := IntermediateField.adjoin K ({x, gm M H L} : Set (LG M H L)) with hF
  have : FiniteDimensional K F := IntermediateField.finiteDimensional_adjoin fun y hy ↦ by
    rcases hy with rfl | rfl
    exacts [hxK, hγK]
  obtain ⟨δ, hδ⟩ := Field.exists_primitive_element K F
  set δ' : LG M H L := δ.1 with hδ'
  have hδK : IsIntegral K δ' := (Algebra.IsIntegral.isIntegral (R := K) δ).map F.val
  have hFδ : K⟮δ'⟯ = F := by
    have := congrArg (IntermediateField.map F.val) hδ
    rw [adjoin_map, Set.image_singleton, ← AlgHom.fieldRange_eq_map, fieldRange_val] at this
    exact this
  -- `[K(δ) : K] ≤ d`
  have hirr := irreducible_map_of_intClosed hcl _ (minpoly.monic hδK) (minpoly.irreducible hδK)
  have hminL : minpoly L δ' = (minpoly K δ').map (algebraMap K L) :=
    (minpoly.eq_of_irreducible_of_monic hirr (by rw [aeval_map_algebraMap, minpoly.aeval]) ((minpoly.monic hδK).map _)).symm
  have hδL : IsIntegral L δ' := hδK.tower_top
  have hle : (minpoly K δ').natDegree ≤ dH M H := by
    have h1 := minpoly.natDegree_le (A := L) (B := LG M H L) δ'
    rw [hminL, natDegree_map] at h1
    refine h1.trans_eq ?_
    rw [(AdjoinRoot.powerBasis (Fact.out : ((tp H).map (algebraMap K L)).Monic).ne_zero).finrank,
      AdjoinRoot.powerBasis_dim, natDegree_map]
  have hminγ : minpoly K (gm M H L) = tp H :=
    (minpoly.eq_of_irreducible_of_monic Fact.out (aeval_gm_K M H L) Fact.out).symm
  have hγF : K⟮gm M H L⟯ ≤ F := adjoin_simple_le_iff.2 (subset_adjoin K _ (by simp))
  have hfr : Module.finrank K K⟮gm M H L⟯ = Module.finrank K F := by
    refine le_antisymm (IntermediateField.finrank_le_of_le_right hγF) ?_
    rw [← hFδ, adjoin.finrank hδK, adjoin.finrank hγK, hminγ]
    exact hle
  have heq := IntermediateField.eq_of_le_of_finrank_eq hγF hfr
  have hxF : x ∈ K⟮gm M H L⟯ := heq ▸ subset_adjoin K _ (by simp)
  obtain ⟨r, s, hrs⟩ := (mem_adjoin_simple_iff K x).1 hxF
  refine ⟨AdjoinRoot.mk _ r / AdjoinRoot.mk _ s, ?_⟩
  rw [hrs]
  show _ = polyMap M H L (C _)
  rw [polyMap_C, map_div₀, kgMap_mk, kgMap_mk]

variable {M H L} in
/-- **The constants of `L(γ)` lie in `K'`** when those of `L` lie in `K`. -/
theorem const_lg (hHc : ∀ n, ((tp H).coeff n)′ = 0) (hconst : ∀ x : L, x′ = 0 → x ∈ Set.range (algebraMap K L))
    (x : LG M H L) (hx : x′ = 0) : x ∈ Set.range (algebraMap (AL M H) (LG M H L)) := by
  obtain ⟨q, rfl, -, hq⟩ := const_adjoin (deriv_gm hHc) (isIntegral_gm M H L) (adjoin_gm M H L) hx
  have hl : q ∈ lifts (algebraMap K L) := (lifts_iff_coeff_lifts q).2 fun n ↦ hconst _ (hq n)
  obtain ⟨q₀, rfl⟩ := (lifts_iff_set_range q).1 hl
  exact ⟨AdjoinRoot.mk _ q₀, by rw [aeval_map_algebraMap]; rfl⟩

/-! ### Logarithms over `K'` are logarithms over `K` -/

lemma isIntegralElem_of_comp {R S A : Type*} [CommRing R] [CommRing S] [CommRing A] (f : R →+* S) (g : S →+* A) {x : A}
    (h : (g.comp f).IsIntegralElem x) : g.IsIntegralElem x := by
  obtain ⟨p, hm, hp⟩ := h
  exact ⟨p.map f, hm.map f, by rw [eval₂_map]; exact hp⟩

variable {M H L} in
/-- **Logarithms that cover the units of `L(γ)` away from `e` over `K'[t]` cover them over `K[t]`.** -/
theorem logCover_lg {e : K[X]} {r : ℕ} {us : ℕ → LG M H L} (h : LogCover (AL M H) (e.map (algebraMap K (AL M H))) r us) :
    letI : Algebra K[X] (LG M H L) := (ιL M H L).toAlgebra
    LogCover K e r us := by
  letI : Algebra K[X] (LG M H L) := (ιL M H L).toAlgebra
  have : FiniteDimensional K (AL M H) := (AdjoinRoot.powerBasis (Fact.out : (tp H).Monic).ne_zero).finite
  refine ⟨h.1, fun E _ _ _ _ _ hgen u hu ↦ ?_⟩
  have hmap : (algebraMap (LG M H L) E).comp (algebraMap K[X] (LG M H L)) =
      ((algebraMap (LG M H L) E).comp (algebraMap (AL M H)[X] (LG M H L))).comp (mapRingHom (algebraMap K (AL M H))) := by
    refine RingHom.ext fun p ↦ ?_
    show algebraMap (LG M H L) E (ιL M H L p) = algebraMap (LG M H L) E (polyMap M H L (p.map _))
    rw [polyMap_map]
  have haway : ∀ y : E, AwayInt ((algebraMap (LG M H L) E).comp (algebraMap K[X] (LG M H L))) e y →
      AwayInt ((algebraMap (LG M H L) E).comp (algebraMap (AL M H)[X] (LG M H L))) (e.map (algebraMap K (AL M H))) y :=
    fun y ⟨N, hN⟩ ↦ ⟨N, by
      rw [hmap] at hN
      refine isIntegralElem_of_comp (mapRingHom (algebraMap K (AL M H)))
        ((algebraMap (LG M H L) E).comp (algebraMap (AL M H)[X] (LG M H L))) ?_
      convert hN using 2
      rfl⟩
  obtain ⟨n, hn, a, ha, hai, m, hm⟩ := h.2 E hgen u ⟨hu.1, haway _ hu.2.1, haway _ hu.2.2⟩
  refine ⟨n, hn, a, ha, ?_, m, hm⟩
  letI : Algebra (AL M H) E := ((algebraMap (LG M H L) E).comp (algebraMap (AL M H) (LG M H L))).toAlgebra
  letI : Algebra K E := ((algebraMap (LG M H L) E).comp (algebraMap K (LG M H L))).toAlgebra
  have : IsScalarTower K (AL M H) E := IsScalarTower.of_algebraMap_eq fun c ↦ by
    show algebraMap _ E (algebraMap K (LG M H L) c) = algebraMap _ E (kgMap M H L (algebraMap K (AL M H) c))
    rw [(kgMap M H L).commutes]
  have h1 : IsIntegral (AL M H) a := by
    have : (algebraMap (LG M H L) E).comp ((algebraMap (AL M H)[X] (LG M H L)).comp C) = algebraMap (AL M H) E :=
      RingHom.ext fun c ↦ by
        show algebraMap _ E (polyMap M H L (C c)) = algebraMap _ E (kgMap M H L c); rw [polyMap_C]
    rw [this] at hai; exact hai
  have h2 : IsIntegral K a := isIntegral_trans a h1
  have : (algebraMap (LG M H L) E).comp ((algebraMap K[X] (LG M H L)).comp C) = algebraMap K E := by
    ext c; simp only [RingHom.comp_apply]
    show algebraMap (LG M H L) E (ιL M H L (C c)) = _
    rw [ιL_C]; rfl
  rw [this]; exact h2

end Field

/-! ### Codes: an element over `K'` as a polynomial in `γ` over `L` -/

section Code

variable {α : Type*} (O : COps α)

/-- A polynomial over `K`, with coefficients in `K(t)`. -/
def kfLift (c : GPoly α) : GPoly (GFrac α) := c.map fun a ↦ ([a], [O.one])

/-- `t` in `K(t)[y]/(H)`. -/
def tY : GPoly (GFrac α) := [([O.zero, O.one], [O.one])]

/-- A polynomial in `t` over `K' = K[y]/(H)`, rewritten in `K(t)[y]/(H)`. -/
def swapT (H : GPoly α) (p : GPoly (GPoly α)) : GPoly (GFrac α) :=
  VerifiedRisch.horner ((O.nmonomial []).algExt (kfLift O H)) (kfLift O) (tY O) p

/-- `q θⁱ`, for a fraction `q` of `K(t)`. -/
def elAt (n : ℕ) (q : GFrac α) (i : ℕ) : El α :=
  if GPoly.isZero O q.2 then ([O.one], []) else (q.2, mkRow n fun j ↦ if j = i then q.1 else [])

/-- **An element of `L(γ)` coded over `K'`, as the coefficients of a polynomial in `γ` over `L`.** -/
def splitEl (n : ℕ) (H : GPoly α) (u : El (GPoly α)) : List (El α) :=
  let A := (O.nmonomial []).algExt (kfLift O H)
  let iv := A.inv (swapT O H u.1)
  let m : ℕ → GPoly (GFrac α) := fun i ↦ GPoly.algRed (O.nmonomial []) (kfLift O H) (A.mul (swapT O H (ent i u.2)) iv)
  (List.range (degOf O H)).map fun l ↦
    elSum O ((List.range n).map fun i ↦ elAt O n ((m i).getD l (O.nmonomial []).zero) i)

end Code

/-- The value of `horner`. -/
lemma sem_horner_gen {α β K E : Type*} [Field K] [Differential K] [Field E] [Differential E] {O : COps α} {Q : COps β}
    (M : CField α K O) (N : CField β E Q) (f : α → β) (g : K →+* E) (hf : ∀ a, N.sem (f a) = g (M.sem a)) (τ : β)
    (p : GPoly α) : N.sem (VerifiedRisch.horner Q f τ p) = (GPoly.toPoly M p).eval₂ g (N.sem τ) := by
  induction p with
  | nil => simp [VerifiedRisch.horner, N.sem_zero]
  | cons a p ih =>
    rw [VerifiedRisch.horner, List.foldr_cons, ← VerifiedRisch.horner, N.sem_add, N.sem_mul, ih, hf, toPoly_cons, eval₂_add, eval₂_C, eval₂_mul,
      eval₂_X]

section CodeSpec

variable {α K : Type} [Field K] [Differential K] [CharZero K] {O : COps α} (M : CField α K O)
  (H : GPoly α) [Fact (Irreducible (GPoly.toPoly M H))] [Fact (GPoly.toPoly M H).Monic]
  {L : Type} [Field L] [Differential L] [CharZero L] [Algebra K L] [DifferentialAlgebra K L]
  [Fact (Irreducible ((GPoly.toPoly M H).map (algebraMap K L)))]
  [Algebra K[X] L] [IsScalarTower K K[X] L] [FaithfulSMul K[X] L] [Algebra (RatFunc K) L] [IsScalarTower K[X] (RatFunc K) L]

local notation "tp" => GPoly.toPoly M

omit [Fact (Irreducible ((GPoly.toPoly M H).map (algebraMap K L)))] in
/-- `K → K(t) → L` is `K → L`. -/
lemma algebraMap_ratFunc_L (c : K) : algebraMap (RatFunc K) L (algebraMap K (RatFunc K) c) = algebraMap K L c := by
  rw [RatFunc.algebraMap_eq_C, ← RatFunc.algebraMap_C, ← IsScalarTower.algebraMap_apply,
    IsScalarTower.algebraMap_apply K K[X] L]; rfl

variable (θ : L) (k : ℕ)

omit [Fact (Irreducible ((GPoly.toPoly M H).map (algebraMap K L)))] [Fact (Irreducible (GPoly.toPoly M H))]
  [Fact (GPoly.toPoly M H).Monic] [CharZero L] [DifferentialAlgebra K L] [CharZero K] in
lemma elAt_spec (q : GFrac α) {i : ℕ} (hi : i < k + 1) :
    ElOk M k (elAt O (k + 1) q i) ∧ esem M θ k (elAt O (k + 1) q i) = algebraMap (RatFunc K) L (GFrac.sem M q) * θ ^ i := by
  have : NzUnit K L := nzUnit_field
  unfold elAt
  split_ifs with h
  · rw [GPoly.isZero_iff M] at h
    refine ⟨⟨by simp [M.sem_one], fun j _ ↦ by simp⟩, ?_⟩
    rw [esem_zeroEl, GFrac.sem, h, map_zero, div_zero, map_zero, zero_mul]
  · rw [GPoly.isZero_iff M] at h
    have hr : ∀ j, rsem M (mkRow (k + 1) fun j ↦ if j = i then q.1 else []) j = if j = i then tp q.1 else 0 := by
      intro j
      simp only [rsem]
      rcases lt_or_ge j (k + 1) with hj | hj
      · rw [ent_mkRow _ _ hj]; split_ifs <;> simp
      · rw [ent, List.getD_eq_default _ _ (by simp [mkRow]; omega)]
        simp; omega
    refine ⟨⟨h, fun j hj ↦ by rw [hr]; simp; omega⟩, ?_⟩
    rw [esem_eq_div, ev, Finset.sum_eq_single i (fun j _ hj ↦ by simp [hr, hj]) (fun h' ↦ absurd (Finset.mem_range.2 hi) h'),
      hr, if_pos rfl, GFrac.sem, map_div₀, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]
    ring

omit [Fact (Irreducible ((GPoly.toPoly M H).map (algebraMap K L)))] [Fact (Irreducible (GPoly.toPoly M H))]
  [Fact (GPoly.toPoly M H).Monic] [CharZero L] [DifferentialAlgebra K L] [CharZero K] [Algebra (RatFunc K) L]
  [IsScalarTower K[X] (RatFunc K) L] [FaithfulSMul K[X] L] [IsScalarTower K K[X] L] in
lemma aeval_elPolyL {E : Type*} [Field E] [Algebra L E] (x : E) (S : List (El α)) :
    aeval x (elPolyL M θ k S) = ∑ l ∈ Finset.range S.length, algebraMap L E (esem M θ k (S.getD l ([], []))) * x ^ l := by
  induction S with
  | nil => simp [elPolyL]
  | cons a S ih =>
    rw [elPolyL, List.foldr_cons, ← elPolyL, map_add, map_mul, aeval_C, aeval_X, ih, List.length_cons, Finset.sum_range_succ',
      Finset.mul_sum]
    simp only [List.getD_cons_succ, List.getD_cons_zero, pow_zero, mul_one, pow_succ]
    rw [add_comm]
    congr 1
    exact Finset.sum_congr rfl fun l _ ↦ by ring

/-- `H` over `K(t)`. -/
noncomputable abbrev Hf : (RatFunc K)[X] := (tp H).map (algebraMap K (RatFunc K))

include L in
lemma irreducible_Hf : Irreducible (Hf M H) := by
  refine Monic.irreducible_of_irreducible_map (algebraMap (RatFunc K) L) _ ((Fact.out : (tp H).Monic).map _) ?_
  rw [Polynomial.map_map]
  convert (Fact.out : Irreducible ((tp H).map (algebraMap K L))) using 2
  exact RingHom.ext (algebraMap_ratFunc_L (L := L))

/-- **`splitEl` keeps the value**: `Σ γˡ Sₗ` is the element of `L(γ)` that `u` codes over `K'`. -/
theorem splitEl_spec (u : El (GPoly α)) (hu : ElOk (algM M H) k u) :
    (∀ S ∈ splitEl O (k + 1) H u, ElOk M k S) ∧
      aeval (gm M H L) (elPolyL M θ k (splitEl O (k + 1) H u)) = esem (algM M H) (thG M H L θ) k u := by
  classical
  letI : Differential (RatFunc K) := ratFuncOfDeriv (tp ([] : GPoly α))
  set M₁ := CField.nmonomial M ([] : GPoly α) with hM₁
  set H₁ := kfLift O H with hH₁d
  have hH₁ : GPoly.toPoly M₁ H₁ = (tp H).map (algebraMap K (RatFunc K)) := toPoly_map_hom M M₁ (algebraMap K (RatFunc K)) (fun a ↦ by
    show GFrac.sem M ([a], [O.one]) = _
    simp [GFrac.sem, M.sem_one, RatFunc.algebraMap_C]) H
  haveI : Fact (Irreducible (GPoly.toPoly M₁ H₁)) := ⟨hH₁ ▸ irreducible_Hf M H (L := L)⟩
  haveI : Fact (GPoly.toPoly M₁ H₁).Monic := ⟨hH₁ ▸ (Fact.out : (tp H).Monic).map _⟩
  set A₁ := algM M₁ H₁ with hA₁
  set d := dH M H with hd
  have hdeg : (GPoly.toPoly M₁ H₁).natDegree = d := by rw [hH₁, natDegree_map]
  -- `K(t)[y]/(H) → L(γ)`
  have hKL : ((algebraMap L (LG M H L)).comp (algebraMap (RatFunc K) L)).comp (algebraMap K (RatFunc K)) =
      algebraMap K (LG M H L) := RingHom.ext fun c ↦ by
    rw [RingHom.comp_apply, RingHom.comp_apply, algebraMap_ratFunc_L, ← IsScalarTower.algebraMap_apply]
  let ψ : AL M₁ H₁ →+* LG M H L := AdjoinRoot.lift ((algebraMap L (LG M H L)).comp (algebraMap (RatFunc K) L)) (gm M H L)
    (by rw [hH₁, eval₂_map, hKL]; exact aeval_gm_K M H L)
  let g : AL M H →+* AL M₁ H₁ := AdjoinRoot.lift ((AdjoinRoot.of _).comp (algebraMap K (RatFunc K))) (AdjoinRoot.root _)
    (by rw [← eval₂_map, ← hH₁]; exact AdjoinRoot.eval₂_root _)
  have hg : ∀ c, A₁.sem (kfLift O c) = g ((algM M H).sem c) := fun c ↦ by
    rw [algM_sem, algM_sem, AdjoinRoot.lift_mk, ← eval₂_map, ← AdjoinRoot.algebraMap_eq, ← aeval_def, AdjoinRoot.aeval_eq]
    congr 1
    exact toPoly_map_hom M M₁ (algebraMap K (RatFunc K)) (fun a ↦ by
      show GFrac.sem M ([a], [O.one]) = _
      simp [GFrac.sem, M.sem_one, RatFunc.algebraMap_C]) c
  have hψg : ψ.comp g = (kgMap M H L : AL M H →+* LG M H L) := by
    refine RingHom.ext fun a ↦ ?_
    obtain ⟨q, rfl⟩ := AdjoinRoot.mk_surjective a
    rw [RingHom.comp_apply, AdjoinRoot.lift_mk, hom_eval₂, AdjoinRoot.lift_root, RingHom.coe_coe, kgMap_mk, aeval_def]
    congr 1
    refine RingHom.ext fun c ↦ ?_
    rw [RingHom.comp_apply, RingHom.comp_apply, AdjoinRoot.lift_of, ← hKL]; rfl
  have hψt : ψ (A₁.sem (tY O)) = tg M H L := by
    rw [algM_sem, AdjoinRoot.lift_mk]
    simp only [tY, toPoly_cons, GPoly.toPoly_nil, mul_zero, add_zero, eval₂_C, RingHom.comp_apply]
    show algebraMap L (LG M H L) (algebraMap (RatFunc K) L (GFrac.sem M ([O.zero, O.one], [O.one]))) = _
    simp [GFrac.sem, M.sem_zero, M.sem_one, tg]
    rw [← RatFunc.algebraMap_X, ← IsScalarTower.algebraMap_apply]
  have hswap : ∀ p, ψ (A₁.sem (swapT O H p)) = polyMap M H L (GPoly.toPoly (algM M H) p) := fun p ↦ by
    rw [swapT, sem_horner_gen (algM M H) A₁ (kfLift O) g hg, hom_eval₂, hψg, hψt]; rfl
  -- the quotients
  have hden : polyMap M H L (GPoly.toPoly (algM M H) u.1) ≠ 0 := fun h0 ↦
    hu.1 ((injective_iff_map_eq_zero _).1 (polyMap_injective M H L) _ h0)
  have hd0 : A₁.sem (swapT O H u.1) ≠ 0 := fun h0 ↦ hden (by rw [← hswap, h0, map_zero])
  set m : ℕ → GPoly (GFrac α) := fun i ↦ GPoly.algRed (O.nmonomial []) H₁
    (((O.nmonomial []).algExt H₁).mul (swapT O H (ent i u.2)) (((O.nmonomial []).algExt H₁).inv (swapT O H u.1))) with hm
  have hmsem : ∀ i, ψ (A₁.sem (m i)) = polyMap M H L (rsem (algM M H) u.2 i) / polyMap M H L (GPoly.toPoly (algM M H) u.1) :=
    fun i ↦ by
      rw [hm, algM_sem_algRed, A₁.sem_mul, A₁.sem_inv, map_mul, map_inv₀, hswap, hswap, div_eq_mul_inv]; rfl
  have hmexp : ∀ i, ψ (A₁.sem (m i)) = ∑ l ∈ Finset.range d,
      algebraMap L (LG M H L) (algebraMap (RatFunc K) L (GFrac.sem M ((m i).getD l (O.nmonomial []).zero))) * gm M H L ^ l :=
    fun i ↦ by
      rw [algM_sem, ← AdjoinRoot.aeval_eq, aeval_eq_sum_range' (n := d) (by rw [← hdeg]; exact natDegree_algRed_lt M₁ H₁ _),
        map_sum]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [Algebra.smul_def, map_mul, map_pow, AdjoinRoot.algebraMap_eq, AdjoinRoot.lift_of, AdjoinRoot.lift_root,
        coeff_toPoly_sem]
      rfl
  -- the parts `Sₗ`
  set F : ℕ → El α := fun l ↦ elSum O ((List.range (k + 1)).map fun i ↦ elAt O (k + 1) ((m i).getD l (O.nmonomial []).zero) i)
    with hF
  have hdd : degOf O H = d := (natDegree_eq_degOf M H (Fact.out : (tp H).Monic).ne_zero).symm
  have hsplit : splitEl O (k + 1) H u = (List.range d).map F := by rw [← hdd]; rfl
  have hS : ∀ l, ElOk M k (F l) ∧ esem M θ k (F l) = ∑ i ∈ Finset.range (k + 1),
      algebraMap (RatFunc K) L (GFrac.sem M ((m i).getD l (O.nmonomial []).zero)) * θ ^ i := fun l ↦ by
    have hall : ∀ x ∈ (List.range (k + 1)).map fun i ↦ elAt O (k + 1) ((m i).getD l (O.nmonomial []).zero) i, ElOk M k x := by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
      exact (elAt_spec M θ k _ (List.mem_range.1 hi)).1
    obtain ⟨h1, h2⟩ := elSum_spec M θ k _ hall
    refine ⟨h1, ?_⟩
    rw [h2, List.map_map, sum_map_range]
    exact Finset.sum_congr rfl fun i hi ↦ (elAt_spec M θ k _ (Finset.mem_range.1 hi)).2
  rw [hsplit]
  refine ⟨fun S hS' ↦ ?_, ?_⟩
  · obtain ⟨l, -, rfl⟩ := List.mem_map.1 hS'
    exact (hS l).1
  rw [aeval_elPolyL, List.length_map, List.length_range]
  have hrhs : esem (algM M H) (thG M H L θ) k u = ∑ i ∈ Finset.range (k + 1), ψ (A₁.sem (m i)) * thG M H L θ ^ i := by
    rw [esem_eq_div, VerifiedRisch.R2.ev, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hmsem, div_mul_eq_mul_div]; rfl
  rw [hrhs]
  simp only [hmexp, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  rw [getD_map_lt _ _ _ 0 (by simpa using Finset.mem_range.1 hl), List.getD_eq_getElem _ _ (by simpa using Finset.mem_range.1 hl),
    List.getElem_range, (hS l).2, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_mul, map_pow]; ring

omit [CharZero K] in
/-- `LogCover` depends only on the first `r` elements. -/
lemma LogCover.congr {K E : Type} [Field K] [Field E] [Differential E] [Algebra K[X] E] {e : K[X]} {r : ℕ} {f g : ℕ → E}
    (h : LogCover K e r f) (hfg : ∀ i < r, f i = g i) : LogCover K e r g := by
  refine ⟨fun i hi ↦ hfg i hi ▸ h.1 i hi, fun E' _ _ _ _ _ hgen u hu ↦ ?_⟩
  obtain ⟨n, hn, a, ha, hai, m, hm⟩ := h.2 E' hgen u hu
  refine ⟨n, hn, a, ha, hai, m, hm.trans ?_⟩
  exact congrArg _ (Finset.prod_congr rfl fun i hi ↦ by rw [hfg i (Finset.mem_range.1 hi)])

/-- **The bridge.** Logarithms that cover the units of `L(γ)` away from `e`, coded over `K' = K(γ)`, are
logarithms `S(γ)` with `S` over `L` (`splitEl`) as `ConstCovers` asks. -/
theorem constCovers_of_lg (hHc : ∀ n, ((tp H).coeff n)′ = 0) {e : GPoly α} {us : List (El (GPoly α))}
    (hcov : Covers (algM M H) (thG M H L θ) k (liftK e) us) :
    ConstCovers M θ k e H (us.map (splitEl O (k + 1) H)) := by
  obtain ⟨hok, hlog⟩ := hcov
  refine ⟨fun S hS a ha ↦ ?_, (Fact.out : (tp H).Monic).map _, Fact.out, LG M H L, inferInstance, inferInstance, inferInstance,
    inferInstance, gm M H L, deriv_gm hHc, aeval_gm M H L, adjoin_gm M H L, ?_⟩
  · obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hS
    exact (splitEl_spec M H θ k u (hok u hu)).1 a ha
  rw [toPoly_liftK] at hlog
  rw [List.length_map]
  refine logCover_lg (hlog.congr fun i hi ↦ ?_)
  rw [getD_map_lt _ _ _ ([], []) hi, (splitEl_spec M H θ k _ (hok _ (by
    rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi))).2]

end CodeSpec

end VerifiedRisch.R2
