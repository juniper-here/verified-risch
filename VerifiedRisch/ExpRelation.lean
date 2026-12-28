import RischTragerBronstein.Transcendence.Schanuel
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic

/-!
# Relations between exponents, from Schanuel's conjecture

A tower of exponentials and logarithms of numbers is listed by its exponents `zs`, newest first
(`ExpTower`): for each one, `z` or `exp z` is algebraic over what the earlier ones generate.
`pivot`: if both `z` and `exp z` are algebraic over the tower, `z` is a rational combination of
the earlier exponents. `exists_relation`: so there are integers with `n z = Σ mⱼ zⱼ`, `n > 0`.

Schanuel's conjecture is a hypothesis (`RTB.Schanuel.Statement`), not an axiom.
-/

open Cardinal Set RTB.Schanuel

namespace VerifiedRisch.ExpLog

/-- Everything algebraic over `ℚ(T)`. -/
noncomputable def AC (T : Set ℂ) : IntermediateField ℚ ℂ :=
  (algebraicClosure (IntermediateField.adjoin ℚ T) ℂ).restrictScalars ℚ

lemma isAlgebraic_of_hom {K L A : Type*} [Field K] [Field L] [Field A] [Algebra K A] [Algebra L A]
    (φ : K →+* L) (h : (algebraMap L A).comp φ = algebraMap K A) {x : A} (hx : IsAlgebraic K x) :
    IsAlgebraic L x := by
  obtain ⟨p, hp0, hp⟩ := hx
  refine ⟨p.map φ, (Polynomial.map_ne_zero_iff φ.injective).2 hp0, ?_⟩
  rw [Polynomial.aeval_def, Polynomial.eval₂_map, h]
  exact hp

lemma mem_AC {T : Set ℂ} {x : ℂ} :
    x ∈ AC T ↔ IsAlgebraic (IntermediateField.adjoin ℚ T) x := mem_algebraicClosure_iff

lemma subset_AC (T : Set ℂ) : T ⊆ AC T := fun x hx ↦ mem_AC.2 <|
  isAlgebraic_algebraMap
    (⟨x, IntermediateField.subset_adjoin _ _ hx⟩ : IntermediateField.adjoin ℚ T)

lemma AC_mono {T U : Set ℂ} (h : T ⊆ U) : AC T ≤ AC U := by
  intro x hx
  rw [mem_AC] at hx ⊢
  let _ := (IntermediateField.inclusion (IntermediateField.adjoin.mono ℚ T U h)).toRingHom.toAlgebra
  have : IsScalarTower (IntermediateField.adjoin ℚ T) (IntermediateField.adjoin ℚ U) ℂ :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  exact hx.tower_top _

/-- `AC T` is algebraically closed in `ℂ`. -/
lemma AC_of_pow {T : Set ℂ} {x : ℂ} {n : ℕ} (hn : 0 < n) (h : x ^ n ∈ AC T) : x ∈ AC T := by
  rw [mem_AC] at h ⊢; exact h.of_pow hn

lemma trdeg_AC_le (T : Set ℂ) : Algebra.trdeg ℚ (AC T) ≤ #T := by
  let s : Set (AC T) := {w | (w : ℂ) ∈ T}
  have hs : #s ≤ #T := mk_le_of_injective (f := fun w : s ↦ (⟨w.1.1, w.2⟩ : T))
    fun a b h ↦ Subtype.ext (Subtype.ext (congrArg (fun t : T ↦ (t : ℂ)) h))
  have : Algebra.IsAlgebraic (Algebra.adjoin ℚ s) (AC T) := by
    rw [← IntermediateField.isAlgebraic_adjoin_iff_top]
    constructor
    intro w
    have hw := mem_AC.1 w.2
    have e : IntermediateField.adjoin ℚ T = (IntermediateField.adjoin ℚ s).map (AC T).val := by
      rw [IntermediateField.adjoin_map]; congr 1; ext x
      exact ⟨fun hx ↦ ⟨⟨x, subset_AC T hx⟩, hx, rfl⟩, by rintro ⟨y, hy, rfl⟩; exact hy⟩
    let φ : IntermediateField.adjoin ℚ T →+* IntermediateField.adjoin ℚ s :=
      ((IntermediateField.equivMap (IntermediateField.adjoin ℚ s) (AC T).val).symm.toRingEquiv.toRingHom).comp
        (IntermediateField.inclusion e.le).toRingHom
    have hφ : ∀ a, (((φ a : IntermediateField.adjoin ℚ s) : AC T) : ℂ) = a := by
      intro a
      have := (IntermediateField.equivMap (IntermediateField.adjoin ℚ s) (AC T).val).apply_symm_apply
        (IntermediateField.inclusion e.le a)
      exact congrArg Subtype.val this
    have h2 : IsAlgebraic (IntermediateField.adjoin ℚ s) (w : ℂ) :=
      isAlgebraic_of_hom φ (RingHom.ext hφ) hw
    obtain ⟨p, hp0, hp⟩ := h2
    refine ⟨p, hp0, Subtype.ext ?_⟩
    refine Eq.trans ?_ hp
    rw [Polynomial.aeval_def, Polynomial.aeval_def]
    exact Polynomial.hom_eval₂ p _ (algebraMap (AC T) ℂ) w
  exact (Algebra.IsAlgebraic.trdeg_le_cardinalMk ℚ s).trans hs

/-- Schanuel for a finite set `B` whose elements and exponentials lie in `AC T`. -/
lemma card_le (hS : Statement) {B T : Finset ℂ} (hB : LinearIndepOn ℚ id (B : Set ℂ))
    (h : ∀ b ∈ B, b ∈ AC (T : Set ℂ) ∧ Complex.exp b ∈ AC (T : Set ℂ)) : B.card ≤ T.card := by
  let z : Fin B.card → ℂ := fun i ↦ (B.equivFin.symm i : ℂ)
  have hz : LinearIndependent ℚ z := hB.comp _ B.equivFin.symm.injective
  have hle : IntermediateField.adjoin ℚ (Set.range z ∪ Set.range (Complex.exp ∘ z)) ≤
      AC (T : Set ℂ) := by
    rw [IntermediateField.adjoin_le_iff]
    rintro x (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · exact (h _ (B.equivFin.symm i).2).1
    · exact (h _ (B.equivFin.symm i).2).2
  have h1 := (hS _ z hz).trans
    ((trdeg_le_of_injective _ (IntermediateField.inclusion_injective hle)).trans
      (trdeg_AC_le _))
  simpa using h1

/-- A tower of constants: `zs` lists the exponents, newest first. For each one, `z` or `exp z` is
algebraic over what the earlier ones generate. -/
def gens (zs : List ℂ) : Set ℂ := {x | ∃ z ∈ zs, x = z ∨ x = Complex.exp z}

def ExpTower : List ℂ → Prop
  | [] => True
  | z :: zs => (z ∈ AC (gens zs) ∨ Complex.exp z ∈ AC (gens zs)) ∧ ExpTower zs

lemma gens_cons (z : ℂ) (zs : List ℂ) :
    gens (z :: zs) = {z, Complex.exp z} ∪ gens zs := by
  ext x; simp [gens]

lemma AC_le_AC {S T : Set ℂ} (h : S ⊆ AC T) : AC S ≤ AC T := by
  intro x hx
  rw [mem_AC] at hx
  have hle : IntermediateField.adjoin ℚ S ≤ AC T := IntermediateField.adjoin_le_iff.2 h
  have h2 : IsAlgebraic (algebraicClosure (IntermediateField.adjoin ℚ T) ℂ) x :=
    isAlgebraic_of_hom (L := algebraicClosure (IntermediateField.adjoin ℚ T) ℂ)
      (IntermediateField.inclusion hle).toRingHom (RingHom.ext fun _ ↦ rfl) hx
  exact mem_AC.2 (h2.restrictScalars (IntermediateField.adjoin ℚ T))

/-- `exp` of a rational combination of members of `zs` is algebraic over the exponentials. -/
lemma exp_mem_of_span {T : Set ℂ} {S : Set ℂ} (hS : ∀ s ∈ S, Complex.exp s ∈ AC T) {x : ℂ}
    (hx : x ∈ Submodule.span ℚ S) : Complex.exp x ∈ AC T := by
  induction hx using Submodule.span_induction with
  | mem s hs => exact hS s hs
  | zero => rw [Complex.exp_zero]; exact one_mem _
  | add a b _ _ ha hb => rw [Complex.exp_add]; exact mul_mem ha hb
  | smul q a _ ha =>
    refine AC_of_pow q.den_pos ?_
    rw [← Complex.exp_nat_mul]
    have : (q.den : ℂ) * (q • a) = (q.num : ℂ) * a := by
      rw [Rat.smul_def, ← mul_assoc]; congr 1
      exact_mod_cast Rat.den_mul_eq_num q
    rw [this, Complex.exp_int_mul]
    exact zpow_mem ha _

/-- The transcendence degree of a tower is at most the rank of its exponents. -/
lemma tower_basis : ∀ zs : List ℂ, ExpTower zs → ∃ B T : Finset ℂ, B.card = T.card ∧
    LinearIndepOn ℚ id (B : Set ℂ) ∧ (B : Set ℂ) ⊆ {z | z ∈ zs} ∧
    (∀ z ∈ zs, z ∈ Submodule.span ℚ (B : Set ℂ)) ∧ gens zs ⊆ AC (T : Set ℂ) := by
  classical
  intro zs
  induction zs with
  | nil => exact fun _ ↦ ⟨∅, ∅, rfl, by simp, by simp, by simp, by simp [gens]⟩
  | cons z zs ih =>
    rintro ⟨hz, ht⟩
    obtain ⟨B, T, hc, hB, hsub, hspan, hg⟩ := ih ht
    have hBg : ∀ b ∈ B, b ∈ AC (T : Set ℂ) ∧ Complex.exp b ∈ AC (T : Set ℂ) := fun b hb ↦
      ⟨hg ⟨b, hsub hb, Or.inl rfl⟩, hg ⟨b, hsub hb, Or.inr rfl⟩⟩
    have hAC := AC_le_AC hg
    by_cases hin : z ∈ Submodule.span ℚ (B : Set ℂ)
    · refine ⟨B, T, hc, hB, fun b hb ↦ List.mem_cons_of_mem _ (hsub hb), ?_, ?_⟩
      · intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        exacts [hin, hspan w hw]
      · rw [gens_cons]
        refine union_subset ?_ hg
        rintro x (rfl | rfl)
        · have : Submodule.span ℚ (B : Set ℂ) ≤ (AC (T : Set ℂ)).toSubalgebra.toSubmodule :=
            Submodule.span_le.2 fun b hb ↦ (hBg b hb).1
          exact this hin
        · exact exp_mem_of_span (fun b hb ↦ (hBg b hb).2) hin
    · have hzB : z ∉ B := fun h ↦ hin (Submodule.subset_span h)
      have key : ∀ t : ℂ, ({z, Complex.exp z} : Set ℂ) ⊆ AC (insert t (T : Set ℂ)) →
          ∃ T' : Finset ℂ, T'.card ≤ T.card + 1 ∧ gens (z :: zs) ⊆ AC (T' : Set ℂ) := fun t h ↦
        ⟨insert t T, Finset.card_insert_le _ _, by
          rw [gens_cons, Finset.coe_insert]
          exact union_subset h (hg.trans (AC_mono (subset_insert _ _)))⟩
      obtain ⟨T', hT', hg'⟩ : ∃ T' : Finset ℂ, T'.card ≤ T.card + 1 ∧
          gens (z :: zs) ⊆ AC (T' : Set ℂ) := by
        rcases hz with h | h
        · refine key (Complex.exp z) ?_
          rintro x (rfl | rfl)
          exacts [AC_mono (subset_insert _ _) (hAC h), subset_AC _ (mem_insert _ _)]
        · refine key z ?_
          rintro x (rfl | rfl)
          exacts [subset_AC _ (mem_insert _ _), AC_mono (subset_insert _ _) (hAC h)]
      obtain ⟨T'', hsub', hcard⟩ : ∃ T'' : Finset ℂ, T' ⊆ T'' ∧ T''.card = T.card + 1 :=
        Infinite.exists_superset_card_eq T' _ hT'
      refine ⟨insert z B, T'', ?_, ?_, ?_, ?_, hg'.trans (AC_mono (by exact_mod_cast hsub'))⟩
      · rw [Finset.card_insert_of_notMem hzB, hcard, hc]
      · rw [Finset.coe_insert]; exact hB.id_insert hin
      · intro b hb
        rcases Finset.mem_insert.1 hb with rfl | hb
        exacts [List.mem_cons_self, List.mem_cons_of_mem _ (hsub hb)]
      · intro w hw
        rw [Finset.coe_insert]
        rcases List.mem_cons.1 hw with rfl | hw
        exacts [Submodule.subset_span (mem_insert _ _),
          Submodule.span_mono (subset_insert _ _) (hspan w hw)]

/-- **Pivot theorem** (assuming Schanuel): if both `z` and `exp z` are algebraic over the tower,
then `z` is a rational combination of the earlier exponents. -/
theorem pivot (hS : Statement) {zs : List ℂ} (ht : ExpTower zs) {z : ℂ}
    (h1 : z ∈ AC (gens zs)) (h2 : Complex.exp z ∈ AC (gens zs)) :
    z ∈ Submodule.span ℚ {w | w ∈ zs} := by
  classical
  obtain ⟨B, T, hc, hB, hsub, -, hg⟩ := tower_basis zs ht
  by_contra hin
  have hin' : z ∉ Submodule.span ℚ (B : Set ℂ) := fun h ↦ hin (Submodule.span_mono hsub h)
  have hzB : z ∉ B := fun h ↦ hin' (Submodule.subset_span h)
  have := card_le hS (B := insert z B) (T := T) (by rw [Finset.coe_insert]; exact hB.id_insert hin')
    (fun b hb ↦ by
      rcases Finset.mem_insert.1 hb with rfl | hb
      · exact ⟨AC_le_AC hg h1, AC_le_AC hg h2⟩
      · exact ⟨hg ⟨b, hsub hb, Or.inl rfl⟩, hg ⟨b, hsub hb, Or.inr rfl⟩⟩)
  rw [Finset.card_insert_of_notMem hzB] at this
  omega

/-! ### Integer relations -/

/-- `Σ mⱼ zⱼ` over two lists. -/
def zdot (ms : List ℤ) (zs : List ℂ) : ℂ := (List.zipWith (fun (m : ℤ) z ↦ (m : ℂ) * z) ms zs).sum

lemma zdot_cons (m : ℤ) (ms : List ℤ) (z : ℂ) (zs : List ℂ) :
    zdot (m :: ms) (z :: zs) = m * z + zdot ms zs := by simp [zdot]

lemma zdot_mul (k : ℤ) (ms : List ℤ) (zs : List ℂ) :
    zdot (ms.map (k * ·)) zs = k * zdot ms zs := by
  induction ms generalizing zs with
  | nil => simp [zdot]
  | cons m ms ih =>
    cases zs with
    | nil => simp [zdot]
    | cons z zs => rw [List.map_cons, zdot_cons, zdot_cons, ih]; push_cast; ring

lemma exists_zdot_of_span (zs : List ℂ) : ∀ z ∈ Submodule.span ℚ {w | w ∈ zs},
    ∃ (n : ℕ) (ms : List ℤ), 0 < n ∧ ms.length = zs.length ∧ (n : ℂ) * z = zdot ms zs := by
  induction zs with
  | nil => intro z hz; exact ⟨1, [], one_pos, rfl, by simpa [zdot] using hz⟩
  | cons w zs ih =>
    intro z hz
    rw [show {x | x ∈ w :: zs} = insert w {x | x ∈ zs} by ext; simp, Submodule.mem_span_insert] at hz
    obtain ⟨q, y, hy, rfl⟩ := hz
    obtain ⟨n, ms, hn, hl, h⟩ := ih y hy
    refine ⟨q.den * n, (n * q.num) :: ms.map ((q.den : ℤ) * ·), Nat.mul_pos q.den_pos hn,
      by simp [hl], ?_⟩
    have hq : (q.den : ℂ) * (q : ℂ) = q.num := by exact_mod_cast Rat.den_mul_eq_num q
    rw [zdot_cons, zdot_mul, ← h, Rat.smul_def]
    push_cast
    linear_combination (n : ℂ) * w * hq

/-- **The relation the search looks for** (assuming Schanuel). -/
theorem exists_relation (hS : Statement) {zs : List ℂ} (ht : ExpTower zs) {z : ℂ}
    (h1 : z ∈ AC (gens zs)) (h2 : Complex.exp z ∈ AC (gens zs)) :
    ∃ (n : ℕ) (ms : List ℤ), 0 < n ∧ ms.length = zs.length ∧ (n : ℂ) * z = zdot ms zs :=
  exists_zdot_of_span zs z (pivot hS ht h1 h2)

/-- The exponential of an integer combination. -/
lemma exp_zdot (ms : List ℤ) (zs : List ℂ) : Complex.exp (zdot ms zs) =
    (List.zipWith (fun (m : ℤ) z ↦ Complex.exp z ^ m) ms zs).prod := by
  induction ms generalizing zs with
  | nil => simp [zdot]
  | cons m ms ih =>
    cases zs with
    | nil => simp [zdot]
    | cons z zs => rw [zdot_cons, Complex.exp_add, ih, Complex.exp_int_mul]; simp

/-- A logarithm of `1` smaller than `6` is `0`. -/
theorem eq_zero_of_exp_eq_one {s : ℂ} (h : Complex.exp s = 1) (hs : ‖s‖ < 6) : s = 0 := by
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 h
  rcases eq_or_ne n 0 with rfl | h0
  · simpa using hn
  · exfalso
    have h1 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs h0
    rw [hn] at hs
    simp only [norm_mul, Complex.norm_intCast, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_eq_abs, Complex.norm_I, mul_one, abs_of_pos Real.pi_pos] at hs
    nlinarith [Real.pi_gt_three, Real.pi_pos]

/-- A root of a nonzero polynomial with coefficients in `AC T` is in `AC T`. -/
lemma AC_of_root {T : Set ℂ} {p : Polynomial ℂ} (hp : ∀ n, p.coeff n ∈ AC T) (h0 : p ≠ 0)
    {x : ℂ} (hx : p.eval x = 0) : x ∈ AC T := by
  obtain ⟨q, rfl⟩ : ∃ q : Polynomial (AC T), q.map (algebraMap (AC T) ℂ) = p :=
    (Polynomial.mem_lifts _).1 ((Polynomial.lifts_iff_coeff_lifts _).2 fun n ↦ ⟨⟨_, hp n⟩, rfl⟩)
  have h : IsAlgebraic (algebraicClosure (IntermediateField.adjoin ℚ T) ℂ) x :=
    ⟨q, fun h ↦ h0 (by rw [show q = 0 from h]; exact Polynomial.map_zero _), by
      rw [Polynomial.eval_map] at hx; exact hx⟩
  exact mem_AC.2 (h.restrictScalars (IntermediateField.adjoin ℚ T))

end VerifiedRisch.ExpLog
