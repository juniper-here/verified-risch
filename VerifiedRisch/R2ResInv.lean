import VerifiedRisch.R2ResRoot
import VerifiedRisch.R2ResOrd

/-!
# The inverse residue ideal: a witness of its order (milestone 2, step 6e, bridge T2d, part 2)

The residue ideal `J_r = gⁿ Ō + D Ō` (`g = G − r D′`) has order `f β = ord_β D` along the
branches where `g` vanishes and `0` elsewhere (`ordIs_resIdeal`). Its inverse `(Ō : J_r)` has
every order `≥ −f β` (`mem_idInv_iff`); here is an element reaching `−f β₀` at a given branch
`β₀` without a pole elsewhere (`exists_inv_witness`): `1` when `f β₀ = 0`, else `Hⁿ/D` with
`H = D′ᵉ Q(G/D′)`, where `Q` is the residue polynomial `R` with the factor `(Z − r)` removed.
`H` vanishes at every branch above a root of `D` with another value of `G/D′` (all those values
are roots of `R`), and not at `β₀`. Evaluation at a branch (`bev`) detects positive order
(`ord_pos_iff_bev`).
-/

open Polynomial HahnSeries Curves Differential IntermediateField

namespace VerifiedRisch.R2

set_option linter.unusedSectionVars false

open GPoly Ech Round2

variable {α K : Type*} [Field K] [CharZero K] [Differential K] {O : COps α} {M : CField α K O}
variable {L : Type*} [Field L] [CharZero L] [Algebra K[X] L] [FaithfulSMul K[X] L]
  [NoZeroSMulDivisors K[X] L] [Algebra K L] [IsScalarTower K K[X] L] {θ : L} {k : ℕ}
  {fs : Row α} (S : Setup M θ k fs)
variable {K' : Type*} [Field K'] [CharZero K'] [Algebra K K']
variable (Ob : Subalgebra K[X] L)
  (hOF : ∀ x ∈ Ob, x ∈ K⟮(S.curve fs).x⟯⟮(S.curve fs).y⟯)
  (hreg : ∀ v : K⟮(S.curve fs).x⟯⟮(S.curve fs).y⟯, (v : L) ∈ Ob ↔ RegAll K' v)

/-- **Positive order is a zero of `bev`**, for nonzero elements of `Ō`. -/
lemma ord_pos_iff_bev (β : Br (S.curve fs) K') (x : Ob) (hx : toFF S Ob hOF x ≠ 0) :
    0 < β.ord (toFF S Ob hOF x) ↔ bev S Ob hOF hreg β x = 0 := by
  have h0 : 0 ≤ β.ord (toFF S Ob hOF x) := (hreg _).1 x.2 β
  rw [bev_apply]
  constructor
  · exact fun h ↦ coeff_eq_zero_of_lt_order h
  · intro h
    refine lt_of_le_of_ne h0 fun he ↦ β.emb_ne_zero hx (coeff_order_eq_zero.1 ?_)
    rw [show (β.emb (toFF S Ob hOF x)).order = 0 from he.symm]; exact h

/-- `g = 0` or `g` vanishes along `β`: a zero of `bev`. -/
lemma zero_or_pos_iff_bev (β : Br (S.curve fs) K') (x : Ob) :
    (toFF S Ob hOF x = 0 ∨ 0 < β.ord (toFF S Ob hOF x)) ↔ bev S Ob hOF hreg β x = 0 := by
  by_cases hx : toFF S Ob hOF x = 0
  · have h1 : (x : L) = 0 := congrArg Subtype.val hx
    have : x = 0 := Subtype.ext h1
    exact ⟨fun _ ↦ by rw [this, map_zero], fun _ ↦ Or.inl hx⟩
  · simp only [hx, false_or]; exact ord_pos_iff_bev S Ob hOF hreg β x hx

/-- A polynomial in `x`, as an element of the function field. -/
lemma toFF_alg (p : K[X]) : toFF S Ob hOF (algebraMap K[X] Ob p) =
    ⟨algebraMap K[X] L p, S.alg_mem fs p⟩ := rfl

/-- The homogenized value `D′ᵉ Q(G/D′)` (`e = deg Q`), an element of `Ō`. -/
noncomputable def homVal (Q : K[X]) (g d : Ob) : Ob :=
  ∑ i ∈ Finset.range (Q.natDegree + 1), C (Q.coeff i) • (g ^ i * d ^ (Q.natDegree - i))

lemma bev_homVal (β : Br (S.curve fs) K') (Q : K[X]) (g : Ob) (p : K[X])
    (hp : evA β.a p ≠ 0) :
    bev S Ob hOF hreg β (homVal Ob Q g (algebraMap K[X] Ob p)) =
      evA β.a p ^ Q.natDegree * evA (bev S Ob hOF hreg β g / evA β.a p) Q := by
  have hQ : evA (bev S Ob hOF hreg β g / evA β.a p) Q = ∑ i ∈ Finset.range (Q.natDegree + 1),
      algebraMap K K' (Q.coeff i) * (bev S Ob hOF hreg β g / evA β.a p) ^ i := by
    rw [evA, eval_eq_sum_range' (n := Q.natDegree + 1) (by rw [natDegree_map]; omega)]
    simp [coeff_map]
  rw [homVal, map_sum, hQ, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi' : i ≤ Q.natDegree := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  rw [bev_smul, map_mul, map_pow, map_pow, bev_alg, Polynomial.map_C, eval_C, div_pow]
  change _ = evA β.a p ^ Q.natDegree * _
  rw [← Nat.sub_add_cancel hi', pow_add, Nat.add_sub_cancel]
  field_simp

/-- At a root of a squarefree `P`, `P′` does not vanish. -/
lemma evA_deriv_ne {a : K'} {P : K[X]} (hc : IsCoprime P (derivative P)) (ha : evA a P = 0) :
    evA a (derivative P) ≠ 0 := by
  obtain ⟨u, v, huv⟩ := hc
  intro h
  have h2 : eval a ((u * P + v * derivative P).map (algebraMap K K')) = 1 := by rw [huv]; simp
  simp only [Polynomial.map_add, Polynomial.map_mul, eval_add, eval_mul] at h2
  rw [show eval a (P.map (algebraMap K K')) = 0 from ha,
    show eval a ((derivative P).map (algebraMap K K')) = 0 from h] at h2
  simp at h2

lemma evA_alg (a : K') (r : K) : evA a (C r) = algebraMap K K' r := by simp [evA]

variable {o : Ord α} (G : Good M k o) (hO : ∀ x, x ∈ Ob ↔ x ∈ ordOf M θ k o)

include G hO in
/-- **A witness for the order of `(Ō : J_r)` at `β₀`**: an element with order `≥ −f β` along
every finite branch and `= −f β₀` along `β₀`, where `f` gives the orders of
`J_r = gⁿ Ō + D Ō`, `g = G − r D′` (`ordIs_resIdeal`). Needs `D` squarefree, the residue
polynomial `R ≠ 0` with every branch value `G/D′` above a root of `D` a root of `R`
(`resPoly_root`), and `ord_β D ≤ N` (`D` has simple roots). -/
theorem exists_inv_witness (gl : Ob) (P : K[X]) (hP : P ≠ 0) (r : K) (R : K[X]) (hR : R ≠ 0)
    (hc : IsCoprime P (derivative P))
    (hroot : ∀ β : Br (S.curve fs) K', evA β.a P = 0 →
      evA (bev S Ob hOF hreg β gl / evA β.a (derivative P)) R = 0)
    (g d : K⟮(S.curve fs).x⟯⟮(S.curve fs).y⟯)
    (hg : g = toFF S Ob hOF (gl - algebraMap K[X] Ob (C r * derivative P)))
    (hd : d = toFF S Ob hOF (algebraMap K[X] Ob P)) (hdN : ∀ β : Br (S.curve fs) K', β.ord d ≤ β.N)
    (β0 : Br (S.curve fs) K') :
    ∃ x : K⟮(S.curve fs).x⟯⟮(S.curve fs).y⟯, x ≠ 0 ∧
      (∀ β : Br (S.curve fs) K', -(open Classical in if g = 0 ∨ 0 < β.ord g then β.ord d else 0)
        ≤ β.ord x) ∧
      β0.ord x = -(open Classical in if g = 0 ∨ 0 < β0.ord g then β0.ord d else 0) := by
  classical
  set f : Br (S.curve fs) K' → ℤ := fun β ↦ if g = 0 ∨ 0 < β.ord g then β.ord d else 0 with hf
  have hd0 : d ≠ 0 := by
    rw [hd]; intro h
    have h1 : algebraMap K[X] L P = 0 := congrArg Subtype.val h
    exact hP ((FaithfulSMul.algebraMap_injective K[X] L) (h1.trans (map_zero _).symm))
  have hdnn : ∀ β : Br (S.curve fs) K', 0 ≤ β.ord d := fun β ↦ by
    rw [hd]; exact (hreg _).1 (algebraMap K[X] Ob P).2 β
  have hfle : ∀ β, f β = β.ord d ∨ f β = 0 := fun β ↦ by
    simp only [hf]; split_ifs <;> simp
  -- `bev g = 0` exactly when `G/D′ = r` at a root of `D`
  have hbevg : ∀ β : Br (S.curve fs) K', (g = 0 ∨ 0 < β.ord g) ↔
      bev S Ob hOF hreg β gl = algebraMap K K' r * evA β.a (derivative P) := fun β ↦ by
    rw [hg, zero_or_pos_iff_bev S Ob hOF hreg β, map_sub, bev_alg, sub_eq_zero]
    simp [evA]
  have hbevd : ∀ β : Br (S.curve fs) K', 0 < β.ord d ↔ evA β.a P = 0 := fun β ↦ by
    rw [show evA β.a P = bev S Ob hOF hreg β (algebraMap K[X] Ob P) from
      (bev_alg S Ob hOF hreg β P).symm, ← ord_pos_iff_bev S Ob hOF hreg β _ (hd ▸ hd0), ← hd]
  by_cases hf0 : f β0 = 0
  · refine ⟨1, one_ne_zero, fun β ↦ ?_, ?_⟩
    · rw [β.ord_one]
      change -f β ≤ 0
      rcases hfle β with h | h <;> rw [h] <;> [exact neg_nonpos.2 (hdnn β); rfl]
    · rw [β0.ord_one]; change (0 : ℤ) = -f β0; rw [hf0, neg_zero]
  -- `β₀` lies above a root of `D`, with `G/D′ = r` there
  have hc0 : g = 0 ∨ 0 < β0.ord g := by
    by_contra h; exact hf0 (by simp only [hf, h, ↓reduceIte])
  have hfd0 : f β0 = β0.ord d := by simp only [hf, hc0, ↓reduceIte]
  have hpos0 : 0 < β0.ord d := lt_of_le_of_ne (hdnn β0) fun h ↦ hf0 (hfd0.trans h.symm)
  have hP0 := (hbevd β0).1 hpos0
  have hD'0 := evA_deriv_ne hc hP0
  have hv0 := (hbevg β0).1 hc0
  set Q := R /ₘ (X - Polynomial.C r) ^ rootMultiplicity r R with hQdef
  set H := homVal Ob Q gl (algebraMap K[X] Ob (derivative P))
  have hbevH : ∀ β : Br (S.curve fs) K', evA β.a P = 0 → bev S Ob hOF hreg β H =
      evA β.a (derivative P) ^ Q.natDegree *
        evA (bev S Ob hOF hreg β gl / evA β.a (derivative P)) Q := fun β hβ ↦
    bev_homVal S Ob hOF hreg β Q gl _ (evA_deriv_ne hc hβ)
  have hH0 : bev S Ob hOF hreg β0 H ≠ 0 := by
    rw [hbevH β0 hP0, hv0, mul_div_cancel_right₀ _ hD'0]
    refine mul_ne_zero (pow_ne_zero _ hD'0) ?_
    rw [evA, eval_map, eval₂_at_apply]
    exact (_root_.map_ne_zero _).2 (eval_divByMonic_pow_rootMultiplicity_ne_zero r hR)
  have hHne : toFF S Ob hOF H ≠ 0 := fun h ↦ hH0 (by
    have h1 : (H : L) = 0 := congrArg Subtype.val h
    rw [show H = 0 from Subtype.ext h1, map_zero])
  have hHnn : ∀ β : Br (S.curve fs) K', 0 ≤ β.ord (toFF S Ob hOF H) := fun β ↦ (hreg _).1 H.2 β
  refine ⟨toFF S Ob hOF H ^ (k + 1) / d, div_ne_zero (pow_ne_zero _ hHne) hd0, fun β ↦ ?_, ?_⟩
  · rw [β.ord_div (pow_ne_zero _ hHne) hd0, Br.ord_pow' S β]
    change -f β ≤ _
    have hH := hHnn β
    rcases hfle β with h | h
    · rw [h]; push_cast; nlinarith
    · rw [h]
      by_cases hdp : 0 < β.ord d
      swap
      · have := hdnn β; push_cast; nlinarith
      have hPa := (hbevd β).1 hdp
      have hD' := evA_deriv_ne hc hPa
      have hne : ¬ (g = 0 ∨ 0 < β.ord g) := fun hc' ↦ by
        have : f β = β.ord d := by simp only [hf, hc', ↓reduceIte]
        omega
      have hvne : bev S Ob hOF hreg β gl / evA β.a (derivative P) ≠ algebraMap K K' r :=
        fun he ↦ hne ((hbevg β).2 (by rw [← he, div_mul_cancel₀ _ hD']))
      have hQ : evA (bev S Ob hOF hreg β gl / evA β.a (derivative P)) Q = 0 := by
        have h1 := hroot β hPa
        rw [← pow_mul_divByMonic_rootMultiplicity_eq R r] at h1
        simp only [evA, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub,
          Polynomial.map_X, Polynomial.map_C, eval_mul, eval_pow, eval_sub, eval_X, eval_C] at h1
        exact (mul_eq_zero.1 h1).resolve_left (pow_ne_zero _ (sub_ne_zero.2 hvne))
      have hHz : bev S Ob hOF hreg β H = 0 := by rw [hbevH β hPa, hQ, mul_zero]
      have hHpos := (ord_pos_iff_bev S Ob hOF hreg β H hHne).2 hHz
      obtain ⟨Pm, hPm, hPmd, hPme⟩ := exists_monic_of_mem S Ob G hO H
      have hram := S.ram_le β (toFF S Ob hOF H) Pm hPm hPme hHpos
      rw [hPmd] at hram
      have := hdN β
      push_cast at hram ⊢
      linarith
  · have h0 : β0.ord (toFF S Ob hOF H) = 0 :=
      le_antisymm (not_lt.1 fun h ↦ hH0 ((ord_pos_iff_bev S Ob hOF hreg β0 H hHne).1 h))
        (hHnn β0)
    rw [β0.ord_div (pow_ne_zero _ hHne) hd0, Br.ord_pow' S β0, h0]
    change _ = -f β0
    rw [hfd0]; ring

end VerifiedRisch.R2
