import VerifiedRisch.R2ResIdealSpec
import VerifiedRisch.R2Ramif

/-!
# Orders of the residue ideal (milestone 2, step 6e, bridge T2c, part 2)

`ordIs_sup_mulOb`: along a finite branch, `a Ō + b Ō` has order `min(ord a, ord b)` (when `Ō` is
the ring of functions with no finite pole). With `fracI_resIdeal`, the residue ideal
`J_r = gᵏ Ō + D Ō` (`g = G − r D′`) has order `min(k ord g, ord D)`.
-/

open Polynomial HahnSeries Curves Differential IntermediateField

namespace VerifiedRisch.R2

set_option linter.unusedSectionVars false

open GPoly Ech Round2

variable {α K : Type*} [Field K] [CharZero K] [Differential K] {O : COps α} {M : CField α K O}
variable {L : Type*} [Field L] [CharZero L] [Algebra K[X] L] [FaithfulSMul K[X] L]
  [NoZeroSMulDivisors K[X] L] [Algebra K L] [IsScalarTower K K[X] L] {θ : L} {k : ℕ}
  {fs : Row α} (S : Setup M θ k fs)
variable {K' : Type*} [Field K'] [Algebra K K']
variable (Ob : Subalgebra K[X] L)

include S in
/-- A nonzero element of `a Ō` has order at least `ord a`. -/
lemma ord_ge_of_mulOb (hOF : ∀ x ∈ Ob, x ∈ K⟮(S.curve fs).x⟯⟮(S.curve fs).y⟯)
    (hreg : ∀ v : K⟮(S.curve fs).x⟯⟮(S.curve fs).y⟯, (v : L) ∈ Ob ↔ RegAll K' v)
    (β : Br (S.curve fs) K') {a : K⟮(S.curve fs).x⟯⟮(S.curve fs).y⟯} (ha : a ≠ 0)
    {z : K⟮(S.curve fs).x⟯⟮(S.curve fs).y⟯}
    (hz : (z : L) ∈ mulOb Ob (a : L)) (hz0 : z ≠ 0) : β.ord a ≤ β.ord z := by
  obtain ⟨u, hu, hzu⟩ := (mem_mulOb Ob).1 hz
  set u' : K⟮(S.curve fs).x⟯⟮(S.curve fs).y⟯ := ⟨u, hOF u hu⟩
  have hzu' : z = a * u' := Subtype.ext hzu
  have hu0 : u' ≠ 0 := right_ne_zero_of_mul (hzu' ▸ hz0)
  rw [hzu', β.ord_mul ha hu0]
  have := (hreg u').1 hu β
  omega

include S in
/-- **`a Ō + b Ō` has order `min(ord a, ord b)`.** -/
theorem ordIs_sup_mulOb (hOF : ∀ x ∈ Ob, x ∈ K⟮(S.curve fs).x⟯⟮(S.curve fs).y⟯)
    (hreg : ∀ v : K⟮(S.curve fs).x⟯⟮(S.curve fs).y⟯, (v : L) ∈ Ob ↔ RegAll K' v)
    (β : Br (S.curve fs) K') {a b : K⟮(S.curve fs).x⟯⟮(S.curve fs).y⟯} (ha : a ≠ 0) (hb : b ≠ 0) :
    OrdIs S β (mulOb Ob (a : L) ⊔ mulOb Ob (b : L)) (min (β.ord a) (β.ord b)) := by
  refine ⟨fun z hz hz0 ↦ ?_, ?_⟩
  · obtain ⟨p, hp, q, hq, hpq⟩ := Submodule.mem_sup.1 hz
    obtain ⟨u, hu, rfl⟩ := (mem_mulOb Ob).1 hp
    obtain ⟨v, hv, rfl⟩ := (mem_mulOb Ob).1 hq
    set p' : K⟮(S.curve fs).x⟯⟮(S.curve fs).y⟯ := a * ⟨u, hOF u hu⟩
    set q' : K⟮(S.curve fs).x⟯⟮(S.curve fs).y⟯ := b * ⟨v, hOF v hv⟩
    have hz' : z = p' + q' := Subtype.ext hpq.symm
    have hp' : (p' : L) ∈ mulOb Ob (a : L) := (mem_mulOb Ob).2 ⟨u, hu, rfl⟩
    have hq' : (q' : L) ∈ mulOb Ob (b : L) := (mem_mulOb Ob).2 ⟨v, hv, rfl⟩
    rw [hz'] at hz0 ⊢
    by_cases hp0 : p' = 0
    · rw [hp0, zero_add] at hz0 ⊢
      exact le_trans (min_le_right _ _) (ord_ge_of_mulOb S Ob hOF hreg β hb hq' hz0)
    by_cases hq0 : q' = 0
    · rw [hq0, add_zero] at hz0 ⊢
      exact le_trans (min_le_left _ _) (ord_ge_of_mulOb S Ob hOF hreg β ha hp' hp0)
    exact le_trans (min_le_min (ord_ge_of_mulOb S Ob hOF hreg β ha hp' hp0)
      (ord_ge_of_mulOb S Ob hOF hreg β hb hq' hq0)) (β.ord_add hz0)
  · rcases le_total (β.ord a) (β.ord b) with h | h
    · exact ⟨a, Submodule.mem_sup_left ((mem_mulOb Ob).2 ⟨1, one_mem _, (mul_one _).symm⟩), ha,
        (min_eq_left h).symm⟩
    · exact ⟨b, Submodule.mem_sup_right ((mem_mulOb Ob).2 ⟨1, one_mem _, (mul_one _).symm⟩), hb,
        (min_eq_right h).symm⟩

/-- **Ramification is at most the degree**, for an element integral over `K[t]` with a monic
equation of degree `n`. -/
theorem Setup.ram_le [CharZero K'] (β : Br (S.curve fs) K')
    (v : K⟮(S.curve fs).x⟯⟮(S.curve fs).y⟯) (P : K[X][X]) (hP : P.Monic)
    (hev : aeval (v : L) P = 0) (hv : 0 < β.ord v) : (β.N : ℤ) ≤ P.natDegree * β.ord v := by
  classical
  exact β.ram_le v P hP ((map_aeval_t P _).trans hev) hv

variable {o : Ord α} (G : Good M k o) (hO : ∀ x, x ∈ Ob ↔ x ∈ ordOf M θ k o)

include S G hO in
/-- **Cayley–Hamilton**: every element of `Ō` is a root of a monic polynomial of degree
`k + 1` over `K[t]`. -/
lemma exists_monic_of_mem (x : Ob) :
    ∃ P : K[X][X], P.Monic ∧ P.natDegree = k + 1 ∧ aeval (x : L) P = 0 := by
  have := Module.Free.of_basis (obasis S G Ob hO)
  have := Module.Finite.of_basis (obasis S G Ob hO)
  set f := Algebra.lmul K[X] Ob x
  refine ⟨f.charpoly, f.charpoly_monic, ?_, ?_⟩
  · rw [LinearMap.charpoly_natDegree, Module.finrank_eq_card_basis (obasis S G Ob hO),
      Fintype.card_fin]
  · have h := LinearMap.aeval_self_charpoly f
    have h1 : aeval x f.charpoly = 0 := by
      have := congrArg (fun g : Module.End K[X] Ob ↦ g 1) h
      simp only [f] at this
      rw [Polynomial.aeval_algHom_apply (Algebra.lmul K[X] Ob) x] at this
      simpa [f] using this
    rw [← Polynomial.aeval_subalgebra_coe, h1, Subalgebra.coe_zero]

lemma Br.ord_pow' (β : Br (S.curve fs) K') (v : K⟮(S.curve fs).x⟯⟮(S.curve fs).y⟯) (n : ℕ) :
    β.ord (v ^ n) = n * β.ord v := by
  rw [Br.ord, Br.ord, map_pow, order_pow, nsmul_eq_mul]

lemma mulOb_zero : mulOb Ob (0 : L) = ⊥ := by
  ext z; simp only [mem_mulOb, zero_mul, Submodule.mem_bot]
  exact ⟨fun ⟨_, _, h⟩ ↦ h, fun h ↦ ⟨0, zero_mem _, h⟩⟩

include S in
/-- **The orders of the residue ideal**: `gʲ⁺¹ Ō + D Ō` has order `min((j + 1) ord g, ord D)`,
and order `ord D` when `g = 0`. -/
theorem ordIs_resIdeal_min (hOF : ∀ x ∈ Ob, x ∈ K⟮(S.curve fs).x⟯⟮(S.curve fs).y⟯)
    (hreg : ∀ v : K⟮(S.curve fs).x⟯⟮(S.curve fs).y⟯, (v : L) ∈ Ob ↔ RegAll K' v)
    (β : Br (S.curve fs) K') {g d : K⟮(S.curve fs).x⟯⟮(S.curve fs).y⟯} (hd : d ≠ 0) (j : ℕ) :
    OrdIs S β (mulOb Ob ((g : L) ^ (j + 1)) ⊔ mulOb Ob (d : L))
      (open Classical in if g = 0 then β.ord d else min ((j + 1 : ℕ) * β.ord g) (β.ord d)) := by
  split_ifs with hg
  · rw [hg, ZeroMemClass.coe_zero, zero_pow (Nat.succ_ne_zero j), mulOb_zero, bot_sup_eq,
      ← sup_idem (mulOb Ob (d : L)), ← min_self (β.ord d)]
    exact ordIs_sup_mulOb S Ob hOF hreg β hd hd
  · rw [← Br.ord_pow' S β g (j + 1)]
    exact ordIs_sup_mulOb S Ob hOF hreg β (a := g ^ (j + 1)) (pow_ne_zero _ hg) hd

include G hO in
/-- **The orders of the residue ideal, at `k = n`**: if `g, D ∈ Ō` and `ord_β D ≤ N` (`D` has at
most a simple zero below `β`), then `gⁿ Ō + D Ō` has order `ord_β D` where `g` vanishes and `0`
elsewhere (the ramification bound `Setup.ram_le` makes `n ord_β g ≥ N` once `g` vanishes). -/
theorem ordIs_resIdeal [CharZero K'] (hOF : ∀ x ∈ Ob, x ∈ K⟮(S.curve fs).x⟯⟮(S.curve fs).y⟯)
    (hreg : ∀ v : K⟮(S.curve fs).x⟯⟮(S.curve fs).y⟯, (v : L) ∈ Ob ↔ RegAll K' v)
    (β : Br (S.curve fs) K') {g d : K⟮(S.curve fs).x⟯⟮(S.curve fs).y⟯} (hgO : (g : L) ∈ Ob)
    (hdO : (d : L) ∈ Ob) (hd : d ≠ 0) (hdN : β.ord d ≤ β.N) :
    OrdIs S β (mulOb Ob ((g : L) ^ (k + 1)) ⊔ mulOb Ob (d : L))
      (open Classical in if g = 0 ∨ 0 < β.ord g then β.ord d else 0) := by
  classical
  have h := ordIs_resIdeal_min S Ob hOF hreg β (g := g) hd k
  by_cases hg : g = 0
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hg)] at h
    rwa [ite_eq_left_of_eq_true _ _ (eq_true (Or.inl hg))]
  have hg0 : 0 ≤ β.ord g := (hreg g).1 hgO β
  have hd0 : 0 ≤ β.ord d := (hreg d).1 hdO β
  simp only [hg, ↓reduceIte, false_or] at h ⊢
  split_ifs with hpos
  · obtain ⟨P, hP, hPd, hPe⟩ := exists_monic_of_mem S Ob G hO ⟨g, hgO⟩
    have := S.ram_le β g P hP hPe hpos
    rw [hPd] at this
    rwa [min_eq_right (by push_cast at this ⊢; omega)] at h
  · rwa [show β.ord g = 0 by omega, mul_zero, min_eq_left hd0] at h

end VerifiedRisch.R2
