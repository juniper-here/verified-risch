import VerifiedRisch.R2CurveSol
import VerifiedRisch.R2InfWf
import VerifiedRisch.R2CurveRows
import VerifiedRisch.R2InfXSpec
import VerifiedRisch.R2AutoCompleteRed
import VerifiedRisch.R2ResAlg

/-!
# `curvePrde` meets the oracle spec (milestone H6)

`curvePrde_spec`: for `K = κ(x)` and a reduced residue algebra `A` with a found primitive element,
`curvePrde` meets `OSpec`, given the oracle `mkR` for the inner curve.
-/

set_option linter.unusedSectionVars false

open Polynomial Differential

namespace VerifiedRisch.R2

open GPoly Ech Round2

section Spec

universe u

variable {β : Type*} {Pi : RischOps β} {O : COps (GFrac β)} {κ : Type u} [Field κ]
  [Differential κ] [CharZero κ] (R : RischField κ Pi) [Differential (RatFunc κ)]
  (M : CField (GFrac β) (RatFunc κ) O)

local notation "tp" => GPoly.toPoly R.M

lemma rsem_mem_supp_of_length (R : RischField κ Pi) (n : ℕ) (r : Row β) (h : r.length ≤ n) :
    rsem R.M r ∈ supp n := fun j hj ↦ by
  show toPoly R.M (r.getD j []) = 0
  rw [List.getD_eq_default _ _ (by omega), GPoly.toPoly_nil]

/-- The coordinates of `esem z` for `θ = L Z`, through the powers of the primitive element. -/
lemma repr_esem {A : Type*} [CommRing A] [Algebra (RatFunc κ) A]
    [Algebra κ[X] A] [IsScalarTower κ[X] (RatFunc κ) A] [FaithfulSMul κ[X] A] [NzUnit κ A]
    {n : ℕ} (b : Module.Basis (Fin n) (RatFunc κ) A) {c : List (List (List (GFrac β)))}
    {one v : List (GFrac β)} (hsem : ∀ q, M.sem q = GFrac.sem R.M q) (hc : IsTable M n b c)
    (hone : ∀ l : Fin n, M.sem (one.getD l O.zero) = b.repr 1 l) (k : ℕ) (hn : n = k + 1)
    (L : GPoly β) (hL : tp L ≠ 0) (z : El β) (hz : tp z.1 ≠ 0) (i : Fin n) :
    b.repr (esem R.M (algebraMap κ[X] A (tp L) * eltB M n b v) k z) i =
      M.sem (sumA O (fun l ↦ O.mul ((ofInner n Pi O L z).getD l O.zero)
        (((powsK O n c one v).getD l []).getD i O.zero)) n) := by
  subst hn
  rw [← sum_ofInner R M hsem k L hL _ z hz, sem_sumA, map_sum, Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  rw [← eltB_powsK M (k + 1) b hc hone v l (Finset.mem_range.1 hl), ← Algebra.smul_def, map_smul,
    Finsupp.smul_apply, smul_eq_mul, M.sem_mul]
  simp [eltB, map_sum, Finsupp.single_apply]

/-- **`curvePrde` meets the oracle spec** (`CurveSpec`), given the spec of the oracle `mkR` on
every curve over `κ(x)` with a `Setup` in a reduced algebra (the inner curves are such curves:
`R̄` read as a curve over `κ(x)` can be reducible). `curvePrde_spec` below asks it of every
`fs`. -/
theorem curvePrde_spec_of (k : ℕ) (expx : Bool) (ηx : β)
    (mkR : ℕ → Row β → Ord β → List ℤ → β → List (List β) → List (List β) × List (List β))
    (hsem : ∀ q, M.sem q = GFrac.sem R.M q)
    (hconst : ∀ a : RatFunc κ, a′ = 0 → a ∈ Set.range (algebraMap κ (RatFunc κ)))
    (hDx : ∀ p : κ[X], (algebraMap κ[X] (RatFunc κ) p)′ =
      algebraMap κ[X] (RatFunc κ) (implicitDeriv (tp (ktW Pi.O expx ηx)) p))
    (hW : NoNewConst (tp (ktW Pi.O expx ηx))) (hηok : expx = true → R.ldrOk (R.M.sem ηx))
    (hmk : ∀ (A : Type u) [CommRing A] [IsReduced A] [IsArtinianRing A] [Differential A]
      [Algebra κ[X] A] [FaithfulSMul κ[X] A] [NzUnit κ A] [Algebra κ A] [IsScalarTower κ κ[X] A]
      [Algebra (RatFunc κ) A] [IsScalarTower κ[X] (RatFunc κ) A]
      [Algebra.IsSeparable (RatFunc κ) A] [FiniteDimensional (RatFunc κ) A]
      (θ : A) (fs : Row β) (o : Ord β) (e : List ℤ), Setup R.M θ k fs →
      ⊤ ≤ Submodule.span (RatFunc κ) (Set.range fun i : Fin (k + 1) ↦ θ ^ (i : ℕ)) →
      invOk Pi.O (k + 1) fs ([Pi.O.one], fYRow Pi.O (k + 1) fs) = true →
      normBasis Pi.O (k + 1) fs = some (o, e) →
      (∀ p : κ[X], (algebraMap κ[X] A p)′ =
        algebraMap κ[X] A (implicitDeriv (tp (ktW Pi.O expx ηx)) p)) →
      (∀ i < k + 1, ∀ j < k + 1,
        DegLe (tp (mat (derivMat Pi.O (k + 1) fs (ktW Pi.O expx ηx) o).2 i j))
          ((tp (derivMat Pi.O (k + 1) fs (ktW Pi.O expx ηx) o).1).natDegree + e.getD j 0 -
            e.getD i 0)) →
      OSpec R.M (k + 1) (mkR (k + 1) fs o e) (dTop (R.M.sem (ktW1 Pi.O expx ηx))
        (tp (derivMat Pi.O (k + 1) fs (ktW Pi.O expx ηx) o).1)
        (fun i j ↦ tp (mat (derivMat Pi.O (k + 1) fs (ktW Pi.O expx ηx) o).2 i j)) e)) :
    CurveSpec (K := RatFunc κ) Pi M (k + 1) expx ηx mkR := by
  intro A _ _ b δ c Rm one cand hres hone hprim
  obtain ⟨⟨v, m⟩, hp⟩ := Option.isSome_iff_exists.1 hprim
  have hc := hres.table
  let : Algebra κ[X] A :=
    ((algebraMap (RatFunc κ) A).comp (algebraMap κ[X] (RatFunc κ))).toAlgebra
  have : IsScalarTower κ[X] (RatFunc κ) A := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : Nontrivial A := ⟨⟨b ⟨0, by omega⟩, 0, b.ne_zero _⟩⟩
  have := algKX_faithful κ A
  have := Module.Finite.of_basis b
  have : IsReduced A := isReduced_of_primEltC M (k + 1) b hc hp
  have : IsArtinianRing A := isArtinian_of_tower (RatFunc κ) inferInstance
  have : NzUnit κ A := nzUnit_of_tower (K := κ) (L := A) (RatFunc κ)
  have : Algebra.IsSeparable (RatFunc κ) A := isSeparable_of_reduced (RatFunc κ) A
  let : Differential A := mkDiff A δ hres.add hres.leibniz
  set L : GPoly β := (List.range (k + 1)).foldl
    (fun l i ↦ lcmP Pi.O l (fixDen Pi (m.getD i O.zero)).2) [Pi.O.one] with hL
  set fs : Row β := (List.range (k + 1)).map (fun i ↦ GPoly.trim Pi.O (GPoly.mul Pi.O
    (GPoly.mul Pi.O (fixDen Pi (m.getD i O.zero)).1
      (GPoly.div Pi.O L (fixDen Pi (m.getD i O.zero)).2)) (gpow Pi.O L (k + 1 - i - 1)))) with hfs
  have hL0 : tp L ≠ 0 := (tp_foldl_lcm Pi (k + 1) R _
    (fun i ↦ toPoly_fixDen_snd_ne Pi R.M _)).1
  have S := inner_setup Pi (k + 1) R M b k hsem rfl hc hp L hL fs hfs
  have hsp := theta_span R M b k rfl hc hp hL0
  have hinv := inner_invOk R M b k hsem rfl hc hp L hL fs hfs
  obtain ⟨o, e, hnb, hdo, -, ⟨hlo, hso⟩, -, hlio, -⟩ := normBasis_spec (RatFunc κ) S hsp
  have hI : inner (k + 1) Pi O c cand ((k + 1) ^ 3) = some ⟨v, L, fs, o, e⟩ := by
    unfold inner
    simp only [hp]
    dsimp only [bind, Option.bind, pure]
    rw [hnb]
  rw [hI]
  have hδ : ∀ x : A, x′ = δ x := fun x ↦ rfl
  have hδ1 : δ 1 = 0 := by
    have := hres.leibniz 1 1
    rw [one_mul, mul_one] at this
    linear_combination -this
  have hδa : ∀ a : RatFunc κ, δ (algebraMap (RatFunc κ) A a) = algebraMap (RatFunc κ) A a′ := by
    intro a
    have := hres.smul a 1
    simpa [Algebra.smul_def, hδ1] using this
  have hD : ∀ p : κ[X], (algebraMap κ[X] A p)′ =
      algebraMap κ[X] A (implicitDeriv (tp (ktW Pi.O expx ηx)) p) := by
    intro p
    rw [hδ, alg_eq' (A := A), hδa, hDx, ← alg_eq']
  intro f hs π V hπ hV
  choose π0 hπ0 using fun p ↦ hconst _ (hπ p)
  have hrepr : ∀ (u : List (GFrac β)) (i : Fin (k + 1)),
      b.repr (eltB M (k + 1) b u) i = M.sem (u.getD i O.zero) := by
    intro u i
    simp [eltB, map_sum, Finsupp.single_apply]
  have heq : δ (coordElt b V) + M.sem f • coordElt b V =
      ∑ p ∈ Finset.range hs.length, π p • eltB M (k + 1) b (hs.getD p []) := by
    refine b.ext_elem fun i ↦ ?_
    rw [hres.coord_eq V (M.sem f) i]
    simp only [map_sum, map_smul, Finsupp.finsetSum_apply, Finsupp.smul_apply, hrepr,
      smul_eq_mul]
    have := hV i i.2
    rw [← Fin.sum_univ_eq_sum_range (fun j ↦ M.sem ((Rm.getD j []).getD i O.zero) * V j)]
      at this
    exact this
  have hli := powers_linearIndependent M (k + 1) b hc hp
  have hesem : ∀ u : List (GFrac β), esem R.M (algebraMap κ[X] A (tp L) * eltB M (k + 1) b v) k
      (toInner (k + 1) Pi O L (toPowers O (k + 1) c one v u)) = eltB M (k + 1) b u := by
    intro u
    rw [esem_toInner R k L hL0, eltB_toPowers M (k + 1) b hc hone v hli u,
      ← Fin.sum_univ_eq_sum_range
      (fun l ↦ algebraMap (RatFunc κ) A
        (GFrac.sem R.M ((toPowers O (k + 1) c one v u).getD l O.zero))
        * eltB M (k + 1) b v ^ l)]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Algebra.smul_def, hsem]
  have hgs : ∀ g ∈ hs.map (fun h ↦ toInner (k + 1) Pi O L (toPowers O (k + 1) c one v h)),
      ElOk R.M k g := by
    intro g hg
    obtain ⟨h, -, rfl⟩ := List.mem_map.1 hg
    refine ⟨(toInner_den R k L hL0 _).1, rsem_mem_supp_of_length R _ _ (by simp [toInner])⟩
  have hκ : ∀ a : κ, (algebraMap κ (RatFunc κ) a)′ = algebraMap κ (RatFunc κ) a′ := by
    intro a
    have := hDx (C a)
    rwa [algebraMap_C_eq, implicitDeriv_C, algebraMap_C_eq] at this
  have hπc : ∀ p, (π0 p)′ = 0 := fun p ↦ by
    apply (algebraMap κ (RatFunc κ)).injective
    rw [← hκ, hπ0, hπ, map_zero]
  have hSf : ∃ f' : GFrac β, tp f'.2 ≠ 0 ∧ (∀ gs, rdeAuto (k + 1) fs Pi (mkR (k + 1) fs o e) expx
      ηx o e f gs = rdeAuto (k + 1) fs Pi (mkR (k + 1) fs o e) expx ηx o e f' gs) ∧
      algebraMap κ[X] A (tp f'.1) * Ring.inverse (algebraMap κ[X] A (tp f'.2)) =
        algebraMap (RatFunc κ) A (M.sem f) := by
    by_cases hf : tp f.2 = 0
    · refine ⟨([], [Pi.O.one]), by simp [R.M.sem_one], fun gs ↦
        rdeAuto_zero_den (k + 1) fs Pi _ expx ηx o e f gs ((GPoly.isZero_iff R.M f.2).2 hf), ?_⟩
      rw [hsem, GFrac.sem, hf]; simp
    · refine ⟨f, hf, fun _ ↦ rfl, ?_⟩
      rw [inverse_alg hf, alg_eq' (A := A) (tp f.1), ← map_mul, hsem, GFrac.sem, div_eq_mul_inv]
  obtain ⟨f', hf', hcong, e1⟩ := hSf
  have hZ : (coordElt b V)′ + algebraMap κ[X] A (tp f'.1) *
      Ring.inverse (algebraMap κ[X] A (tp f'.2))
      * coordElt b V = ∑ m ∈ Finset.range (hs.map fun h ↦ toInner (k + 1) Pi O L
        (toPowers O (k + 1) c one v h)).length, algebraMap κ[X] A (C (π0 m)) *
        esem R.M (algebraMap κ[X] A (tp L) * eltB M (k + 1) b v) k
          ((hs.map fun h ↦ toInner (k + 1) Pi O L (toPowers O (k + 1) c one v h)).getD m
            ([], [])) := by
    have heq' : δ (coordElt b V) + algebraMap (RatFunc κ) A (M.sem f) * coordElt b V =
        ∑ p ∈ Finset.range hs.length, π p • eltB M (k + 1) b (hs.getD p []) := by
      rw [← Algebra.smul_def]; exact heq
    rw [e1, hδ, heq', List.length_map]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hm' : m < hs.length := Finset.mem_range.1 hm
    have h2 : (hs.map fun h ↦ toInner (k + 1) Pi O L (toPowers O (k + 1) c one v h)).getD m
        ([], []) = toInner (k + 1) Pi O L (toPowers O (k + 1) c one v (hs.getD m [])) := by
      rw [List.getD_eq_getElem _ _ (by simpa using hm'), List.getElem_map,
        List.getD_eq_getElem _ ([] : List (GFrac β)) hm']
    rw [h2, hesem, alg_eq' (A := A), algebraMap_C_eq, hπ0, Algebra.smul_def]
  let : Algebra κ A := ((algebraMap (RatFunc κ) A).comp (algebraMap κ (RatFunc κ))).toAlgebra
  have : IsScalarTower κ κ[X] A := IsScalarTower.of_algebraMap_eq fun a ↦ by
    change algebraMap (RatFunc κ) A (algebraMap κ (RatFunc κ) a) =
      algebraMap (RatFunc κ) A (algebraMap κ[X] (RatFunc κ) (algebraMap κ κ[X] a))
    rw [Polynomial.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply,
      RatFunc.algebraMap_C]
    rfl
  have hkey := rdeAuto_complete_nb_red R (RatFunc κ) S hsp (mkR (k + 1) fs o e) expx ηx o e hnb f'
    _ hD hW hηok hinv hgs hf' (hmk A _ fs o e S hsp hinv hnb hD) (coordElt b V) π0
    (fun m _ ↦ hπc m) hZ
  have hdet := det_ne_zero_of_li R.M hlo hso hdo hlio
  have hQ0 : tp (rdeAuto (k + 1) fs Pi (mkR (k + 1) fs o e) expx ηx o e f'
      (hs.map fun h ↦ toInner (k + 1) Pi O L (toPowers O (k + 1) c one v h))).1 ≠ 0 := by
    refine rdeAuto_fst_ne_zero R (k + 1) fs _ expx ηx o e f' _ (denH_ne_zero R.M (k + 1) o _ ?_)
    intro q hq'
    obtain ⟨g', hg', rfl⟩ := List.mem_map.1 hq'
    exact (toW_spec' (θ := algebraMap κ[X] A (tp L) * eltB M (k + 1) b v) R.M hlo hso hdo hdet g'
      (hgs g' hg')).1
  have hwf := rdeAuto_wf (k + 1) fs Pi (mkR (k + 1) fs o e) expx ηx o e f'
    (hs.map fun h ↦ toInner (k + 1) Pi O L (toPowers O (k + 1) c one v h))
  unfold AutoFindsR at hkey
  simp only [curvePrde, Prod.mk.eta, hcong]
  generalize rdeAuto (k + 1) fs Pi (mkR (k + 1) fs o e) expx ηx o e f'
    (hs.map fun h ↦ toInner (k + 1) Pi O L (toPowers O (k + 1) c one v h)) = r at hkey hQ0 hwf ⊢
  obtain ⟨y, hy, π', hπ'c, hπ'm, hyπ, hrows⟩ := hkey
  have hZ2 : algebraMap κ[X] A (tp r.1) * coordElt b V = ∑ i ∈ Finset.range (k + 1),
      algebraMap κ[X] A (polyOf R.M (r.2.ys.getD i []) π') *
        wv R.M (algebraMap κ[X] A (tp L) * eltB M (k + 1) b v) k o i := by
    rw [hy]; exact Finset.sum_congr rfl fun i hi ↦ by rw [hyπ i (Finset.mem_range.1 hi)]
  have hsum := sol_sum R _ k o hlo hdo r.1 hQ0 r.2.ys r.2.np hwf.1 π' _ hZ2
  have hz : ∀ p, tp (ofW Pi.O o (r.1, r.2.ys.map fun y ↦ y.map fun φ ↦ φ.getD p Pi.O.zero)).1
      ≠ 0 := fun p ↦ by
    simp only [ofW, GPoly.toPoly_mul]; exact mul_ne_zero hQ0 hdo
  refine ⟨fun l ↦ algebraMap κ (RatFunc κ) (π' l), fun l ↦ by rw [hκ, hπ'c, map_zero], ?_, ?_⟩
  · intro kk hkk
    simp only [List.length_map, List.length_range]
    have h1 : V kk = b.repr (coordElt b V) ⟨kk, hkk⟩ := (repr_coordElt V ⟨kk, hkk⟩).symm
    rw [h1, hsum, map_sum, Finsupp.finsetSum_apply]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    rw [getD_map_range _ _ _ (Finset.mem_range.1 hp), getD_map_range _ _ _ hkk,
      ← repr_esem R M b hsem hc hone k rfl L hL0 _ (hz p) ⟨kk, hkk⟩, alg_eq' (A := A),
      algebraMap_C_eq, ← Algebra.smul_def, map_smul, Finsupp.smul_apply, smul_eq_mul]
  · intro ρ hρ
    simp only [List.length_map, List.length_range]
    have hk' : hs.length ≤ r.2.np := by simpa using hwf.2.2
    have hπ' : ∀ q < hs.length, π q = algebraMap κ (RatFunc κ) (π' q) := fun q _ ↦ by
      rw [hπ'm q (by simpa using ‹q < hs.length›), ← hπ0]
    rcases List.mem_append.1 hρ with h | h
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 h
      exact units_sum M hs.length r.2.np p (List.mem_range.1 hp) hk' π _
        (hπ' p (List.mem_range.1 hp))
    · obtain ⟨ρ0, hρ0, rfl⟩ := List.mem_map.1 h
      have hm := (List.mem_filter.1 hρ0).1
      rw [rows_sum R M hsem ρ0 hs.length r.2.np hk' (hwf.2.1 ρ0 hm) π π' hπ', hrows ρ0 hm, map_zero]

/-- **`curvePrde` meets the oracle spec** (`CurveSpec`), given the spec of `mkR` on every curve
`fs` with a normal basis. -/
theorem curvePrde_spec (k : ℕ) (expx : Bool) (ηx : β)
    (mkR : ℕ → Row β → Ord β → List ℤ → β → List (List β) → List (List β) × List (List β))
    (hsem : ∀ q, M.sem q = GFrac.sem R.M q)
    (hconst : ∀ a : RatFunc κ, a′ = 0 → a ∈ Set.range (algebraMap κ (RatFunc κ)))
    (hDx : ∀ p : κ[X], (algebraMap κ[X] (RatFunc κ) p)′ =
      algebraMap κ[X] (RatFunc κ) (implicitDeriv (tp (ktW Pi.O expx ηx)) p))
    (hW : NoNewConst (tp (ktW Pi.O expx ηx))) (hηok : expx = true → R.ldrOk (R.M.sem ηx))
    (hmk : ∀ (fs : Row β) (o : Ord β) (e : List ℤ), normBasis Pi.O (k + 1) fs = some (o, e) →
      (∀ i < k + 1, ∀ j < k + 1,
        DegLe (tp (mat (derivMat Pi.O (k + 1) fs (ktW Pi.O expx ηx) o).2 i j))
          ((tp (derivMat Pi.O (k + 1) fs (ktW Pi.O expx ηx) o).1).natDegree + e.getD j 0 -
            e.getD i 0)) →
      OSpec R.M (k + 1) (mkR (k + 1) fs o e) (dTop (R.M.sem (ktW1 Pi.O expx ηx))
        (tp (derivMat Pi.O (k + 1) fs (ktW Pi.O expx ηx) o).1)
        (fun i j ↦ tp (mat (derivMat Pi.O (k + 1) fs (ktW Pi.O expx ηx) o).2 i j)) e)) :
    CurveSpec (K := RatFunc κ) Pi M (k + 1) expx ηx mkR :=
  curvePrde_spec_of R M k expx ηx mkR hsem hconst hDx hW hηok
    fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ fs o e _ _ _ hnb _ ↦ hmk fs o e hnb

end Spec

end VerifiedRisch.R2
