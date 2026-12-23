import VerifiedRisch.R2InfOne
import VerifiedRisch.R2InfRam
import VerifiedRisch.R2RamSpec

/-!
# The oracle at infinity over `k(x)` meets the spec (W7)

`xOracle_spec`: for the geometric `R̄` of a curve with a `Setup`, `xOracle` meets `OSpec`, given

* `hcurve` (`CurveSpec`): `curvePrde` meets `OSpec` on any residue algebra with a primitive
  element found (this is `curvePrde_spec`, not proved yet; it needs `IsResAlg` only, and a
  found primitive element instead of `IsReduced`, whose converse is not in the library);
* `hab`: the Abhyankar property (`AbhyankarProp`, proved as `R2AbhPlug.abhyankar`), for `1 ≤ k` only: for `n = k + 1 = 1`, `eCands 1` is
  empty, but `R̄` is one-dimensional, hence reduced, so the primitive element of the `t`-curve
  itself is found (`isReduced_of_basis_one`);
* `hSsem` (`RamSem`): the semantics of the `s`-curve of a found ramified `E`, which for a
  reducible `s`-curve needs the `Setup` of the `s`-curve (not available).

The unramified branch uses `resAlg_one_spec`; the ramified one `ramPrde_spec` (`R2RamSpec`).
-/

open Polynomial Differential

namespace VerifiedRisch.R2

open GPoly Ech Round2

universe u

variable {β : Type*} {K : Type u} [Field K] [Differential K] (Pi : RischOps β)
  {O : COps (GFrac β)} (M : CField (GFrac β) K O) (n : ℕ)

/-- **`curvePrde` meets the oracle spec on every residue algebra** with a found primitive
element (`cand` the candidates). -/
def CurveSpec (expx : Bool) (ηx : β)
    (mkR : ℕ → Row β → Ord β → List ℤ → β → List (List β) → List (List β) × List (List β)) :
    Prop :=
  ∀ (A : Type u) [CommRing A] [Algebra K A] (b : Module.Basis (Fin n) K A) (δ : A → A)
    (c : List (List (List (GFrac β)))) (R : List (List (GFrac β))) (one : List (GFrac β))
    (cand : List (List (GFrac β))),
    IsResAlg M n b δ c R → (∀ l : Fin n, M.sem (one.getD l O.zero) = b.repr 1 l) →
    (primEltC n O c cand (n ^ 3)).isSome →
    OSpec M n (curvePrde n Pi O expx ηx mkR c one (inner n Pi O c cand (n ^ 3)))
      (fun i k ↦ M.sem ((R.getD i []).getD k O.zero))

/-- **The Abhyankar property**: some `E ∈ eCands n` has an `s`-curve whose residue algebra is
reduced. -/
def AbhyankarProp (fs : Row (GFrac β)) (o : Ord (GFrac β)) (e : List ℤ) (exp : Bool)
    (η : GFrac β) : Prop :=
  ∃ E ∈ eCands n, ∃ r, ramData O n fs exp η o e E = some r ∧
    ∃ (A : Type u) (_ : CommRing A) (_ : Algebra K A) (b : Module.Basis (Fin n) K A),
      IsTable M n b (resTableG O n r.fsS r.oS r.eS) ∧ IsReduced A

omit [Differential K] in
/-- A `K`-algebra with a basis of one element is reduced (it is `K`). -/
lemma isReduced_of_basis_one {A : Type*} [CommRing A] [Algebra K A] (b : Module.Basis (Fin 1) K A) :
    IsReduced A := by
  have hnt : Nontrivial A := by
    by_contra h
    rw [not_nontrivial_iff_subsingleton] at h
    exact b.linearIndependent.ne_zero 0 (Subsingleton.elim _ _)
  have hsurj : Function.Surjective (algebraMap K A) := by
    intro x
    have h1 : (1 : A) = b.repr 1 0 • b 0 := by
      conv_lhs => rw [← b.sum_repr 1]
      simp
    have hx : x = b.repr x 0 • b 0 := by
      conv_lhs => rw [← b.sum_repr x]
      simp
    have hc : b.repr 1 0 ≠ 0 := fun h0 ↦ one_ne_zero (h1.trans (by rw [h0, zero_smul]))
    generalize b.repr 1 0 = c at h1 hc
    generalize b.repr x 0 = a at hx
    refine ⟨a * c⁻¹, ?_⟩
    rw [Algebra.algebraMap_eq_smul_one]
    conv_lhs => rw [h1]
    rw [smul_smul, mul_assoc, inv_mul_cancel₀ hc, mul_one]
    exact hx.symm
  refine ⟨fun x ⟨m, hm⟩ ↦ ?_⟩
  obtain ⟨c, rfl⟩ := hsurj x
  rw [← map_pow] at hm
  have := (map_eq_zero_iff _ (algebraMap K A).injective).1 hm
  rw [pow_eq_zero_iff'] at this
  rw [this.1, map_zero]

/-- The level-`0` matrix of the derivation's levels. -/
def levelZero (C : List (List (List (GFrac β)))) : List (List (GFrac β)) :=
  (List.range n).map fun j ↦ (List.range n).map fun l ↦ ((C.getD j []).getD l []).getD 0 O.zero

/-- **The semantics of the `s`-curve** of `E`: its residue algebra, with the derivation of
level `0`, and the coordinate facts of `R̄` in it (`d` the matrix of `R̄`'s derivation). -/
def RamSem (E : ℕ) (r : RamData (GFrac β)) (d : ℕ → ℕ → K) : Prop :=
  (∃ (A : Type u) (_ : CommRing A) (_ : Algebra K A) (b : Module.Basis (Fin n) K A)
      (δ : A → A), IsResAlg M n b δ (resTableG O n r.fsS r.oS r.eS) (levelZero (O := O) n r.C) ∧
      ∀ l : Fin n, M.sem ((resOne O n r.oS r.eS).getD l O.zero) = b.repr 1 l) ∧
    RamFacts M n E d r.iota r.C r.w1E

lemma OSpec_congr {p : GFrac β → List (List (GFrac β)) → List (List (GFrac β)) ×
    List (List (GFrac β))} {d d' : ℕ → ℕ → K} (h : OSpec M n p d)
    (hd : ∀ i < n, ∀ k < n, d i k = d' i k) : OSpec M n p d' := by
  intro f hs π V hπ hV
  refine h f hs π V hπ fun k hk ↦ ?_
  rw [Finset.sum_congr rfl fun i hi ↦ by rw [hd i (Finset.mem_range.1 hi) k hk]]
  exact hV k hk

section Geometric

variable [CharZero K] {L : Type u} [Field L] [Differential L] [Algebra K[X] L]
  [FaithfulSMul K[X] L] [NoZeroSMulDivisors K[X] L] [Algebra K L] [IsScalarTower K K[X] L]
  {θ : L} {k : ℕ} {fs : Row (GFrac β)}
  {F : Type*} [Field F] [Algebra K[X] F] [IsFractionRing K[X] F] [Algebra F L]
  [IsScalarTower K[X] F L] [Algebra.IsSeparable F L] [FiniteDimensional F L]

local notation "tp" => GPoly.toPoly M

/-- **`xOracle` meets the oracle spec** for the geometric `R̄` (`d` the matrix of its
derivation), given `curvePrde_spec` (`hcurve`), the Abhyankar property (`hab`, proved as `abhyankar`) and the semantics of
the `s`-curve (`hSsem`). -/
theorem xOracle_spec (expx : Bool) (ηx : β)
    (mkR : ℕ → Row β → Ord β → List ℤ → β → List (List β) → List (List β) × List (List β))
    (exp : Bool) (η : GFrac β) {o : Ord (GFrac β)} {e : List ℤ}
    (S : Setup M θ k fs)
    (hsp : ⊤ ≤ Submodule.span F (Set.range fun i : Fin (k + 1) ↦ θ ^ (i : ℕ)))
    (hinv : invOk O (k + 1) fs ([O.one], fYRow O (k + 1) fs) = true)
    (hnb : normBasis O (k + 1) fs = some (o, e))
    (hD : ∀ p : K[X], (algebraMap K[X] L p)′ =
      algebraMap K[X] L (implicitDeriv (tp (ktW O exp η)) p))
    (hw : (tp (ktW O exp η)).natDegree ≤ 1)
    (hcurve : CurveSpec (K := K) Pi M (k + 1) expx ηx mkR)
    (hab : 1 ≤ k → AbhyankarProp (K := K) M (k + 1) fs o e exp η)
    (hSsem : ∀ E ∈ eCands (k + 1), ∀ r, ramData O (k + 1) fs exp η o e E = some r →
      (primEltC (k + 1) O (resTableG O (k + 1) r.fsS r.oS r.eS)
        ((List.range (k + 1 - 1)).map fun i ↦ resTheta (k + 1) O r.oS r.eS (i + 1))
        ((k + 1) ^ 3)).isSome →
      RamSem (K := K) M (k + 1) E r
        (fun i l ↦ M.sem (((resDeriv O (k + 1) fs (ktW O exp η) o e).getD i []).getD l O.zero))) :
    OSpec M (k + 1) (xOracle (k + 1) Pi O exp η expx ηx mkR fs o e)
      (fun i l ↦ M.sem (((resDeriv O (k + 1) fs (ktW O exp η) o e).getD i []).getD l O.zero)) := by
  obtain ⟨o', es, hN, N, hR, h1⟩ := resAlg_one_spec S hsp hinv (ktW O exp η) hD hw
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (hN.symm.trans hnb))
  unfold xOracle
  dsimp only
  rcases hp : primEltC (k + 1) O (resTableG O (k + 1) fs o' es)
    ((List.range (k + 1 - 1)).map fun i ↦ resTheta (k + 1) O o' es (i + 1)) ((k + 1) ^ 3)
    with _ | v
  · by_cases hk0 : k = 0
    · exfalso
      subst hk0
      have : IsReduced (RBar K L) := isReduced_of_basis_one N.rbarBasis
      have : Module.Finite K (RBar K L) := Module.Finite.of_basis N.rbarBasis
      have hs := primEltC_isSome M (0 + 1) N.rbarBasis _ hR.table
        ((List.range (0 + 1 - 1)).map fun i ↦ resTheta (0 + 1) O o' es (i + 1))
      rw [hp] at hs
      exact absurd hs (by simp)
    rcases hf : (eCands (k + 1)).findSome? fun E ↦ (ramData O (k + 1) fs exp η o' es E).bind
        fun r ↦ (primEltC (k + 1) O (resTableG O (k + 1) r.fsS r.oS r.eS)
          ((List.range (k + 1 - 1)).map fun i ↦ resTheta (k + 1) O r.oS r.eS (i + 1))
          ((k + 1) ^ 3)).map fun _ ↦ (E, r, resTableG O (k + 1) r.fsS r.oS r.eS)
      with _ | ⟨E, r0, cS0⟩
    · exfalso
      obtain ⟨E, hE, r, hr, A, _, _, b, hT, hred⟩ := hab (Nat.one_le_iff_ne_zero.2 hk0)
      have : Module.Finite K A := Module.Finite.of_basis b
      have hs := primEltC_isSome M (k + 1) b _ hT
        ((List.range (k + 1 - 1)).map fun i ↦ resTheta (k + 1) O r.oS r.eS (i + 1))
      have := (List.findSome?_eq_none_iff.1 hf) E hE
      simp only [hr, Option.bind_some, Option.map_eq_none_iff] at this
      rw [this] at hs
      exact absurd hs (by simp)
    · obtain ⟨l1, a, l2, hl, hfa, -⟩ := List.findSome?_eq_some_iff.1 hf
      have ha : a ∈ eCands (k + 1) := by rw [hl]; simp
      simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq] at hfa
      obtain ⟨r, hr', p, hpr, rfl, rfl, rfl⟩ := hfa
      have hsome : (primEltC (k + 1) O (resTableG O (k + 1) r.fsS r.oS r.eS)
          ((List.range (k + 1 - 1)).map fun i ↦ resTheta (k + 1) O r.oS r.eS (i + 1))
          ((k + 1) ^ 3)).isSome = true := by rw [hpr]; rfl
      obtain ⟨⟨A, _, _, b, δ, hres, hone⟩, hfacts⟩ := hSsem a ha r hr' hsome
      have hOS := hcurve A b δ _ _ _ _ hres hone (by simpa using hsome)
      refine ramPrde_spec ?_ hfacts
      refine OSpec_congr M _ hOS fun i hi j hj ↦ ?_
      simp only [levelZero, cc]
      rw [gdMapRange _ _ _ hi, gdMapRange _ _ _ hj]
  · exact hcurve _ N.rbarBasis _ _ _ _ _ hR h1 (by simp only [Nat.add_sub_cancel] at hp; simp [hp])

end Geometric

end VerifiedRisch.R2
