import VerifiedRisch.R2SSem

/-!
# The oracle at infinity meets the spec on reduced curves

`xOracle_spec_red`: `xOracle_spec_s` for a curve whose algebra `L` is reduced (a finite product
of fields), not only a field. This is the form the tower recursion needs: the inner curve of
`curvePrde` is the residue algebra `R̄` read as a curve over `k(x)`, and `R̄` is reduced but can
be reducible (`θ² = t² + 1` has `R̄ = K × K`), so the oracle one level down (`mkR`, which is
`xOracle` again) has to meet its spec on such curves.

The proof is `xOracle_spec`'s, with `resAlg_one_spec`, `ramSem_spec` and `abhyankar`, all stated
for a reduced `L`. Only `hcurve` (`CurveSpec`) remains, as in `xOracle_spec_s`.
-/

open Polynomial Differential

namespace VerifiedRisch.R2

open GPoly Ech Round2

universe u

variable {β : Type*} {K : Type u} [Field K] [Differential K] [CharZero K] (Pi : RischOps β)
  {O : COps (GFrac β)} (M : CField (GFrac β) K O)
  {L : Type u} [CommRing L] [IsReduced L] [IsArtinianRing L] [Differential L]
  [Algebra K[X] L] [FaithfulSMul K[X] L] [NzUnit K L] [Algebra K L] [IsScalarTower K K[X] L]
  {θ : L} {k : ℕ} {fs : Row (GFrac β)}
  {F : Type*} [Field F] [Algebra K[X] F] [IsFractionRing K[X] F] [Algebra F L]
  [IsScalarTower K[X] F L] [Algebra.IsSeparable F L] [FiniteDimensional F L]

local notation "tp" => GPoly.toPoly M

/-- **`xOracle` meets the oracle spec on a reduced curve**, given `curvePrde_spec` (`hcurve`);
the Abhyankar property is `abhyankar`, the semantics of the `s`-curve `ramSem_spec`. -/
theorem xOracle_spec_red (expx : Bool) (ηx : β)
    (mkR : ℕ → Row β → Ord β → List ℤ → β → List (List β) → List (List β) × List (List β))
    (exp : Bool) (η : GFrac β) {o : Ord (GFrac β)} {e : List ℤ}
    (S : Setup M θ k fs)
    (hsp : ⊤ ≤ Submodule.span F (Set.range fun i : Fin (k + 1) ↦ θ ^ (i : ℕ)))
    (hinv : invOk O (k + 1) fs ([O.one], fYRow O (k + 1) fs) = true)
    (hnb : normBasis O (k + 1) fs = some (o, e))
    (hD : ∀ p : K[X], (algebraMap K[X] L p)′ =
      algebraMap K[X] L (implicitDeriv (tp (ktW O exp η)) p))
    (hcurve : CurveSpec (K := K) Pi M (k + 1) expx ηx mkR) :
    OSpec M (k + 1) (xOracle (k + 1) Pi O exp η expx ηx mkR fs o e)
      (fun i l ↦ M.sem (((resDeriv O (k + 1) fs (ktW O exp η) o e).getD i []).getD l O.zero)) := by
  have hw := natDegree_ktW_le M exp η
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
      obtain ⟨E, hE, r, hr, A, _, _, b, hT, hred⟩ :=
        abhyankar M F S (Nat.one_le_iff_ne_zero.2 hk0) o' es exp η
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
      obtain ⟨⟨A, _, _, b, δ, hres, hone⟩, hfacts⟩ :=
        ramSem_spec (pos_of_mem_eCands ha) S hsp hinv hnb exp η hD hw hr'
      have hOS := hcurve A b δ _ _ _ _ hres hone (by simpa using hsome)
      refine ramPrde_spec ?_ hfacts
      refine OSpec_congr M _ hOS fun i hi j hj ↦ ?_
      simp only [levelZero, cc]
      rw [gdMapRange _ _ _ hi, gdMapRange _ _ _ hj]
  · exact hcurve _ N.rbarBasis _ _ _ _ _ hR h1 (by simp only [Nat.add_sub_cancel] at hp; simp [hp])

end VerifiedRisch.R2
