import VerifiedRisch.R2CoverPrimeP
import VerifiedRisch.R2CoverEnum

/-!
# All the places over `e`, of any degree

`codesOverP`: the codes and degrees of the places over the distinct monic irreducible factors of `e`
(`ResF.dedupP` of `fac e`). **`codesOverP_spec`**: they enumerate the places over `e` exactly once, with the
prime code (`CodesP`) and a residue basis of the given size (`ResB`). Distinct factors are coprime, so no
place lies over two of them.
-/

open Polynomial IsDedekindDomain

set_option linter.unusedSectionVars false

namespace VerifiedRisch.R2

open GPoly Ech

/-- The codes and degrees of the places over the factors `qs`. -/
def codesOverP {α : Type*} (O : COps α) (n : ℕ) (fac : GPoly α → List (GPoly α)) (fs : Row α) (o : Ord α)
    (qs : List (GPoly α)) : List (Idl α × ℕ) :=
  qs.flatMap (placeCodesP O n fac fs o)

variable {α K : Type*} [Field K] [Differential K] [CharZero K] {O : COps α} {M : CField α K O}
variable {L : Type*} [Field L] [Algebra K[X] L] [NoZeroSMulDivisors K[X] L] [FaithfulSMul K[X] L]
  {θ : L} {k : ℕ} {fs : Row α} (S : Setup M θ k fs) {o : Ord α} (G : Good M k o)
  (hO : ∀ x, x ∈ integralClosure K[X] L ↔ x ∈ ordOf M θ k o)
  [IsDedekindDomain (integralClosure K[X] L)] [IsFractionRing (integralClosure K[X] L) L]

local notation "Bc" => integralClosure K[X] L
local notation "tp" => GPoly.toPoly M

variable (K) in
/-- `Bc / v` has a basis of `d` elements of `Bc` over `K`. -/
def ResB (v : HeightOneSpectrum Bc) (d : ℕ) : Prop :=
  ∃ r : Fin d → Bc, (∀ x : Bc, ∃ c : Fin d → K, x - ∑ l, algebraMap K[X] Bc (C (c l)) * r l ∈ v.asIdeal) ∧
    ∀ c : Fin d → K, ∑ l, algebraMap K[X] Bc (C (c l)) * r l ∈ v.asIdeal → c = 0

variable {fac : GPoly α → List (GPoly α)}

/-- **The places over the factors `qs`**, each once, with their codes and residue bases. -/
theorem codesOverP_spec (hfac : FacCl M fac) (qs : List (GPoly α)) (hqs : ∀ q ∈ qs, (tp q).Monic ∧ Irreducible (tp q))
    (hpw : qs.Pairwise fun q q' ↦ tp q ≠ tp q') (Pv : HeightOneSpectrum Bc → Prop)
    (hPv : ∀ v, Pv v ↔ ∃ q ∈ qs, algebraMap K[X] Bc (tp q) ∈ v.asIdeal) :
    ∃ φ : Fin (codesOverP O (k + 1) fac fs o qs).length ≃ {v // Pv v},
      ∀ i, IdlOk (M := M) (k := k) ((codesOverP O (k + 1) fac fs o qs).get i).1 ∧
        CodesP S G hO ((codesOverP O (k + 1) fac fs o qs).get i).1 (φ i).1 ∧
        ResB K (φ i).1 ((codesOverP O (k + 1) fac fs o qs).get i).2 := by
  classical
  set FL := codesOverP O (k + 1) fac fs o qs with hFL
  have hblock : ∀ q ∈ qs, ∃ P : Fin (placeCodesP O (k + 1) fac fs o q).length → HeightOneSpectrum Bc,
      (∀ j, algebraMap K[X] Bc (tp q) ∈ (P j).asIdeal) ∧ Function.Injective P ∧
      (∀ v, algebraMap K[X] Bc (tp q) ∈ v.asIdeal → ∃ j, P j = v) ∧
      ∀ j, IdlOk (M := M) (k := k) ((placeCodesP O (k + 1) fac fs o q).get j).1 ∧
        CodesP S G hO ((placeCodesP O (k + 1) fac fs o q).get j).1 (P j) ∧
        ResB K (P j) ((placeCodesP O (k + 1) fac fs o q).get j).2 := by
    intro q hq
    obtain ⟨P, hX, hinj, hall, hcode, hres⟩ := placeCodesP_spec S G hO hfac (hqs q hq).1
    exact ⟨P, hX, hinj, hall, fun j ↦ ⟨(hcode j).1, (hcode j).2, hres j⟩⟩
  have hover : ∀ q ∈ qs, ∀ F ∈ placeCodesP O (k + 1) fac fs o q, ∀ v, CodesP S G hO F.1 v →
      algebraMap K[X] Bc (tp q) ∈ v.asIdeal := by
    intro q hq F hF v hv
    obtain ⟨P, hX, -, -, hcode⟩ := hblock q hq
    obtain ⟨j, rfl⟩ := List.get_of_mem hF
    rw [← (hcode j).2.1.unique S G hO hv]; exact hX j
  have hex : ∀ F ∈ FL, IdlOk (M := M) (k := k) F.1 ∧ ∃ v, Pv v ∧ CodesP S G hO F.1 v ∧ ResB K v F.2 := by
    intro F hF
    obtain ⟨q, hq, hF⟩ := List.mem_flatMap.1 hF
    obtain ⟨P, hX, -, -, hcode⟩ := hblock q hq
    obtain ⟨j, rfl⟩ := List.get_of_mem hF
    exact ⟨(hcode j).1, P j, (hPv _).2 ⟨q, hq, hX j⟩, (hcode j).2⟩
  have hsurj : ∀ v, Pv v → ∃ F ∈ FL, CodesP S G hO F.1 v := by
    intro v hv
    obtain ⟨q, hq, hqv⟩ := (hPv v).1 hv
    obtain ⟨P, -, -, hall, hcode⟩ := hblock q hq
    obtain ⟨j, rfl⟩ := hall v hqv
    exact ⟨_, List.mem_flatMap.2 ⟨q, hq, List.get_mem _ _⟩, (hcode j).2.1⟩
  have hpw' : FL.Pairwise fun F F' ↦ ∀ v v', CodesP S G hO F.1 v → CodesP S G hO F'.1 v' → v ≠ v' := by
    rw [hFL, codesOverP, List.pairwise_flatMap]
    refine ⟨fun q hq ↦ ?_, hpw.imp_of_mem fun {q q'} hq hq' hne F hF F' hF' v v' hv hv' hvv ↦ ?_⟩
    · obtain ⟨P, -, hinj, -, hcode⟩ := hblock q hq
      refine List.pairwise_iff_getElem.2 fun j j' hj hj' hlt v v' hv hv' hvv ↦ ?_
      have h1 := (hcode ⟨j, hj⟩).2.1.unique S G hO (by simpa using hv)
      have h2 := (hcode ⟨j', hj'⟩).2.1.unique S G hO (by simpa using hv')
      have := hinj (h1.trans (hvv.trans h2.symm))
      exact absurd (congrArg Fin.val this) (by simp; omega)
    · subst hvv
      have h1 := hover q hq F hF v hv
      have h2 := hover q' hq' F' hF' v hv'
      -- distinct monic irreducible factors are coprime
      have hcop : IsCoprime (tp q) (tp q') := by
        refine (EuclideanDomain.dvd_or_coprime _ _ (hqs q hq).2).resolve_left fun hd ↦ hne ?_
        obtain ⟨u, hu⟩ := hd
        have hunit := ((hqs q' hq').2.isUnit_or_isUnit hu).resolve_left (hqs q hq).2.not_isUnit
        have hu1 : u = 1 := by
          have := congrArg leadingCoeff hu
          rw [leadingCoeff_mul, (hqs q hq).1.leadingCoeff, (hqs q' hq').1.leadingCoeff, one_mul] at this
          obtain ⟨c, hc, rfl⟩ := Polynomial.isUnit_iff.1 hunit
          rw [leadingCoeff_C] at this
          rw [← this, map_one]
        rw [hu, hu1, mul_one]
      obtain ⟨a, b, hab⟩ := hcop
      have : algebraMap K[X] Bc 1 ∈ v.asIdeal := by
        rw [← hab, map_add, map_mul, map_mul]
        exact v.asIdeal.add_mem (v.asIdeal.mul_mem_left _ h1) (v.asIdeal.mul_mem_left _ h2)
      rw [map_one] at this
      exact v.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ this isUnit_one)
  choose hok hφ using fun i : Fin FL.length ↦ hex _ (List.get_mem FL i)
  let φ : Fin FL.length → {v // Pv v} := fun i ↦ ⟨(hφ i).choose, (hφ i).choose_spec.1⟩
  have hφc : ∀ i, CodesP S G hO (FL.get i).1 (φ i).1 := fun i ↦ (hφ i).choose_spec.2.1
  have hinj : Function.Injective φ := by
    intro i i' h
    by_contra hne
    rcases lt_or_gt_of_ne (fun h : i.1 = i'.1 ↦ hne (Fin.ext h)) with hlt | hlt
    · exact List.pairwise_iff_getElem.1 hpw' i i' i.2 i'.2 hlt _ _ (hφc i) (hφc i') (congrArg Subtype.val h)
    · exact List.pairwise_iff_getElem.1 hpw' i' i i'.2 i.2 hlt _ _ (hφc i') (hφc i)
        (congrArg Subtype.val h.symm)
  have hsurj' : Function.Surjective φ := by
    rintro ⟨v, hv⟩
    obtain ⟨F, hF, hFv⟩ := hsurj v hv
    obtain ⟨i, rfl⟩ := List.get_of_mem hF
    exact ⟨i, Subtype.ext ((hφc i).unique S G hO hFv)⟩
  exact ⟨Equiv.ofBijective φ ⟨hinj, hsurj'⟩, fun i ↦ ⟨hok i, hφc i, (hφ i).choose_spec.2.2⟩⟩

end VerifiedRisch.R2
