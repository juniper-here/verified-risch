import VerifiedRisch.CurveShape

/-!
# Valid branch data for a curve over a number field

`exists_valid_nf`: a curve problem over `K = ℚ[θ]/(f)` with valid shape, separable at the finite
fibres and at infinity, has valid branch data over some certified number field `ℚ[γ]/(M)`, after
the base change `θ ↦ r` along a root `r` of `f` (`embC`). The field also contains a prescribed
finite set of algebraic numbers and primitive roots of unity of every ramification index, and the
special points are distinct roots of `D · disc`.

This is RTB's `exists_valid_ext` with coefficients in `K` instead of `ℚ`. The embedding
`ι : K → ℚ̄` is `θ ↦ z` for a root `z` of `f`. The number field is taken to contain `z`, and its
preimage `r` gives the base change with `ρ ∘ embC = ι`.
-/

open Polynomial

namespace CurveNF

open CPoly Sup NFC Curves

variable (f : CPoly ℚ) [Fact (Irreducible (toPoly f))]

/-- **Valid branch data exist** for a curve over a number field. -/
theorem exists_valid_nf (P0 : CurveProb (NF f)) (hS : P0.shapeOK = true)
    {z : QB} (hz : aeval z (toPoly f) = 0)
    (hsep : ∃ (R : (NF f)[X]) (A B : (NF f)[X][X]), R ≠ 0 ∧
      Polynomial.C R = A * toB P0.Fc + B * derivative (toB P0.Fc))
    (hsepI : ∃ (R : (NF f)[X]) (A B : (NF f)[X][X]), R ≠ 0 ∧ Polynomial.C R =
      A * toB (invB P0.Fc P0.k (P0.k * P0.n)) +
        B * derivative (toB (invB P0.Fc P0.k (P0.k * P0.n)))) (extra : Finset QB) :
    ∃ M : CPoly ℚ, ∃ hM : Kron.irredQ M = true, (∀ q ∈ M, q.den = 1) ∧
      ∃ γ : QB, ∃ hγ : aeval γ (toPoly M) = 0,
      haveI : Fact (Irreducible (toPoly M)) := ⟨Kron.irredQ_sound M hM⟩
      (∀ s ∈ extra, ∃ c : NF M, rho M hγ c = s) ∧
      ∃ r : NF M, ∃ hr : aeval r (toPoly f) = 0, (rho M hγ).comp (embC f M hr) = rho f hz ∧
      ∃ (pts : List (NF M × BranchCert (NF M))) (inf : BranchCert (NF M)),
        (P0.baseChange (embC f M hr) P0.k pts inf).valid = true ∧
        (pts.map Prod.fst).Nodup ∧
        (∀ ac ∈ pts, ((toPoly (mul P0.D (discRC P0.Fc P0.n P0.k))).map (rho f hz)).eval
          (rho M hγ ac.1) = 0) ∧
        (∀ ac ∈ pts, ∃ ζF : NF M, IsPrimitiveRoot (rho M hγ ζF) ac.2.N) := by
  classical
  obtain ⟨-, ⟨hmon, hn, hk⟩, ⟨hmonI, hnI⟩, -, hQ0⟩ := shapeFacts P0 hS
  set ι : NF f →+* QB := rho f hz with hι
  obtain ⟨R, A, B, hR, hAB⟩ := hsep
  obtain ⟨RI, AI, BI, hRI, hABI⟩ := hsepI
  -- Puiseux data at every point of `ℚ̄`, and at infinity
  have hbr := fun a : QB ↦ exists_branchCert0 ((toB P0.Fc).map (mapRingHom ι)) P0.n (hmon.map _)
    (by rw [hmon.natDegree_map, hn]) (R.map ι) ((Polynomial.map_ne_zero_iff ι.injective).mpr hR)
    _ _ (bezoutMap ι _ R A B hAB) a
  choose N p0 hN hys using hbr
  choose ys _ hyscert using hys
  obtain ⟨NI, p0I, hNI, hysI⟩ := exists_branchCert0
    ((toB (invB P0.Fc P0.k (P0.k * P0.n))).map (mapRingHom ι)) P0.n (hmonI.map _)
    (by rw [hmonI.natDegree_map, hnI]) (RI.map ι)
    ((Polynomial.map_ne_zero_iff ι.injective).mpr hRI) _ _ (bezoutMap ι _ RI AI BI hABI) 0
  -- precisions above the orders of `R0` and `D` along the branches
  set ord : CPoly (NF f) → QB → ℕ := fun P a ↦
    (((toPoly P).map ι).comp (Polynomial.C a + X ^ N a)).natTrailingDegree with hord
  set pr : QB → ℕ := fun a ↦ p0 a + ord P0.R0 a + ord P0.D a + 1 with hpr
  have hpr0 : ∀ a, p0 a ≤ pr a := fun a ↦ by simp only [hpr]; omega
  set prI := p0I + NI * (P0.DWb + P0.DA + 1) + 1 with hprI
  obtain ⟨ysI, -, hysIcert⟩ := hysI prI (by omega)
  -- the special points, roots of unity, and the field containing everything
  set Z : Finset QB := ((toPoly (mul P0.D (discRC P0.Fc P0.n P0.k))).map ι).roots.toFinset with hZ
  have hζ : ∀ a : QB, ∃ ζ : QB, IsPrimitiveRoot ζ (N a) := fun a ↦ by
    have : NeZero ((N a : ℕ) : ℚ) := ⟨by exact_mod_cast (hN a).ne'⟩
    exact HasEnoughRootsOfUnity.exists_primitiveRoot QB (N a)
  choose ζq hζq using hζ
  set ysAt : QB → List (CPoly QB) := fun a ↦ ys a (pr a) (hpr0 a) with hysAt
  set S : Finset QB := insert z (Z ∪ Z.biUnion (fun a ↦ (ysAt a).flatten.toFinset) ∪
    ysI.flatten.toFinset ∪ extra ∪ Z.image ζq) with hSdef
  have mZ : ∀ a ∈ Z, a ∈ S := fun a ha ↦ by simp [hSdef, ha]
  have mY : ∀ a ∈ Z, ∀ x ∈ (ysAt a).flatten, x ∈ S := fun a ha x hx ↦ by
    simp only [hSdef, Finset.mem_insert, Finset.mem_union, Finset.mem_biUnion]
    exact Or.inr (Or.inl (Or.inl (Or.inl (Or.inr ⟨a, ha, List.mem_toFinset.mpr hx⟩))))
  have mI : ∀ x ∈ ysI.flatten, x ∈ S := fun x hx ↦ by
    simp only [hSdef, Finset.mem_insert, Finset.mem_union]
    exact Or.inr (Or.inl (Or.inl (Or.inr (List.mem_toFinset.mpr hx))))
  have mE : ∀ s ∈ extra, s ∈ S := fun s hs ↦ by simp [hSdef, hs]
  have mζ : ∀ a ∈ Z, ζq a ∈ S := fun a ha ↦ by
    simp only [hSdef, Finset.mem_insert, Finset.mem_union, Finset.mem_image]
    exact Or.inr (Or.inr ⟨a, ha, rfl⟩)
  obtain ⟨M, hM, hMint, γ, hγ, hSM⟩ := exists_nf_int S
  have : Fact (Irreducible (toPoly M)) := ⟨Kron.irredQ_sound M hM⟩
  set ψ : NF M →+* QB := rho M hγ with hψ
  set pre : QB → NF M := preOf ψ with hpredef
  have hpre : ∀ x ∈ S, ψ (pre x) = x := fun x hx ↦ preOf_spec ψ (hSM x hx)
  have hzS : z ∈ S := Finset.mem_insert_self _ _
  have hr : aeval (pre z) (toPoly f) = 0 := aeval_pre_root f M ψ hz (hpre z hzS)
  set φ := embC f M hr with hφ
  have hψφ : ψ.comp φ = ι := comp_embC f M ψ ι hr (by rw [hpre z hzS, hι, rho_gen])
  -- the certificates
  set cert : QB → BranchCert (NF M) := fun a ↦ ⟨N a, (ysAt a).map (·.map pre), pr a⟩ with hcert
  set pts : List (NF M × BranchCert (NF M)) := Z.toList.map fun a ↦ (pre a, cert a) with hpts
  set inf : BranchCert (NF M) := ⟨NI, ysI.map (·.map pre), prI⟩ with hinf
  have hmemZ : ∀ ac ∈ pts, ∃ a ∈ Z, ac = (pre a, cert a) := fun ac hac ↦ by
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hac
    exact ⟨a, Finset.mem_toList.mp ha, rfl⟩
  refine ⟨M, hM, hMint, γ, hγ, fun s hs ↦ hSM s (mE s hs), pre z, hr, hψφ, pts, inf, ?_, ?_,
    ?_, ?_⟩
  rotate_left
  · -- distinct points
    rw [hpts, List.map_map]
    refine (List.nodup_map_iff_inj_on (Finset.nodup_toList Z)).mpr fun a ha b hb h ↦ ?_
    have h' := congrArg ψ h
    simp only [Function.comp_apply] at h'
    rwa [hpre a (mZ a (Finset.mem_toList.mp ha)), hpre b (mZ b (Finset.mem_toList.mp hb))] at h'
  · -- roots of `D · disc`
    intro ac hac
    obtain ⟨a, ha, rfl⟩ := hmemZ ac hac
    show _ = 0
    rw [hpre a (mZ a ha)]
    rw [hZ, Multiset.mem_toFinset] at ha
    exact (mem_roots'.mp ha).2
  · -- roots of unity
    intro ac hac
    obtain ⟨a, ha, rfl⟩ := hmemZ ac hac
    exact ⟨pre (ζq a), by rw [hpre _ (mζ a ha)]; exact hζq a⟩
  -- validity
  have hFc : (toB (P0.Fc.map (·.map φ))).map (mapRingHom ψ) = (toB P0.Fc).map (mapRingHom ι) := by
    rw [toB_mapL, Polynomial.map_map, mapRingHom_comp, hψφ]
  have hFcI : (toB (invB (P0.Fc.map (·.map φ)) P0.k (P0.k * P0.n))).map (mapRingHom ψ) =
      (toB (invB P0.Fc P0.k (P0.k * P0.n))).map (mapRingHom ι) := by
    rw [invB_map, toB_mapL, Polynomial.map_map, mapRingHom_comp, hψφ]
  have hQφ : toPoly (mul (P0.D.map φ) (discRC (P0.Fc.map (·.map φ)) P0.n P0.k)) =
      (toPoly (mul P0.D (discRC P0.Fc P0.n P0.k))).map φ := by
    rw [CPoly.toPoly_mul, CPoly.toPoly_mul, Polynomial.map_mul, toPoly_mapHom,
      toPoly_discRC_map φ P0.Fc P0.n P0.k hmon hn hk]
  refine valid_of_shapeOK _ (shapeOK_baseChange φ P0 hS pts inf) hNI ?_ ?_ ?_ ?_ ?_
  · intro ac hac
    obtain ⟨a, ha, rfl⟩ := hmemZ ac hac
    exact hyscert a (pr a) (hpr0 a) ψ _ (pre a) _ hFc (hpre a (mZ a ha))
      (map_pre ψ pre S hpre _ (mY a ha))
  · exact hysIcert ψ _ 0 _ hFcI (map_zero ψ) (map_pre ψ pre S hpre _ mI)
  · refine coverCheck_complete _ _ (by
      show toPoly (mul (P0.D.map φ) (discRC (P0.Fc.map (·.map φ)) P0.n P0.k)) ≠ 0
      rw [hQφ]; exact (Polynomial.map_ne_zero_iff φ.injective).mpr hQ0) ψ fun a ha ↦ ?_
    change ((toPoly (mul (P0.D.map φ) (discRC (P0.Fc.map (·.map φ)) P0.n P0.k))).map ψ).eval a
      = 0 at ha
    rw [hQφ, Polynomial.map_map, hψφ] at ha
    have haZ : a ∈ Z := by
      rw [hZ, Multiset.mem_toFinset, mem_roots ((Polynomial.map_ne_zero_iff ι.injective).mpr hQ0)]
      exact ha
    exact ⟨pre a, List.mem_map.mpr ⟨(pre a, cert a), List.mem_map.mpr
      ⟨a, Finset.mem_toList.mpr haZ, rfl⟩, rfl⟩, (hpre a (mZ a haZ)).symm⟩
  · intro ac hac
    obtain ⟨a, ha, rfl⟩ := hmemZ ac hac
    obtain ⟨e1, l1, e2, l2⟩ := mu_baseChange φ ψ P0 hS pts inf (pre a) (hN a)
    rw [hψφ, hpre a (mZ a ha)] at e1 e2
    refine ⟨?_, ?_, l1, l2⟩
    · change _ < pr a
      rw [e1]; simp only [hpr, hord]; omega
    · change _ < pr a + N a
      rw [e2]; simp only [hpr, hord]; omega
  · have hinfP : (P0.baseChange φ P0.k pts inf).inf = inf := rfl
    have hsb : (P0.baseChange φ P0.k pts inf).sbInf = -((NI * P0.DWb : ℕ) : ℤ) +
        ((NI * degT (P0.baseChange φ P0.k pts inf).R0 : ℕ) : ℤ) := by
      unfold CurveProb.sbInf; rw [DWb_baseChange, hinfP]
    have hsf : (P0.baseChange φ P0.k pts inf).sfInf = -((NI * P0.DA : ℕ) : ℤ) +
        ((NI * degT (P0.baseChange φ P0.k pts inf).D : ℕ) : ℤ) := by
      unfold CurveProb.sfInf; rw [DA_baseChange, hinfP]
    rw [hsb, hsf, hinfP]
    have e1 : NI * P0.DWb ≤ prI := by rw [hprI]; nlinarith
    have e2 : NI + NI * P0.DA < prI := by rw [hprI]; nlinarith
    constructor
    · show -(-((NI * P0.DWb : ℕ) : ℤ) + _) ≤ ((prI : ℕ) : ℤ)
      push_cast; omega
    · show ((NI : ℕ) : ℤ) - (-((NI * P0.DA : ℕ) : ℤ) + _) < ((prI : ℕ) : ℤ)
      push_cast; omega

end CurveNF
