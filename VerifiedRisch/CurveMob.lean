import VerifiedRisch.CurveNonTors
import RischTragerBronstein.Torsion.CertExistsFinal
import RischTragerBronstein.Torsion.SepInf

/-!
# Certificates exist for every curve problem over a number field

* `sep_of_shape`, `sepInf_of_shape`: the Bézout identities for separability at the finite
  fibres and at infinity follow from `shapeOK`, over any field of characteristic zero;
* `certExistsK_of_mobN`: a certificate for the Möbius-transformed problem gives one for the
  problem (RTB's `mobCheck` and `baseChange_mobT` after `θ ↦ r`);
* `certExistsK_of_curve`: **certificates exist** for every problem over `K = ℚ[θ]/(f)` with valid
  shape whose curve exists over `Kc`, embedded by `θ ↦ z`. The transformation `x ↦ e + 1/x` for a
  point `e` with `D(e) ≠ 0` removes the residues above infinity (`resInf_mob_eq_zero`).
-/

open Polynomial

namespace CurveNF

open CPoly Sup NFC Curves

section Sep

variable {F : Type*} [Field F] [DecidableEq F] [CharZero F]

/-- `Res(F, F_Y) ≠ 0` from the shape (`D · disc ≠ 0`). -/
lemma resultant_ne_zero_of_shape (P : CurveProb F) (hS : P.shapeOK = true) :
    resultant (toB P.Fc) (derivative (toB P.Fc)) P.n (P.n - 1) ≠ 0 := by
  obtain ⟨-, ⟨hmon, hn, hk⟩, -, hR0, -⟩ := shapeFacts P hS
  rw [← toPoly_discRC P.Fc P.n P.k hmon hn hk]
  intro h0
  apply hR0
  simp only [CurveProb.R0, toPoly_trim, CPoly.toPoly_mul, h0, zero_mul]

omit [DecidableEq F] [CharZero F] in
/-- A Bézout identity `C R = A G + B G'` with `R ≠ 0` from a non-zero resultant. -/
lemma bezout_of_resultant (G : F[X][X]) (n : ℕ) (h0 : 0 < n) (hn : G.natDegree = n)
    (hR : resultant G (derivative G) n (n - 1) ≠ 0) :
    ∃ (R : F[X]) (A B : F[X][X]), R ≠ 0 ∧ Polynomial.C R = A * G + B * derivative G := by
  obtain ⟨p, q, -, -, hpq⟩ := exists_mul_add_mul_eq_C_resultant G (derivative G)
    (m := n) (n := n - 1) (by rw [hn])
    (by have := natDegree_derivative_le G; rw [hn] at this; exact this) (Or.inl (by omega))
  exact ⟨_, p, q, hR, by rw [← hpq]; ring⟩

/-- **Separability at the finite fibres** from the shape. -/
lemma sep_of_shape (P : CurveProb F) (hS : P.shapeOK = true) :
    ∃ (R : F[X]) (A B : F[X][X]), R ≠ 0 ∧
      Polynomial.C R = A * toB P.Fc + B * derivative (toB P.Fc) :=
  bezout_of_resultant _ P.n (shapeFacts P hS).1 (shapeFacts P hS).2.1.2.1 (resultant_ne_zero_of_shape P hS)

/-- **Separability at infinity** from the shape. -/
lemma sepInf_of_shape (P : CurveProb F) (hS : P.shapeOK = true) :
    ∃ (R : F[X]) (A B : F[X][X]), R ≠ 0 ∧ Polynomial.C R =
      A * toB (invB P.Fc P.k (P.k * P.n)) + B * derivative (toB (invB P.Fc P.k (P.k * P.n))) := by
  obtain ⟨h1, ⟨hmon, hn, -⟩, ⟨hmonI, hnI⟩, -, -⟩ := shapeFacts P hS
  have hS' := hS
  simp only [CurveProb.shapeOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range, Bool.not_eq_true'] at hS'
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨-, -⟩, -⟩, -⟩, -⟩, h6⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := hS'
  have hInv : InvOK P.k (P.k * P.n) 0 P.Fc := fun j hj ↦ by
    have := h6 j hj; rw [zero_add]; omega
  exact bezout_of_resultant _ P.n h1 hnI
    (resultant_invB_ne_zero P.Fc P.n P.k hmon hn hInv hmonI hnI (resultant_ne_zero_of_shape P hS))

end Sep

variable (f : CPoly ℚ) [Fact (Irreducible (toPoly f))]

/-- **Certificates through the Möbius option**, over `K`. -/
theorem certExistsK_of_mobN (P0 : CurveProb (NF f)) (e : NF f) (k₀ DA k' : ℕ)
    (hF : invOKb k₀ (k₀ * P0.n) (shiftB P0.Fc e) = true)
    (hA : invOKb k₀ DA (shiftB P0.A e) = true)
    (hl : (compC P0.D (shiftC e 1)).length ≤ P0.D.length - 1 + 1) (hDA : P0.D.length - 1 ≤ DA + 2)
    (h : CertExistsKN f (P0.mobT e k₀ DA k' [] ⟨1, [], 0⟩)) : CertExistsK f P0 := by
  obtain ⟨M, hM, r, hr, pts, inf, ws, twps, h⟩ := h
  have : Fact (Irreducible (toPoly M)) := ⟨Kron.irredQ_sound M hM⟩
  set φ := embC f M hr
  refine ⟨⟨⟨M, hM⟩, r, (pts, inf, ws, twps, some (φ e, k₀, DA, k'))⟩, ?_⟩
  have hr0 : EllQuad.evalQK f r = 0 := by rw [EllQuad.evalQK_eq]; exact hr
  unfold CertK.run
  simp only [hr0, ↓reduceDIte]
  have hm := mobCheck_baseChange φ P0 e k₀ DA k' [] ⟨1, [], 0⟩ pts inf hF hA hl hDA
  have hb := baseChange_mobT φ P0 e k₀ DA k' [] ⟨1, [], 0⟩ pts inf [] ⟨1, [], 0⟩
  change (if mobCheck (P0.baseChange φ P0.k [] ⟨1, [], 0⟩)
      ((P0.baseChange φ P0.k [] ⟨1, [], 0⟩).mobT (φ e) k₀ DA k' pts inf) (φ e) k₀ DA = true then
      decideLogTP (redAtM M) ((P0.baseChange φ P0.k [] ⟨1, [], 0⟩).mobT (φ e) k₀ DA k' pts inf)
        ws [] twps else none).isSome = true
  rw [hm, hb]
  simp only [↓reduceIte]
  exact h

section Final

variable {Kc E : Type*} [Field Kc] [Field E] [Algebra Kc E] [CharZero Kc] [IsAlgClosed Kc]

/-- **Certificates exist** for every problem over `K` with valid shape whose curve exists over
`Kc`, with `K` embedded by `θ ↦ z` followed by `ℚ̄ → Kc`. -/
theorem certExistsK_of_curve (P0 : CurveProb (NF f)) (hS : P0.shapeOK = true)
    {z : QB} (hz : aeval z (toPoly f) = 0) (S : CurveData Kc E)
    (hSF : S.F = (toB P0.Fc).map (mapRingHom ((liftK (Kc := Kc)).comp (rho f hz)))) :
    CertExistsK f P0 := by
  classical
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap Kc E).injective
  set ιc : NF f →+* Kc := (liftK (Kc := Kc)).comp (rho f hz) with hιc
  have hS' := hS
  simp only [CurveProb.shapeOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range, Bool.not_eq_true'] at hS'
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, -⟩, -⟩, h6⟩, h7⟩, -⟩, -⟩, h10⟩, h11⟩ := hS'
  have hD0 : toPoly P0.D ≠ 0 := fun h0 ↦ by
    rw [← trim_eq_nil_iff] at h0; rw [h0] at h10; simp at h10
  -- the point of the transformation
  obtain ⟨e, he⟩ : ∃ e : NF f, (toPoly P0.D).eval e ≠ 0 := by
    have : CharZero (NF f) := ιc.charZero
    have : Infinite (NF f) := Infinite.of_injective (Nat.cast : ℕ → NF f) Nat.cast_injective
    by_contra hall
    push Not at hall
    exact hD0 (Polynomial.eq_zero_of_infinite_isRoot _
      (Set.infinite_univ.mono fun x _ ↦ hall x))
  set n := P0.n with hn
  set k := P0.k with hk
  set DA := P0.DA + P0.D.length with hDAdef
  set P0m := P0.mobT e k DA (k * n) [] ⟨1, [], 0⟩ with hP0m
  -- the conditions of the Möbius check
  have hF : invOKb k (k * n) (shiftB P0.Fc e) = true := by
    refine List.all_eq_true.mpr fun j hj ↦ decide_eq_true ?_
    have hj' : j < P0.Fc.length := by simpa [shiftB] using List.mem_range.mp hj
    rw [shiftB_getD]
    have := h6 j hj'
    have := length_compC_shiftC_le e (P0.Fc.getD j [])
    omega
  have hA : invOKb k DA (shiftB P0.A e) = true := by
    refine List.all_eq_true.mpr fun j hj ↦ decide_eq_true ?_
    have hj' : j < P0.A.length := by simpa [shiftB] using List.mem_range.mp hj
    rw [shiftB_getD]
    have := h11 j hj'
    have := length_compC_shiftC_le e (P0.A.getD j [])
    omega
  have hl : (compC P0.D (shiftC e 1)).length ≤ P0.D.length - 1 + 1 :=
    (length_compC_shiftC_le e P0.D).trans (by omega)
  have hDA : P0.D.length - 1 ≤ DA + 2 := by omega
  -- the transformed curve
  obtain ⟨hmon', hn', -⟩ := mobFc_monic P0 hS e
  obtain ⟨hmon, hnF, -⟩ := shape_monic P0.Fc P0.n P0.k h2 h3 h7
  have hSn : S.F.natDegree = n := by rw [hSF, hmon.natDegree_map, hnF]
  set c : Kc := ιc e with hc
  have hFs : shiftP S.F c = (shiftP (toB P0.Fc) e).map (mapRingHom ιc) := by
    rw [hSF, shiftP_map]
  have hInvF : InvOK k (k * n) 0 (shiftB P0.Fc e) := invOKb_spec hF
  have hG : invP (shiftP S.F c) k (k * n) =
      (toB (invB (shiftB P0.Fc e) k (k * n))).map (mapRingHom ιc) := by
    rw [hFs, ← invP_map, ← toB_shiftB, ← toB_invB _ _ _ hInvF]
  have hGm : (invP (shiftP S.F c) k (k * n)).Monic := by rw [hG]; exact hmon'.map _
  have hGn : (invP (shiftP S.F c) k (k * n)).natDegree = S.F.natDegree := by
    rw [hG, hmon'.natDegree_map, hSn]; exact hn'
  have hM : ∀ i ≤ (shiftP S.F c).natDegree,
      ((shiftP S.F c).coeff i).natDegree + k * i ≤ k * n := by
    intro i hi
    have hb := invBound_of_invOK _ _ _ hInvF i (by
      rw [toB_shiftB]
      refine le_trans hi ?_
      rw [hFs]; exact natDegree_map_le)
    rw [hFs, coeff_map, ← toB_shiftB, coe_mapRingHom]
    have h2 := natDegree_map_le (f := ιc) (p := (toB (shiftB P0.Fc e)).coeff i)
    omega
  set S' := mobCurve S c k (k * n) hM hGm hGn with hS'
  have hS'F : S'.F = (toB P0m.Fc).map (mapRingHom ιc) := hG
  -- the transformed problem has valid shape
  have hres : resultant (toB (invB (shiftB P0.Fc e) P0.k (P0.k * P0.n)))
      (derivative (toB (invB (shiftB P0.Fc e) P0.k (P0.k * P0.n)))) P0.n (P0.n - 1) ≠ 0 := by
    intro h0
    apply S'.discR_ne_zero
    have hdeg : S'.F.natDegree = n := by
      show (invP (shiftP S.F c) k (k * n)).natDegree = n
      rw [hGn, hSn]
    rw [CurveData.discR, hdeg, show S'.F = _ from hG, ← resultant_map_deriv]
    exact (congrArg _ h0).trans (map_zero _)
  have hSm : P0m.shapeOK = true := mobT_shapeOK P0 hS e DA [] ⟨1, [], 0⟩ hres
  -- no residues above infinity
  have hinf0 : ∀ (M : CPoly ℚ) (hM : Kron.irredQ M = true),
      haveI : Fact (Irreducible (toPoly M)) := ⟨Kron.irredQ_sound M hM⟩
      ∀ (r : NF M) (hr : aeval r (toPoly f) = 0) (pts : List (NF M × BranchCert (NF M)))
        (inf : BranchCert (NF M)), (P0m.baseChange (embC f M hr) P0m.k pts inf).valid = true →
        ∀ wt ∈ inf.ys, (P0m.baseChange (embC f M hr) P0m.k pts inf).resInf wt = 0 := by
    intro M hM
    have : Fact (Irreducible (toPoly M)) := ⟨Kron.irredQ_sound M hM⟩
    intro r hr pts inf hvalid wt hwt
    set φ := embC f M hr with hφ
    obtain ⟨ψ, hψ⟩ := exists_lift_comp f M ιc hr
    set P := P0.baseChange φ P0.k [] ⟨1, [], 0⟩ with hP
    have hSFP : S.F = (toB P.Fc).map (mapRingHom ψ) := by
      rw [hSF, hP, CurveProb.baseChange, toB_mapL, Polynomial.map_map, mapRingHom_comp, hψ]
    have hmob := mobCheck_baseChange φ P0 e k DA (k * n) [] ⟨1, [], 0⟩ pts inf hF hA hl hDA
    rw [baseChange_mobT φ P0 e k DA (k * n) [] ⟨1, [], 0⟩ pts inf [] ⟨1, [], 0⟩] at hmob
    have hV' := (P0m.baseChange φ P0m.k pts inf).valid_spec hvalid
    refine resInf_mob_eq_zero S P _ ψ hSFP (φ e) k DA hmob hV' ?_ wt hwt
    show (toPoly (P0.D.map φ)).eval (φ e) ≠ 0
    rw [toPoly_mapHom, eval_map, eval₂_at_apply]
    exact fun h ↦ he (φ.injective (by rw [h, map_zero]))
  exact certExistsK_of_mobN f P0 e k DA (k * n) hF hA hl hDA
    (certExistsK_of_inf0 f P0m hSm hz (sep_of_shape P0m hSm) (sepInf_of_shape P0m hSm) S' hS'F
      hinf0)

end Final

end CurveNF
