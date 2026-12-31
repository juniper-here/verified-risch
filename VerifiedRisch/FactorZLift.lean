import RischTragerBronstein.Computable.BigPrime
import RischTragerBronstein.Computable.QuickFactor
import Mathlib.NumberTheory.MahlerMeasure

/-!
# Irreducible over `ℤ`, by factors modulo a power of a small prime

Zassenhaus' method. `F` is monic with integral coefficients, `F ≡ ∏ gᵢ (mod p ^ k)`, and the `gᵢ` are irreducible and different modulo `p`. A monic divisor
`G` of `F` is the product of some of the `gᵢ` modulo `p`, and then also modulo `p ^ k`, since factors that are coprime modulo `p` have only one lift
(`hensel_unique`). Its coefficients are at most `2 ^ n ∑ |Fⱼ|` (Mignotte's bound, from Mathlib), so if `p ^ k` is larger than twice that, `G` is the
symmetric representative of the product, and `irrL` tests all of these. The cost is that of arithmetic with coefficients of the size of `F`, where the test
with one large prime needs powers modulo a prime of that size.
-/

open Polynomial CPoly

namespace VerifiedRisch.Lift

/-! ### Polynomials modulo `m` -/

/-- The reduction modulo `m`. -/
noncomputable abbrev md (m : ℕ) : ℤ[X] →+* (ZMod m)[X] := mapRingHom (Int.castRingHom (ZMod m))

lemma md_eq_iff {m : ℕ} {P Q : ℤ[X]} : md m P = md m Q ↔ C (m : ℤ) ∣ P - Q := by
  rw [C_dvd_iff_dvd_coeff, Polynomial.ext_iff]
  refine forall_congr' fun i ↦ ?_
  simp only [coe_mapRingHom, coeff_map, eq_intCast, coeff_sub]
  rw [eq_comm, ZMod.intCast_eq_intCast_iff_dvd_sub]

lemma md_eq_zero_iff {m : ℕ} {P : ℤ[X]} : md m P = 0 ↔ C (m : ℤ) ∣ P := by
  simpa using md_eq_iff (m := m) (P := P) (Q := 0)

/-- **Coprime factors have one lift.** -/
theorem hensel_unique {p : ℕ} [Fact p.Prime] {k : ℕ} {G H G' H' : ℤ[X]} (mG : G.Monic) (mG' : G'.Monic) (h : md (p ^ k) (G * H) = md (p ^ k) (G' * H'))
    (hG : md p G = md p G') (hH : md p H = md p H') (hc : IsCoprime (md p G) (md p H)) : md (p ^ k) G = md (p ^ k) G' := by
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have key : ∀ j, j + 1 ≤ k → C ((p ^ (j + 1) : ℕ) : ℤ) ∣ G - G' ∧ C ((p ^ (j + 1) : ℕ) : ℤ) ∣ H - H' := by
    intro j
    induction j with
    | zero => intro _; simpa using ⟨md_eq_iff.1 hG, md_eq_iff.1 hH⟩
    | succ j ih =>
      intro hj
      obtain ⟨⟨A, hA⟩, B, hB⟩ := ih (by omega)
      have h1 : C ((p ^ (j + 2) : ℕ) : ℤ) ∣ G * H - G' * H' := by
        refine dvd_trans (map_dvd C ?_) (md_eq_iff.1 h)
        exact_mod_cast pow_dvd_pow p hj
      have e : G * H - G' * H' = C ((p ^ (j + 1) : ℕ) : ℤ) * (A * H + G' * B) := by linear_combination H * hA + G' * hB
      have e2 : C ((p ^ (j + 2) : ℕ) : ℤ) = C ((p ^ (j + 1) : ℕ) : ℤ) * C (p : ℤ) := by rw [← C_mul]; congr 1
      rw [e, e2] at h1
      have h2 : C (p : ℤ) ∣ A * H + G' * B := (mul_dvd_mul_iff_left (by simpa using hp0)).1 h1
      have h3 := md_eq_zero_iff.2 h2
      rw [map_add, map_mul, map_mul, ← hG] at h3
      have h4 : md p G ∣ md p A * md p H := ⟨-md p B, by linear_combination h3⟩
      have h5 : md p G ∣ md p A := hc.dvd_of_dvd_mul_right h4
      have hdeg : A = 0 ∨ A.natDegree < G.natDegree ∨ G = 1 := by
        by_cases hA0 : A = 0
        · exact .inl hA0
        by_cases hG1 : G = 1
        · exact .inr (.inr hG1)
        refine .inr (.inl ?_)
        have hd : G.natDegree = G'.natDegree := by
          have h6 := congrArg natDegree hG
          simp only [coe_mapRingHom] at h6
          rwa [mG.natDegree_map, mG'.natDegree_map] at h6
        have h7 : (G - G').degree < G.degree :=
          degree_sub_lt_left (by rw [degree_eq_natDegree mG.ne_zero, degree_eq_natDegree mG'.ne_zero, hd]) mG.ne_zero (by rw [mG.leadingCoeff, mG'.leadingCoeff])
        rw [hA, degree_C_mul (by exact_mod_cast pow_ne_zero _ (Fact.out : p.Prime).ne_zero)] at h7
        exact natDegree_lt_natDegree hA0 h7
      have hA' : md p A = 0 := by
        rcases hdeg with h0 | h0 | h0
        · rw [h0, map_zero]
        · refine eq_zero_of_dvd_of_natDegree_lt h5 ?_
          simp only [coe_mapRingHom]
          rw [mG.natDegree_map]
          exact natDegree_map_le.trans_lt h0
        · have h8 : G' = 1 := by
            have h6 := congrArg natDegree hG
            simp only [coe_mapRingHom] at h6
            rw [mG.natDegree_map, mG'.natDegree_map, h0, natDegree_one] at h6
            exact mG'.natDegree_eq_zero.1 h6.symm
          rw [h0, h8, sub_self, eq_comm, mul_eq_zero] at hA
          rcases hA with hA | hA
          · exact absurd hA (by simpa using hp0)
          · rw [hA, map_zero]
      have hB' : md p B = 0 := by
        rw [hA', zero_mul, zero_add, mul_eq_zero] at h3
        refine h3.resolve_left ?_
        simp only [coe_mapRingHom]
        exact (mG.map _).ne_zero
      obtain ⟨A', rfl⟩ := md_eq_zero_iff.1 hA'
      obtain ⟨B', rfl⟩ := md_eq_zero_iff.1 hB'
      refine ⟨⟨A', ?_⟩, B', ?_⟩
      · rw [hA, show j + 1 + 1 = j + 2 from rfl, e2]; ring
      · rw [hB, show j + 1 + 1 = j + 2 from rfl, e2]; ring
  rcases k with - | k
  · exact md_eq_iff.2 (by simp)
  · exact md_eq_iff.2 (key k le_rfl).1

/-! ### The test -/

/-- Reduced coefficients. -/
def red (m : ℕ) (a : CPoly ℤ) : CPoly ℤ := a.map (· % (m : ℤ))

/-- Modulo `p`. -/
def cd (p : ℕ) (a : CPoly ℤ) : CPoly (ZMod p) := a.map (Int.castRingHom (ZMod p))

/-- The sum of the `|Fⱼ|`. -/
def size1 (F : CPoly ℤ) : ℕ := (F.map Int.natAbs).sum

/-- `t` holds for the product of each part of `gs` with `a`, reduced, whose degree with that of `a`, `d`, is at most `b`. -/
def parts (m b : ℕ) (t : CPoly ℤ → ℕ → Bool) : List (CPoly ℤ) → CPoly ℤ → ℕ → Bool
  | [], a, d => t a d
  | g :: gs, a, d => parts m b t gs a d && (b < d + (g.length - 1) || parts m b t gs (red m (CPoly.mul g a)) (d + (g.length - 1)))

/-- The symmetric representative `c` of `a` modulo `m` is no divisor of `F`: it has a coefficient above the bound `B`, or division has a remainder. -/
def noDiv (m B : ℕ) (F : CPoly ℤ) (a : CPoly ℤ) : Bool :=
  let c := a.map (Int.bmod · m)
  c.any (fun x ↦ decide (B < x.natAbs)) || !isZero (divMod (F.map ((↑) : ℤ → ℚ)) (c.map ((↑) : ℤ → ℚ))).2

/-- **The test**: `F` is monic of positive degree and squarefree modulo `p`, `F ≡ ∏ gs (mod p ^ k)` with `gs` monic and irreducible modulo `p`, `p ^ k` is
large, and no part of `gs` lifts to a divisor of `F`. -/
def irrL (p k : ℕ) (gs : List (CPoly ℤ)) (F : CPoly ℤ) : Bool :=
  if hp : p.Prime then
    haveI : Fact p.Prime := ⟨hp⟩
    let m := p ^ k
    let B := 2 ^ (F.length - 1) * size1 F
    let f := cd p F
    F.getLast? == some 1 && decide (2 ≤ F.length) && decide ((CPoly.trim (CPoly.egcd f (CPoly.deriv f)).1).length = 1) && decide (2 * B < m) &&
      gs.all (fun g ↦ g.getLast? == some 1 && BigPrime.irrChk p (cd p g)) &&
      (CPoly.sub (gs.foldr (fun g a ↦ red m (CPoly.mul g a)) [1]) F).all (fun x ↦ decide ((m : ℤ) ∣ x)) &&
      parts m ((F.length - 1) / 2) (fun a d ↦ d = 0 || noDiv m B F a) gs [1] 0
  else false

lemma md_red (m : ℕ) (a : CPoly ℤ) : md m (toPoly (red m a)) = md m (toPoly a) := by
  simp only [coe_mapRingHom]
  rw [← DegCert.toPoly_mapL, ← DegCert.toPoly_mapL, red, List.map_map]
  congr 1
  refine List.map_congr_left fun x _ ↦ ?_
  simp

lemma md_all {m : ℕ} {a b : CPoly ℤ} (h : (CPoly.sub a b).all (fun x ↦ decide ((m : ℤ) ∣ x)) = true) : md m (toPoly a) = md m (toPoly b) := by
  refine md_eq_iff.2 (C_dvd_iff_dvd_coeff _ _ |>.2 fun i ↦ ?_)
  rw [← toPoly_sub, coeff_toPoly, List.getD_eq_getElem?_getD]
  rcases h1 : (CPoly.sub a b)[i]? with - | x
  · simp
  · exact of_decide_eq_true (List.all_eq_true.1 h x (List.mem_of_getElem? h1))

lemma parts_sound {m b : ℕ} {t : CPoly ℤ → ℕ → Bool} : ∀ {gs : List (CPoly ℤ)} {a : CPoly ℤ} {d : ℕ}, parts m b t gs a d = true →
    ∀ S : List (CPoly ℤ), S.Sublist gs → d + (S.map fun g ↦ g.length - 1).sum ≤ b →
    ∃ a', t a' (d + (S.map fun g ↦ g.length - 1).sum) = true ∧ md m (toPoly a') = md m ((S.map toPoly).prod * toPoly a) := by
  intro gs
  induction gs with
  | nil =>
    intro a d h S hS _
    obtain rfl := List.sublist_nil.1 hS
    exact ⟨a, by simpa [parts] using h, by simp⟩
  | cons g gs ih =>
    intro a d h S hS hb
    rw [parts, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
    rcases List.sublist_cons_iff.1 hS with hS | ⟨S, rfl, hS1⟩
    · exact ih h.1 S hS hb
    · rw [List.map_cons, List.sum_cons, ← add_assoc] at hb ⊢
      obtain ⟨a', h1, h2⟩ := ih (h.2.resolve_left (by omega)) S hS1 hb
      refine ⟨a', h1, ?_⟩
      rw [h2, map_mul, md_red, toPoly_mul, List.map_cons, List.prod_cons, map_mul, map_mul, map_mul]
      ring

lemma size1_sum {F : CPoly ℤ} (hF : F ≠ []) : ((toPoly F).map (Int.castRingHom ℂ)).mahlerMeasure ≤ size1 F := by
  refine (mahlerMeasure_le_sum_norm_coeff _).trans ?_
  have key : ∀ F : CPoly ℤ, ∑ i ∈ Finset.range F.length, (|(F.getD i 0 : ℤ)| : ℝ) = size1 F := by
    intro F
    induction F with
    | nil => simp [size1]
    | cons a F ih =>
      rw [List.length_cons, Finset.sum_range_succ']
      simp only [List.getD_cons_succ, List.getD_cons_zero, ih, size1, List.map_cons, List.sum_cons]
      push_cast [Nat.cast_natAbs]; ring
  rw [← key, sum_over_range' _ (fun _ ↦ norm_zero) F.length]
  · refine le_of_eq (Finset.sum_congr rfl fun i _ ↦ ?_)
    rw [coeff_map, coeff_toPoly]; simp
  · exact Nat.lt_of_lt_of_le (Nat.lt_succ_of_le natDegree_map_le) (by
      have := DegCert.natDegree_toPoly_lt F
      have := List.length_pos_iff.2 hF
      omega)

/-- **A polynomial that passes is irreducible**, over `ℤ`. -/
theorem irrL_sound {p k : ℕ} {gs : List (CPoly ℤ)} {F : CPoly ℤ} (h : irrL p k gs F = true) : (toPoly F).Monic ∧ Irreducible (toPoly F) := by
  unfold irrL at h
  split_ifs at h with hp
  have : Fact p.Prime := ⟨hp⟩
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true (l := gs)] at h
  obtain ⟨⟨⟨⟨⟨⟨hlast, h2⟩, hsq⟩, hB⟩, hgs⟩, hprod⟩, hparts⟩ := h
  have mon : ∀ g : CPoly ℤ, g.getLast? = some 1 → (toPoly g).Monic ∧ (toPoly g).natDegree = g.length - 1 := fun g hg ↦ by
    obtain ⟨l, rfl⟩ := List.getLast?_eq_some_iff.1 hg
    have hp : toPoly (l ++ [1]) = X ^ l.length + toPoly l := by
      clear hg
      induction l with
      | nil => simp [toPoly_cons]
      | cons a l ih => rw [List.cons_append, toPoly_cons, ih, toPoly_cons, List.length_cons]; ring
    have hdl : (toPoly l).degree < (l.length : WithBot ℕ) := by
      rw [degree_lt_iff_coeff_zero]; intro m hm; rw [coeff_toPoly, List.getD_eq_default _ _ hm]
    refine ⟨by rw [hp]; exact monic_X_pow_add hdl, ?_⟩
    rw [hp, natDegree_add_eq_left_of_degree_lt (by rw [degree_X_pow]; exact hdl), natDegree_X_pow]; simp
  obtain ⟨mF, dF⟩ := mon F hlast
  have hcd : ∀ g, toPoly (cd p g) = md p (toPoly g) := fun g ↦ DegCert.toPoly_mapL _ _
  refine ⟨mF, (mF.irreducible_iff_lt_natDegree_lt fun h1 ↦ ?_).2 fun q mq hq hqF ↦ ?_⟩
  · rw [h1, natDegree_one] at dF; omega
  obtain ⟨H, hH⟩ := hqF
  have mH : H.Monic := mq.of_mul_monic_left (hH ▸ mF)
  rw [Finset.mem_Ioc, dF] at hq
  -- the factorisation modulo `p ^ k`
  have h3 : md (p ^ k) (gs.map toPoly).prod = md (p ^ k) (toPoly F) := by
    rw [← md_all hprod]
    clear * -
    induction gs with
    | nil => simp [toPoly_cons]
    | cons g gs ih => rw [List.map_cons, List.prod_cons, List.foldr_cons, md_red, toPoly_mul, map_mul, map_mul, ih]
  have hk : k ≠ 0 := by rintro rfl; simp at hB; have : 0 < size1 F := Nat.pos_of_ne_zero fun h0 ↦ ?_; · omega
                        have h1 := size1_sum (F := F) (by rintro rfl; simp at h2)
                        rw [h0, Nat.cast_zero] at h1
                        exact absurd ((one_le_mahlerMeasure_of_ne_zero mF.ne_zero).trans h1) (by norm_num)
  have h4 : md p (gs.map toPoly).prod = md p (toPoly F) :=
    md_eq_iff.2 (dvd_trans (map_dvd C (by exact_mod_cast dvd_pow_self p hk)) (md_eq_iff.1 h3))
  -- the part of `q`
  have h5 : md p (toPoly F) = md p q * md p H := by rw [hH, map_mul]
  have hprod' : md p (gs.map toPoly).prod = ((gs.map (cd p)).map toPoly).prod := by
    rw [map_list_prod, List.map_map, List.map_map]; exact congrArg _ (List.map_congr_left fun g _ ↦ (hcd g).symm)
  obtain ⟨S', hS', hA⟩ := BigPrime.exists_sublist_of_dvd (gs.map (cd p)) (fun g hg ↦ by
      obtain ⟨g, hg1, rfl⟩ := List.mem_map.1 hg
      exact BigPrime.irrChk_sound p (by simp) _ (hgs g hg1).2) (md p q) (by rw [← hprod', h4, h5]; exact dvd_mul_right _ _)
  obtain ⟨S, hS, rfl⟩ := List.sublist_map_iff.1 hS'
  obtain ⟨T, hT⟩ := hS.exists_perm_append
  have mS : ∀ L : List (CPoly ℤ), (∀ g ∈ L, g ∈ gs) → (L.map toPoly).prod.Monic ∧ (L.map toPoly).prod.natDegree = (L.map fun g ↦ g.length - 1).sum := by
    intro L
    induction L with
    | nil => intro _; simp
    | cons g L ih =>
      intro hL
      obtain ⟨a1, a2⟩ := mon g (hgs g (hL g List.mem_cons_self)).1
      obtain ⟨b1, b2⟩ := ih fun x hx ↦ hL x (List.mem_cons_of_mem _ hx)
      rw [List.map_cons, List.prod_cons, List.map_cons, List.sum_cons]
      exact ⟨a1.mul b1, by rw [a1.natDegree_mul b1, a2, b2]⟩
  obtain ⟨s1, s2⟩ := mS S fun g hg ↦ hS.subset hg
  obtain ⟨t1, -⟩ := mS T fun g hg ↦ hT.mem_iff.2 (List.mem_append_right _ hg)
  have hq1 : md p q = md p (S.map toPoly).prod := by
    refine eq_of_monic_of_associated (mq.map _) (s1.map _) ?_
    have : ((S.map (cd p)).map toPoly).prod = md p (S.map toPoly).prod := by
      rw [map_list_prod, List.map_map, List.map_map]; exact congrArg _ (List.map_congr_left fun g _ ↦ hcd g)
    rwa [this] at hA
  have hpr : (gs.map toPoly).prod = (S.map toPoly).prod * (T.map toPoly).prod := by
    rw [(hT.map toPoly).prod_eq, List.map_append, List.prod_append]
  have hH1 : md p H = md p (T.map toPoly).prod := by
    refine mul_left_cancel₀ (mq.map (Int.castRingHom (ZMod p))).ne_zero ?_
    change md p q * md p H = md p q * _
    rw [← h5, ← h4, hpr, map_mul, hq1]
  have hsep : (md p (toPoly F)).Separable := by
    rw [← hcd]
    have hb := egcd_spec (cd p F) (deriv (cd p F))
    set e := (egcd (cd p F) (deriv (cd p F))).1
    have he : trim e ≠ [] := fun h0 ↦ by rw [h0] at hsq; simp at hsq
    have hed : (toPoly e).natDegree = 0 := by have := length_trim he; omega
    have he0 : toPoly e ≠ 0 := fun h0 ↦ he ((trim_eq_nil_iff e).mpr h0)
    have hu : IsUnit (toPoly e) := by
      rw [eq_C_of_natDegree_eq_zero hed] at he0 ⊢
      exact isUnit_C.mpr (isUnit_iff_ne_zero.mpr (C_ne_zero.mp he0))
    obtain ⟨u, hu'⟩ := hu.exists_left_inv
    refine ⟨u * toPoly (egcd (cd p F) (deriv (cd p F))).2.1, u * toPoly (egcd (cd p F) (deriv (cd p F))).2.2, ?_⟩
    rw [toPoly_deriv] at hb
    rw [mul_assoc, mul_assoc, ← mul_add, hb, hu']
  have h6 := hensel_unique (k := k) mq s1 (H := H) (H' := (T.map toPoly).prod) (by rw [← hpr, h3, hH]) hq1 hH1 (by rw [h5] at hsep; exact hsep.isCoprime)
  -- its test
  have hd : q.natDegree = (S.map fun g ↦ g.length - 1).sum := by
    have h7 := congrArg natDegree hq1
    simp only [coe_mapRingHom] at h7
    rwa [mq.natDegree_map, s1.natDegree_map, s2] at h7
  obtain ⟨a, ha, h8⟩ := parts_sound hparts S hS (by omega)
  have h9 : md (p ^ k) (toPoly a) = md (p ^ k) q := by rw [h8, h6]; simp [toPoly_cons]
  have hbd : ∀ i, (q.coeff i).natAbs ≤ 2 ^ (F.length - 1) * size1 F := fun i ↦ by
    have h10 := norm_coeff_le_choose_mul_mahlerMeasure_of_one_le_mahlerMeasure i (q.map (Int.castRingHom ℂ)) (H.map (Int.castRingHom ℂ))
      (one_le_mahlerMeasure_of_ne_zero mH.ne_zero)
    rw [← Polynomial.map_mul, ← hH, mq.natDegree_map, coeff_map] at h10
    have h11 := h10.trans (mul_le_mul_of_nonneg_left (size1_sum (F := F) (by rintro rfl; simp at h2)) (Nat.cast_nonneg _))
    have h12 : ((q.natDegree.choose i : ℕ) : ℝ) ≤ 2 ^ (F.length - 1) := by
      exact_mod_cast (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right two_pos (by omega))
    have h13 : ((q.coeff i).natAbs : ℝ) ≤ 2 ^ (F.length - 1) * size1 F := by
      refine le_trans (le_of_eq ?_) (h11.trans (mul_le_mul_of_nonneg_right h12 (Nat.cast_nonneg _)))
      simp [Nat.cast_natAbs]
    exact_mod_cast h13
  have hc : ∀ i, (a.getD i 0).bmod (p ^ k) = q.coeff i := fun i ↦ by
    have h10 := congrArg (fun P : (ZMod (p ^ k))[X] ↦ P.coeff i) h9
    simp only [coe_mapRingHom, coeff_map, coeff_toPoly, eq_intCast] at h10
    have h11 : (a.getD i 0) % ((p ^ k : ℕ) : ℤ) = q.coeff i % ((p ^ k : ℕ) : ℤ) := (ZMod.intCast_eq_intCast_iff' _ _ _).1 h10
    have h12 := hbd i
    rw [← Int.bmod_eq_of_le_mul_two (x := q.coeff i) (y := p ^ k) (by omega) (by omega), ← Int.emod_bmod, h11, Int.emod_bmod]
  have hd0 : S.map (fun g ↦ g.length - 1) |>.sum |> (· ≠ 0) := by rw [← hd]; omega
  simp only [zero_add, Bool.or_eq_true, decide_eq_true_eq] at ha
  have ha := ha.resolve_left hd0
  rw [noDiv, Bool.or_eq_true] at ha
  have hcq : toPoly (a.map (Int.bmod · (p ^ k))) = q := by
    ext i
    rw [coeff_toPoly, BigPrime.getD_map_zero _ (by simp), hc]
  rcases ha with ha | ha
  · obtain ⟨x, hx, hx2⟩ := List.any_eq_true.1 ha
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    have h10 := hbd i
    rw [← hcq, coeff_toPoly, List.getD_eq_getElem _ _ hi] at h10
    exact absurd h10 (not_le.2 (of_decide_eq_true hx2))
  · rw [Bool.not_eq_true'] at ha
    have e : ∀ l : CPoly ℤ, toPoly (l.map ((↑) : ℤ → ℚ)) = (toPoly l).map (Int.castRingHom ℚ) := fun l ↦ DegCert.toPoly_mapL (Int.castRingHom ℚ) l
    have hdv : toPoly ((a.map (Int.bmod · (p ^ k))).map ((↑) : ℤ → ℚ)) ∣ toPoly (F.map ((↑) : ℤ → ℚ)) := by
      rw [e, e, hcq, hH, Polynomial.map_mul]; exact dvd_mul_right _ _
    have h0 : toPoly ((a.map (Int.bmod · (p ^ k))).map ((↑) : ℤ → ℚ)) ≠ 0 := by
      rw [e, hcq]; exact (mq.map _).ne_zero
    have hr0 : toPoly (divMod (F.map ((↑) : ℤ → ℚ)) ((a.map (Int.bmod · (p ^ k))).map ((↑) : ℤ → ℚ))).2 = 0 := by
      refine Polynomial.eq_zero_of_dvd_of_degree_lt ?_ (divMod_degree_lt _ _ h0)
      have := divMod_spec (F.map ((↑) : ℤ → ℚ)) ((a.map (Int.bmod · (p ^ k))).map ((↑) : ℤ → ℚ))
      rw [← sub_eq_iff_eq_add'] at this
      rw [← this]
      exact dvd_sub hdv (dvd_mul_left _ _)
    rw [(isZero_iff _).2 hr0] at ha
    cases ha

/-! ### The search (nothing is proved about it) -/

/-- Quotient and remainder modulo `m`, for a monic `b`. -/
def divM (m : ℕ) (a b : CPoly ℤ) : CPoly ℤ × CPoly ℤ :=
  let t := b.reverse.tail
  let rec go : ℕ → List ℤ → List ℤ → List ℤ × List ℤ
    | 0, q, r => (q, r)
    | n + 1, q, c :: r => go n (c :: q) ((r.zipIdx).map fun x ↦ match t[x.2]? with
      | some y => (x.1 - c * y) % (m : ℤ)
      | none => x.1)
    | _ + 1, q, [] => (q, [])
  let a := red m a
  let (q, r) := go (a.length + 1 - b.length) [] a.reverse
  (q, r.reverse)

/-- From `F ≡ G H` and `S G + T H ≡ 1` modulo `m` to the same modulo `m ^ 2` (`G`, `H` monic). -/
def liftStep (m : ℕ) (F G H S T : CPoly ℤ) : CPoly ℤ × CPoly ℤ × CPoly ℤ × CPoly ℤ :=
  let n := m * m
  let fix (a : CPoly ℤ) (d : ℕ) : CPoly ℤ := (red n a).take d
  let e := red n (CPoly.sub F (CPoly.mul G H))
  let (q, r) := divM n (CPoly.mul S e) H
  let G' := fix (CPoly.add G (CPoly.add (CPoly.mul T e) (CPoly.mul q G))) G.length
  let H' := fix (CPoly.add H r) H.length
  let b := red n (CPoly.sub (CPoly.add (CPoly.mul S G') (CPoly.mul T H')) [1])
  let (c, d) := divM n (CPoly.mul S b) H'
  (G', H', fix (CPoly.sub S d) (H.length - 1), fix (CPoly.sub T (CPoly.add (CPoly.mul T b) (CPoly.mul c G'))) (G.length - 1))

/-- The factors `gs` of `F` modulo `p`, lifted to the modulus `p ^ 2 ^ j`. -/
def liftAll (p : ℕ) [Fact p.Prime] (j : ℕ) : ℕ → CPoly ℤ → List (CPoly (ZMod p)) → List (CPoly ℤ)
  | _, _, [] => []
  | 0, F, _ => [F]
  | _, F, [_] => [F]
  | n + 1, F, gs =>
    let l := gs.take (gs.length / 2)
    let r := gs.drop (gs.length / 2)
    let up (a : CPoly (ZMod p)) : CPoly ℤ := (CPoly.trim a).map fun c ↦ (c.val : ℤ)
    let G := l.foldr CPoly.mul [1]
    let H := r.foldr CPoly.mul [1]
    let e := CPoly.egcd G H
    let c := ((CPoly.trim e.1).getD 0 1)⁻¹
    let (_, G, H, _, _) := (List.range j).foldl (fun (m, G, H, S, T) _ ↦ (m * m, liftStep m F G H S T)) (p, up G, up H, up (CPoly.smul c e.2.1), up (CPoly.smul c e.2.2))
    liftAll p j n G l ++ liftAll p j n H r

/-- The products `(d, h)` of the irreducible factors of degree `d` modulo `p`; none if `F` is not squarefree modulo `p`. -/
def degreesM (p : ℕ) [Fact p.Prime] (F : CPoly ℤ) : Option (List (ℕ × CPoly (ZMod p))) :=
  let f := cd p F
  if (CPoly.trim (CPoly.egcd f (CPoly.deriv f)).1).length = 1 then some (Kron.ddfP f F.length 1 [0, 1] f) else none

/-- Some numbers without a pattern, from the seed `s`. -/
def noise : ℕ → ℕ → List ℕ
  | 0, _ => []
  | n + 1, s => let s := (s * 1103515245 + 12345) % 2 ^ 31; s / 2 ^ 16 :: noise n s

/-- Splitting of a product of irreducible factors of degree `d` modulo an odd `p`: `w ^ ((p ^ d - 1) / 2) - 1` for polynomials `w` with arbitrary
coefficients (`w = X + a` alone is not enough for a small `p`). -/
def splitM (p : ℕ) [Fact p.Prime] (d : ℕ) : ℕ → ℕ → CPoly (ZMod p) → List (CPoly (ZMod p))
  | 0, _, h => [h]
  | fuel + 1, a, h =>
    let h := Kron.monicP h
    if h.length ≤ d + 1 then [h] else
      let w : CPoly (ZMod p) := (noise (h.length - 1) (a + 1)).map fun c ↦ ((c % p : ℕ) : ZMod p)
      let g := Kron.gcdP h (CPoly.sub (DegCert.powMod h w ((p ^ d - 1) / 2)) [1])
      if 1 < g.length ∧ g.length < h.length then splitM p d fuel (a + 1) g ++ splitM p d fuel (a + 1) (CPoly.divMod h g).1 else splitM p d fuel (a + 1) h

/-- The first `k` primes among the `n` numbers from `p` on modulo which `F` is squarefree, with the numbers of factors. -/
def usable (F : CPoly ℤ) : ℕ → ℕ → ℕ → List (ℕ × ℕ)
  | 0, _, _ => []
  | _, 0, _ => []
  | n + 1, k + 1, p => match degs p with
    | some c => (c, p) :: usable F n k (p + 1)
    | none => usable F n (k + 1) (p + 1)
where
  degs (p : ℕ) : Option ℕ := if hp : p.Prime then
      haveI : Fact p.Prime := ⟨hp⟩
      (degreesM p F).map fun l ↦ (l.map fun t ↦ ((CPoly.trim t.2).length - 1) / t.1).sum
    else none

/-- A prime, an exponent and the lifted factors of the monic polynomial `F`: of the first usable primes, the one with the fewest factors. -/
def liftData (F : CPoly ℤ) : ℕ × ℕ × List (CPoly ℤ) :=
  match (usable F 1000 6 11).mergeSort (fun a b ↦ a.1 ≤ b.1) with
  | [] => (0, 0, [])
  | (_, p) :: _ =>
    if hp : p.Prime then
      haveI : Fact p.Prime := ⟨hp⟩
      let b := (2 * 2 ^ (F.length - 1) * size1 F).log2 + 1
      let j := (b / p.log2).log2 + 1
      (p, 2 ^ j, liftAll p j F.length F (((degreesM p F).getD []).flatMap fun t ↦ splitM p t.1 200 0 t.2))
    else (0, 0, [])

/-- A product of some of the `gs` that lifts to a divisor of `F`, with the quotient. -/
def findDiv (m B b : ℕ) (F : CPoly ℤ) : List (CPoly ℤ) → CPoly ℤ → ℕ → Option (CPoly ℤ × CPoly ℤ)
  | [], a, d =>
    let c := a.map (Int.bmod · m)
    if d = 0 || c.any (fun x ↦ decide (B < x.natAbs)) then none else
      let q := (divM (m * m) F c).1.map (Int.bmod · (m * m))
      if CPoly.beq (CPoly.mul c q) F then some (c, q) else none
  | g :: gs, a, d => (findDiv m B b F gs a d).orElse fun _ ↦
    if b < d + (g.length - 1) then none else findDiv m B b F gs (red m (CPoly.mul g a)) (d + (g.length - 1))

/-! ### Factors of a monic polynomial over `ℤ` -/

/-- The monic irreducible factors of `F`, each certified; none if the search fails, as it does for a repeated factor. -/
def facMonic : ℕ → CPoly ℤ → Option (List (CPoly ℤ))
  | 0, _ => none
  | n + 1, F =>
    let D := liftData F
    if irrL D.1 D.2.1 D.2.2 F then some [F] else
      match findDiv (D.1 ^ D.2.1) (2 ^ (F.length - 1) * size1 F) ((F.length - 1) / 2) F D.2.2 [1] 0 with
      | none => none
      | some (g, q) => if CPoly.beq (CPoly.mul g q) F then do return (← facMonic n g) ++ (← facMonic n q) else none

theorem facMonic_spec : ∀ {n : ℕ} {F : CPoly ℤ} {l : List (CPoly ℤ)}, facMonic n F = some l →
    (l.map toPoly).prod = toPoly F ∧ ∀ g ∈ l, (toPoly g).Monic ∧ Irreducible (toPoly g)
  | 0, F, l, h => by simp [facMonic] at h
  | n + 1, F, l, h => by
    unfold facMonic at h
    dsimp only at h
    split_ifs at h with h1
    · obtain rfl := Option.some.inj h
      simpa using irrL_sound h1
    · split at h
      · cases h
      · rename_i g q _
        split_ifs at h with h2
        obtain ⟨a, ha, h⟩ := Option.bind_eq_some_iff.1 h
        obtain ⟨b, hb, h⟩ := Option.bind_eq_some_iff.1 h
        obtain rfl := Option.some.inj h
        obtain ⟨a1, a2⟩ := facMonic_spec ha
        obtain ⟨b1, b2⟩ := facMonic_spec hb
        refine ⟨?_, fun x hx ↦ (List.mem_append.1 hx).elim (a2 x) (b2 x)⟩
        rw [List.map_append, List.prod_append, a1, b1, ← (beq_iff _ _).1 h2, toPoly_mul]

end VerifiedRisch.Lift
