import VerifiedRisch.R2AnsExists

/-!
# Step 7: `prdeAns` solves the parametric Risch equation on a curve over the constants

`prdeAns_spec`: `PRDESpec` for the basis and rows `prdeAns` returns, with the coefficient
`a = r.1 / r.2` for `r = normFrac fr`; `prdeAns_spec'` states it with `a = fr.1 / fr.2`.
-/

open Polynomial Differential IntermediateField HahnSeries Curves

namespace VerifiedRisch.R2

set_option linter.unusedSectionVars false

open GPoly Ech

variable {α K : Type*} [Field K] [CharZero K] [Differential K] {P : RischOps α}
variable {L : Type*} [Field L] [Algebra K[X] L] [FaithfulSMul K[X] L] [Algebra K L]
  [IsScalarTower K K[X] L] [CharZero L] [Differential L] [DifferentialAlgebra K L]
  {θ : L} {k : ℕ} {fs : Row α}
variable (F : Type*) [Field F] [Algebra K[X] F] [IsFractionRing K[X] F] [Algebra F L]
  [IsScalarTower K[X] F L]

lemma combo_map_neg_right {R : Type*} [CommRing R] (xs ys : List R) :
    combo xs (ys.map fun y ↦ -y) = -combo xs ys := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih => cases ys <;> simp [combo] at ih ⊢; simp [ih]; ring

/-- **The parametric Risch equation on a curve over the constants is solved by `prdeAns`**:
`y′ + a y = Σ cₘ gₘ` (constant `cₘ`) iff `y` is a constant combination of the basis `hs` whose
coefficients, together with the `cₘ`, satisfy the linear `rows`. -/
theorem prdeAns_spec (R : RischField K P) (S : Setup R.M θ k fs) (hC : ∀ c : K, c′ = 0)
    (hD : ∀ p : K[X], (algebraMap K[X] L p)′ = algebraMap K[X] L (derivative p))
    (hK : ∀ y : L, y′ = 0 → ∃ c : K, y = algebraMap K L c)
    (hsp : ⊤ ≤ Submodule.span F (Set.range fun i : Fin (k + 1) ↦ θ ^ (i : ℕ)))
    (hinv : invOk P.O (k + 1) fs ([P.O.one], fYRow P.O (k + 1) fs) = true)
    (o : Ord α) (hl : o.2.length = k + 1) (hs : ∀ r ∈ o.2, rsem R.M r ∈ supp (k + 1))
    (hd : toPoly R.M o.1 ≠ 0) (hdet : (matOf R.M (k + 1) o.2).det ≠ 0)
    (hint : ∀ x, x ∈ ordOf R.M θ k o ↔ IsIntegral K[X] x) (es : List ℤ)
    (hnorm : ∀ y : Fin (k + 1) → F, IntInf K L (∑ i, algebraMap F L (y i) * wv R.M θ k o i) ↔
      ∀ i : Fin (k + 1), y i * tE K F ^ (-es.getD i 0) ∈ infRing K F)
    (fr : GPoly α × GPoly α) (gs : List (El α)) (hgs : ∀ g ∈ gs, ElOk R.M k g) :
    PRDESpec (algebraMap K[X] L (toPoly R.M (normFrac P.O fr).1) /
        algebraMap K[X] L (toPoly R.M (normFrac P.O fr).2))
      (gs.map (esem R.M θ k)) ((prdeAns (k + 1) fs P o es fr gs).1.map (esem R.M θ k))
      ((prdeAns (k + 1) fs P o es fr gs).2.map fun ρ ↦
        ρ.map fun a ↦ algebraMap K L (R.M.sem a)) := by
  classical
  intro y cs hlen hcs
  set M := R.M
  set B := ansBounds (k + 1) P o es fr gs
  set Qc := ansQ P.O (k + 1) o fr gs B.2
  set hsE := ansHs P.O (k + 1) o es Qc B.1
  set r := normFrac P.O fr
  set a := algebraMap K[X] L (toPoly M r.1) / algebraMap K[X] L (toPoly M r.2)
  obtain ⟨-, hmon, -⟩ := normFrac_spec M fr
  have hgW : ∀ g ∈ gs, toPoly M (toW P.O (k + 1) o g).1 ≠ 0 := fun g hg ↦
    (toW_spec' M (θ := θ) hl hs hd hdet g (hgs g hg)).1
  obtain ⟨-, -, -, -, -, hg0, hQ⟩ := ansQ_spec M o fr gs B.2 hgW
  have hQ0 : toPoly M Qc ≠ 0 := by
    rw [hQ]; exact mul_ne_zero hg0 (pow_ne_zero _ hmon.ne_zero)
  have hhs : ∀ h ∈ hsE, ElOk M k h := by
    intro h hh
    simp only [hsE, ansHs, List.mem_flatMap, List.mem_map] at hh
    obtain ⟨i, -, j, -, rfl⟩ := hh
    exact ofW_ok M k o hs hd _ _ hQ0
  have hf : ElOk M k (r.2, [r.1]) := fracEl_ok M k r.1 r.2 hmon.ne_zero
  have hone : toPoly M [P.O.one] = 1 := by simp [GPoly.toPoly_cons, M.sem_one]
  have hD' : ∀ p : K[X], (algebraMap K[X] L p)′ =
      algebraMap K[X] L (implicitDeriv (toPoly M [P.O.one]) p) := fun p ↦ by
    rw [hD, hone]; congr 1
    induction p using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add, map_add, hp, hq]
    | monomial n c =>
      rw [← C_mul_X_pow_eq_monomial, Derivation.leibniz, Derivation.leibniz_pow, implicitDeriv_C,
        implicitDeriv_X, hC, C_0, smul_zero, add_zero, derivative_C_mul_X_pow]
      simp [smul_eq_mul]; ring
  obtain ⟨hcok, hceq⟩ := cols_spec M θ k S hD' hinv _ hf gs hsE hgs hhs
  rw [esem_fracEl, show algebraMap K[X] L (toPoly M r.1) / algebraMap K[X] L (toPoly M r.2) = a
    from rfl] at hceq
  set cols := gs.map (fun g ↦ (g.1, rSmul P.O [P.O.neg P.O.one] g.2)) ++
    hsE.map fun h ↦ elAdd P.O (elDeriv P.O (k + 1) fs (ktW P.O false P.O.one)
      (thetaD P.O (k + 1) fs (ktW P.O false P.O.one)) h) (elMul P.O (k + 1) fs (r.2, [r.1]) h)
  have hrw : (prdeAns (k + 1) fs P o es fr gs).2 = elRows P.O (k + 1) cols := rfl
  have key : ∀ ds : List L, ds.length = hsE.length → (∀ d ∈ ds, d′ = 0) →
      ((∀ ρ ∈ (prdeAns (k + 1) fs P o es fr gs).2.map fun ρ ↦
        ρ.map fun a ↦ algebraMap K L (M.sem a), combo ρ (cs ++ ds) = 0) ↔
      (combo ds (hsE.map (esem M θ k)))′ + a * combo ds (hsE.map (esem M θ k)) =
        combo cs (gs.map (esem M θ k))) := by
    intro ds hdl hds
    have hcd : ∀ x ∈ cs ++ ds, x′ = 0 := fun x hx ↦ by
      rcases List.mem_append.1 hx with h | h
      exacts [hcs x h, hds x h]
    obtain ⟨κ, hκ⟩ := exists_kappa hK _ hcd
    have hlen' : (cs ++ ds).length = cols.length := by
      simp [cols, hlen, hdl]
    rw [List.forall_mem_map, hrw, elRows_iff_L M θ k S cols hcok (cs ++ ds) hlen' κ
      (fun j _ ↦ hκ j), hceq, combo_append _ _ (by rw [hlen, List.length_map, List.length_map])]
    have e1 : combo cs (gs.map fun g ↦ -esem M θ k g) = -combo cs (gs.map (esem M θ k)) := by
      rw [← combo_map_neg_right, List.map_map]; rfl
    have e2 : combo ds (hsE.map fun h ↦ (esem M θ k h)′ + a * esem M θ k h) =
        combo ds ((hsE.map (esem M θ k)).map (·′)) + a * combo ds (hsE.map (esem M θ k)) := by
      rw [← combo_lin, List.map_map]; rfl
    rw [e1, e2, ← deriv_combo_const _ _ hds]
    constructor <;> intro h <;> linear_combination h
  constructor
  · intro hE
    obtain ⟨κ, hκ⟩ := exists_kappa hK cs hcs
    have hy : y′ + a * y = ∑ m ∈ Finset.range gs.length,
        algebraMap K L (κ m) * esem M θ k (gs.getD m ([], [])) := by
      rw [hE, combo_eq_sum, List.length_map]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      rw [hκ, List.getD_eq_getElem _ _ (by simpa using hm), List.getElem_map,
        List.getD_eq_getElem _ _ (Finset.mem_range.1 hm)]
    obtain ⟨c, hc⟩ := ans_exists F R S hC hD hsp o hl hs hd hdet hint es hnorm fr gs hgs y κ hy
    have hdl := length_ansDs (k := k) (O := P.O) o es Qc B.1 fun i j ↦ algebraMap K L (c i j)
    have hds : ∀ d ∈ ansDs (k + 1) (fun i ↦ (B.1 + degZ P.O Qc + es.getD i 0 + 1).toNat)
        (fun i j ↦ algebraMap K L (c i j)), d′ = 0 := by
      intro d hd
      simp only [ansDs, List.mem_flatMap, List.mem_map] at hd
      obtain ⟨i, -, j, -, rfl⟩ := hd
      rw [deriv_algebraMap, hC, map_zero]
    refine ⟨_, by rw [List.length_map]; exact hdl, hds, hc, (key _ hdl hds).2 ?_⟩
    rw [← hc, hE]
  · rintro ⟨ds, hdl, hds, rfl, hrows⟩
    rw [List.length_map] at hdl
    exact (key ds hdl hds).1 hrows

/-- `prdeAns_spec` with the coefficient written as the input fraction `fr.1 / fr.2`. -/
theorem prdeAns_spec' (R : RischField K P) (S : Setup R.M θ k fs) (hC : ∀ c : K, c′ = 0)
    (hD : ∀ p : K[X], (algebraMap K[X] L p)′ = algebraMap K[X] L (derivative p))
    (hK : ∀ y : L, y′ = 0 → ∃ c : K, y = algebraMap K L c)
    (hsp : ⊤ ≤ Submodule.span F (Set.range fun i : Fin (k + 1) ↦ θ ^ (i : ℕ)))
    (hinv : invOk P.O (k + 1) fs ([P.O.one], fYRow P.O (k + 1) fs) = true)
    (o : Ord α) (hl : o.2.length = k + 1) (hs : ∀ r ∈ o.2, rsem R.M r ∈ supp (k + 1))
    (hd : toPoly R.M o.1 ≠ 0) (hdet : (matOf R.M (k + 1) o.2).det ≠ 0)
    (hint : ∀ x, x ∈ ordOf R.M θ k o ↔ IsIntegral K[X] x) (es : List ℤ)
    (hnorm : ∀ y : Fin (k + 1) → F, IntInf K L (∑ i, algebraMap F L (y i) * wv R.M θ k o i) ↔
      ∀ i : Fin (k + 1), y i * tE K F ^ (-es.getD i 0) ∈ infRing K F)
    (fr : GPoly α × GPoly α) (hfr : toPoly R.M fr.2 ≠ 0) (gs : List (El α))
    (hgs : ∀ g ∈ gs, ElOk R.M k g) :
    PRDESpec (algebraMap K[X] L (toPoly R.M fr.1) / algebraMap K[X] L (toPoly R.M fr.2))
      (gs.map (esem R.M θ k)) ((prdeAns (k + 1) fs P o es fr gs).1.map (esem R.M θ k))
      ((prdeAns (k + 1) fs P o es fr gs).2.map fun ρ ↦
        ρ.map fun a ↦ algebraMap K L (R.M.sem a)) := by
  obtain ⟨he, hmon, -⟩ := normFrac_spec R.M fr
  have injR := IsFractionRing.injective K[X] (RatFunc K)
  have injL := FaithfulSMul.algebraMap_injective K[X] L
  have h2 : algebraMap K[X] (RatFunc K) (toPoly R.M fr.2) ≠ 0 :=
    (map_ne_zero_iff _ injR).2 hfr
  have h2' : algebraMap K[X] (RatFunc K) (toPoly R.M (normFrac P.O fr).2) ≠ 0 :=
    (map_ne_zero_iff _ injR).2 hmon.ne_zero
  rw [div_eq_div_iff h2' h2, ← map_mul, ← map_mul] at he
  have he' := congrArg (algebraMap K[X] L) (injR he)
  rw [map_mul, map_mul] at he'
  rw [← (div_eq_div_iff ((map_ne_zero_iff _ injL).2 hmon.ne_zero)
    ((map_ne_zero_iff _ injL).2 hfr)).2 he']
  exact prdeAns_spec F R S hC hD hK hsp hinv o hl hs hd hdet hint es hnorm fr gs hgs

end VerifiedRisch.R2
