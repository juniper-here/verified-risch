import VerifiedRisch.R2HermChain
import VerifiedRisch.R2HermDen

/-!
# One Hermite step, proved (milestone 2, step 5)

`hermStep_some`: when `hermStep` takes a step on `f = Σ Aⱼ wⱼ / D` (`w` an integral basis, every
irreducible factor of `D` normal), it returns `(V^m, B)` and `(C, D′)` with

  `f = (Σ Bⱼ wⱼ / V^m)′ + Σ Cⱼ wⱼ / D′`,

`D′` has normal irreducible factors and multiplicities at most `m`, while `D` has one of
multiplicity `m + 1` (so the multiplicities drop). `hermStep_none`: when it does not, `D` is
squarefree.

The pieces: the gcd chain (`R2HermChain`) gives `V`; the denominator `E` of the derivation matrix
is squarefree with normal factors (`R2HermDen`), so `U = Mf U₀` is coprime to `V` and `E ∣ U V`;
Bronstein's Proposition 2.2 (`R2HermInv`) makes the determinant of the system a unit modulo `V`,
so the adjugate solves it (`adj_solve`), and `V` divides the numerators of `C` exactly.
-/

open Polynomial Differential IsDedekindDomain Matrix

set_option linter.unusedSectionVars false

namespace VerifiedRisch.R2

/-! ### Linear algebra modulo `V` -/

section Mod

variable {K : Type*} [Field K]

/-- Entrywise congruent matrices have congruent determinants. -/
lemma dvd_det_sub {n : ℕ} (A B : Matrix (Fin n) (Fin n) K[X]) (V : K[X])
    (h : ∀ i j, V ∣ A i j - B i j) : V ∣ A.det - B.det := by
  set f := Ideal.Quotient.mk (Ideal.span {V})
  have hAB : f.mapMatrix A = f.mapMatrix B := by
    ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, f]
    rw [Ideal.Quotient.eq, Ideal.mem_span_singleton]; exact h i j
  rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq]
  change f A.det = f B.det
  rw [RingHom.map_det, RingHom.map_det, hAB]

/-- Entrywise congruent matrices have congruent adjugates. -/
lemma dvd_adj_sub {n : ℕ} (A B : Matrix (Fin n) (Fin n) K[X]) (V : K[X])
    (h : ∀ i j, V ∣ A i j - B i j) (i j : Fin n) : V ∣ A.adjugate i j - B.adjugate i j := by
  set f := Ideal.Quotient.mk (Ideal.span {V})
  have hAB : f.mapMatrix A = f.mapMatrix B := by
    ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, f]
    rw [Ideal.Quotient.eq, Ideal.mem_span_singleton]; exact h i j
  rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq]
  have := congrFun (congrFun (congrArg Matrix.adjugate hAB) i) j
  rw [← RingHom.map_adjugate, ← RingHom.map_adjugate] at this
  simpa using this

/-- A unit modulo `V` stays one when changed by a multiple of `V`. -/
lemma isCoprime_of_dvd_sub {a b V : K[X]} (h : IsCoprime a V) (hab : V ∣ b - a) :
    IsCoprime b V := by
  obtain ⟨u, v, huv⟩ := h
  obtain ⟨c, hc⟩ := hab
  exact ⟨u, v - u * c, by linear_combination huv + u * hc⟩

/-- **The adjugate solves the system modulo `V`**: if `d ≡ det N` is a unit modulo `V` and
`Bₖ d ≡ (adj N · A)ₖ`, then `N B ≡ A`. -/
lemma adj_solve {n : ℕ} (N : Matrix (Fin n) (Fin n) K[X]) (V d : K[X]) (hd : V ∣ d - N.det)
    (hcop : IsCoprime d V) (A B : Fin n → K[X])
    (hB : ∀ k, V ∣ B k * d - ∑ j, N.adjugate k j * A j) : ∀ j, V ∣ (N *ᵥ B) j - A j := by
  set f := Ideal.Quotient.mk (Ideal.span {V}) with hf
  have hmod : ∀ x y : K[X], f x = f y ↔ V ∣ x - y := fun x y ↦ by
    rw [Ideal.Quotient.eq, Ideal.mem_span_singleton]
  have hu : IsUnit (f d) := by
    obtain ⟨a, b, hab⟩ := hcop
    refine isUnit_iff_exists_inv.2 ⟨f a, ?_⟩
    have : f (a * d + b * V) = 1 := by rw [hab, map_one]
    rwa [map_add, map_mul, map_mul,
      Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self V), mul_zero, add_zero,
      mul_comm] at this
  set N' := f.mapMatrix N
  have hdet : f d = N'.det := by
    rw [show N'.det = f N.det from (RingHom.map_det f N).symm]; exact (hmod _ _).2 hd
  have hadj : N'.adjugate = N.adjugate.map f := (RingHom.map_adjugate f N).symm
  have hB' : (fun k ↦ f (B k)) * (fun _ ↦ f d) = N'.adjugate *ᵥ (fun j ↦ f (A j)) := by
    funext k
    have := (hmod _ _).2 (hB k)
    rw [map_mul, map_sum] at this
    simp only [Pi.mul_apply, this, mulVec, dotProduct, hadj, map_mul, Matrix.map_apply]
  intro j
  rw [← hmod, RingHom.map_mulVec]
  change (N' *ᵥ fun k ↦ f (B k)) j = f (A j)
  have key : (N' *ᵥ fun k ↦ f (B k)) * (fun _ ↦ f d) = (fun j ↦ f (A j)) * (fun _ ↦ f d) := by
    funext i
    have h1 : (N' *ᵥ ((fun k ↦ f (B k)) * fun _ ↦ f d)) i = (N' *ᵥ fun k ↦ f (B k)) i * f d := by
      simp only [mulVec, dotProduct, Pi.mul_apply, Finset.sum_mul, mul_assoc]
    simp only [Pi.mul_apply]
    rw [← h1, hB', mulVec_mulVec, mul_adjugate, ← hdet]
    simp [mulVec, dotProduct, Matrix.smul_apply, Matrix.one_apply, mul_comm]
  have := congrFun key j
  simp only [Pi.mul_apply] at this
  exact hu.mul_left_inj.1 this

end Mod

/-! ### Small code lemmas -/

section Code

variable {α K : Type*} [Field K] [Differential K] {O : COps α} (M : CField α K O)

open GPoly Ech

local notation "tp" => GPoly.toPoly M

lemma toPoly_monicC (p : GPoly α) :
    tp (monicC O p) = C (M.sem (O.inv (GPoly.lead O (GPoly.trim O p)))) * tp p := by
  simp [monicC]

lemma associated_monicC {p : GPoly α} (hp : tp p ≠ 0) : Associated (tp (monicC O p)) (tp p) := by
  have htr : GPoly.trim O p ≠ [] := fun h ↦ hp ((trim_eq_nil_iff M p).1 h)
  have hl := (natDegree_toPoly_of_trim_ne_nil M htr).2.2
  rw [toPoly_monicC, M.sem_inv]
  exact (associated_unit_mul_left _ _ (isUnit_C.2 (isUnit_iff_ne_zero.2 (inv_ne_zero hl)))).symm
    |>.symm

lemma toPoly_powP (p : GPoly α) (j : ℕ) : tp (powP O p j) = tp p ^ j := by
  induction j with
  | zero => simp [powP, M.sem_one]
  | succ j ih => simp [powP, ih, pow_succ]

lemma dvd_sub_modP (V p : GPoly α) : tp V ∣ tp p - tp (modP O V p) := by
  have := divMod_spec M p V
  refine ⟨tp (GPoly.divMod O p V).1, ?_⟩
  rw [modP, toPoly_trim]; linear_combination this

lemma toPoly_div_mul {num V : GPoly α} {x : K[X]} (hV : tp V ≠ 0) (he : tp num = x)
    (hd : tp V ∣ x) : tp (GPoly.div O num V) * tp V = x := by
  rw [← he]; exact (GPoly.div_mul_of_dvd M num V hV (he ▸ hd)).symm

variable [CharZero K]

/-- **No step means a squarefree denominator.** -/
theorem hermStep_none (n : ℕ) (w : GPoly α) (EM : GPoly α × List (Row α)) (A : Row α)
    (D : GPoly α) (hD0 : tp D ≠ 0) (h : hermStep O n w EM A D = none) : Squarefree (tp D) := by
  unfold hermStep at h
  dsimp only at h
  split_ifs at h with hm0
  · exact squarefree_of_chain_le_one M hD0 (by omega)

end Code

/-! ### The step -/

section Main

open GPoly Ech

variable {α K : Type*} [Field K] [Differential K] [CharZero K] {O : COps α} (M : CField α K O)
  {L : Type*} [Field L] [Algebra K[X] L] [FaithfulSMul K[X] L] [Differential L] (θ : L)
  (k : ℕ) (w : GPoly α) (fs : Row α) (hfs : rsem M fs ∈ supp (k + 1))
  (hθ : θ ^ (k + 1) = -∑ j ∈ Finset.range (k + 1), algebraMap K[X] L (rsem M fs j) * θ ^ j)
  (hD : ∀ p : K[X], (algebraMap K[X] L p)′ =
    algebraMap K[X] L (Differential.implicitDeriv (toPoly M w) p))

attribute [local instance] algKL towerKL

local notation "tp" => GPoly.toPoly M
local notation "alg" => algebraMap K[X] L

variable [IsDedekindDomain (integralClosure K[X] L)] [Module.Finite K[X] (integralClosure K[X] L)]
  [IsFractionRing (integralClosure K[X] L) L]
include hfs hθ hD

/-- **One Hermite step is exact** (see the module doc). -/
theorem hermStep_some (hinv : invOk O (k + 1) fs ([O.one], fYRow O (k + 1) fs) = true)
    {o : Ord α} (hl : o.2.length = k + 1) (hs : ∀ r ∈ o.2, rsem M r ∈ supp (k + 1))
    (hd : tp o.1 ≠ 0) (hli : LinearIndependent K[X] fun i : Fin (k + 1) ↦ wv M θ k o i)
    (hint : ∀ x, x ∈ ordOf M θ k o ↔ IsIntegral K[X] x)
    (A : Row α) (D : GPoly α) (hD0 : tp D ≠ 0)
    (hDn : ∀ p : K[X], Irreducible p → p ∣ tp D → ¬ p ∣ implicitDeriv (tp w) p)
    {Vm D' : GPoly α} {B C : Row α}
    (h : hermStep O (k + 1) w (derivMat O (k + 1) fs w o) A D = some ((Vm, B), (C, D'))) :
    tp Vm ≠ 0 ∧ tp D' ≠ 0 ∧
      (∑ j ∈ Finset.range (k + 1), alg (rsem M A j) * wv M θ k o j) / alg (tp D) =
        ((∑ j ∈ Finset.range (k + 1), alg (rsem M B j) * wv M θ k o j) / alg (tp Vm))′ +
          (∑ j ∈ Finset.range (k + 1), alg (rsem M C j) * wv M θ k o j) / alg (tp D') ∧
      (∀ p : K[X], Irreducible p → p ∣ tp D' → ¬ p ∣ implicitDeriv (tp w) p) ∧
      ∃ m, 1 ≤ m ∧ MultLe (tp D') m ∧ ¬ MultLe (tp D) m := by
  classical
  have injL := FaithfulSMul.algebraMap_injective K[X] L
  have algne : ∀ {p : K[X]}, p ≠ 0 → alg p ≠ 0 := fun hp ↦ (map_ne_zero_iff _ injL).2 hp
  -- the derivation matrix and the basis
  obtain ⟨hE0, hEM⟩ := derivMat_spec M θ k w fs hfs hθ hD hinv hl hs hd
    (det_ne_zero_of_li M hl hs hd hli)
  have hEgood := derivMat_den_good M θ k w fs hfs hθ hD hinv hl hs hd hli hint
  rcases hEMd : derivMat O (k + 1) fs w o with ⟨E, Mx⟩
  rw [hEMd] at h hE0 hEM hEgood
  -- unfold the step
  unfold hermStep at h
  dsimp only at h
  split_ifs at h with hm0
  simp only [Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨⟨rfl, rfl⟩, rfl, rfl⟩ := h
  set ch := gcdChain O D.length D with hch
  set m := ch.length - 1 with hm
  set V := monicC O (ch.getD m [O.one]) with hV
  set U0 := GPoly.div O D (powP O V (m + 1)) with hU0
  set g := GPoly.gcd O E (GPoly.mul O U0 V) with hg
  set Mf := GPoly.div O E g with hMf
  set U := GPoly.mul O Mf U0 with hU
  set UVE := GPoly.div O (GPoly.mul O U V) E with hUVE
  set mUV' := GPoly.mul O (GPoly.mul O [O.natCast m] U) (GPoly.derivT O w V) with hmUV
  set Nr := (List.range (k + 1)).map fun j ↦ mkRow (k + 1) fun l ↦
    modP O V (GPoly.add O (if j = l then GPoly.neg O mUV' else [])
      (GPoly.mul O UVE (ent j (Mx.getD l [])))) with hNr
  set dN := modP O V (detL O (k + 1) Nr) with hdN
  set aN := adjL O (k + 1) Nr with haN
  set A2 := A.map (GPoly.mul O Mf) with hA2
  clear_value A2 aN dN Nr mUV' UVE U Mf g U0 V m ch
  -- the chain: `m + 1` is the highest multiplicity
  have hlen : ch.length = m + 1 := by omega
  have hm1 : 1 ≤ m := by omega
  obtain ⟨hVc0, hVcdeg, hVcsq, hVciff, hVcdvd, -⟩ :=
    chainV_spec M hD0 (show (gcdChain O D.length D).length = m + 1 by rw [← hch]; exact hlen)
  rw [← hch] at hVc0 hVcdeg hVcsq hVciff hVcdvd
  have hmulD := multLe_chain M hD0
  rw [← hch, hlen] at hmulD
  -- `V` is the monic form of the last term
  have hVa : Associated (tp V) (tp (ch.getD m [O.one])) := by
    rw [hV]; exact associated_monicC M hVc0
  have hV0 : tp V ≠ 0 := fun h0 ↦ hVc0 (by rw [← hVa.eq_zero_iff, h0])
  have hVsq : Squarefree (tp V) := hVa.squarefree_iff.2 hVcsq
  have hViff : ∀ p : K[X], Irreducible p → (p ∣ tp V ↔ p ^ (m + 1) ∣ tp D) := fun p hp ↦ by
    rw [hVa.dvd_iff_dvd_right]; exact hVciff p hp
  have hVdvd : tp V ^ (m + 1) ∣ tp D :=
    ((hVa.pow_pow (n := m + 1)).dvd_iff_dvd_left).2 hVcdvd
  have hVdeg : 0 < (tp V).natDegree := by
    rw [natDegree_eq_of_degree_eq (degree_eq_degree_of_associated hVa)]; exact hVcdeg
  -- `D = U₀ V^(m+1)`, `U₀` coprime to `V`
  have hpow0 : tp (powP O V (m + 1)) ≠ 0 := by rw [toPoly_powP]; exact pow_ne_zero _ hV0
  have hDU0 : tp D = tp U0 * tp V ^ (m + 1) := by
    rw [hU0, ← toPoly_powP]
    exact GPoly.div_mul_of_dvd M D _ hpow0 (by rw [toPoly_powP]; exact hVdvd)
  have hU0V : IsCoprime (tp U0) (tp V) := by
    refine isCoprime_of_irreducible_dvd (fun h ↦ hV0 h.2) fun p hp hpU hpV ↦ hmulD p hp ?_
    rw [hDU0, pow_succ']
    exact mul_dvd_mul hpU (pow_dvd_pow_of_dvd hpV _)
  -- `E = Mf g`, `Mf` squarefree and coprime to `U₀ V`
  have hgd := GPoly.egcd_dvd M E (GPoly.mul O U0 V)
  rw [← GPoly.toPoly_gcd, ← hg] at hgd
  have hg0 : tp g ≠ 0 := fun h0 ↦ hE0 (zero_dvd_iff.1 (h0 ▸ hgd.1))
  have hEMf : tp E = tp Mf * tp g := by
    rw [hMf]; exact GPoly.div_mul_of_dvd M E g hg0 hgd.1
  have hgcd : ∀ q : K[X], q ∣ tp E → q ∣ tp U0 * tp V → q ∣ tp g := fun q h1 h2 ↦ by
    rw [hg, GPoly.toPoly_gcd]
    exact GPoly.dvd_egcd M _ _ h1 (by rwa [GPoly.toPoly_mul])
  have hMfE : tp Mf ∣ tp E := ⟨tp g, hEMf⟩
  have hMfsq : Squarefree (tp Mf) := hEgood.2.1.squarefree_of_dvd hMfE
  have hMfc : IsCoprime (tp Mf) (tp U0 * tp V) := by
    refine isCoprime_of_irreducible_dvd (fun h ↦ hMfsq.ne_zero h.1) fun p hp hpM hpUV ↦ ?_
    have hpg : p ∣ tp g := hgcd p (hpM.trans hMfE) hpUV
    exact hp.not_isUnit (hEgood.2.1 p (by rw [hEMf]; exact mul_dvd_mul hpM hpg))
  have hUt : tp U = tp Mf * tp U0 := by rw [hU, GPoly.toPoly_mul]
  have hUV : IsCoprime (tp U) (tp V) := by
    rw [hUt]
    exact IsCoprime.mul_left (hMfc.of_mul_right_right) hU0V
  -- `E Q = U V`
  have hEUV : tp E ∣ tp U * tp V := by
    rw [hEMf, hUt, mul_assoc]
    exact mul_dvd_mul_left _ (by rw [← GPoly.toPoly_mul]; exact hgd.2)
  have hQ : tp E * tp UVE = tp U * tp V := by
    have := GPoly.div_mul_of_dvd M (GPoly.mul O U V) E hE0 (by rwa [GPoly.toPoly_mul])
    rw [GPoly.toPoly_mul] at this
    rw [hUVE, this, mul_comm]; rfl
  have hVn : ∀ p : K[X], Irreducible p → p ∣ tp V → ¬ p ∣ implicitDeriv (tp w) p :=
    fun p hp hpV ↦ hDn p hp (hpV.trans ((dvd_pow_self _ (by omega)).trans hVdvd))
  -- the basis, in `Fin` form
  set b : Fin (k + 1) → L := fun i ↦ wv M θ k o i with hb
  set Mx' : Fin (k + 1) → Fin (k + 1) → K[X] := fun i j ↦ rsem M (Mx.getD i []) j with hMx'
  have hEMF : ∀ i, alg (tp E) * (b i)′ = ∑ j, alg (Mx' i j) * b j := fun i ↦ by
    rw [hEM i i.2, ← Fin.sum_univ_eq_sum_range (fun j ↦ alg (rsem M (Mx.getD i []) j) *
      wv M θ k o j)]
  have hbI : ∀ y : Fin (k + 1) → K[X], ∑ i, alg (y i) * b i ∈ integralClosure K[X] L := by
    intro y
    refine (hint _).1 (Submodule.sum_mem _ fun i _ ↦ ?_)
    rw [← Algebra.smul_def]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hbC : ∀ x : L, IsIntegral K[X] x → ∃ y : Fin (k + 1) → K[X], x = ∑ i, alg (y i) * b i := by
    intro x hx
    obtain ⟨c, hc⟩ := Submodule.mem_span_range_iff_exists_fun K[X] |>.1 ((hint x).2 hx)
    exact ⟨c, by rw [← hc]; simp [Algebra.smul_def, b]⟩
  have hbL : ∀ y : Fin (k + 1) → K[X], ∑ i, alg (y i) * b i = 0 → ∀ i, y i = 0 := by
    intro y hy
    exact Fintype.linearIndependent_iff.1 hli y (by simpa [Algebra.smul_def] using hy)
  -- Proposition 2.2
  set H := hermMat (tp w) (tp UVE) (tp U) (tp V) Mx' m with hH
  have hcopH : IsCoprime H.det (tp V) :=
    hermMat_det_coprime (tp w) hD b hbI hbC hbL (tp E) (tp UVE) (tp U) (tp V) Mx' hEMF hQ hVsq
      hVn hUV hm1
  -- the code's matrix is `H` modulo `V`
  have hmUVt : tp mUV' = (m : K[X]) * tp U * implicitDeriv (tp w) (tp V) := by
    rw [hmUV]; simp [GPoly.toPoly_derivT, M.sem_natCast]
  have hNent : ∀ i j : Fin (k + 1), matOf M (k + 1) Nr i j =
      tp (modP O V (GPoly.add O (if (i : ℕ) = j then GPoly.neg O mUV' else [])
        (GPoly.mul O UVE (ent i (Mx.getD j []))))) := by
    intro i j
    rw [matOf, Matrix.of_apply, hNr, List.getD_eq_getElem _ _ (by simp; omega), List.getElem_map,
      List.getElem_range, rsem_mkRow, if_pos j.2]
  have hcong : ∀ i j, tp V ∣ matOf M (k + 1) Nr i j - H i j := by
    intro i j
    have h1 := dvd_sub_modP M V (GPoly.add O (if (i : ℕ) = j then GPoly.neg O mUV' else [])
      (GPoly.mul O UVE (ent i (Mx.getD j []))))
    have h2 : tp (GPoly.add O (if (i : ℕ) = j then GPoly.neg O mUV' else [])
        (GPoly.mul O UVE (ent i (Mx.getD j [])))) = H i j := by
      rw [hH, hermMat, GPoly.toPoly_add, GPoly.toPoly_mul, ← hmUVt]
      simp only [Fin.val_inj]
      split_ifs <;> simp [rsem, Mx']
    rw [hNent, ← h2]
    have := dvd_neg.2 h1
    rwa [neg_sub] at this
  have hdetN : tp V ∣ tp dN - H.det := by
    have h1 := dvd_det_sub _ _ _ hcong
    have h2 := dvd_sub_modP M V (detL O (k + 1) Nr)
    rw [toPoly_detL] at h2
    rw [hdN]
    have := dvd_sub h1 h2
    rwa [show (matOf M (k + 1) Nr).det - H.det - ((matOf M (k + 1) Nr).det -
      tp (modP O V (detL O (k + 1) Nr))) = tp (modP O V (detL O (k + 1) Nr)) - H.det by ring]
      at this
  have hdNcop : IsCoprime (tp dN) (tp V) := isCoprime_of_dvd_sub hcopH (by
    have := dvd_neg.2 hdetN; rwa [neg_sub] at this)
  -- the solution `B` of the system modulo `V`
  set Brow := mkRow (k + 1) fun l ↦ (solveBezout O dN V (modP O V
    (sumN O (fun j ↦ GPoly.mul O (ent j (aN.getD l [])) (ent j A2)) (k + 1)))).1 with hBrow
  set Bf : Fin (k + 1) → K[X] := fun l ↦ rsem M Brow l with hBf
  set A2' : Fin (k + 1) → K[X] := fun j ↦ tp Mf * rsem M A j with hA2'
  have hA2r : ∀ j, tp (ent j A2) = tp Mf * rsem M A j := fun j ↦ by
    rw [hA2]
    exact (rsem_map M (GPoly.mul O Mf) (by simp) A j).trans (by simp [rsem])
  have hB : ∀ l, tp V ∣ Bf l * tp dN - ∑ j, H.adjugate l j * A2' j := by
    intro l
    have hsb := GPoly.solveBezout_spec M dN V (modP O V
      (sumN O (fun j ↦ GPoly.mul O (ent j (aN.getD l [])) (ent j A2)) (k + 1))) hV0 hdNcop
    have hBl : Bf l = tp (solveBezout O dN V (modP O V
        (sumN O (fun j ↦ GPoly.mul O (ent j (aN.getD l [])) (ent j A2)) (k + 1)))).1 := by
      show rsem M Brow l = _
      rw [hBrow, rsem_mkRow, if_pos l.2]
    have h1 : tp V ∣ Bf l * tp dN - tp (modP O V
        (sumN O (fun j ↦ GPoly.mul O (ent j (aN.getD l [])) (ent j A2)) (k + 1))) :=
      ⟨-tp (solveBezout O dN V (modP O V
        (sumN O (fun j ↦ GPoly.mul O (ent j (aN.getD l [])) (ent j A2)) (k + 1)))).2,
        by rw [hBl]; linear_combination hsb⟩
    have h2 := dvd_sub_modP M V
      (sumN O (fun j ↦ GPoly.mul O (ent j (aN.getD l [])) (ent j A2)) (k + 1))
    have hsum : tp (sumN O (fun j ↦ GPoly.mul O (ent j (aN.getD l [])) (ent j A2)) (k + 1)) =
        ∑ j, (matOf M (k + 1) Nr).adjugate l j * A2' j := by
      rw [toPoly_sumN, ← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [GPoly.toPoly_mul, hA2r, haN, ← rsem_adjL M k Nr l j]; rfl
    have h3 : tp V ∣ ∑ j, (matOf M (k + 1) Nr).adjugate l j * A2' j -
        ∑ j, H.adjugate l j * A2' j := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.dvd_sum fun j _ ↦ by
        rw [← sub_mul]; exact (dvd_adj_sub _ _ _ hcong l j).mul_right _
    rw [hsum] at h2
    have := dvd_add (dvd_sub h1 h2) h3
    convert this using 1; ring
  have hsys := adj_solve H (tp V) (tp dN) hdetN hdNcop A2' Bf hB
  -- `V` divides the numerators of `C`
  set Nsem : ℕ → K[X] := fun j ↦ tp (ent j A2) -
      tp U * tp V * implicitDeriv (tp w) (tp (ent j Brow)) -
      tp UVE * ∑ i ∈ Finset.range (k + 1), tp (ent i Brow) * tp (ent j (Mx.getD i [])) +
      tp mUV' * tp (ent j Brow) with hNsem
  have hNH : ∀ j : Fin (k + 1),
      Nsem j = A2' j - tp U * tp V * implicitDeriv (tp w) (Bf j) - (H *ᵥ Bf) j := by
    intro j
    have hs : ∑ l, tp UVE * Mx' l j * Bf l = tp UVE * ∑ i ∈ Finset.range (k + 1),
        tp (ent i Brow) * tp (ent j (Mx.getD i [])) := by
      rw [Finset.mul_sum, ← Fin.sum_univ_eq_sum_range
        (fun i ↦ tp UVE * (tp (ent i Brow) * tp (ent j (Mx.getD i []))))]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [Mx', Bf, rsem]; ring
    have hHB : (H *ᵥ Bf) j = -(tp mUV' * Bf j) + ∑ l, tp UVE * Mx' l j * Bf l := by
      simp only [hH, hermMat, mulVec, dotProduct, add_mul, Finset.sum_add_distrib, ite_mul,
        zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true, neg_mul, hmUVt]
    rw [hHB, hs]
    simp only [hNsem, hA2r, A2', Bf, rsem]
    ring
  have hNdvd : ∀ j : Fin (k + 1), tp V ∣ Nsem j := fun j ↦ by
    rw [hNH]
    have h1 := hsys j
    have h2 : tp V ∣ tp U * tp V * implicitDeriv (tp w) (Bf j) := ⟨tp U * implicitDeriv (tp w) (Bf j),
      by ring⟩
    have := dvd_add (dvd_neg.2 h1) (dvd_neg.2 h2)
    convert this using 1; ring
  -- the identity
  have hU0ne : tp U0 ≠ 0 := fun h0 ↦ hD0 (by rw [hDU0, h0, zero_mul])
  have hMf0 : tp Mf ≠ 0 := hMfsq.ne_zero
  have hUne : tp U ≠ 0 := by rw [hUt]; exact mul_ne_zero hMf0 hU0ne
  have hD'eq : tp (GPoly.mul O U (powP O V m)) = tp Mf * tp U0 * tp V ^ m := by
    rw [GPoly.toPoly_mul, toPoly_powP, hUt]
  have key : ∀ Crow : Row α, (∀ j < k + 1, rsem M Crow j * tp V = Nsem j) →
      (∑ j ∈ Finset.range (k + 1), alg (rsem M A j) * wv M θ k o j) / alg (tp D) =
        ((∑ j ∈ Finset.range (k + 1), alg (rsem M Brow j) * wv M θ k o j) /
          alg (tp (powP O V m)))′ +
        (∑ j ∈ Finset.range (k + 1), alg (rsem M Crow j) * wv M θ k o j) /
          alg (tp (GPoly.mul O U (powP O V m))) := by
    intro Crow hC
    have hX := hermX_eq (tp w) hD b (tp E) (tp UVE) (tp U) (tp V) Mx' hEMF hQ hV0 hm1 Bf
    have hSB : ∑ kk, alg (Bf kk) * b kk =
        ∑ j ∈ Finset.range (k + 1), alg (rsem M Brow j) * wv M θ k o j :=
      Fin.sum_univ_eq_sum_range (fun j ↦ alg (rsem M Brow j) * wv M θ k o j) (k + 1)
    rw [hSB] at hX
    set SB := ∑ j ∈ Finset.range (k + 1), alg (rsem M Brow j) * wv M θ k o j
    set SA := ∑ j ∈ Finset.range (k + 1), alg (rsem M A j) * wv M θ k o j with hSA
    set SC := ∑ j ∈ Finset.range (k + 1), alg (rsem M Crow j) * wv M θ k o j with hSC
    have hFA : ∀ (f : ℕ → K[X]), ∑ j ∈ Finset.range (k + 1), alg (f j) * wv M θ k o j =
        ∑ j : Fin (k + 1), alg (f j) * b j := fun f ↦
      (Fin.sum_univ_eq_sum_range (fun j ↦ alg (f j) * wv M θ k o j) (k + 1)).symm
    -- `Mf A = U V^(m+1) g′ + V C`
    have hmain : alg (tp Mf) * SA =
        alg (tp U) * alg (tp V) ^ (m + 1) * (SB / alg (tp V) ^ m)′ + alg (tp V) * SC := by
      rw [hX, hSA, hSC, hFA (rsem M A), hFA (rsem M Crow), Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul, ← add_mul, ← map_add]
      congr 2
      rw [mul_comm (tp V), hC j j.2, hNH j]
      simp only [A2', Bf]
      ring
    have hDrel : alg (tp Mf) * alg (tp D) = alg (tp U) * alg (tp V) ^ (m + 1) := by
      rw [← map_mul, ← map_pow, ← map_mul, hDU0, hUt]; ring_nf
    rw [GPoly.toPoly_mul, toPoly_powP, map_mul, map_pow]
    have hD0' := algne hD0
    have hV0' := algne hV0
    have hU' := algne hUne
    have hMf0' := algne hMf0
    have e1 : SA / alg (tp D) = (alg (tp Mf) * SA) / (alg (tp Mf) * alg (tp D)) := by
      rw [mul_div_mul_left _ _ hMf0']
    rw [e1, hmain, hDrel, add_div, mul_div_cancel_left₀ _
      (mul_ne_zero (algne hUne) (pow_ne_zero _ hV0'))]
    congr 1
    rw [pow_succ]
    field_simp
  -- the conclusions
  refine ⟨by rw [toPoly_powP]; exact pow_ne_zero _ hV0,
    by rw [hD'eq]; exact mul_ne_zero (mul_ne_zero hMf0 hU0ne) (pow_ne_zero _ hV0),
    key _ fun j hj ↦ ?_, fun p hp hpd ↦ ?_, m, hm1, ?_, ?_⟩
  · rw [rsem_mkRow, if_pos hj]
    refine toPoly_div_mul M hV0 ?_ (hNdvd ⟨j, hj⟩)
    simp only [GPoly.toPoly_add, GPoly.toPoly_sub, GPoly.toPoly_mul, GPoly.toPoly_derivT,
      toPoly_sumN, hNsem]
  · rw [hD'eq] at hpd
    rcases hp.prime.dvd_or_dvd hpd with h1 | h1
    · rcases hp.prime.dvd_or_dvd h1 with h2 | h2
      · exact hEgood.2.2 p hp (h2.trans hMfE)
      · exact hDn p hp (by rw [hDU0]; exact h2.mul_right _)
    · exact hVn p hp (hp.prime.dvd_of_dvd_pow h1)
  · rw [hD'eq]
    exact multLe_step hm1 hVsq hU0V (fun p hp h ↦ (hViff p hp).2 (hDU0 ▸ h)) hMfsq hMfc
  · intro hML
    have hnu : ¬ IsUnit (tp V) := fun hu ↦ by
      rw [natDegree_eq_zero_of_isUnit hu] at hVdeg; exact lt_irrefl _ hVdeg
    obtain ⟨p, hp, hpV⟩ := WfDvdMonoid.exists_irreducible_factor hnu hV0
    exact hML p hp ((hViff p hp).1 hpV)



end Main

end VerifiedRisch.R2
